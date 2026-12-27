import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s25185 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1597552) (lf 155655) (lf 155655)) (node (lf 15235080355) (lf 81371847065620) (lf 15235080355) (lf 15235080355)) (node (lf 5839167571) (lf 129751902421006) (lf 5839167571) (lf 5839167571)) (lf 1040503)) (node (node (lf 918820095354028164) (lf 125355600674856) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 96768768655502) (lf 15838576691) (lf 96768768655502) (lf 96768768655502)) (node (lf 139103053766813) (lf 8707755000186771390490) (lf 139103053766813) (lf 139103053766813)) (lf 70927023841345)) (node (node (lf 18143619768329) (lf 1008892085954936860) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416622745) (lf 8560009900915381501960) (lf 12416622745) (lf 12416622745)) (node (lf 827491) (lf 8707863098672456384560) (lf 827491) (lf 827491)) (lf 3408153)) (node (node (lf 121506572181645) (lf 806221308240166920) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231053472) (lf 792710505600253964) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 1135037413527748780) (lf 3408215))) (node (node (node (lf 9463472261) (lf 878307492936286266) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 135800021450778) (lf 1384489) (lf 1384489)) (node (lf 12544308438262509879316) (lf 8707556838504631844884) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1121531563521933496)) (node (node (lf 1204243) (lf 13423247412) (lf 1204243) (lf 1204243)) (node (lf 864788446912544936) (lf 1153057309863182440) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 53332690001951) (lf 8707908122574102265882) (lf 53332690001951) (lf 53332690001951)) (lf 141304358969537)) (node (node (lf 828750302635278484) (lf 864793394579767354) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 137451705688242) (lf 999873890375827464) (lf 137451705688242) (lf 137451705688242)) (node (lf 6912794663) (lf 9445795924111591833670) (lf 6912794663) (lf 6912794663)) (lf 3227941)) (node (node (lf 86441664369572614550798358) (lf 1062947927477813256) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8486430125394151096454) (lf 129751768203276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8657969233) (lf 3309929))) (node (node (node (lf 11208351879) (lf 136352529055856) (lf 11208351879) (lf 11208351879)) (node (lf 128105521225897) (lf 10738393120) (lf 128105521225897) (lf 128105521225897)) (node (lf 1108007568553853078) (lf 8191246162823429537812) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2072701)) (node (node (lf 10182836931263069331474) (lf 15436677222) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7852171285) (lf 5903597689503081414664) (lf 7852171285) (lf 7852171285)) (node (lf 9371954918371161129118) (lf 999887084515360800) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3260675)) (node (node (lf 8043618171440365453450) (lf 8265006135112823734324) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1423205656265392156) (lf 5460875833932270125068) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 136904835916005) (lf 122060555403356) (lf 136904835916005) (lf 136904835916005)) (lf 3244349)) (node (node (lf 7010483411371519295630) (lf 9396215820) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1679499) (lf 9445399576558056931342) (lf 1679499) (lf 1679499)) (lf 2007267) (lf 3375481))) (node (node (node (lf 900803497552822404) (lf 98966515908636) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 129754184654988) (lf 2023504) (lf 129754184654988) (lf 129754184654988)) (node (lf 14832853147) (lf 8707908119275567382548) (lf 14832853147) (lf 14832853147)) (lf 1153060609204256988)) (node (node (lf 1677910035) (lf 864774698855563288) (lf 1677910035) (lf 1677910035)) (node (lf 1564839) (lf 8707529810309797806088) (lf 1564839) (lf 1564839)) (node (lf 123710025212065) (lf 891809488611885104) (lf 123710025212065) (lf 123710025212065)) (lf 3326221)) (node (node (lf 2214830093) (lf 109964048597056) (lf 2214830093) (lf 2214830093)) (node (lf 1581121) (lf 84671790792716) (lf 1581121) (lf 1581121)) (node (lf 137454793089250) (lf 9445795942803289505896) (lf 137454793089250) (lf 137454793089250)) (lf 3342663)) (node (node (lf 10625756967207516225564) (lf 806229005224329230) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 663631) (lf 96766553096206) (lf 663631) (lf 663631)) (lf 8121131109) (lf 13087506460)))) (node (node (node (node (lf 1335429) (lf 1026927928699289640) (lf 1335429) (lf 1335429)) (node (lf 19596607528) (lf 990890334245060628) (lf 19596607528) (lf 19596607528)) (node (lf 5839151123) (lf 8707854072781503954958) (lf 5839151123) (lf 5839151123)) (lf 2089207)) (node (node (lf 1171471) (lf 1638572) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 17181335680) (lf 1450033) (lf 1450033)) (node (lf 139103053717661) (lf 999883785980477466) (lf 139103053717661) (lf 139103053717661)) (lf 70927023743041)) (node (node (lf 10330428900450345598996) (lf 837764099294576670) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711688377) (lf 96766150443016) (lf 16711688377) (lf 16711688377)) (node (lf 7852630117) (lf 999907975236288582) (lf 7852630117) (lf 7852630117)) (lf 3162395)) (node (node (lf 990878240020267148) (lf 806232303356608520) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1859779) (lf 108861046964236) (lf 1859779) (lf 1859779)) (lf 8523669551) (lf 3178845))) (node (node (node (lf 1105927) (lf 1135014321366990912) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 999883785980239898) (lf 26940786663433) (lf 26940786663433)) (node (lf 120960574963860) (lf 8117288049742616723476) (lf 120960574963860) (lf 120960574963860)) (lf 8523833435)) (node (node (lf 1812127763) (lf 105565599039546) (lf 1812127763) (lf 1812127763)) (node (lf 105564995944616) (lf 5903588682303826657288) (lf 105564995944616) (lf 105564995944616)) (node (lf 69825364418591) (lf 792721500716531744) (lf 69825364418591) (lf 69825364418591)) (lf 141304224555201)) (node (node (lf 1269787) (lf 125357748748388) (lf 1269787) (lf 1269787)) (node (lf 4362559517) (lf 122054918258696) (lf 4362559517) (lf 4362559517)) (node (lf 9076843046387410583718) (lf 15838576720) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195179)) (node (node (lf 122606352326811) (lf 806225706555179020) (lf 122606352326811) (lf 122606352326811)) (node (lf 15570903238) (lf 8560289126291302236172) (lf 15570903238) (lf 15570903238)) (lf 62129722695729) (lf 3309933))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (node (lf 1044936280432255142) (lf 1062937480976498720) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 6241869907) (lf 990873288056635412) (lf 6241869907) (lf 6241869907)) (lf 114852675792889672658419804)) (node (node (lf 86321931657363) (lf 14227996756) (lf 86321931657363) (lf 86321931657363)) (node (lf 1098979476296319124) (lf 8117206978352254140424) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332690051153) (lf 120957017227296) (lf 53332690051153) (lf 53332690051153)) (lf 3514795)) (node (node (lf 18143888236557) (lf 1008905280094470196) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228243487) (lf 78074720927756) (lf 4228243487) (lf 4228243487)) (node (lf 128108608430249) (lf 129757271130206) (lf 128108608430249) (lf 128108608430249)) (lf 3522881)) (node (node (lf 8191210140627843072142) (lf 990868891822161932) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1794243) (lf 8191048001141289992206) (lf 1794243) (lf 1794243)) (lf 2023651) (lf 3473785))) (node (node (node (lf 900812294652502148) (lf 10469900316) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1433647) (lf 122057803939920) (lf 1433647) (lf 1433647)) (node (lf 14698569883) (lf 87971265249306) (lf 14698569883) (lf 14698569883)) (lf 115457138711704186634616894)) (node (node (lf 5838725143) (lf 9371954879332323426328) (lf 5838725143) (lf 5838725143)) (node (lf 2023591) (lf 84671522357256) (lf 2023591) (lf 2023591)) (node (lf 123709958095008) (lf 990888681219424304) (lf 123709958095008) (lf 123709958095008)) (lf 3293455)) (node (node (lf 51129237020685) (lf 1135012667536048192) (lf 51129237020685) (lf 51129237020685)) (node (lf 70922862469153) (lf 8707556834106585333772) (lf 70922862469153) (lf 70922862469153)) (lf 200119438671981) (lf 3260747)) (node (node (lf 123705863954589) (lf 12013649934) (lf 123705863954589) (lf 123705863954589)) (node (lf 5302181903) (lf 8707655914397899292686) (lf 5302181903) (lf 5302181903)) (lf 7852564565) (lf 13087653934)))) (node (node (node (node (lf 1597575) (lf 1144021519011135528) (lf 1597575) (lf 1597575)) (node (lf 6912598055) (lf 1062947928283119636) (lf 6912598055) (lf 6912598055)) (node (lf 14430134419) (lf 8707908115977032499214) (lf 14430134419) (lf 14430134419)) (lf 113643749955258445950943288)) (node (node (lf 1216014783430770703) (lf 16912842876) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1369129474381430824) (lf 1062970470351863900) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 9298167940976811278492) (lf 120956614574106) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70926621089889)) (node (node (lf 84122774184073) (lf 900815594260381736) (lf 84122774184073) (lf 84122774184073)) (node (lf 9150449853405299277976) (lf 891787498379329544) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 134706081112293) (lf 122059079008326) (lf 134706081112293) (lf 134706081112293)) (lf 3293467)) (node (node (lf 52229017165851) (lf 74774777298952) (lf 52229017165851) (lf 52229017165851)) (node (lf 21744091220) (lf 990868890010124300) (lf 21744091220) (lf 21744091220)) (lf 13503584177087937364014) (lf 3162463))) (node (node (node (lf 2617368583) (lf 1135023667417153620) (lf 2617368583) (lf 2617368583)) (node (lf 3825541129) (lf 1112516661644951578) (lf 3825541129) (lf 3825541129)) (node (lf 1761367) (lf 7305703368091958116372) (lf 1761367) (lf 1761367)) (lf 16980599019)) (node (node (lf 10403094675) (lf 123158187999296) (lf 10403094675) (lf 10403094675)) (node (lf 417811) (lf 76974940848136) (lf 417811) (lf 417811)) (node (lf 140202833862871) (lf 8707655924293503942688) (lf 140202833862871) (lf 140202833862871)) (lf 9482770506747171569856)) (node (node (lf 10404369013426501156891) (lf 123156845953120) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8389091357) (lf 8191345235418162102280) (lf 8389091357) (lf 8389091357)) (node (lf 62129454243941) (lf 1062970465587003472) (lf 62129454243941) (lf 62129454243941)) (lf 3326251)) (node (node (lf 122606352326799) (lf 1112473779751305228) (lf 122606352326799) (lf 122606352326799)) (node (lf 127556839325832) (lf 9445795892225754628108) (lf 127556839325832) (lf 127556839325832)) (lf 70926084153425) (lf 3285391))) (node (node (node (lf 1188972293469052934) (lf 105563317338136) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 19998916654) (lf 16577331248) (lf 19998916654) (lf 19998916654)) (node (lf 8255168603) (lf 120956211920916) (lf 8255168603) (lf 8255168603)) (lf 141304224719085)) (node (node (lf 117110136316053) (lf 16643981424) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515699) (lf 5903624711100845686792) (lf 1515699) (lf 1515699)) (node (lf 53332689952801) (lf 140748226822176) (lf 53332689952801) (lf 53332689952801)) (lf 3227913)) (node (node (lf 1946378261) (lf 8265006138411358617658) (lf 1946378261) (lf 1946378261)) (node (lf 17114341567) (lf 9445372553860781031436) (lf 17114341567) (lf 17114341567)) (node (lf 136904835670185) (lf 140753327095916) (lf 136904835670185) (lf 136904835670185)) (lf 3227973)) (node (node (lf 35736342749209) (lf 1044933529236733964) (lf 35736342749209) (lf 35736342749209)) (node (lf 1925259) (lf 720654011073822734) (lf 1925259) (lf 1925259)) (lf 2056403) (lf 3219847))) (node (node (node (lf 1155085) (lf 105563719991326) (lf 1155085) (lf 1155085)) (node (lf 3288719375) (lf 129754385449040) (lf 3288719375) (lf 3288719375)) (node (lf 53332555816989) (lf 792718202181648410) (lf 53332555816989) (lf 53332555816989)) (lf 1153061709118619838)) (node (node (lf 14429659287) (lf 864785696924631068) (lf 14429659287) (lf 14429659287)) (node (lf 8120639541) (lf 8707556831907562078216) (lf 8120639541) (lf 8120639541)) (node (lf 194620404039779) (lf 120958090969136) (lf 194620404039779) (lf 194620404039779)) (lf 3522835)) (node (node (lf 88521223397517) (lf 1144030867007455316) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197744801) (lf 720652911562194956) (lf 141300197744801) (lf 141300197744801)) (lf 139104127590573) (lf 3211601)) (node (node (lf 106113677893785) (lf 693635709898276884) (lf 106113677893785) (lf 106113677893785)) (node (lf 14966972615) (lf 9530114062) (lf 14966972615) (lf 14966972615)) (lf 16712114357) (lf 1638595)))) (node (node (node (node (lf 1335443) (lf 954870335466537012) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 806241100657721370) (lf 15503515811) (lf 15503515811)) (node (lf 5704933397) (lf 84672327663636) (lf 5704933397) (lf 5704933397)) (lf 141303956185273)) (node (node (lf 927828394254614662) (lf 116559910174766) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 97318524526761) (lf 1112516666208354398) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332690034775) (lf 8191345245313766752282) (lf 53332690034775) (lf 53332690034775)) (lf 116061638510494949099438144)) (node (node (lf 101715094446217) (lf 864790096044884020) (lf 101715094446217) (lf 101715094446217)) (node (lf 1007675) (lf 8707754990291166740488) (lf 1007675) (lf 1007675)) (node (lf 134156258181349) (lf 8707854103567829532742) (lf 134156258181349) (lf 134156258181349)) (lf 3277089)) (node (node (lf 52231030448159) (lf 999897532694511624) (lf 52231030448159) (lf 52231030448159)) (node (lf 1468229558850871302) (lf 1152998479011381260) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 7584194609) (lf 3342687))) (node (node (node (lf 10134560903) (lf 125357412712548) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824393) (lf 98417028759584) (lf 97318121824393) (lf 97318121824393)) (node (lf 122609976533143) (lf 8191147083631627206676) (lf 122609976533143) (lf 122609976533143)) (lf 17114816699)) (node (node (lf 7748434236364146507923) (lf 138551351017536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466515) (lf 8707493781512778776584) (lf 1466515) (lf 1466515)) (node (lf 140202699579551) (lf 8707755003485306273824) (lf 140202699579551) (lf 140202699579551)) (lf 3162371)) (node (node (lf 120407194837147) (lf 1144009971320356910) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389042205) (lf 8707863076682223829000) (lf 8389042205) (lf 8389042205)) (node (lf 62129454227497) (lf 1153043558988234832) (lf 62129454227497) (lf 62129454227497)) (lf 3359031)) (node (node (lf 122606218076303) (lf 76973800554508) (lf 122606218076303) (lf 122606218076303)) (node (lf 1695949) (lf 81373390077966) (lf 1695949) (lf 1695949)) (lf 974931) (lf 3391859))) (node (node (node (lf 110511187370117) (lf 10201464856) (lf 110511187370117) (lf 110511187370117)) (node (lf 19998916654) (lf 999907980940656710) (lf 19998916654) (lf 19998916654)) (node (lf 104576584825608357357961242) (lf 140747421515796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1153060609606975724)) (node (node (lf 7822230220957885309074) (lf 774704908015468568) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2023609) (lf 81372987424776) (lf 2023609) (lf 2023609)) (node (lf 70925010313249) (lf 8707863089876363362336) (lf 70925010313249) (lf 70925010313249)) (lf 3195149)) (node (node (lf 6241361947) (lf 9298167921729048674362) (lf 6241361947) (lf 6241361947)) (node (lf 12819226783) (lf 8191020978444014092300) (lf 12819226783) (lf 12819226783)) (node (lf 1117020816129196200) (lf 8707908158857985982556) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3162439)) (node (node (lf 53330676293657) (lf 1062926485860220940) (lf 53330676293657) (lf 53330676293657)) (node (lf 15906480269) (lf 8707583856803861233678) (lf 15906480269) (lf 15906480269)) (lf 1728691) (lf 3383707))) (node (node (node (lf 17985404941) (lf 102265856147496) (lf 17985404941) (lf 17985404941)) (node (lf 4228243471) (lf 16577691740) (lf 4228243471) (lf 4228243471)) (node (lf 12839492374438441861148) (lf 8560081968405024210970) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2105473)) (node (node (lf 14429708439) (lf 900822190524940316) (lf 14429708439) (lf 14429708439)) (node (lf 8120639529) (lf 720650712538939400) (lf 8120639529) (lf 8120639529)) (node (lf 15504007331) (lf 140749300564016) (lf 15504007331) (lf 15504007331)) (lf 3277077)) (node (node (lf 121506572230797) (lf 9372063005305799114848) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197630113) (lf 8560009903114404757516) (lf 141300197630113) (lf 141300197630113)) (lf 1135037413930598572) (lf 3391829)) (node (node (lf 1008894837821505688) (lf 1112477078823108628) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 184724396580942) (lf 1152999578523009038) (lf 184724396580942) (lf 184724396580942)) (lf 16443547861) (lf 15033983072))))) (node (node (node (node (node (lf 17314234374) (lf 16644595832) (lf 17314234374) (lf 17314234374)) (node (lf 124256760676515) (lf 135799618797588) (lf 124256760676515) (lf 124256760676515)) (node (lf 6107603027) (lf 140747018862606) (lf 6107603027) (lf 6107603027)) (lf 974951)) (node (node (lf 918828891447050372) (lf 12081004596) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 104465417232526) (lf 15839158380) (lf 104465417232526) (lf 104465417232526)) (node (lf 139103322218709) (lf 9445624763136495632410) (lf 139103322218709) (lf 139103322218709)) (lf 70927023808625)) (node (node (lf 18143619751945) (lf 9150593952646429409308) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622837) (lf 8707583853505326350344) (lf 16711622837) (lf 16711622837)) (node (lf 7315726437) (lf 8707908134668730171440) (lf 7315726437) (lf 7315726437)) (lf 3473689)) (node (node (lf 720662262378037388) (lf 806222407751811080) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1153027619828400288) (lf 96766418878476) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 8523751527) (lf 3424599))) (node (node (node (lf 10000343173) (lf 107214866874426) (lf 10000343173) (lf 10000343173)) (node (lf 3288670247) (lf 12013748250) (lf 3288670247) (lf 3288670247)) (node (lf 121510330785941) (lf 6493974571253223391252) (lf 121510330785941) (lf 121510330785941)) (lf 1153058410315186360)) (node (node (lf 1543675923) (lf 116560312827956) (lf 1543675923) (lf 1543675923)) (node (lf 97318457409704) (lf 1153057310131617900) (lf 97318457409704) (lf 97318457409704)) (node (lf 69825498701855) (lf 9445777885523826507802) (lf 69825498701855) (lf 69825498701855)) (lf 141304358772929)) (node (node (lf 828746454143238280) (lf 102266125025338) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1126004372998078618) (lf 1044909887320621064) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 128108608643271) (lf 14764703824) (lf 128108608643271) (lf 128108608643271)) (lf 3309861)) (node (node (lf 88521357615255) (lf 1062924286836965384) (lf 88521357615255) (lf 88521357615255)) (node (lf 8486466154191170060422) (lf 140746884644876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8657969201) (lf 3178861))) (node (node (node (lf 13355835527) (lf 138551552344176) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289417) (lf 16577200160) (lf 128104984289417) (lf 128104984289417)) (node (lf 9076798001593970114710) (lf 8707754996888236507156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658067565)) (node (node (lf 10182981046451145187346) (lf 1638512) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 101167217918100) (lf 6493893499862860808200) (lf 101167217918100) (lf 101167217918100)) (node (lf 9371954918370892693662) (lf 1044923081460154400) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3293443)) (node (node (lf 8043618172539877081226) (lf 864790092018352180) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362592287) (lf 5682236762817187397644) (lf 4362592287) (lf 4362592287)) (node (lf 128108608659657) (lf 127558113624156) (lf 128108608659657) (lf 128108608659657)) (lf 3277117)) (node (node (lf 8191075032088930599054) (lf 16577036300) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1695939) (lf 6493947546356924235790) (lf 1695939) (lf 1695939)) (lf 2007251) (lf 3408249))) (node (node (node (lf 900812293645844612) (lf 13423050780) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 129754184654988) (lf 120958292295760) (lf 129754184654988) (lf 129754184654988)) (node (lf 14967070931) (lf 9445777882225291624468) (lf 14967070931) (lf 14967070931)) (lf 2089087)) (node (node (lf 2080579607) (lf 8486457120597125791768) (lf 2080579607) (lf 2080579607)) (node (lf 1564823) (lf 6493947543058389352456) (lf 1564823) (lf 1564823)) (node (lf 141302345490593) (lf 108863462883376) (lf 141302345490593) (lf 141302345490593)) (lf 3162383)) (node (node (lf 51129505521677) (lf 1008911877164236864) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362477601) (lf 8117261023746805940236) (lf 4362477601) (lf 4362477601)) (lf 1941613) (lf 3162443)) (node (node (lf 10625756967207516209176) (lf 891811142040076302) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 5436465167) (lf 8117360104038119899150) (lf 5436465167) (lf 5436465167)) (lf 8121131093) (lf 13087522846)))) (node (node (node (node (lf 1597573) (lf 107213658914856) (lf 1597573) (lf 1597573)) (node (lf 19596607540) (lf 999897533499818004) (lf 19596607540) (lf 19596607540)) (node (lf 14430150867) (lf 9445723835731228196878) (lf 14430150867) (lf 14430150867)) (lf 2023655)) (node (node (lf 1215997190170861574) (lf 15033794656) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 62125695688745) (lf 999920075568562268) (lf 62125695688745) (lf 62125695688745)) (node (lf 9298167940976811344076) (lf 1044919782925271066) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926889590897)) (node (node (lf 10330428896601853558792) (lf 1144008873956327454) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416524441) (lf 8117360100739585015816) (lf 12416524441) (lf 12416524441)) (node (lf 893029) (lf 1044943972181082182) (lf 893029) (lf 893029)) (lf 3195163)) (node (node (lf 990879889489035404) (lf 891811141637423112) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 21744091220) (lf 8191246158425383026700) (lf 21744091220) (lf 21744091220)) (lf 1648386740367179854) (lf 3195229))) (node (node (node (lf 1006706695) (lf 125357748936804) (lf 1006706695) (lf 1006706695)) (node (lf 3825606697) (lf 999897533902471194) (lf 3825606697) (lf 3825606697)) (node (lf 134154714497172) (lf 8191075026037589147668) (lf 134154714497172) (lf 134154714497172)) (lf 8523833403)) (node (node (lf 5570256915) (lf 13423296570) (lf 5570256915) (lf 5570256915)) (node (lf 1466419) (lf 6493884492663606050824) (lf 1466419) (lf 1466419)) (node (lf 105784551419033653416149022) (lf 96767761055776) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141303956119745)) (node (node (lf 50029859659795) (lf 126457260376166) (lf 50029859659795) (lf 50029859659795)) (node (lf 8389140539) (lf 127552476479496) (lf 8389140539) (lf 8389140539)) (node (lf 1108013067185733798) (lf 17180917840) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3244331)) (node (node (lf 88521357582479) (lf 1112470481216372748) (lf 88521357582479) (lf 88521357582479)) (node (lf 13490503816) (lf 8707863078881247084556) (lf 13490503816) (lf 13490503816)) (lf 70926084186193) (lf 3162479))) (node (node (node (lf 22541666164743) (lf 86871619387416) (lf 22541666164743) (lf 22541666164743)) (node (lf 1044931881915957384) (lf 1112518861070893088) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8255152219) (lf 999880487445594132) (lf 8255152219) (lf 8255152219)) (lf 141304224768237)) (node (node (lf 117108525670547) (lf 14362214486) (lf 117108525670547) (lf 117108525670547)) (node (lf 134152566751380) (lf 8190993954647226564616) (lf 134152566751380) (lf 134152566751380)) (node (lf 70925010329693) (lf 122056528871456) (lf 70925010329693) (lf 70925010329693)) (lf 3547567)) (node (node (lf 2214830107) (lf 9298167918430513791028) (lf 2214830107) (lf 2214830107)) (node (lf 12953575611) (lf 8117206980551277395980) (lf 12953575611) (lf 12953575611)) (node (lf 136904835899593) (lf 140752387571806) (lf 136904835899593) (lf 136904835899593)) (lf 3547567)) (node (node (lf 8191210140077751713934) (lf 999897532962947084) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1925315) (lf 8707556835206096961550) (lf 1925315) (lf 1925315)) (lf 2023635) (lf 3506553))) (node (node (node (lf 1155211) (lf 138548935098396) (lf 1155211) (lf 1155211)) (node (lf 3288719375) (lf 135804584968272) (lf 3288719375) (lf 3288719375)) (node (lf 16846119067) (lf 8117288053041151606810) (lf 16846119067) (lf 16846119067)) (lf 141304358985951)) (node (node (lf 10268893331) (lf 9371657643955939688476) (lf 10268893331) (lf 10268893331)) (node (lf 2023575) (lf 8117261021547782684680) (lf 2023575) (lf 2023575)) (node (lf 1153045214564941984) (lf 999895880608383024) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326223)) (node (node (lf 6241361941) (lf 1144019866925006912) (lf 6241361941) (lf 6241361941)) (node (lf 96718788228421268019740704) (lf 9445426597056309575692) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 200119438647396) (lf 3293515)) (node (node (lf 106113677910169) (lf 9530433550) (lf 106113677910169) (lf 106113677910169)) (node (lf 778319) (lf 891790796914212878) (lf 778319) (lf 778319)) (lf 16980582645) (lf 13087703092)))) (node (node (node (node (lf 1204363) (lf 13423370412) (lf 1204363) (lf 1204363)) (node (lf 11745435815) (lf 1112518860265586708) (lf 11745435815) (lf 11745435815)) (node (lf 8043744303020015894674) (lf 5903651739295679725588) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 13872528070710259515448)) (node (node (lf 9961593105864873598982) (lf 17047060606) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1369155862660497448) (lf 1062970466325332060) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 9298154428528259072156) (lf 122056126218266) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70926621089857)) (node (node (lf 88520954929289) (lf 109962437984296) (lf 88520954929289) (lf 88520954929289)) (node (lf 1531963) (lf 108860778528776) (lf 1531963) (lf 1531963)) (node (lf 129757943210210) (lf 129755660517446) (lf 129757943210210) (lf 129757943210210)) (lf 3326235)) (node (node (lf 18144022421519) (lf 135798813491208) (lf 18144022421519) (lf 18144022421519)) (node (lf 1630279) (lf 999876089399083020) (lf 1630279) (lf 1630279)) (lf 7584194665) (lf 3211615))) (node (node (node (lf 4764852231) (lf 123158389456992) (lf 4764852231) (lf 4764852231)) (node (lf 7046897705) (lf 1112518860668239898) (lf 7046897705) (lf 7046897705)) (node (lf 52232641372183) (lf 792714903646765076) (lf 52232641372183) (lf 52232641372183)) (lf 16980598971)) (node (node (lf 14161191059) (lf 125357211287616) (lf 14161191059) (lf 14161191059)) (node (lf 1482931) (lf 8117197971152999383048) (lf 1482931) (lf 1482931)) (node (lf 123710025162911) (lf 108862389141536) (lf 123710025162911) (lf 123710025162911)) (lf 1157564759124213952)) (node (node (lf 10404369013426366930962) (lf 138550008840304) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4362510365) (lf 8560280116893024223240) (lf 4362510365) (lf 4362510365)) (node (lf 66528037642343) (lf 1153042459476590672) (lf 66528037642343) (lf 66528037642343)) (lf 3178801)) (node (node (lf 122608365609119) (lf 806241099718197260) (lf 122608365609119) (lf 122608365609119)) (node (lf 15570903176) (lf 5682263785514463297550) (lf 15570903176) (lf 15570903176)) (lf 62129454063665) (lf 3309935))) (node (node (node (lf 145138219417609) (lf 13423018008) (lf 145138219417609) (lf 145138219417609)) (node (lf 2441262) (lf 13289021510) (lf 2441262) (lf 2441262)) (node (lf 6376087579) (lf 122055723565076) (lf 6376087579) (lf 6376087579)) (lf 141304224719069)) (node (node (lf 117110136348821) (lf 16912449648) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564857) (lf 6493920521460625080328) (lf 1564857) (lf 1564857)) (node (lf 70925010329633) (lf 8191345248612301635616) (lf 70925010329633) (lf 70925010329633)) (lf 3293449)) (node (node (lf 51129237069845) (lf 864793390553235514) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325103) (lf 5682263784414951669772) (lf 12819325103) (lf 12819325103)) (node (lf 1117020816129425576) (lf 8560289170271767347292) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3260741)) (node (node (lf 53328528793625) (lf 1044912087350706188) (lf 53328528793625) (lf 53328528793625)) (node (lf 8634058124478226382986) (lf 87970459942926) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 2056371) (lf 3416479))) (node (node (node (lf 17985404941) (lf 13423067166) (lf 17985404941) (lf 17985404941)) (node (lf 385063) (lf 129750358917200) (lf 385063) (lf 385063)) (node (lf 51133398294557) (lf 96767358402586) (lf 51133398294557) (lf 51133398294557)) (lf 9445881521099733975230)) (node (node (lf 10671546515) (lf 8264925057125391384604) (lf 10671546515) (lf 10671546515)) (node (lf 4362543145) (lf 9445426594857286320136) (lf 4362543145) (lf 4362543145)) (node (lf 15504023779) (lf 122057602613296) (lf 15504023779) (lf 15504023779)) (lf 3178773)) (node (node (lf 121506840682651) (lf 136352864600176) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115288670369) (lf 87970325725196) (lf 106115288670369) (lf 106115288670369)) (lf 130307497500845) (lf 3244369)) (node (node (lf 123708011454621) (lf 806229005626982420) (lf 123708011454621) (lf 123708011454621)) (node (lf 13893165199) (lf 990869989521752078) (lf 13893165199) (lf 13893165199)) (lf 16980549861) (lf 14228676692)))) (node (node (node (node (lf 1597587) (lf 107214464221236) (lf 1597587) (lf 1597587)) (node (lf 11745419399) (lf 792718204798894106) (lf 11745419399) (lf 11745419399)) (node (lf 7852499029) (lf 8117261028144852451348) (lf 7852499029) (lf 7852499029)) (lf 1153058410315284712)) (node (node (lf 927837190347636870) (lf 11677859886) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 106114751783085) (lf 1153057309192093790) (lf 106114751783085) (lf 106114751783085)) (node (lf 69825498701915) (lf 8560280126788628873242) (lf 69825498701915) (lf 69825498701915)) (lf 141304359002361)) (node (node (lf 101715631349897) (lf 109963243782196) (lf 101715631349897) (lf 101715631349897)) (node (lf 8254873627) (lf 9445624753240890982408) (lf 8254873627) (lf 8254873627)) (node (lf 1892455) (lf 9445723866517553774662) (lf 1892455) (lf 1892455)) (lf 3326241)) (node (node (lf 52228882915343) (lf 1044933528968298504) (lf 52228882915343) (lf 52228882915343)) (node (lf 127007486189767) (lf 120955675049996) (lf 127007486189767) (lf 127007486189767)) (lf 8657969257) (lf 3440993))) (node (node (node (lf 11208302727) (lf 1117018065000661092) (lf 11208302727) (lf 11208302727)) (node (lf 128104984289447) (lf 87968916832288) (lf 128104984289447) (lf 128104984289447)) (node (lf 1108007568553951430) (lf 891794095449096212) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16846250171)) (node (node (lf 1220629) (lf 14228717652) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 9445363544462503018504) (lf 1482805) (lf 1482805)) (node (lf 9371954918371161194702) (lf 9445624766435030515744) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3195139)) (node (node (lf 6862900449933387776138) (lf 900822192135553076) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1423172670513905692) (lf 9445732839631948070920) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 66527500738601) (lf 1062977062656868432) (lf 66527500738601) (lf 66527500738601)) (lf 3408183)) (node (node (lf 122608365592731) (lf 135799081926668) (lf 122608365592731) (lf 122608365592731)) (node (lf 1679555) (lf 8117234003248553295886) (lf 1679555) (lf 1679555)) (lf 111830139851395718072385586) (lf 3506547))) (node (node (node (lf 110512261111941) (lf 139648178307096) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304007577741) (lf 1062958375723958342) (lf 130304007577741) (lf 130304007577741)) (node (lf 14967087323) (lf 8191345242015231868948) (lf 14967087323) (lf 14967087323)) (lf 1153060609606975708)) (node (node (lf 7822230218758660702340) (lf 6641530511643681980440) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564851) (lf 8117233999950018412552) (lf 1564851) (lf 1564851)) (node (lf 70925010214945) (lf 9445732852826087604256) (lf 70925010214945) (lf 70925010214945)) (lf 3244301)) (node (node (lf 18143888187405) (lf 9371954898024021098554) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325167) (lf 8559955859918876213260) (lf 17114325167) (lf 17114325167)) (node (lf 1117020815994978472) (lf 9445777921807710224476) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3211591)) (node (node (lf 10625612834976808796184) (lf 1153019920293822476) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1695823) (lf 9445453619753585475598) (lf 1695823) (lf 1695823)) (lf 9224480056518695862450) (lf 3309953))) (node (node (node (lf 95118293049477) (lf 105564391079976) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318524477583) (lf 15570108467) (lf 97318524477583) (lf 97318524477583)) (node (lf 12839492372788973043740) (lf 891797393983979546) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023841401)) (node (node (lf 14429642887) (lf 8265006121918684200988) (lf 14429642887) (lf 14429642887)) (node (lf 8120639513) (lf 87970057289736) (lf 8120639513) (lf 8120639513)) (node (lf 8634112179769926238370) (lf 8191345257408394657840) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3293461)) (node (node (lf 88521223348365) (lf 1144039658134306916) (lf 88521223348365) (lf 88521223348365)) (node (lf 869299194036617376) (lf 8707583855704349605900) (lf 869299194036617376) (lf 869299194036617376)) (lf 1067481769849749676) (lf 3490133)) (node (node (lf 1008911880453079196) (lf 806241100255068180) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 184725470322766) (lf 120955809267726) (lf 184725470322766) (lf 184725470322766)) (lf 16443547829) (lf 15301959780))))) (node (node (node (node (node (lf 1106053) (lf 16913031292) (lf 1106053) (lf 1106053)) (node (lf 6778429481) (lf 12013699092) (lf 6778429481) (lf 6778429481)) (node (lf 5704933395) (lf 8191345238716696985614) (lf 5704933395) (lf 5704933395)) (lf 974935)) (node (node (lf 918828892453707914) (lf 12483657786) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 855780697969049742) (lf 15838666860) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 139103322218701) (lf 10335420442) (lf 139103322218701) (lf 139103322218701)) (lf 70927023808609)) (node (node (lf 31338296188949) (lf 9371954881531346681884) (lf 31338296188949) (lf 31338296188949)) (node (lf 12953526441) (lf 9445453616455050592264) (lf 12953526441) (lf 12953526441)) (node (lf 7315726437) (lf 13288210502) (lf 7315726437) (lf 7315726437)) (lf 3490073)) (node (node (lf 990879889489084564) (lf 806225706286743560) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630403) (lf 8191147079233580695564) (lf 1630403) (lf 1630403)) (lf 7584145455) (lf 3539287))) (node (node (node (lf 10000375941) (lf 954870336271843392) (lf 10000375941) (lf 10000375941)) (node (lf 2751782921) (lf 16577151002) (lf 2751782921) (lf 2751782921)) (node (lf 134705007206549) (lf 720657309608706068) (lf 134705007206549) (lf 134705007206549)) (lf 8389615707)) (node (node (lf 1812111379) (lf 136351522422836) (lf 1812111379) (lf 1812111379)) (node (lf 105564995961004) (lf 5460866824533992112136) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232909938719) (lf 9445795899922336022554) (lf 52232909938719) (lf 52232909938719)) (lf 141304224751841)) (node (node (lf 828750302635278472) (lf 105564659908672) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 137451504287898) (lf 1062924286098538504) (lf 137451504287898) (lf 137451504287898)) (node (lf 128108608413863) (lf 14898937936) (lf 128108608413863) (lf 128108608413863)) (lf 3457321)) (node (node (lf 88521357615247) (lf 1153057303420731400) (lf 88521357615247) (lf 88521357615247)) (node (lf 8486466157489704943750) (lf 8191345237617185357836) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7583965233) (lf 3195245))) (node (node (node (lf 13355901063) (lf 139651063988336) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160329) (lf 1062937480237834272) (lf 128105521160329) (lf 128105521160329)) (node (lf 1794139) (lf 9445624759837960749076) (lf 1794139) (lf 1794139)) (lf 8658067549)) (node (node (lf 10182981059645553156114) (lf 17047289982) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 134152768102578) (lf 7305550239107557474312) (lf 134152768102578) (lf 134152768102578)) (node (lf 9371950412022486253726) (lf 1062937480238071840) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3318163)) (node (node (lf 1286173) (lf 1135017069340753972) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 6493893502061884063756) (lf 4228341791) (lf 4228341791)) (node (lf 128108608659625) (lf 129757136912476) (lf 128108608659625) (lf 128108608659625)) (lf 3309885)) (node (node (lf 8191210140627843104918) (lf 990868890009886732) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1794255) (lf 693632413309550606) (lf 1794255) (lf 1794255)) (lf 2007219) (lf 3424633))) (node (node (node (lf 7379454317793297612932) (lf 116558702215196) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15839109260) (lf 120954265763920) (lf 15839109260) (lf 15839109260)) (node (lf 16846151899) (lf 9445795896623801139220) (lf 16846151899) (lf 16846151899)) (lf 8658083935)) (node (node (lf 5838675991) (lf 954846691403137048) (lf 5838675991) (lf 5838675991)) (node (lf 2023615) (lf 7305604282303086018568) (lf 2023615) (lf 2023615)) (node (lf 141302345474209) (lf 8117459201921619902512) (lf 141302345474209) (lf 141302345474209)) (lf 3211535)) (node (node (lf 6241394717) (lf 9298167925027583557696) (lf 6241394717) (lf 6241394717)) (node (lf 8657575985) (lf 8191048000041778364428) (lf 8657575985) (lf 8657575985)) (lf 68727060930661) (lf 3195211)) (node (node (lf 88521357631641) (lf 1112497969141694478) (lf 88521357631641) (lf 88521357631641)) (node (lf 6375989319) (lf 8191147080333092323342) (lf 6375989319) (lf 6375989319)) (lf 8121131061) (lf 13087604776)))) (node (node (node (node (lf 1138823) (lf 1116999921246863400) (lf 1138823) (lf 1138823)) (node (lf 3154452519) (lf 1044933529773604884) (lf 3154452519) (lf 3154452519)) (node (lf 14295916691) (lf 8707863079980758712334) (lf 14295916691) (lf 14295916691)) (lf 2023639)) (node (node (lf 1216014782356905990) (lf 15302230116) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 62126769446959) (lf 1044956071842349148) (lf 62126769446959) (lf 62126769446959)) (node (lf 8265136760400524181660) (lf 1062934181703188506) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70926889590849)) (node (node (lf 10330428900450345598984) (lf 1144001175227334686) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16711622825) (lf 8191147077034557440008) (lf 16711622825) (lf 16711622825)) (node (lf 958565) (lf 1153030364848586822) (lf 958565) (lf 958565)) (lf 3244315)) (node (node (lf 1302559) (lf 74772159815688) (lf 1302559) (lf 1302559)) (node (lf 2654292) (lf 9445624755439914237964) (lf 2654292) (lf 2654292)) (lf 1648379043114500142) (lf 3277149))) (node (node (node (lf 4764803079) (lf 13423370352) (lf 4764803079) (lf 4764803079)) (node (lf 3288670217) (lf 999883787658313754) (lf 3288670217) (lf 3288670217)) (node (lf 1098999269653364884) (lf 8560009907512451268628) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8255135803)) (node (node (lf 82814444134824463330082835) (lf 12483166266) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 434227) (lf 7305541231908302716936) (lf 434227) (lf 434227)) (node (lf 105785658228184424664121374) (lf 8117360113933724549152) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 1157564759124410592)) (node (node (lf 10404224882845128286226) (lf 13423181936) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959857181) (lf 129751499767816) (lf 3959857181) (lf 3959857181)) (node (lf 1108012517094375590) (lf 999920069864292432) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3260715)) (node (node (lf 122606352326807) (lf 806229005090111500) (lf 122606352326807) (lf 122606352326807)) (node (lf 127556839325832) (lf 9445732841830971326476) (lf 127556839325832) (lf 127556839325832)) (lf 70926084186161) (lf 3211631))) (node (node (node (lf 145137145552902) (lf 98966247473176) (lf 145137145552902) (lf 145137145552902)) (node (lf 1044936279962468488) (lf 12013928496) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6241869851) (lf 1044916484390387732) (lf 6241869851) (lf 6241869851)) (lf 141304224768221)) (node (node (lf 86321931657349) (lf 15033303136) (lf 86321931657349) (lf 86321931657349)) (node (lf 974871) (lf 8707502788712033533960) (lf 974871) (lf 974871)) (node (lf 53332690051105) (lf 127554087092256) (lf 53332690051105) (lf 53332690051105)) (lf 3178761)) (node (node (lf 51129505521691) (lf 1135006070466281524) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953575599) (lf 8190993956846249820172) (lf 12953575599) (lf 12953575599)) (node (lf 136904835899561) (lf 129757942218856) (lf 136904835899561) (lf 136904835899561)) (lf 3178821)) (node (node (lf 1318945) (lf 1112511163147206668) (lf 1318945) (lf 1318945)) (node (lf 1925339) (lf 9445426598155821203470) (lf 1925339) (lf 1925339)) (lf 2023603) (lf 3539321))) (node (node (node (lf 1171595) (lf 11544018974) (lf 1171595) (lf 1171595)) (node (lf 401455) (lf 135805256138832) (lf 401455) (lf 401455)) (node (lf 1810525) (lf 8707583863400931000346) (lf 1810525) (lf 1810525)) (lf 141304358756543)) (node (node (lf 10671562903) (lf 810742501396086812) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361316282518) (lf 8191047997842755108872) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140752589668512) (lf 1044931877553176624) (lf 140752589668512) (lf 140752589668512)) (lf 3391763)) (node (node (lf 6241361933) (lf 1035944475950366804) (lf 6241361933) (lf 6241361933)) (node (lf 106115691323553) (lf 6493974566855176880140) (lf 106115691323553) (lf 106115691323553)) (lf 130307900350637) (lf 3342667)) (node (node (lf 123705863954585) (lf 990890333842407438) (lf 123705863954585) (lf 123705863954585)) (node (lf 6375989263) (lf 108861181181966) (lf 6375989263) (lf 6375989263)) (lf 16712114405) (lf 13087752250)))) (node (node (node (node (lf 1335435) (lf 878304193998700596) (lf 1335435) (lf 1335435)) (node (lf 15503532199) (lf 1112477079225761818) (lf 15503532199) (lf 15503532199)) (node (lf 1744981) (lf 7305604288900155785236) (lf 1744981) (lf 1744981)) (lf 13872496543863466164280)) (node (node (lf 113811198828687) (lf 98967723868206) (lf 113811198828687) (lf 113811198828687)) (node (lf 1369155863667154990) (lf 1112518865097424988) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 9298167940976408625308) (lf 127553684439066) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70926620958785)) (node (node (lf 88520954912905) (lf 95669055258670) (lf 88520954912905) (lf 88520954912905)) (node (lf 516155) (lf 8117459179931387346952) (lf 516155) (lf 516155)) (node (lf 134155989721314) (lf 140750776959046) (lf 134155989721314) (lf 134155989721314)) (lf 3440927)) (node (node (lf 34636831121423) (lf 12013600776) (lf 34636831121423) (lf 34636831121423)) (node (lf 1468229559387799623) (lf 1044912086343876620) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 8657969261) (lf 3277151))) (node (node (node (lf 4764917767) (lf 1135030264486920288) (lf 4764917767) (lf 4764917767)) (node (lf 7046766601) (lf 1153019921233346586) (lf 7046766601) (lf 7046766601)) (node (lf 12618104422856248672278) (lf 96766955749396) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17114816747)) (node (node (lf 10403111059) (lf 12885819456) (lf 10403111059) (lf 10403111059)) (node (lf 1532083) (lf 8190984947447971807240) (lf 1532083) (lf 1532083)) (node (lf 140202833862815) (lf 8117459193125526880288) (lf 140202833862815) (lf 140202833862815)) (lf 1157564758855778496)) (node (node (lf 87421711769747) (lf 864786793483468846) (lf 87421711769747) (lf 87421711769747)) (node (lf 8389140533) (lf 8707854069482969071624) (lf 8389140533) (lf 8389140533)) (node (lf 62129454243881) (lf 1044957166320730192) (lf 62129454243881) (lf 62129454243881)) (lf 3211569)) (node (node (lf 87421577519247) (lf 891811141905858572) (lf 87421577519247) (lf 87421577519247)) (node (lf 745551) (lf 6493920524759159963662) (lf 745551) (lf 745551)) (lf 70926083956785) (lf 3342703))) (node (node (node (lf 110512261111943) (lf 125354526933016) (lf 110512261111943) (lf 110512261111943)) (node (lf 19998916654) (lf 990900781685899334) (lf 19998916654) (lf 19998916654)) (node (lf 6107586587) (lf 127553281785876) (lf 6107586587) (lf 6107586587)) (lf 141304224653533)) (node (node (lf 6641530511650192507012) (lf 17046683760) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515687) (lf 7305577260705321746440) (lf 1515687) (lf 1515687)) (node (lf 70925010313297) (lf 8707854082677108604960) (lf 70925010313297) (lf 70925010313297)) (lf 3326217)) (node (node (lf 1946378253) (lf 9371810782835944980538) (lf 1946378253) (lf 1946378253)) (node (lf 12819325087) (lf 666609716033650700) (lf 12819325087) (lf 12819325087)) (node (lf 1049465172316979368) (lf 8707863122861712195676) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3293509)) (node (node (lf 53330676293663) (lf 1112516660705427468) (lf 53330676293663) (lf 53330676293663)) (node (lf 15906611405) (lf 8117288046444081840142) (lf 15906611405) (lf 15906611405)) (lf 1859795) (lf 3539325))) (node (node (node (lf 2195469) (lf 11544100904) (lf 2195469) (lf 2195469)) (node (lf 516143) (lf 135805524607056) (lf 516143) (lf 516143)) (node (lf 68725987057749) (lf 8117360110635189665818) (lf 68725987057749) (lf 68725987057749)) (lf 1153061708849987774)) (node (node (lf 14429642899) (lf 7084360458003596869660) (lf 14429642899) (lf 14429642899)) (node (lf 8120705081) (lf 6493974564656153624584) (lf 8120705081) (lf 8120705081)) (node (lf 15369789603) (lf 127555160834096) (lf 15369789603) (lf 15369789603)) (lf 3195157)) (node (node (lf 86322065875085) (lf 138551887888496) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197695665) (lf 8117288045344570212364) (lf 141300197695665) (lf 141300197695665)) (lf 139104127393965) (lf 3293521)) (node (node (lf 123708011454617) (lf 693635714461679636) (lf 123708011454617) (lf 123708011454617)) (node (lf 14966972559) (lf 999877188910710798) (lf 14966972559) (lf 14966972559)) (lf 16980549845) (lf 14362894422)))) (node (node (node (node (lf 1597603) (lf 1135014320561684532) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 891811142845382682) (lf 15503581351) (lf 15503581351)) (node (lf 6241820693) (lf 8191048004439824875540) (lf 6241820693) (lf 6241820693)) (lf 9445854497302812360888)) (node (node (lf 927837191354310794) (lf 102266661453876) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 106114751783081) (lf 1062977067421630568) (lf 106114751783081) (lf 106114751783081)) (node (lf 53332690034719) (lf 8707854079378573721626) (lf 53332690034719) (lf 53332690034719)) (lf 141304359002337)) (node (node (lf 6789122479188201341064) (lf 1026919682630516788) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001528610971) (lf 9127460872) (lf 138001528610971) (lf 138001528610971)) (node (lf 7047274567) (lf 8707863110767084290118) (lf 7047274567) (lf 7047274567)) (lf 3178789)) (node (node (lf 52228882882575) (lf 1112516660436992008) (lf 52228882882575) (lf 52228882882575)) (node (lf 127008023060679) (lf 122055186694156) (lf 127008023060679) (lf 127008023060679)) (lf 7584161873) (lf 3514795))) (node (node (node (lf 13355786375) (lf 1135032463510175844) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402121) (lf 135800424103968) (lf 128104447402121) (lf 128104447402121)) (node (lf 1108007568553951382) (lf 108861583835156) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16846119099)) (node (node (lf 46730922074131) (lf 14362935382) (lf 46730922074131) (lf 46730922074131)) (node (lf 3825639445) (lf 5460875831733246869512) (lf 3825639445) (lf 3825639445)) (node (lf 8265145767599913156766) (lf 10738073632) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3227907)) (node (node (lf 8043492070650799079562) (lf 8264979113515059462196) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1423205656265441308) (lf 8707908112678497615880) (lf 1423205656265441308) (lf 1423205656265441308)) (node (lf 66528037642281) (lf 1153049056546455632) (lf 66528037642281) (lf 66528037642281)) (lf 3522871)) (node (node (lf 122606218043535) (lf 9395658764) (lf 122606218043535) (lf 122606218043535)) (node (lf 1794253) (lf 8191020979543525720078) (lf 1794253) (lf 1794253)) (lf 2023669) (lf 3539315))) (node (node (node (lf 110512261243017) (lf 11544002588) (lf 110512261243017) (lf 110512261243017)) (node (lf 11812577420) (lf 1153057307581481030) (lf 11812577420) (lf 11812577420)) (node (lf 14832853203) (lf 8707854076080038838292) (lf 14832853203) (lf 14832853203)) (lf 1153060609606910172)) (node (node (lf 7822230220957683957892) (lf 6641584554839210524696) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466535) (lf 8191020976244990836744) (lf 1466535) (lf 1466535)) (node (lf 12987084341976450695200) (lf 8707908125872637149216) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3260685)) (node (node (lf 2214830101) (lf 1135009369001164858) (lf 2214830101) (lf 2214830101)) (node (lf 17114325151) (lf 5903651734897633214476) (lf 17114325151) (lf 17114325151)) (node (lf 15906726115) (lf 9445795936206219739228) (lf 15906726115) (lf 15906726115)) (lf 3227975)) (node (node (lf 10625756950164884652056) (lf 666610813599121422) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 5436465223) (lf 7305703364793423233038) (lf 5436465223) (lf 5436465223)) (lf 2007157) (lf 13087473688))) (node (node (node (lf 112711552966797) (lf 13423149096) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015240155279) (lf 15570231400) (lf 105015240155279) (lf 105015240155279)) (node (lf 12839492374438441811996) (lf 8117459189826991996954) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023841393)) (node (node (lf 7895918115861830975622) (lf 1135017067730141212) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526453) (lf 8117288043145546956808) (lf 12953526453) (lf 12953526453)) (node (lf 1876069) (lf 8560280138883256778800) (lf 1876069) (lf 1876069)) (lf 3326229)) (node (node (lf 121506840682645) (lf 98415686901772) (lf 121506840682645) (lf 121506840682645)) (node (lf 1153027620231119024) (lf 9445453618654073847820) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1135037413930401964) (lf 3539285)) (node (node (lf 1008911880453079192) (lf 891811142442729492) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1513271053890756686) (lf 122055320911886) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16443416757) (lf 15302418532))))) (node (node (node (node (node (lf 1204357) (lf 17047249022) (lf 1204357) (lf 1204357)) (node (lf 19596214312) (lf 16577101844) (lf 19596214312) (lf 19596214312)) (node (lf 6107619411) (lf 8560280120191559106574) (lf 6107619411) (lf 6107619411)) (lf 2040055)) (node (node (lf 7527046286980775231620) (lf 12886310976) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 104465350049934) (lf 16577822828) (lf 104465350049934) (lf 104465350049934)) (node (lf 139103322218653) (lf 990876586591518746) (lf 139103322218653) (lf 139103322218653)) (lf 70927023743073)) (node (node (lf 31338296188937) (lf 9372062967922403770396) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953526425) (lf 792708306576998408) (lf 12953526425) (lf 12953526425)) (node (lf 860261) (lf 990900775847329862) (lf 860261) (lf 860261)) (lf 3522841)) (node (node (lf 990879889489084556) (lf 806229004821676040) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1728707) (lf 891789697402585100) (lf 1728707) (lf 1728707)) (lf 8523751471) (lf 3490139))) (node (node (node (lf 81373256810629) (lf 107215269527616) (lf 81373256810629) (lf 81373256810629)) (node (lf 7046766631) (lf 990890334647713818) (lf 7046766631) (lf 7046766631)) (node (lf 134155184283858) (lf 87970862596116) (lf 134155184283858) (lf 134155184283858)) (lf 8389615675)) (node (node (lf 5570207763) (lf 139650057355316) (lf 5570207763) (lf 5570207763)) (node (lf 105564995961000) (lf 5682227753418909384712) (lf 105564995961000) (lf 105564995961000)) (node (lf 69825364451359) (lf 7305703374689027883040) (lf 69825364451359) (lf 69825364451359)) (lf 141304224751809)) (node (node (lf 828750302635262088) (lf 1144019870012129344) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4362559541) (lf 120955406614536) (lf 4362559541) (lf 4362559541)) (node (lf 1108013067185963174) (lf 15570108496) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3162411)) (node (node (lf 105014166282395) (lf 806222408020246540) (lf 105014166282395) (lf 105014166282395)) (node (lf 128106595147913) (lf 8560280119092047478796) (lf 128106595147913) (lf 128106595147913)) (lf 62129722695761) (lf 3244397))) (node (node (node (lf 13356032135) (lf 1144052856904466556) (lf 13356032135) (lf 13356032135)) (node (lf 828759099802173576) (lf 1062947929088426016) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 6376104027) (lf 9932767252) (lf 6376104027) (lf 6376104027)) (lf 8389501021)) (node (node (lf 10182981059645553180693) (lf 123159530176596) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 1098979476296319124) (lf 78074452492296) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1843297) (lf 1153009474127659040) (lf 1843297) (lf 1843297)) (lf 3326211)) (node (node (lf 18143888236565) (lf 954862084565925940) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523341883) (lf 639588118269378572) (lf 8523341883) (lf 8523341883)) (node (lf 136904835915945) (lf 140752253354076) (lf 136904835915945) (lf 136904835915945)) (lf 3350935)) (node (node (lf 8191210140627843104910) (lf 990890333708189708) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1925327) (lf 84671925010446) (lf 1925327) (lf 1925327)) (lf 2056439) (lf 3449251))) (node (node (node (lf 900812294652502150) (lf 125354795368476) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 129754184654988) (lf 135804450734160) (lf 129754184654988) (lf 129754184654988)) (node (lf 14967070875) (lf 720660608143589402) (lf 14967070875) (lf 14967070875)) (lf 8523604031)) (node (node (lf 5838659603) (lf 9371900836136794882072) (lf 5838659603) (lf 5838659603)) (node (lf 1368215) (lf 693629114774667272) (lf 1368215) (lf 1368215)) (node (lf 140752589668572) (lf 11811815472) (lf 140752589668572) (lf 140752589668572)) (lf 3244303)) (node (node (lf 1946329101) (lf 9371954901322555981888) (lf 1946329101) (lf 1946329101)) (node (lf 8657575969) (lf 8559982881516640485388) (lf 8657575969) (lf 8657575969)) (lf 200118633341028) (lf 3244363)) (node (node (lf 106113677910173) (lf 9529876494) (lf 106113677910173) (lf 106113677910173)) (node (lf 647239) (lf 8560081961807954444302) (lf 647239) (lf 647239)) (lf 8389566565) (lf 1597612)))) (node (node (node (node (lf 1204359) (lf 1135014319756378152) (lf 1204359) (lf 1204359)) (node (lf 6912548903) (lf 1112516661242298388) (lf 6912548903) (lf 6912548903)) (node (lf 14698602707) (lf 9445732842930482954254) (lf 14698602707) (lf 14698602707)) (lf 13872528070710259515496)) (node (node (lf 1216014783430647814) (lf 1409136) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 62126769446953) (lf 1062970465587003443) (lf 62126769446953) (lf 62126769446953)) (node (lf 9298167940976811344028) (lf 1153006175592775706) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70926889525313)) (node (node (lf 88520954929301) (lf 109962706878504) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711622809) (lf 8707655911099364409352) (lf 16711622809) (lf 16711622809)) (node (lf 130307766132963) (lf 120959567364166) (lf 130307766132963) (lf 130307766132963)) (lf 3277083)) (node (node (lf 18144022454287) (lf 98415418146824) (lf 18144022454287) (lf 18144022454287)) (node (lf 2654308) (lf 9395896332) (lf 2654308) (lf 2654308)) (lf 1648386740366983214) (lf 3342685))) (node (node (node (lf 1543626759) (lf 138551888470140) (lf 1543626759) (lf 1543626759)) (node (lf 7046832169) (lf 1044933530176258074) (lf 7046832169) (lf 7046832169)) (node (lf 134155184283796) (lf 8707583860102396117012) (lf 134155184283796) (lf 134155184283796)) (lf 17114833147)) (node (node (lf 10134659219) (lf 13423345728) (lf 10134659219) (lf 10134659219)) (node (lf 483379) (lf 630578719991365640) (lf 483379) (lf 483379)) (node (lf 105785658228184424395685918) (lf 8191147090228696973344) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 1157564759124410560)) (node (node (lf 10404368998033204142098) (lf 136352865026168) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8389091381) (lf 140746616209416) (lf 8389091381) (lf 8389091381)) (node (lf 1908841) (lf 1044956066809086032) (lf 1908841) (lf 1908841)) (lf 3309867)) (node (node (lf 105014166282383) (lf 693631316415168524) (lf 105014166282383) (lf 105014166282383)) (node (lf 127556839325832) (lf 9445777877827245113356) (lf 127556839325832) (lf 127556839325832)) (lf 62129722499121) (lf 3260783))) (node (node (node (lf 145138219294726) (lf 102264782405656) (lf 145138219294726) (lf 145138219294726)) (node (lf 1044936280432255112) (lf 11812134960) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 6376087635) (lf 1062930883168305172) (lf 6376087635) (lf 6376087635)) (lf 139105067180253)) (node (node (lf 99516339658901) (lf 15301738596) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123072213014) (lf 5682263782215928414216) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 70925010329681) (lf 129753110380576) (lf 70925010329681) (lf 70925010329681)) (lf 3211529)) (node (node (lf 15944730714125) (lf 1144013269855240244) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575583) (lf 8559928838321111941132) (lf 12953575583) (lf 12953575583)) (node (lf 128108474212521) (lf 140753058660456) (lf 128108474212521) (lf 128108474212521)) (lf 3195205)) (node (node (lf 18144022470681) (lf 1044912086343639052) (lf 18144022470681) (lf 18144022470681)) (node (lf 1794187) (lf 6493974567954688507918) (lf 1794187) (lf 1794187)) (lf 2056419) (lf 3187075))) (node (node (node (lf 1269899) (lf 102265185058846) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 129749620490291) (lf 4228259887) (lf 4228259887)) (node (lf 53332555817045) (lf 7305703371390492999706) (lf 53332555817045) (lf 53332555817045)) (lf 1153061709118619870)) (node (node (lf 10268893319) (lf 837764099160358940) (lf 10268893319) (lf 10268893319)) (node (lf 1515577) (lf 8559982879317617229832) (lf 1515577) (lf 1515577)) (node (lf 6913040483) (lf 1062946276331094064) (lf 6913040483) (lf 6913040483)) (lf 3490067)) (node (node (lf 88521223397525) (lf 116561655234644) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197744817) (lf 7305631306099873546252) (lf 141300197744817) (lf 141300197744817)) (lf 139104127639725) (lf 3178833)) (node (node (lf 123708011454623) (lf 1062947927880466446) (lf 123708011454623) (lf 123708011454623)) (node (lf 647183) (lf 8117459183229922230286) (lf 647183) (lf 647183)) (lf 16712114389) (lf 13087801408)))) (node (node (node (node (lf 1597579) (lf 878307492533633076) (lf 1597579) (lf 1597579)) (node (lf 11745419427) (lf 792718200235491354) (lf 11745419427) (lf 11745419427)) (node (lf 6241820755) (lf 693635711844433940) (lf 6241820755) (lf 6241820755)) (lf 141303956283625)) (node (node (lf 783713206178758790) (lf 105564793733166) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1369155863667154984) (lf 1044957171353976926) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1826911) (lf 129752707727386) (lf 1826911) (lf 1826911)) (lf 70926084087873)) (node (node (lf 101715631349909) (lf 837768498280611892) (lf 101715631349909) (lf 101715631349909)) (node (lf 483355) (lf 8191246156226359771144) (lf 483355) (lf 483355)) (node (lf 134156258156770) (lf 8191345269503022563398) (lf 134156258156770) (lf 134156258156770)) (lf 3211553)) (node (node (lf 52229017165839) (lf 990890333439754248) (lf 52229017165839) (lf 52229017165839)) (node (lf 1468220762757849094) (lf 1062926485121794060) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 7584194641) (lf 3318163))) (node (node (node (lf 9597689991) (lf 1035953271707844708) (lf 9597689991) (lf 9597689991)) (node (lf 89464347826477860678582280) (lf 87966299349024) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 122609976631495) (lf 8117360107336654782484) (lf 122609976631495) (lf 122609976631495)) (lf 17114816731)) (node (node (lf 14161240211) (lf 136352327729216) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 8559919828922833928200) (lf 1466531) (lf 1466531)) (node (lf 122610245099679) (lf 8191246169420499304480) (lf 122610245099679) (lf 122610245099679)) (lf 1157563659344150720)) (node (node (lf 102815008792731) (lf 954858786031042606) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389140509) (lf 9445723832432693313544) (lf 8389140509) (lf 8389140509)) (node (lf 66528037642341) (lf 1062971565098647632) (lf 66528037642341) (lf 66528037642341)) (lf 3309873)) (node (node (lf 105014032031887) (lf 76971183071244) (lf 105014032031887) (lf 105014032031887)) (node (lf 22146662478) (lf 666610815545278478) (lf 22146662478) (lf 22146662478)) (lf 958547) (lf 3482023))) (node (node (node (lf 92919001325701) (lf 126454038577176) (lf 92919001325701) (lf 92919001325701)) (node (lf 2441274) (lf 1112510067527876678) (lf 2441274) (lf 2441274)) (node (lf 8255135771) (lf 129752305074196) (lf 8255135771) (lf 8255135771)) (lf 139104664527069)) (node (node (lf 7822122132367603810436) (lf 138555109113976) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515671) (lf 666607517010395144) (lf 1515671) (lf 1515671)) (node (lf 53332555735073) (lf 9445723845626832846880) (lf 53332555735073) (lf 53332555735073)) (lf 3178765)) (node (node (lf 51129237069837) (lf 1135017069743407162) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325179) (lf 81373255860236) (lf 17114325179) (lf 17114325179)) (node (lf 9150634525732254580904) (lf 9445732885811436437596) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342661)) (node (node (lf 53328528777241) (lf 1062926485121556492) (lf 53328528777241) (lf 53328528777241)) (node (lf 14832738445) (lf 8191075022739054264334) (lf 14832738445) (lf 14832738445)) (lf 1859763) (lf 3359103))) (node (node (node (lf 17985404941) (lf 98967321215016) (lf 17985404941) (lf 17985404941)) (node (lf 385039) (lf 14765416540) (lf 385039) (lf 385039)) (node (lf 12839366271999406669852) (lf 8191147086930162090010) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1148555360443547838)) (node (node (lf 10671546503) (lf 900818891990007836) (lf 10671546503) (lf 10671546503)) (node (lf 3825541145) (lf 7305631303900850290696) (lf 3825541145) (lf 3825541145)) (node (lf 15772475619) (lf 129754184122416) (lf 15772475619) (lf 15772475619)) (lf 3227925)) (node (node (lf 121506572230805) (lf 1144037459111051360) (lf 121506572230805) (lf 121506572230805)) (node (lf 141300197695649) (lf 8191075021639542636556) (lf 141300197695649) (lf 141300197695649)) (lf 1135037413930598604) (lf 3342673)) (node (node (lf 864779649745649816) (lf 806232304161914900) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1513271053890756686) (lf 1044913185855504398) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16980549813) (lf 15033524320)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144021519816441908) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 98416626106394) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7852433429) (lf 8559982885914686996500) (lf 7852433429) (lf 7852433429)) (lf 1153058410315284664)) (node (node (lf 7600842271574514024582) (lf 105565196386356) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 106114751766697) (lf 1112518865902731368) (lf 106114751766697) (lf 106114751766697)) (node (lf 69825498701911) (lf 9445723842328297963546) (lf 69825498701911) (lf 69825498701911)) (lf 141304359002305)) (node (node (lf 720660063086346376) (lf 98967590142004) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 104466155454618) (lf 990866690986868744) (lf 104466155454618) (lf 104466155454618)) (node (lf 6913024071) (lf 9445732873716808532038) (lf 6913024071) (lf 6913024071)) (lf 3195173)) (node (node (lf 52231030431759) (lf 1062924286098300936) (lf 52231030431759) (lf 52231030431759)) (node (lf 7896134315035445444742) (lf 127552744914956) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7584161841) (lf 3309923))) (node (node (node (lf 10134610055) (lf 1144039662764933220) (lf 10134610055) (lf 10134610055)) (node (lf 101716705222793) (lf 12013797408) (lf 101716705222793) (lf 101716705222793)) (node (lf 1108003719927611542) (lf 8117459186528457113620) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9372081034554964132026)) (node (node (lf 46732801155093) (lf 15302459492) (lf 46732801155093) (lf 46732801155093)) (node (lf 434197) (lf 5682236760618164142088) (lf 434197) (lf 434197)) (node (lf 9371954918371161194654) (lf 990879885126402080) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3252619)) (node (node (lf 8043618172539944263818) (lf 837768494254080052) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1423205655862738972) (lf 9445795890026731372552) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 13282160193960349040680) (lf 1153051255569743952) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3178813)) (node (node (lf 122608365592719) (lf 12013633548) (lf 122608365592719) (lf 122608365592719)) (node (lf 1925325) (lf 8707529813608332689422) (lf 1925325) (lf 1925325)) (lf 2056437) (lf 3252619))) (node (node (node (lf 756688309476966532) (lf 95667980976156) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15839133869) (lf 1466448) (lf 15839133869) (lf 15839133869)) (node (lf 16846135515) (lf 8707863083279293595668) (lf 16846135515) (lf 16846135515)) (lf 1139548161054703836)) (node (node (lf 7822230220957885309060) (lf 954857689203769368) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466519) (lf 8559955857719852957704) (lf 1466519) (lf 1466519)) (node (lf 141302345490653) (lf 9445795903220870905888) (lf 141302345490653) (lf 141302345490653)) (lf 3293453)) (node (node (lf 51129505521685) (lf 9372080998813587701818) (lf 51129505521685) (lf 51129505521685)) (node (lf 9371810785588751483038) (lf 693631313797922828) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16846266603) (lf 8707908159957497610334) (lf 16846266603) (lf 16846266603)) (lf 3293511)) (node (node (lf 87046201075363972919820312) (lf 806225706689396750) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 6376005711) (lf 792711605111881742) (lf 6376005711) (lf 6376005711)) (lf 8389599349) (lf 10470121500))) (node (node (node (lf 774704907278172292) (lf 116559507521576) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 104465417232550) (lf 16577790056) (lf 104465417232550) (lf 104465417232550)) (node (lf 139103322218715) (lf 8191246166121964421146) (lf 139103322218715) (lf 139103322218715)) (lf 70927023841377)) (node (node (lf 1253401) (lf 9371909845535072895004) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 8191075019440519381000) (lf 12416622761) (lf 12416622761)) (node (lf 7315693667) (lf 8707854091473201627184) (lf 7315693667) (lf 7315693667)) (lf 3375385)) (node (node (lf 121506840682637) (lf 1466487) (lf 121506840682637) (lf 121506840682637)) (node (lf 1153027620231119008) (lf 7305703363693911605260) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 9298226494919463764140) (lf 3359063)) (node (node (lf 1008911880453062808) (lf 98416223453204) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 184725470445649) (lf 127552879132686) (lf 184725470445649) (lf 184725470445649)) (lf 991351) (lf 15436636262))))))
set_option maxRecDepth 524288 in
private def p25185 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a2c06b4e1b80d60f5c70d4e8b801e017a744c38f0f4e159a722c06b07ae05fc72246d58e8e1b52743c3fb1d0b1dc4741c6d900e501a6121806780ce00140344d87859e16ec6c3873a9d0306d41764e7f88ba176a6eac3e71ba939f60c3885c848b09141764e5b9cfa058472d4e7d96e20554633478b8e5e1c4239ec2cf0e961cf2385c7d10e151d263a4878a9cf7156c2ac84f30a5939e630b86b69cef0eac2aa4e5d80da119c0dc8e5c9ceb1b3c36cc7d10db139ce1c383d29c3f01bc70f4343856a0d0a3c6c78d0f621d4a738c41d1771397672e813c9cdf39bc5d2815916c939be0aa816d1931389e0d28e269cdb00dc735c02300bd39a61a78e6903911f1e18387c702390c8e15a8355064531ae6358161029605945b14c6b98d605b40ac8b5c98d72dd40aa8c6a9cd30b5c1bd4e678576036a732c3630529398e20585da9cc3186435747b98f7216ea72fc02502ea02c406e4e5d801e026272dc14b16bd396620a838c9bc303b470147a58f4a1f443b847a38f461c9e3e7872704a51bd63e886f48f8f0b8c1bd45058a0a140c6f046f78f7e1bda3dbc0a502651e6e3db879a8e131c243e7874c8f071f1c3c14e57842609fa190c2b5064138e61eb806b1c7137e622d8df89cab078c3bb871b8e8e1c6a6efc60d1bbd0276036809c9ca70d8c0f04e519c260bb430c86b69bab0f841f58d088ef337543bc4e4f814a0302726c17d091938e60bf8e389c9714644914e498c660c82723c3890bb5391601080808e531f4439482529c870c1c1bd4e41899611e271fcdb50f4538f608a80609c77098c4474e3984be021271bc26904a538d601b809a8e871ec43a146e18e8e1b8238cc7b10e3138ce39387cf0e6510fe306843e9c6301b470e8005013138be18b82549c5b116c2604e2b8bea1962711c06b1c4538a60378e278162372a712c06d1c4700dc04c4e2182c201da70fc0b108ce04f270ec3d700da386e0bf80809c331cdc3ba4e178c1a182425d4e1585ba175c293453f8a7e0e3a387c7b10e1d36ee1178dba9c270dc41bb82ec87830eec1e08e1185720adc00f4e0f9a82135c6654e0d862e221239bc7970e6d382e0d884bc9c131ddc3c783f9076a11da009c013000e0f640434e07848a04640324e0582b601ca701c06300c20c2c09047a9835606bc17644c38f2e1ea225fc4c3078a12fa700c3c7079a12f26ffc0f5087919ce3048672858b0ad416242c78566033c18082c6863f0ad418f4dfd809a1b8e37187cf0d9937ee5b681571959072e16b82d3039537e627084908edb1db41db4df78e9e1dc26fac0751be70fe46f8c6e10e8e1dda18fc355063d187e303861e885f181c2174def80ea1b6c02786d18f7e1b423ebc41509151f063e087d69bdb1f443d24d8f8c0e363a6f5c36719f137a61878d8e9bcf0d3c1bd4de582c631d230ec2d705a60702186c607061a18726f1c6e50e9f1f443a74de18f4e0e3a6eecddd00e510be2a8842e9bbf102c21f4ddd871a376e37087470ead14a610a85289bb30b8c08e47d98a1e176a3bfc5ff0bc635bc30a87c10efd1f2e304862f0cdd1f263e987788d931b2408547c585660bf42fb82c68f831f643e047b78f8e1f12364c6c90f950b2e15982ca8e4b1c943db87c89baf0acc17e82c6838f055460941c383860b8c0e347498fa21c5a365c6cb0e9137563e987008e730424382c2cf0e721bfa381c5d305d9043617b8237021a1c943db87028d931b243824dd3856a182431c85da9ba30acc16242c985660b22170c7d90efd0a0e317867085030a0417082829b9f05f40ff46f98f621be26e6c40b0855372e230813c8cc30ad419085c705d90b0e15982c28cbb19842df865c9b930ad431983249b7f181c2f68dc28a330ad418f45138c0e36fa1c1c60b043213e429341278a26170428c411f824e0b5c08f438187060b4c1c0497992ce25dc34989788d471a8c1a886729b8f04940918dc582f61e86035802501011b1609281b305d90dbe1ba836f05d914fe3aa853f0d8a1e823d3c7a70ea31efc3a8462385c20df22e1c3d7004a060404043a1870a0e82217c30d0c4510a621485c3085d14ae2df85d1084d093e10a852a8497092c16a824e9b870c343104dc1861e188a6dfc30f0c41026e036809a9b7b087427985269b7701d414986d90fa21cd26dcc06d0132026c031806101f20d64185836a9b6f36cc6dac7cf0e4d36ce36b874d071a105403c8145092536c6281838e9b5f01dc23c8dad8dba36ae3d8878c9b5300cc1f4808c9b4f142c1c7472f8d8a1cba6d2c11501a9368e1c786bf8d7e1d426d0c38f0416367e3aa87238f2e1c8a6cec6570bb5366e6bb82529b331f443944d9784e2023a6bbcd770e5136561168d93805a013a6c8c26d04a5363e2f5861e9b1b08bc28382089b17090c0314d89886a16ec3c08d878fa61ee2390c2090e421afe35f86db00e91d663e787588b3316642b347398fb21ce26c2c2690545360e39387cf0dad36062818d4e9aff00cc0474d6d86ba18bc6b64d7d8f9e1b8a6bdc11305d935e63e787089aef1f443724d7584ee094a6b9c6db1ae31efc39045058a0a159a6b7c401086935b630484b50d3a19ca066c0c9019a007a1b5c60b042a0bb21a1c3570c720c8a0eac34303aa0daa6b5c21d0a5935a610a85269acf03c421e4d65848208ec1764d63808a0e92307c5ff0c1d) (q (ReplayFast.packedGroup 6 0x1d4c3ab86f90daa3e667ca80c29f2f124424685f50c62176a7cac001009918e60528f6a86af18e41ab86709f270d841534f9186aa05027c7c3f50372388a7c6c25b01053dbe0dc8467013202741e9800f04fa3dbc0a14de19bc2018227cc3130281086610c84f90405166628585989f171d441c64f87806e3a643de8f869f130bb47c3c1191cd9091611e82449f0b114c7c1c3eb0ddd3a6604c8e9901353e0637e878e9eff0d4c1904f7d88463cda7bdc1bd037e0bb274cc3591d313de6208843e9dcb13347724f7782ee3dd605881409ee706dc7b8c3d302823dbe31d8320816702cc7b6c43708253dae0c88453025d3c7e0ad8f1f1e9d39ae1f38e6a9d0306dc7404f5981623d647244457828206dc3a5445588aa115c7b4c4210ef71dec3b24f59828206dc7ac4f67880210d421087c90f013d960838f638e7a1e127b0cd7701213d7e02382ec9ebb0fb40cb808c9eb70f5432b842509253d663a584929eaf124c0a08f5586aa1d2a06fc0df0bb53d4e11a8d929ea300ac0264f399e7201ca7a7c10300993d3601080808d871cbc3614f4b87b23a8e12d80849bb7376c7514f498df21b727a3c52507453d1632a8d8e9e4b17c47924f1b9e3635fa7a1c3ed033602427a0c0d50bfa035a191c63306453cfe0d883f51c493cf627284909e77141c6d14f399bb60e3a79bc55f1e6b15742ed4f3381aa035c2fe8dd09b3b0f541e984910abe3672798ce7f0bb6157c1e94f2f89fa0e3a796c73b0f253cae29385d508793ca61f38eda9e4f08840274f258606187a06fc0b30825036606f800701b13a7e11a8edd1d3e013a739c3d50aee195c3278e7f1ce6176a791c1a51d5d3c861a9874a9e3f39d40394f1d82d210746ee4f1b8dca3c6636c80749e2f1cbc37d4f15883a030a789c58d0f5a3c466cc8d909e1f1ef402f4f0d8ca2176a785c3d50caa15da784cd831b213c1e20e838c9e0b1ae47554f038c8215da780c6b70d6a18bc33b4eff86ae18e433b47d98a221f6277ec4f30a4d3bee1f78db984ee36e277cc3b9078e15ea77bcd8304a53bd63d48099013a00fc13e82ec9de7026401f82ec9de335c436d80789ddf102c21e4eed8df20312758c3ef1d613bae38783b69dd300b4773c6c70eae0e32772c44708ed35ee08d8d7a9dc710e407e4ee18eae3b7e37080729db7141c76d4edd8a0e0e3a76dc38f0a3a1d343ac83989db31d643664ec99d923b5276bc50b0f4615aa206c40d01713b560528153025d03de07980f7003d3b4e6be808c9da3069c0a08ecf86421d2c2e88ecd8b7e10ac2494ecb9b36024a764c7091d453b1e74a874c9d8b00f400f4ec384d6094a760ce9f071d3afe1dc80809d7b1db439886c704a600a413480969d77142c7444eb9888e3ace75982529d6f1e2423b4eb59d1a017a759c7310ed93ac60158d969d5f05bc7244ead84860a9a755c6d700ed3aa613e83209d4f11340984ea582d201e23e9c16f0fa53a8e20e83909d43111c3774e95889a1bba735c51d073139761cc858d0f661d7a724c0b10279389e1b68e949c2b04547354e0780560232087c10f022e0bb26dcc02b011d35be25286ee8fb70fcc021809e8fa702c406b47d18c720d5c19047cf84e235fa3dfc00101191ef611c823f05d91eee1f9804301311ee639e84190b751b1607686c48f5700dc6dc479f87ba0fea3cec0231c0d10d630284348f2f18146b746138bfe184a308c5ff0c2118562ff86148cd31804334479182de389a3a5c2b51c911d1e1fa8e5c8ddb1d2c37647078e961c1a363c7470d8d1cc63a387308e271d1c38946fd8e8e1bf2375c7470dd51cee3e8873a8d771f4435d471f8fa21c7a22cc79d08b102b63ce80ac8ef71e743bd47878fa61ee2360c7d30d8113c63cb84f08ed71e5c3ed47458f2e1d1235ec7bf0d791d763df875c8ddf1f3c37746b98f9e1ae23b4c7cf0f551d9e3e787908b771ef42dd47658f7616ea278c79f09e111663c38458876f1da41db47638ece0eda39dc765076d1bc63b583b68ddf1d8c1db42cf8e760b3a056c6ef01591bb637880ac8d831bb405640038d82000a35dc6bb00051b1e36380028d871b0c00146bd8d7a000a35cc6b9000537fe0b88081077a04f26bfc3e91afd37a63038de88a53182c2944dcb882237fa141c60905051a8e30486a29b8701bc6e54dc18c0e37026dfc6071b8536f63058dbc849f182c127413f80de04fa09dc06f027505060378140828701bc0a143a5870a0e9204bc06d012d027e036809e9ac70e146b1466f8c1219ba192c2b5064919de30486768ce31824338413d80de04f2209c387082502160358084810f01ac043407f80d601fa310c6070c41186e303861a8ceb182433a40b9857202e26b5c60b1ad514b6305852c9ad3182c6b445278c16149a1d1c38507450e7e1c2839e89f70e2427d4203856e080a04cc06d0131020e0358082810301ac0404d678c1a359a21dc60d0875110e3068442887b183421e44418c1a11022e6c5cd1c291ec62a68dbe8b8701ac2e147af882a12323cac58f095a1ebc3d887949d3f1d3c3674e9d8a46176a73fc45f1cfd389e0368e269d370ee41e2848c9d3309ec17647b38f2e1eca74bc6650b1d382e1fa845b09c2382a745c1151d153a561b98e8c9d27142c6d14e918d9e1b94026808d01fe06340fc4e8d80723a32747c51b0aa93a3601d82ec9d17) (ReplayFast.packedGroup 6 0x1882382c3030be23742085c705021543760aa831700f20cfc6ebc7430db9034e2fe80d31bad436e86d8c6902ae332286dc14902c6324286cc41520a9435e2fb8dd0a1ab09dc76b40d186020342835c385070e41aa3fbc7f90fee007a34dc69b1b1d434e0d281711bfe020400783b9013143462f78512a19f19b40d984c0a19b113418b81330f1609526e0c42f1b82017a80cd0190f3d432e021801ea19305d43d050c789ae0ff272ac1031ca943160db80b11ee142861b290a0a18719342ed50a7805a429c3cf4e3187ea06c471850c186020b0a840c103210142fe2c687b504a542f63ba87b30b1542ee01e8062a17310c41d250b7806e3afc0f28096a16b030409681d1067542ce2e885bf085542c61e5801e9fb73f6c1fb4193805e064c046446981623abc2348dc31e82109c06b47b58e621ed2857c03d074142b63978d749db33b6402850ab81fe131c0fe50a987c600ac1fd90a79fa6013a852c02d1b263b6473550a3806e08fc11c87a9012d4286322833ca13f421c3884133862e0564099509d87ae05e47a641a3816a068c09e509b85fe0b0a729c1651ca54266057811101b51e5604c809b031a09a43ca509787ea026284ad0311d49424e0f487baa1231324847c3df07f9419613b906483af0f740eb5003877a400a39ec3e11e0e37dc8094345855e0d1439e508d87c2165c1fe508b8b660ffa81cc3e92071415e1f083fa9b63415c6d85089862e1bc4843c72f04ad42161b18296a09711340a6812ea0731d646be803320720234218904a9d3f00ac74f5083805a0e623d7c1450f5d3b7e07c843c8f1f3b7c3c75081845a014a7e6c1b10f753d1e22d84df1f991e5e074879685e30bc43094047808e3d1a7afc0451ebd3ffe0bc8ffea0ff06e40a1507d80560f8c36b86db1afa1b44047808d009e01340718349041a0bdc39c507b80560f8c7f9cff3009941e6016804ca0ef0c5c64b507588021082839c34f038a0b5c1bf4df39be601ca46dc2bf11b541c601583e31bfb37f4703506f80860fcc1cf506d860e0dfa835c0f1087d41761f08fbf8b4a0fea6ecc3071bb20dfa7d6cdb504a13b4e26883f890cb008c7d6805e90c30fa481c48499092218405f886492430f8c1fc44b582ce01ca1aec4b506ba19d248cc5070a163042478c43f1f7e10f2194c921065223b419388f086532484194832d12313b060158ed3009d248647789170666248273cc6531cf103be760804c81a3034482e40eb81de03ac00f5069871e37dc1fc506787c6023a832c3e3005637f404750638db21dc41fd50618a1e39fa82fc0f5003d41762fe82c8a0b703cc00f408b8056022a049c03307d2024a4abc339065a255a82cc3e307f5415e6fb83faa05b40b41fd50558d7e0e32829c02b009d414636b8074a09f0f84377504d831a10c4257504b831a12f20b4c1691d4a36b66d68476a0933f54823c7710e9e3c1a822c44707be1cea821c6db0db21d443b8838d07f21054263848e892b00cc1cc448f891e0ef424a504186b209fa7b7c1b91ede004404c503f80421a8a81ec665095940ee0b98dc2a07300cc1cb50379af63c3a76ac44d1da940d61c690338f1a11da746c11500460db41b98f331d1a02bc78750319be20ff2768ced1027940be0168396a05b37dc1c64f8d82ae01ca75fc0211d7e38d2351c3d91f19160633a866f05a616fc30f45798af20efc2c044b18c5e12c4351502b88ce04fa814c01f1c22085c176425584da0952813c4470de140961eb817f0919408e35a86b30bd636fa810c04307e6026a80fc5bd0b9610aa163c5f7058d40761f183fb1fbe023a339c62f0ce539062238e409f73066c2298fb90119406e1f0859d07f540667ef8d7ea02f00b4735859d1f961e7a80ac35d0ced404e26a90118b420fda807c4130c6140360a28078a01705e40424e01878e380425d835d0ce113be016844709dd3e467c88e4883af00b478f86cf0eb61dc4026839707f2040426881d700e6377436d8f670ea217a41c750099eae04f2803c46f071940160d881fca0070f342bd500182e63ffe230848c9ffb00940c080869ff7119c7fcc1751c913fde7fa8df11fa93fd60b180729fe73f4c1fc4ff182fe3d2a7f7c46102813b4e76986cc9fdb05bc0d48e489e6b181c2a946318b0215ec3188f349fd70fd40d880989edf0fd47b74fe98caa13942488fe7879a15da7f2c4d71fc7063c7f0c3e31fb20fe27efc6eb0eed3f762268fdb8dde1dba7ecc76f1afa381a7ebc18f01193f5626b83f89ea7169c7a9879f1fa71b543bb4fd18d761b041674e678142399a390c2350e413f3e0168f1e9f9b195424545358dbe1b5c3918759073214d429882089f971d743b94fc98f3e3f1e6f880749f8b113439d4fc389be12427e0c52505d93efe1f883a09f7b119c0e44fbb8e9e0e327dcc6eb0ed9378e1f48e071bc60e3a70fc1b91c3d3ede2fd8dd09b3f367c1c74fb59dd604ca2d4c5a90a09367e6cf82089f6708841514fb187ce1cea7d7ce99037b06f404c4fad801e036a1c8c50b072113be2258449072e0134072838d071e0e5c1cc841b09de36227d5ce2306b238d27d4c3f5037e388a7d3c27101213e960a08f5502791eae1f9803d07421eac1cf4d9787de365a7d1c3d702f20202772c41d1e0e1e347724fa184ee35fa7cfc2e704fd3e7676e8d9f1b193dce7b98dc29f37))) (q (q (ReplayFast.packedGroup 6 0x47561b181daa3a73c1c6a2508b84be020a6fbc5a50752230a440c79f10ab37dc76e41d997422e0c0ec83dd0b5e47341fd450389b62e8a0eccb8900bb0fcc2818e3523a233dc1f98e35006e0e1403680211c221eac1d391d1199e049c6a6822f0a0e22041c7805d04260924182875110aa22cc3b981d92115474613491cf9b4e46ce3aa872f04a5140e5d08b830a060fcc01b83a70742146c8d94503973e140c2d78e88a39b37dc6d351cb8b5e3aea8e4c44d2111471e46691c589a2383a7e0c3a70f3a3f041d0435386a609fa8cdc3f32335082626182090acd3c560a68103014a3c52361c3f503721b0c0a142098e5e1c8c104828b04a53ade28587fc8e93078c3a4847c8e831bdc3a04ea99d52111c266815f083a3ada8e1c2bf068147067ee90c6a37f05e48dec461092546ee1b18317052a3eb439951b9816205d406b51b788c204fa8dac46722a141063dd9041204146ce1f08f138b4a38fe1368f128b33166471f8d908ed316343b48732a36305840f050c588c243127bbc4611eed46be26c91ad86ce07828d5c16102ce30928d4c27d013a0d3c15251a7a2d2050405b8f36a34b05840b68cbe837b062c8a88186807f00fc0de51a38c1218340d884c4a3430e141d687f0a33f0ef41e6857c9deb3bd417380411d31467602187bb03563a628cdc60b0c1a010c1d25199834a04fa8cbc16d02ce30a2819c41d20663c1a8cac40b084d2b3e0aa8167159d3b360d2879108c205cc6e1813f001e02dc8c883210e963b328c9c155225f0c5c8978078a32309f40d78096a31f016c03347099e0e1c2476a518da04209f413d8fcd07e6010c02d83a707420e7c033860b1ace17646bd4b3b8992135459d4a9b8992135454d518b86e60904154518994ee10745025187822a39b28c2cfc707f52c162d08b0499b7132426a8cdaa293141c6cf505b80b6408413e827b0f760fcc1c2803700da008c8a08e6d1c2204647c3914906d7182c1d2405ba04209f43dd83f3006e090c11f905b00b60e841cf85cd01f20daa82dc23f0486408413e827b0f760fcc1c2803700da38443d59149074a182c1c1905aa30700dc01191818752018a798c3d51e6145fe2d08b2e895f0634257517d87aa15dc1e6848aa2730ee489c517b87c216741fb4e4987ce40ba22bc0b108ae39228bcd131220145de1ef917588a61bba8b9cf83164145c60168e6aa2df11342238c88a2db0fd401b8faea2d7114c0c881309b1700dc0118d8a88f311e41da83f8a2d30ae415a81409aaf134426d8d56a2cf02640da8e98a2cb0fd48b1c1b901311f5e26387d69baf01e46eb833a9de305cc0d28dc30d87003c04c42518d8609426c6cef11b19458601b8e3ca11f1344847515f871a45766fb83fea2b73f1c84850c580da38a40bb90c4a2b31cc43bb5157a06201ca8aac3b30741418e03a83e120c5454e1fa81b1013945460588142a29f16fc2e78514a29b010c3dd914907493bce3d48ef2a297136c4bcc66512f1452630680f905d93cd63058f34a28f06d46b2514585fa438274bc3eb1d2d450e83682a8a0b700dc03687bd00b6416a8a0c1111cd944fe33288d4914f44c43cf4589912a1624453513d9bee440a891c507224544ee076812088d305bc23450ed87da3ee27b0c2771ec1433e1ee8fd49fd30f547f4502787be409a809c3e1202504ce22681329dc7138c86745df8d16177a022c0451dc502b615880ac8ddb0ac437646c185621b0284cc34f21d918ae0119098892b0fa424a4347868e18aa0dfc3f5037e0d6c04f4ffd87ae3ff2352c6a51bd1372e3068dcaa2730f1c2be51379f8e416289ad13107f544ce35c86cd009d44c66fb838ea25f421c36f512d84ee065c7b04d839b0635d2895c0750dbe1cbc894c2af04ad449e2308173092144960f6903a9b07360c03a4285869a0a12891c38f1bee406a890c447223912ae22384aaa23f161c256511d87de09dc75947d3804604543e9511b85623c12752c1a706da07ea2a2c4f30a8a35a26edc4e1091936c66ed8ea48b4f169c6d847af871a1ebc03940038df2000a156c2b1055a10740624e2982ee38a278bcf17018144661ee9082a22f0f842ce90e51db93b960af8ee4a22b141c79c4e3d804638f2889cdf11fe944460d78244a21f147429f50198b664062886c0231d15442e1f883d2a21304f41e280989ae335c43954e9180563a42883c47f07a544166b282a8a2070f7c26483f8a2030f7c76950ff80563d7287ec44708f11c8628387209ff30f4c723c3871c8d3e7e7cf81c49ee7063404c4f57800e002c7b94e0987ae060405884611eae3fe231cc1470c711bf626b841d0206057c70486d50dfa3e6287dc1751c3d43e611690a6a1ef0f84875c59707f53ece1348fb29d53111c1f286ee88d711ac04e8ea921d53fb62338feca15308d48544fd987c63f647ea4fff87ae3ffa877c22d005643bc02750f5845a42a2879cf07021143c61f18fd4a1df1b3c761cd991d853e0e2238f82a1db07ac836408787b2021a7dac3171f6943ae058813a8c23039408445df8bbe14f430850e985fa435a2f2c6a70612363a178c5e505e13c3e1ad8674835b06b40d98f0e9ec30fbc7b08d74a1cf3f7c7a150e59bee0ff26b9cd73041519a60aa8167183118ae3158668a1c713f479c46218be21882870c34f06fd437e2d983fa85930c0c16446218606) (ReplayFast.packedGroup 6 0x66c81e4beb9b062faa946c64d0d654a2e13282a2a5131c142a951e9857247a2871c14521c5156630586070ab1460e82d9182a50f444c87852859afe161424a4ee1a32e3b82941cd8f0aa635ac1c4928189ee0f4a6c7cd8f0c3e17bc2494f559c523ddc7aa8a56a2a306e48a8527f81ca3d9a85cc2b3217149f603a86d90ee21b5c6be83e31cea381c0e98920a46f48dc5734f518ea23cba0e7c3e30ee21dbc3b986d91afa1b440398e07039e3d4293dc3791d59197e2de85c70c12197a93cc1a50285408e0b68155190d36fe78090231b7e16fc33b5277a4ee3bc2755cf8302da3aaa93bc3b91d9949d61d58e7aa31f0c3c73d45cd806e46441f9919b2042463c1d0827b0b9a35ea939c4531d6549c6239838ca4df142c3d3526d806e464479a8d7b04f649ae75681eb012d49a61d58888a4cf133c1fb5265887603f2931c7530df2031a2abc5170aad3b1e01e83a2933b3b1c783499b933a266c1764f8b882a3e2c3954dfd805637f2930c18d0259497e78e8b269d1705f47454f9382aa3e4a92ec11500d13e4e03c86df0e8a490418b82691f260cf2744cbb91e3a2fea2cac5951d1139d603a8e751ea1496e3b88ded248d496627e8da2a4af181c30486b4a4ab38446bd5253807a0ea2928c1ff01da07ea282c5930a093a9e18b8ea6a49f0cd4441524d9a46492e20e8c46a4930de48e88eaca48f165c2b445678b2e159a750c3ed1d41491677b8074897b0ee425e5243882a40b285dc3a72175373e08a8dce9f7710547dd408b80ea1b5c6be86db0da200ac02680ff009e08840fe82a7031a09a40455241862e05547d68eaa8f5f1b643a787aea47f02948ef51bd80860e7a300c48b092210540a28ddc8b171804301858a9eb305dc2308f5894af05dc8de4209a336295a02ec20919ee3a4c02e523d8b2e418a91dc14f1f0a3aaa919c50b1989082602e9233041234a291cc7371ca543f626690fca46f0c4c7bb5235862e3eb2919c05d246301d436c877120b948be18b812c841301d410486dea45b05dc70f522b8a0e353222ac44d08a948a66258f85182d46de0b991b68e3f02bc38f476583f60d2c3a540ad815a1d92913c17d091d342e6858c4ca44b05cc2309198a43b0c546c351eba3d60132907c2fd110d0f961f291749a17342c6618fcf164547a615980da88a3114437751d5814e029422c50d3862e055409850b985fa0bb2764c4d11be938e62268ec88b33408410e904084ab42e4869405d80ba09542cc8ce684ab017469441d9862e0952097c0a502a20afc097920f0e1a03fc0ec44ab9f9a2c4a02ec05d23d2487475d8cf70956009482e87710e9e38e48ea44aba44e0f7c91484c9220648943b780430ece12aa914ce1d1a89489e9128fcd1a9148966899223a4124172884c5971d111e36783878d243d42e60028007034a05c488444ab87e61eec8109041031a087485c84aaa443026400780d505fa07da90fc44d083a054c23b521d80ba47a490e921f1612472c90e44c5887e131290fcf3f00423914869859919e233cc2cb90910ede413c639521d965a33dc7228f3f1a8a352490dc4c907be48642d283f6a4333e0c3b7520b888e0f7c39d920aa42f0f7c8fe521582f6097c03f5213824e233a908c60d0c1212fa907c151014a07e40ff818d06c204bc388870d0e8a1bdc1a080c50c821054247520d84da3aca905c771220543ce1228d7b00cd1e163c2870721e548263b986d11b2923be18b88eea40f1a7c1415205834a40ea872d0e51e0d480e2e88676939b27344e587a89ed3435c06c4223869a09fa02ec05d04463da27b5c2bf1b41393e0a58103057e393a7b4d20319cd1e9e1c7856b8f4e15aa6b3c0af003d0c6e2058d6701a902ae0a58f6b22d60c6c0558f68a3db364471991eca4072c746c48d28a403150c1d251ff8206311a8e6c7591b3f13bc3774d898a1608b46cf441b8836105c6c44f9b82063c1c20e815f1f3543ae1a88674844701748f483e10446473487551fd89920fdc822877088b311643b251fba1f631ca8fcc4d719e147de18b8256a3eb06448f9c4530959088e1118cf6a3e3052c8ddc31722d5088e8e58222a1030f7c2d34e5f883a332238fc0b10389088e66782232102472c82e87710ee61c2c38f874f0da208b4029804f02060004116838d082a081c15d8d4518ae397c0998c96a103472c111905d2102315c12f8ffca1031dcc3689080833306642564fc38c32154a729c36323d909be13691ba8457116c7e14223a3962cb2085c36302ca42147328e5303c608ac111826f01c6042a8f7c4010ef71dec83a51ed84da0a528f5c0bd0d713dd60ba8f74a3d32e0c8e58ba0894b129439d51e59e9e2d5a32fc65f0d5d017602e8ce70b3247928f3cf071a4508262858208a3cb34a402ecebb00b9413e226904e92f3133c4bc51e384da226a8f0d0e51b4d477e2298fb49d77165c75d51d9889a3aca8ebc4d719f5017602e8cce9ddb1d4c15f80a51dd9017602e8cf683b31bdc060405d80ba07642d291d70eea1cdc1109084a38f0f7482441d98b4a01740ec91d90042475c3bb871b238e0ee484551d5a3a6315a8e3c0370042017c07f8e23031a475427491c6a3b3476467b51dd9faa35128ebd1d707f5476e2d28800a3b316941fa8e3504d247628eac3d71e9a05148ea51d99a260f741fd87298e521dc28ebc3dd1a25)) (q (ReplayFast.packedGroup 6 0x44dc36d8751071e13f436f874520aa10548be86410caa2b640b382bf06821a5c59741f5a0aa0d7c0fa46a5958e415403a86db0da21a940b386f70dbe1c8c36b82bf10cb47ac025c2070002012c06047df8caa13948be435f86be01d20d3c2d5034d1ce687184908d4b022c5dc46638116198c9508e931a52090c749807525461b6c36c8d130ea21dc41d3838f10fa13f494782050ab6354445086170595198e0458e9325422cb403a802b0dae1b6c82a86d123d6315a1afc6db0da21b5c01591ea81172a043ef808b06be496433186a51a4e4a5c66646a58cc64ab403a86df0e5e1a948fb8c8a8d4b415420a83e31bea131c8be8655199a136c6a746638cc6349c82a84150fa601d436b8d79022a008c1f18df51a8611d464a86a51cce4372352cc950266350a331d0d902fa0f5408a8a8501b208fc6e890d71fce3d6a1e7c18f1d4d0d7e04587df225602ec69381f51655022e04587df06be49641e786630d4a469403c86d71a0a1c066be8fa08d4b01d436c87712546343c8788cb28cc7090c01190ba879f090c79a82430046045402f8029217601d482a86d7082a35f48f48e271d5a09a46bf808f07c634121afd2591502022c12183d506be15d41e787de8b73136c68a43cf80ea1b5c6be8fa1079d15d62bc857b05520a8c2ae85e51ad6154a210c4db1a950f3e03a86d90ee20f541e785770caa34149478d14879f01d436c877120aa10542b7917d098e24845f5435f87aa090c0118385074e00f42aa855b00ca1e74291852520aa080c20a8f4522fa15dc1af83d101990d7e91986a523b90b360aa8ae8847737a42f281fe834f0b4c143408b8fbe02ec04581a7047644ac03a86d90ee207d459390f115f507d693e81f4834f1f7c0d3823b963a01d436b8d7d1df5069e0e6808b15021f7c89580bb03ea069c03a86db0ea20e3c27e83e31bea131c11d837924ae1adc35986170fa20b341af8576859b0f34166816f234d0d7e1de82cd016205bc0a041a780ea1b6c3a8838f09fa0f8c6fa86d704760d7c16680b102de069c1cec4450ddd0d7e1bc83bd0aea0d7c152439b96762cc42678b36859b01d436b83e3059a3a5457442cd84ee0b321afc0750dae35f41f1826901220634757924115d10b369208aea84772cbc26a8b2683eb415403a86db0ea20e3c2f486d10dae0f8c6fa8e7520a61ce417b82cd0b72042438087c90842037e23786ee81171f7c540808b24b202ec95680df00ea1b7c36b872f1afa3bec8fb8ae6821f3e4c64240dfa2560f8c6fa9055098e10548be865507c637d406f8afb09b62cba06fc73924fa2902045d25902fa2a043ef83d5255a219403a86d70db635f43a8838d082a037c11d824103ea0a6414f808b09263da407f8e75131e264c087408b80ea1b5c6bc83d5079a11142bb847f011607ec573818d21a5043e1ea80750db61d441c684151bb61b5c3b3817d091a124c2638dc91ed203fc08781ed1cea0d7c5908ae70cc60fb40cd91f283eb4ab41ea817d200615e42468dc91ed2435c0fa832881bf3cd40be8d8f0aa6156c1d58523073a0e6c4bf80df079e0f3473940df87aa3d6c249864f01bd25fe77d898e90cb2a040be8fe9039a1f7c1ea912b017601d489b83e30db641546fa90430da210542638657091a363c432822120a645fa432cf350aa6156c1d585231cfe45fc4bf907c8fbf2a043ef8bff00ea415436b86db082a1d643a8838f09fa4adc43292b517e121961218023022a42ec432805f17e22fb401483dd0732146c94452b780ea1b6c3a8838f09fa1b7c39792ad254d376e22d817d1bb54abe18982568f1f05b43c78e408fbf2a049578bf10fbe4ad65fd80750db21dc45e992b387c23f52957d2af150139063228e40a55f1f7c9578bf0a5630f748e652af80ea2fec36c877122062ff47f692a9a3262f1a952c72f23ed1f7e23680750db24a943ef92a8a55b0f547bb8e2906aa2792954cbf1158e2fb40eb8bd28fbf4a9403a86d90ee21f7c95452ab83222f12954cbf117a644045fe47df870a01d436f872f20aa105422d83f117a605843ef8177254f47dc5e347df87aa124c42e87df0ade0f4a952c0750db61d441c784fd0db21dc40be8fe917e24a3c60141a7827a05040d389e586421d2c2af857693c7278c4f285da9b1f05f47f483d52466045c6f48fe71b1d48ce38280d8a3bb15dc745c3cd09252a067498a8125423a2c6a64e8f89fa3a3a745ce9300ea415436c8e8b0ee2477474992331a2634a4951c0750dae1d646be9285226d48ce1d3925d199d3a2e1218e93082a2a146678d2900ea1b6c3a8838f0bd213f436c87710dae1d646be846d01763a4c1f189212202064c26384db1ece218468982431e6a008c1d3803d0ab61554032879d0a4614945418d491aa2044417683f10cda0dbc30b839f0d6610dc8614a8580463a2a39cc07524fa41f21a4c3490e712a069508e9315022cb405d8e9300ea1b6c3a8838f150a49f46944a85948a48cc524907c95033a4c5408b2c8ef310843bc8108950301d40e680bb1d2634a45428a8120f911f6322847ca5433a4c600529f816205bc06a529d9d263532807d003201d4a6e0c7904aa53313f48bc5297a50e350a8eecd2907c6477294ac3a7073d494e08a802300ce494c02f515da2ba0e3a949c64b0bb54a46015905307c63ecc047528f8b42415a81ec3ef08a6) (ReplayFast.packedGroup 6 0x124c497c14522291ec61f983a88b9f25c4661445d821e11748a08e6d023209f413d8703004600dc19085cf01621afc51f8a4322cd1afe1e280950285173e03681c501320f0c70882ed232628522abce5f184d117602b83a7021e09a449583d508ba21cc2ba445d806e155c04c810f04d224ac1ea827d00da0a6c22e80ed038a048423082d905a20c3c2e784ed0e4e18041c483cb0ae239ca2e7c3d50caa1abc33b85d10b7e173c2af842b1ce6438c249445d821e0a6c01b8557013209a44958057197a09f4038806d00be002c35f867509da1c9c1e6846108ba07140c182d70f6224a67a28cd112f2332a3d8c3d50aee123c288842a8e4f0f541e9856f0c011afe14d8037013209a449583d50caa1afc1e6845f0aee40542a586ae8d7f09a4495865507aa15ce3938db28aaf043c134827d04f6015c01b809512520f141dc826912560e9c14d86bf0aae001c276805f0c021ec42b986570aa614b42ea842b091a0514531492d857e0302495d19714c524a677c887389fa204e8d9838e8d7f0f141dc826900e20a6c2ab84ed0c023c840a181831d3610548d9838c8aaf0f1c1e283b90aae19542bb84930a22152c21592030d5d14c688990ce884337d42688d48821f408402b81c7021e01c49458e6d023200dc04d83f52042460c8a0844100da0f0c0118e11078e0f141dc8097054e0d3c1bf81c50162007c35f8201871e0e3427e84150aee3cd420986510c963a0410085da821f408402b810f038f090c1d4410fa042015c1d48057006e026c1ed83f50a620f1c1e283b9012e01c468a82a700be0d8400380090a66071c0878375084246ac03c86df0db61d143a8838f09fa15dc32091c3188d10862108df4821f0d3c1fa83c7078a0ee41ed837f0aae19840b080790db61d441c784fd0aee190432a810f238a37d20e3c03700e2015c04b809b07720f141e383f5054e0a8c68a805f000e0024299834f07b632f40e382d706ea071427687b10aee1d2c0a0814500f2332c66886d90b421dc493347b1878a0ee427e8571071e180477041c7869e0f1c1e283b906fe155c33087b10aee13f41c787570dc201e40b381c68f6319047c98c688cc306d433081408aaf0f1c1dc8071028a062c03c86550db63d442bb4533869e0b9c16a821f038a0dfc2a185770e9619540c581408a633a4c7158e9312fe056c03c86d90ee234a47698d488543141c2ab8cb881e300dc04b81eb0541015e07888730b9a27fc1278a0d053224b449580570a6614c449787b11251015e506829d053208fc01b8e3d23223a4c0368057102602640fb814500f21b6c3a8838f09fa3be49154813835628c202bc81300ae044c7088a7f0f79283611080371c7a452401b8097034a3cfc5068a0f21452a5e190814294633cfc01b81a5012a283474c8a0f953228c491d8a0e941b28bc506923b152d21ce439896d13ff03c48c1806700ea21f436d8751071e430410288a092e346cc76e496d85322222439c03701360fd41e283b907b621cc4b8896d20aa37d420a84c709a2136c8e2848b0caa352a4b6c0f112da08848a48ccc92e303c44b682212292349a4b6c0f1230622f668a806690e703c47498127245622fa2abc59d221d13e632a8600896b13e412b40f19d2600dc6c5824300ce03c479f9191231a046c0898dd5096a09ec38186770aae156473d8d7b0bb217142eb842b0c3e35ac1bc8555055213f42b8838f0d661d4426384e50ee627fc8c483f712e2160c4b645578aae2a0c6bd44b581e2090c033803724d503c612180671b163a4c726826904f639d42ac856d07b60fcc1fa80951cf60c3c09080f1096a399c6c78df510e622f42508c52896b12d4613456d8486156401b80630016019c6c5806d013203b42b68121237a463a25ac2691dee12d273acccf18ae399e0ad8a629c9b090c0338d8b1a2938ae6278c2f1d92317a210c4d1084115ce18784ed0ae5155e303860b0b7a17242ab4d5789ae355a713c4d91a5937a665f8f8319811c0e2e387029bb740c403a4db1878a0ee474d8e2b092115ce6f4861f0bde122a2b6c0ed02420c1c18782a90ab615b42b983d3081e12dc21e4d15806e34526c7d1ab14c73bdc03c49ff94c636c44ff4d15812e0a9c07683070241322e6af8f831ab131561ea8e4c97d717e421385d50a292cee62b8f1d1a892a1679d81f4950310746a24a4180663ca24c7c16702c230ba4bfce93199d243e13482a4914b0b5409147bf831e1efc825461b82c233120fac61b03ea022c4528c5481873c1c3a98dab0df2107438480a5243e063485580c2914b3c746a1461b92fe243c0fa808b1a4e01d436d8751071e13f462a9055082a0f8c89b8df5098e45f432b86550596186c6a78691057e22924bfc1f517fd243e0fa929c8cc745f432a86628d4b243c102891a8cc7309c26d8c588833081444141f59b06022c0fa8e8886830f741fc41f58116198c0fa925906822ee40b380790db61d441c68419071e17a436c87710dbe1cbc36b846d22562f4c5f889eb254e4404280812907c2095c377831908b10d06121834086bf02dc215434187aa415420a8bf106822ff41ef8df5098e133c8be865518050d0622d84e10c02123432081731f262f1a0fac1f5163a0d040fa905501160d7c623434197e207d6331912b01161a940fa834124be07d456c434180ea1b643b88921098e)))) (q (q (ReplayFast.packedGroup 6 0x1d54397874d04ae1bbc1898141028a077c0e38b8e83bf2ddc2238b74838f47140ef414f801240fc8c1822100ae053a0c5c037012e0fd41dc80090486450408781c51eb23ddc9568415062613f41c590870ea904fe26b911681730afc27e8da08013015c81f80b9001238d413491b316ae3c1c5cd400980ae40fc1fa8b8f017213a400482330eaa1cbc71b8057207e02e41fa84e907e62e3c00483db0e4e09940e3400980ae40fc1fa83c507b600dc121810f0012025c13482c116c2062c09e813f000e02d477f874b00be048418783070d5a117a160ceb3089a114c5d240098486043c02b903f07ea0f1c1e283b907b600dc04a8d15054e019c02f80070012062c299826516c219841ba8ba316ae1cf45cd4265973a03c62299088817303c4230903f00ae00dc1328e35013209a40dc81b5017219a2119cedd173d02e671a826904a6204c39584fd0ea240fc02b838d082a26fc1ea8e3504f615b41d382430aea3cd401b806d01723a642bb848b0aba13b46b58fc2844f26dc5aa89b9170e2e4c5ca8edb1dba141c8a4851d044e00d43aa874d1b4208cc278872f08a21bbc1608253089e09d46c3426587e60994078803707521c9c35f8007016a380a35fc27d07aa1afc190914f13c91c9e81f8057006e025c0db81b50e4e08848a489d113aa1ef2393c3a91179099607883c70486043c1fa846107aa40fc02b803704ca09a413d8095102613f477c8f3513ca15dc14d813f0d7e19542438283000e0ae405a805f05da0c3c5c7845f96e62e748a58ba284cb00dc04b81b504860a9c1e3810f07ea11841ea903f00ae3454033805f000e00242998b8f16e62d5c23083d5173a1344132838f09fa270c4df89e50aee42e41b782bf0282121c5d185a1129109963a88773211e16845d189c3137e0dba078c0f100ae40fc71a8269006e0264132845f0cd325c45cf445f88b638d4121827b207e01b42b683a704d20f540c1881309fa15d479a86690aee195422f466987aa15bc1298f8b0925099613e8269207e015c0e280ed0cd2015c81f82690e4e2e3c1f082648e4f25c45b346698486019c1d38dd50ae72d847598453173909964b88ba916b62de4052814723bd071e5b38b5d16ca2d7c2689116829f45245cf410f806e09f404b834f054d03c602b903f07ea0f6c0788b5716c248fc5ce40f181e2052c5b940f196ba05745a940b98c9e195c2b78ff880af043c05c918720b6071c02b40b99d2602e459d810f00ae03c41d483f320423bc4134814f0ae503c60878243017200dc8c880710e4e017c08d811304ca03c413d87030642489433447b19b6242cc74d4727821e001c90280b90cd33a4c2e7d193192d02e608780570172416c2d8c1c7230d15fe2d8926688431b643a7873b24e201e20c4c3b9031102e60878057017210841d4414f8afe053c531457f92e232522b9d24112e2307a02cc05924a910863dd84212041087e240857e83d7464c64240b9821e090c01b919100ae087c08d811300b207ac13d8703064202e42b98e248173090c0f5827b022600dc8c8806d07860f147088d7b24da17242e584fd04060e3c00f875701721b8480691988ae7090c21081eb806e025c0f582a681fb09ec121803700be001c1d391911e7e069404c83b9078a0f1c35f8a970e9617442df857d0aee10ec165829b0a9603f4188870289eb0de427281fe843f087c121803700be001c0878f3f00ae0e9c8c8857306e6108404c81f703fa0f1427a8173152e1afc273864b1dfe39822b9c27b048600dc02f800723223cfc2108099078a13d454b85d124ca1c0a27ac3c7077201c433480790db61d441c784fd03133be42bb829b03ee07f42438188884309a40d2866914c5087e121803700be002408780572322026c04b82a707720f1c0c681ab034a0dcc0f781e70586108427a82ed043e150c2bb86410ae619a482a8415109115ce7c98c1889eb17642e2842b1d36281425dcf1d14ed108680f8f351d3613f453c8a071c722892087c421021d11768a08f88821f117408782691d2639d2210d05b08ba043c13e827b00ae3a4c1d48243228239b408c84bb084229c453a82ec8843117474983e1150e1084541916c8977291c52582ec891b195489c445d821e09a422e816114c5117602b845d00b6071a23fc3c31df244e42f985150b9213d46b382ec88bb117401b83f5013206e4087827b04d2015c038806d08fe460c495818323660f5422d838d082a123425983a9074a0e14940852688ff11741fa803f021e09f4134847f125628fc5218f8688ff015c1d3845d006e0fd404c81b9021e09f4036847f1cda13e48a1827d04f60fd401f806d006e02640dc847f1cda046438184f90ce2116c2b9872720d612ea2b9ce6d023201b42b983d50ae2121c941457387aa09a42b944f988b60f5426f84f888ff116c1ea826900e2060c8d9838f071a13f420a8f350aea123424984df08bf15bc327865725060f4c1688e4688bb015c087845d23061ec4134892b0752333422f8269199a00dc04c892b07aa09f413d847f08c2400c0e28dbd01f20e9223fc385006e026403683d30aba149c1d280f91b9607144978f7088bf015c1d4803701320f5408782690b9e09f413d806d053625e41e6846108be071433b82d705be45346de857708fe19544944979870a0f541e9855d0ade149c1d280f91dde) (q (ReplayFast.packedGroup 6 0x95c1298313062a0c6413980a28007000c08c40a38012028405380a302861e1c0da81b7059e359417782310586047446e40ad805a46ac8958f051c42464c79c8ddd1f9e101436f86d70a1a1404500872f0eb2095c724831901ce02b2082c00915ae2abc0048af902b626344c883e7057e01e436f86d70db61b74391872f0dee1c648c9825704a61bbc02c820715ce0c4c18a831904e61114286850105e63c1408c80c5006a04143dc42f38142029c05181430f0e0b3c0c682f305ee076a22ec2a50546025c1a79146889f1c8c39782071f66094a1edc44707ce08fc759864104d20f6a220c1b923690f6e89c809a87830e4c08f83ab10a50e2e8fb8aea858308d485242bd87ae01b47d1846102f23d5a15dc02d046a3b6473542a1889a3bac76a424f888e09a4759423f9f061e2487e42399f8e4402105c3c50285077e0a4807322ee1b5a09fc2bd1ec504b68b28c6682330574496410f88a6054418b80c9a13e1eda03fc2bf041501660b382bf1ae601e202bc7a50acd002602c80570012008c8c3817b1d7e0a6403f400980ae04b4004805900463aec08780c90a0a29b2064cda70e9a01642e19183047e45b40648f830a0a34d2064c5051a5d002612180090232032430585bd0b92181c28b8552823304b402c8023021f00dc0368e1107860e2a064c059048639b408c914100ae008c01b8e9922da0ee41e1808102ea032411c810f012d04b6096805920b6460c127823f0012049c02b85c3004600dc03682c1027e29d46988d3b22da3b740ef8d36827f01b401b800900b2416c011812d024e460c12782c10442015c2e182a105762a7c09f8a9485832a7452d8e110a0e147441b42bb847e45b402c85c300120b0411f916d07c2088402c85c30012134488b8d591916111c38e874d0eda0e34389841505761ef413e8ebf028a05d48dd8ca0857718ac15d820685430a8466e412d80ae00245418a8700b2090c73681192282008c01b916d1d320ee41e18081019205d411c812d012d08e6036827d205104b602c82432282043e08781c4816b1e2c096405980ae02d412a8f3f00b2142c6d3874d1d763dac914405980ae02d412a8e451e7e002402c8c4f1a6e34c46468151044f0fac223805b814a3ed202cc227006e02d48c88057004201b411c827b07820e148cd805b0b9a016402f43c184f60084722803723223cfc0049181047e0a7414c808307720f047798607153e2a5432f8a9b222d08e602b80b504aa391401b9191004200240368ebf0136408404b814503ce0f0c8c081ab1c2208fc11c90a307b62a540618a32844f015c05a80211c8a00dc8c880090486017c08d8113216e09a413d822707b7284c50882ec816b02e405a438ba3a238d201fc3f5007d0b066af813f1aa9099666c8cd5028f132420e8447206902d602b8021016a051c134800912e235320a3c0372042025c1d48de0816b090c05a91d100ae008401b8d1500bd02d600480b504d234a402b8021006e090c02f80ff001209948b28c57192e333c0a380a5057e3c5c12942658012315c02b8021001209941eb822684cb0f84040820102f2089e8d991d2840335240c4ceb3025f114c64b40b580ae008401b824300be03fc0048ebf0136025c0a283f501da44ec16981c502f2315c540838d0ea61be415f80c680af02d409780571d7614145ca40b5816a015c09792490a163aec2ca8b98825f002402b8ba08173369c3aa872f0a16095c6d0832f0f4d02d60048057016a015c5c7800900ae0f845b98b9d174213442cb91e0816b0fd471a8269239e2e82004c037001202d482d85b11c7902d600480b9025e090c11c823f006e46440d28099012e0a640c48ef922720ae405a85f305da172428a412f8172090c02d8057207e002479f82330e9a04bc0f6cb6122ee2e7205cc1ed001202e471281a51e7e40fc02b82330e9a08045b041ed80123cfc8c68dd5017238940d28e3504d240fc02b857283130f1c1e283b9006e46440d28143152e453c3198576825f2e1c5ca8b9316be0f943a68edc81fb26c44d682ec81730fcc01b800901720ea40338057207e0f6c79f812f04f6025c0c681a503da079411982270e9a2d8407e917716b104be1f98037001202e48c083a900ce044c08d8007078a4644381812f034a2a5a097c057207e02e401b812f012e09a4334412f80ae40fc1f980b904661d3400483a900ce046c1ed8f3f139a089c8bb8b60817300dc0048f3f207e015c05c827b012e3ab40c681a503de079c5b08b5701fb1c245ce8b9b08a604ba05cd03f00ae03f44d580b91e6903f600483c5031200dc8c881a501fa046c0898d7b0e060ae454b40fd806e069404b80fd00d1062600483db1e7e40fc02b81891352272c4d680a502a2477a0c4c037001246446bd8189012a1ea41b98eac831300241e3903f006e025c0c4826910e508067c28b9c83bf3e0c3a641c78e161e4c256418b89b640420a7c507221d0026004814f1c6a416c0c59183075225b20c5ce3504fa09a481f80570486450440984fd1e6a26fc7c3414f8012053c01b806d00460f0c708903f00ae09ec13e818b138611720c5c0230786384411f8243053211fa0a7c03700da002401183c31c220fd41e383c507720f6c82d903f00ae025c0a78243031639b48a0810f054e03fc08c84410e3e07141b09099003e063410087530e32) (ReplayFast.packedGroup 6 0x159c08383e7072600241d6819915c22b7c12d851d0b3a141c76e853f0eaa08843d98d850b190666004888904b62cf42838f6a820f0b041c983ad020e318409fc25b1111041e08183c0820345940c240ad8c061484083810107ce3ec435d844d0562066201ac5670826062c00482af006a2b841ec825b01060214002814500122b6c1ed818522ca2b7201ac00307ce107c0af84d7083a02b481a815f1e0e1d4c37c82ad08921d343ac87550e5e3b9420e825307ce09cc2c2827507320e5400080350c0a031409f8434883f104c2b382af00122cd4004818b04b60e4c18a82bf0756246a157c0030ace104c0c582af083e1e7c85387710ede1dcc1108d990e9e1d6436891190c0615b41f39129239915b662e825304b6361220fc00308260abc1f38c511faa1dc43b78d990eb20ffc88c42af805a0f9c7cd8f4f0d9e1b34368874f0eb21dcc1c6911907f6440420f86030a3e16146cc8fb104b21ae4157862d23a9159e75d8002891b165c26b864724b60fda209c0090826123456c45338a1a140422a448d87260c541c982bf00120eac450441383160f5c00184131d7612347d1846102f21d1c00380850282096c1898c5f09e3095c8ac9100891b062c00184131d7600b41eb839309e21dc43b98d990e9e1b44246838f009e096c27e82210ae913c600184131d7600b41f3839300121e7c1fc84f10d9e1d6c02791190442146c2c2881309fa39da278c4c71b321d3c1c6838f082a13f4331848da3ee3082209c10300120f0215dc4151ffd02b626b90e4800702b45018002815b039c1758103015a000c15d8a6c85d728f400140ad988e039c08180ad0012000c30582eb05b216f42e5860914ce0474216841d11c6239c2c188e4815b02b4073c0091326000a056c18b07ae02e4056825b010a062c1eb80b9015a096c0418005020605e420983f5013609a40018a2101ce204a209c17907ae096c0418005000e1234278802d078a3be489c84fd0a1e14443278489071e1d343ab87590daa392402884310442104c15182a904fa0dfc16c82d10bb512361eb825b0106001424684f1a35202640e282eb000502b60c58a75015911fe931838c813f06e404f445787ea3eba202c7730f3d062e004818b0006264c51e8a031f9e26ea0c5c47f08ae00245588ebb17420f9c016840516ae1b3c368810320921d3c3b980ef17360e340c583f909fa10545d184c70caa45f223fcb7308af0f9c0048e9308ae14c422f91851bea2cb4593917f09a213e4594445f8a62075e78c81d688af002457d802d20aa01d436b86db0da247ac613442189fa45f2204c6550af1101601691e487ff161412941c7832218e422981c6862b0b2c2fd83148633002455843158e0a0b2c16182ff0aa6170416a852c859f095c150c313028504b60048b1c814f136c2d083fe800702e40538003015a0094351810587ce34c408291c9191904161f390fb016205d469b87a1088e0ef43b681410e624aba056c003015a04146628c25197e0f6412d841d1e0e020c774874d000a02940968de8820b000c056810507b2096c0428083000a05140c29165054231241ed8c4a85430afc8f3844f0ea904166278f9b1a61000e056802d0b860f5c0018cc5184a096c042817918ce028e05283170d7a1cac12b400387ae170c056802d1e52000c12d8085010605e400380a301ce0e3c952875481cf13f418b85791b922212051cc17143e0afc6d0844f09fa1d7c2bc8e490cae1224218900e80070f5c2e18a6f14e229cc6278d3b0206057415f80031b420284052850d0a02323423081791b86028c0a083550e561d2c37b8493082a031a056c3e700122be459283d904b602140418005004a2b5c0568b1f1d522c841fa916501322b9c0c682a0815b05140bc8ae7057e029418b82570e561cb437b870f0e8642d2053c0a7015a041407382ee833310243608781059e10d433384cd088e0662177cb9116e202ec1f382ef0d9a1d348e489b9136e0bce1c68417071e1404286802d07ce0134027810702020894179872b0ec6095c225921c85e70e3420b802d07ce1d7435e84ef0d823acc13a82ce85df2e441f38db51f061bbc74a8257172611145af8313037206f470f40e785de32fc51d912b01ce05140ab8c671c3e37a482840e787ce10843ad90830a3e392401680791e0a1b5c36d80e71f061bbc3a8844b08360e32177d12b07ce0bbc7fa86d70db61d6436887512106180c8e642efa25606de532802d07ce415403a86df0dae1b6c39787590dde1ae4368875104a6095c8418e490806039c026838f04ea09cc316851f020e14346c3410580122abc57c8b1f02c601e436f86d70e5e0f9c8b9919304ae1bbc5738313088a4542056c0a7017202b4055c46d017604141ea80ab16e2464c63384611eee05dc18984571b6e095a055c46d01762e3c01683e7225605846ee80731e721b5c36d850d0a0235e43ac86d1210639240268603015504160168cc514de29cc5cb861b00f21b5c36d8ddd1e7235e43ac86d10a1a1404724804d0157100483a81010efa3d9c35c80ab0dd902b6053800915f22abc004816100f21b7c3979193246e095a053c105005a0f9c1c98009014e309451c8a3714762dc40b38f2900f2342c36f86d70db61cbc3ac875121060e3c1c6851f0a1a3c148c986ef017a319c22280a2814f02b45c740a3857e))) (q (q (ReplayFast.packedGroup 6 0x8c0378531062a278a045c08b023a49f44e3408b93be269c390808a823b0ad49438fd9135a26a40c68197236a272a026c1d7147e293412d903f07b60b4416f82b5026602ec081811d072a096c81f83db02060134180906513c1013637e810313da0f8c015804d1bfa3d740c682ea826704cc227808707821174504830113e511767fe8175144d0f0609982db05be0ad409481c108ba3ff41e089ec88bb0ad41e089de889f0b6c16f82b5004a277c5048301038227cc1e0c18f078104ce15a82b90266021c01289df1fb23f940c6813b086504ce26b8145089e10cc2269035082a3f944ef802523d203fc95987710ee61c2c3688f950265113e15a82b902ea277c7ec818d032e050c2338a0a8867135c4f089f321e241ec012877101fe1d3c72c91e887b7260c1f183db132e412487889850ee21dbc012870b1afa021c3df8175130d0f6e15a82b31ffa26140ae82bf11da245c0bc8317130d0f0618b890885d70ad415c8a2705d62a2a026c02b0dca1b9c3a786d1071a013405e86ba8633158c2eb85c505660afc28585171239075e0eb8a3e830745940c141d787b60c645268433089e11740eb83c088bb0ad415c89b513fa296478e8a5508b641fc22e41d7937e3f3c29881d71411113e004838500da0adc15c8043004e007a219c3db149a0ad42198f77089e26fc22ec3c103ae28740a4912e83af11b40eb445589b637d2227c433137e3a4c15a8f7705b60b7c22781c50f75113e54183e109f246142d08a88886726fc53b841f87c23fda1edc31907b62932209c2b50566261c203c2bf062e22721edc00900da0adc15a82b907b60bbc4cc803514b20e14021801f004a282c37e830115150f6e004806d05a20adc16f82b907b60e14021801f024a009450282b3132a040c15f884c87b7002416882df056a0f0401a8a1d080e04741ed89fc880f0f842e1802514aa1a8c8e0859714b50f6e0818395862e213a18cca4d05b60b7c24b8319038a482c1ed87bb080e170c1ca8191006a2872203c03514a90e563dd83c100120b4416f811d1096040c1ca43db9446077c4df43c1801200d44c54395806a27f218cca4d0632482c53b438b804a1a8a18cc009056a0ae47bb8461055e050c0bc818d137e28140a284d100e61b7438c81dd0206265218ac2b705720e14762430182f20aba179c385056e0ae40118ec485df119c36142eb88ce050a157c46122d10ab652f85a5149909d606b830101b909ce1ea86310cae15e2132c5111e61039e75d80e6833310e421b85230a4a06620dec04307e6458a0dbc6b70d66186433682ec83330dbc26f8e790bb619ac9464107820e3492096c4f70a4d042669984cd1a71041e2668d2281cf3a4c5c740ab8852237a001c0ab020e000c01286a3006a02ec1f3810914922914073824f18d9039e2e18cd521f602c40ba80e719b1042675d80aa820f002401a8afb006a000c05d8109020e02aa084c03516e5041e01683e71bde01d436b86db0db21d6436887711c9201341fc80e505ee1bbc084840709321bfc1708434815700d417540a9a09e1dba01ac0ab000600d405483e71d76009435180090b862cd408391c915e1041e01286a30012170c59a90fb016205d459c80e78f42409c1de872f096902ae0018035015604b41f380e70a6200246fa807509a21b7c598872f0716095c70f846703720c4c0de40ab800600d405480ab01ce00240b08f3909fa4ab4082d19315d1039e01a8318815b144483040ab9d76002455c89a3133e02ec1f38df520aa01d426886db0dc22ce43a8922d071e2bc4286850108aa1db2054c03501cd01f67ee8fd4806b000c03e85c3004a1a8c054802d01760f9c01a8fd50ee21dbc3b987590ece1b4488c8e49015a41e201ac0bb07ce00d45478a93049e327405590fb1aa902a603e8003004a1a8c00185c30172041203ec00300fa02a422f80bb07ce041c7ea87710ede1dcc6cc874f0eb23a5436891292232180c179410781760f9c4e489c5049e2d8c0558ba507ea06e423391b506261f4412b84c10e5e131c3ba83f8815700b41f391792202143428087710ede1d3c39d86bb0eb211441c684031c9216ec21986ec815300b41f382ef234a388488d86d70db61d6437786d10ea2420c30184ef036d01f6055845f000602ac0cc8107017611b45b0802d07ce052c18b807d0151066623680bb07ce00d44eb89d903322da4127c31704ae1cac39787510de20e34299838e83333ddc916831309e22eaa055c003017202aa054c2570e561d443ae86bd071a0e3c72480a9031717a47b3410787aa38a47bb922d06aa1d2c190863b173a4a642bb407d88a63bac8b5403587ce165c88490f70a1213fc3b887750ede37b46cc874f1f621ecc3ac924722520e342c58e490c4a100c3bd4003872600240c58003006a159c03e8b0304b62b4415f8da109fa141c5808315123e113c2bc8b050eaa19547838afc80fb159c01a818b00fa30bc12d802d1e5230b41ec8083000a001c04289f713f20f9c0838c29030a040422e824f1855041e1ec89f713f205e4609831704ae1cac3a8875d071a0e3c724841509fa10c42bc8657201d01f60c58003006a159c03e8009072649a203ec02d04b6028c636807d020e33540b5826480fb01b41fa874700fa3dba083c3d702f23e8c2308007027a05041aa8ece806b000c0c58009006a) (ReplayFast.packedGroup 6 0x79c6f345d3839a47122e6c4d719b50aae8cd82aa856f0adc3d5457189c215c22e5c0b11f2102ce23180b28b930fd48d145c585f2177a07ac0f51ef116ee05f8a708b630fac3ca458d87d642f22c5c3cd1f2d162613888988aeb06943dd45738fa212fa2b8c45b204915b601e8fc0889f1dc4227876e8acf215486f45518a0e4572132c50f04c914fe11690528a6b0f747f94533878e15da293c3ef1f4d05a620e81688a4305b403c451d80122a12284c007001e018a27fc50b24550d661a6835903f913ee678841d186913de1ec83da88d3008c23444f1843a04b2277c6551e7912ee135924484df169413744b5873a19c224cc46700de0e1488542599aee096222ed14f0aed113e3858d7d0f7d10ce01b9164885b45940dc82ef00820d4c04e4419835240ea206c5a507c20ff21dac1e1065643f21cec3d51e8d0cee18b8fad0e7e0cea1cac00903e90ca618485ed0d56187a180c3011a8e132469543018996133c69142df9a96349426a8d40826b157427d40f385ce2292065c0f3026a032c20642dd9e321d6a15ad03b1c520d7a157c09b06b20262156c17b1e990aae1f9919c854b1cc412b424f80860fcc1d041e9a0ba075e788877081fb008c6d240bf817e2a0c07e81d701bf0f8403a90551bea037c36b41d7950602fc0f480fd009a0ad415c81d70a5e07d403a86d7049e0f848c986ef144e111493c424f80ea1b6c3a8838d082a013415787df0dbe1b643978771251e47dc51a41d783ae2a0c05f80fd049e0a943908a8c854b03f402682b5055e3cec0fa8a2f062e4904455826920420eb2127c2dd05b60b4416f8f3b1335075e54180bf01fa00240eb850703e907a627e81d7950602fc6d180fd81fa13f40f489bf009a3d2c12d817b1fe2075c3518005071e1d343ab87511afa1b543b9824f1fd64a441da424f88ba440c5058301145507a602689bf02e23d2a07ec0fd04b626fa07ec0fd056621d420c888c81fb013407e81d71302090c89189d083af3d2c81f817b02e20e7207ec04d0ba6171416e82db05a201241268ef90af203f47a58ff10d46196c0028379054a0a1c04c8feb03d219dc78085510a8e075c46140fd809a0ad4159888f0b42276c1bc8329055a1cac3a8897d07c2013416e82db05a20aac16f838d082a1f7c4e38f071352093c0b780fc855b243c12940bf855a0e5454180bf085a418c4c089b3052708b4149442d809a104e1ec8dc4817f0e542278395093202fc209842c817f0b7416d827f072a126402685d3056609548a9867707c20fec3b8876f0ee61d3c3ac86d1071a0e74219911920f2180c25a80bf0b1112d6155824f13e5126616e9041089f26541f090570ede35f46dc89e8885b26044d990f91369104e7e48a52856f01b415b82b9070a432a1cac39515050abe0b982ae872b0e545269231137d0e5602685c50bb2391401083d902663714040842d02e210cc22783b5072a104c22eca27060228221cac3d90729113e0108e4500d600dc70891890fe510ce4fe83011439104e20986e50f9d104e6cc874f1e0e27cc1358e2e880f002402e43db82e23d321e0c8ab11420c9c45743959e9a37140b88394876b277c18089e0873b104c4c2439593f60c0450c42939b2209b4719829286030ad4159840683af23042c188c483833ce403a8145208501562d98dba809b0134144805504ba013451f828905b60b441bd8363110d050e26b9049083a0ed481a4055947e013414482db05a20c040eb837b07b2008403582b705660ae41b183190fde0704457801f0ae201540a188b286330084041431586c61fba180c1d702660134144805d2396296c4f782f38f9e09ac6cd42eb84d640720ebc04d03ae0b4416e8289048e0ad415982eb045a21dc193887885d701340eb828905b60b441bd82dd048e08b443d41d785120b6c168837b05ba091c2eb85c5056626241b188870286070445985710a2d070615a82b3113e22a419788b8828721ec102889e827709ac80c408b866a0cac49f404d949a075c51f804d011504ce0358132811727a454285d70b8a022c4df806b05d604ec0108315028600a40198e1114b6145c75b414387c635f4046818d14460ad415c81428277022c4df81c102760bac03583e3056e0ae41798175060200a4019802b131626144d08385003e01ec18c43019afa0ad415c808d031a050e1ce814285e7022c511413b8276289c4c386fd08650bae0e089bf01161b343b782f305d643c4513899702ea00ac7a78a0885e71dbc3a681c1137e01ac0458021062a288c09d817505e60c0486789fc86030f8c82442f39b4e2a420e0c9bf01160c04511413380420c52045c2db05be04a40e08317031e0ad4437404d947e075c026808b137e27a40a483e3031e01dc36b8d7d1af20234000922e811701345268a3f03ae04cc4df84bb01150bae511813b85b60b7c15a82b902763ef48b44133949a075c51f804d01160ad415c8a2308c2050c0c689bf1c0a1b5c6be89e9023b0f8c08e408b856a022c0998f77144504ce15a82b91352277c4f983e3055e11840a28143031a01dc36b8d7d023b09dc048408b81160ad408e83e3026626044d689a9138e01bc87882f30ede26d46be80331eba02344e5818d236904ce1f181f5250e265c5138a0900de0bcc52a803300ea14d489b411d8bae174c2e285d91306277c4f089ed134e)) (q (ReplayFast.packedGroup 6 0x1fb40e887ef053e20043f2820d019e1fac19788050cba121c0c087f703a61f74836830705c60482067c705019e43a440187dd100a17fc17c85c501c61f320e8c1d1064e187230dc1f1115e33e42bd85bd0536186a30ec7dd019e1faa30dc7d1100e1fa42c3880085370eec005808301020a6c3f785e90fc607443ee80cf0fd60c9c19a87ed1e4220122f4c3bb001602042f887ed06560c9c40287eb0cba435c0bc861c8b7b0eec00580110786026404d808301020a6c2f887ef0fda0cac19388050fd619742fb8181059515ee4578cf903e20e1465d8cdf0af6000c5ed457b84ee473a250c7eb0ffa08143f243e983e20a2418ac38106290f961f4863100e507c64578cf90776002c1c281f107ca01c470d8dc501021a8c0b884a1075a012430d80091182290445444a1824e20ac28385e887cb12840f88baf07ca3b72250c1f1115e33e428e91a087cb0e145c681f1175e22bc67c874d0eb20f945a8800922e22aea1f2c4a11a5507c61f2852f115e33e40fa800b03e21a8c5d141f18776002c2bd8e1b1b8a19740f888050b7a10743238c648b7b02e46ae41f18af6002c70d88af19f219741c288b30776002c0408dc51c36004437f824308520b0c02f8831103207c419a882489430e145c683c9078612843d58bac8af70f94457861319f10f961f280110786026c13488af19f202640d5877d0af616f48e78aa28b7b00441e1809b04f60e241c2852d00120abc6b28e768af70f94457877d19f20e2428b80110786026c13d80990356002415783850b7a17b46b2927487cb22bc67c8011070a3fac1e18099034a002c351857b09fa368c1c78b6b171a2eb41f2874c8af700441e1809b04f60e241c2852d00120f2c1dd857b053239da460c3bb070a2e3458d8e4507b60ab468d8c830c4a31122ecc22d0bb122f61c288b387561fc2457d1db1a55186e1dd8baf1c8a0f6c7a682ad1ab6328c0a2861b18c522a65e08c0b0c4a2f32364c01d0016004400d87f68223002c0088dc0808b04440224613950a2e8a2e9c0e505f61b2430941078ba6041a452c03d25291f3e2708dce89331f3c7ef905c887b10f424c843e91430f7c933457f87be15fa06dc70501b51c1e30e90e087cf0f9c72e46ff85a60b5416882d905ae40da30accf517fe002459544ad99ee30040048b2c853b178c30a4247853a091a191cf2d095904de09b83228c2307c472145b785fa0dea248c45b09210b8617d868501ca184437f870705c21f3421a85b70c250d167af83a481c7038c1a246ed8c16087417644d9a08a1bb223ec4d908f9227e1b291ec913b439c84848998f521c0a446c3e31bb5222627286b6815b02b427746b18cee1ac2056c0ad1fd121ee2d08cf890f306ac888414f845e053a43bc2d705a60722328c64b0ca2391a43ac3d9219121ce269903c896f12dc76f486f86ca0a52426c3e3011a3f7c87848498eae1b543a68d7d2521210620e84770dde1e2241bc25b010d1a9638286a4901b119c09e47c184d63c6a032c03d074e01923dfd15920b91ee613b8d9b20cd1eb68e8902088d73c8c0d2816f078a11aa350c6a10ce1091e1828213048d1eae3a6875120721dcc26383408f530f347ad8f7c8f4f0abc0e2462989fa3c2a24dc3e10b4a09b46c890bf241a204c395872f1b32147c28687510eea1eb41c683f70b1e100c237849b0c521162075c0eb02411e961d9906e890b121488347a18d3e0df22f8c137063d0b262f882c881f703ec82f479b8d4e0df23cac5ef1b99102e20588f08f2718d43e5857c847b090c85d4039847a00ec01c90f2847b0184031823d1af51e1e03986db0ea23b740fa47858a5e07d23bec0b90ef91db61f3876c8f030fbc3b6477f84ee25c23bec0bf14bd1dee02183f322a91d8e1fa84e1036238b215ccd751aee3bea07ec2b3057203f2266ccaf099a32b23afc3f500810f461e890b08e8f141c45f4743883a3062020c04101310a2e40087e905161f92175c03305d513763cd84dc8c1f00dc04b43478d0a0d1a266c4cd099232a21a3c60f0f820d1a39ec5d319911cc60b58159182d1c9e575815515650c061dc83bd0981086e1a6821b21710b7e18082de8e4313fc6d040cf819e430238fc00315ed1c260018b6e8e070efc745453b9aca156a29cc6070c121ab229bc4fd0a7214ec29b880a8a732034420853910751bf617c877e82d3111c264816888d3045423446ed832e111c1f184d70dca1dc43c98091223e431a363c26903721f6a32fc0331cd6167432f453587ba00b41a085350ee21dbc3b9874f0eb21b441c6902f009e105c07282f70f0a10d2361c1970a4d12861f1874d0ea235f43ac87731b52218425083f88d830f742d346358c6a19ba0a9c2b10d8d030e0a980c2890f121c32e46bf8d7e3cdc32885110af11afe2bd857d0a22143c94946ab8d5633f41168b328d5708bc11a8b0a8127096404943af870a0eba334c94b064e25922e0c5d50b82109a333cdab0e59113e1f1844f21e1198e7ee83fa8c6318c474346619b523f7c1a0465f9f96416232dc2bf1141015e02b908c8c7300b429a41358a4604d2318c6d70c571d646be92848c4b056430dcf07083a3bb22fdc2ff21ad17a66c08d608a870acc17f82ec85cf150c77e412585aa0b9c09245dfa2023f7c7ae45d9805a44ca2ebcf5d1fbe423a277c3d509dd00d60e6803483cf) (ReplayFast.packedGroup 6 0x1343f7880305ea1a5403082f10f9a1b2c0ea83270fc61fb409b83330fc1034603087ed10023c8414687e8819f0c5c6384063819e018c3fc40cf8efa1f9c026801724ae0184328826280ef121c35a4063809a1fbc34b8800809b013403b8061003a002c008801b0fe6038c0e680cf01a21f1417e84790fba02ec403812105f60df440186a90fee018c17082f90fe904860268061019e0bf423c88070f8a01dc3f980d101c604843f083bb001602041e4838707860e14171834f0b9613140fc87e30886120c25487f4819f018403b87f30bea04843f0800b003a004400d87eb0bd2120c3fb80cf03ce0d2c19687ec819f007400d800b0022018403b87f30bea038c2f484830fee11b43f581cd0cf21a7c403806309ba033a0f3c06100ee1fcc2fa804d002e0df41688309090e200c342880681c7018403b87f30bea04843f0804d0776002c0408389070e0e0410681e70bb60b4407141e785b20b941bd404d8776002c090808100ee01841c4838703ce1a7c1bc877d0fe61f8440085f5041a176c305804c841b0f2400d86330c9a050463541e780c21df410685f5090e079a106c0770fe504860308077070e1fcc2fa8489084d033e030801705e21a9c401407780c20e2400e800b070e004400d8121002e0834304862f00ee1fdc400877d0d22176c2f5880280ef01841068d6d0fc612c43fa80e906a2048433984970c5e182403b822107120e1c3be85db0be617ac06786fd1005083609081e7802e018440388010d061794401412180ee018400e800b0022006c34f86a90d4e200440387f7100614f42f180630b0e0d1c3f487ed069a1d2a031c063024101de03087e508a201dc088c04d1001038e16d837a8107142c67b4063892e127c14c87f480c3020c031862100c214da041c0830419034e7db8576810701843f28805022219e4031806101060bf410783cb07920eec005801105160d343f385b71f6e15dc29487fd046e179c3f683310c4e1f841d780d303ce18440f987f30fc6017c3ee848b08ea0bdc59a8649152608a407187d4846f0eec005851904c605c4040406380c6018414587eb100a083c00883c3046e0cbc3f685f101320a02031c063041b01843f2820d100908de40287eb06721f82031c23700c222f42f6800b0022018c02f854b0a2508de03084a08243128c3f140838fca200414787ee80c301842b1820f04c201842b1820f0776002c845406187960eec11b857700c20bfc7db406187760f2c11b8805022201842bb80830d5e1f440904237841e097c3f34121896e0482030c43b0426083c1828249048e0f2c1dd857b0aee15f42a7834d00160044030823704b915ee1828247069a0eec005826106f6386c6e283db1a8a159662b8625192d098613087e68ab32c0c59a8b391dca2b82294c7fd0aca2002254c4a91cdd020e2a68082887f09b413b8bde88771fa4400843b00ef0e241c28076887716143ff42f987920e1c1e18385087610fc07c84c085330e1c1c280f9088508de1dd800b0c220202107c20f046e090c45e4237841e0e141c48529046e0a643f342378ffe20042c287e8841f0a243f2880505f2083640188010a7a083411b8049117908361c48385041a083c3f48d6b0ffd0be617c8537917a1f94005801100c6152c3fe82050e0a1faa17cc00b00220e142de423785f208da25bc3350656205211bc2370e4a171207ec3cd1c0102be07e8e8c808b02bc022447986a21e8217dc3030f350a7617d829c88bf00948dc440f881e12da228c351240d04463208110836f495c0db4117822e4882217c3eb23bd0efe1df858a8653156473d414382be050a183c3eb08a10a6e0b291ae8223005c14d830706120ca43f88111085e152c792861f0b7e117c1a886a088bf204441f8205103d0fa60cd8c68860f0c1c3f743af8d9207cc3f043298652201423c80168653005c1f4845f1e4a14dc19483af105d14de00b845f0cfa0fa4194882d075f10bc00b85370cfa0eba22fc45f0cfa19fc419445f90861a1c41a43e9860e005c414867d104d0c1e402857b060e005c34783e910710c1e00b868f07120e1c2f683071ba60cac41143e9905a10bc4058f2507d10ebe22f8838822304441d745e9870e109a2bdc57b002d14de407883d040a2072067c537019d16f68c091a08af71a34401451585aa188a243c6090c5e391a23cc67b1005020e1c4808288bf202c1f4c20510350a6e14d8800862b131c6fa4307860e1a243478846860f21143408842853f1a24403429b90061a2c40242159ee607720f8c5a52309020e2f6851480ef0854296404d8ffe160c40340179a56005c02683e919f2020c309404d810607c41c28b7d19764a8c5e9401783e23344695829b03e2058400b831519f1005e00480770db61d441c78e9309fa01dc36c87710dba36ac1e583bb070a005c26b853108f23c0c690401783e2013400b845f134a0a7a00bc3cb0712005c1e1838514ba34847398d1a853f0f2c1c4801707862cfc7398b368537020c5d141d18e021d32028c02d045a0afc103871d0e461ae4369875500a202f41c64121902e0cbc41040cf9072202429e883a8107002c4578cf90d4622bc67c85bd03e20eec0058081010617c42f487ed0fde451438387eb1f460cbc32e8804810707c44578cf90af616f41dd800b01060a6c3f48081003a004400d87e30c36))))) (q (q (q (ReplayFast.packedGroup 6 0xcc2ef884d1afe064c24a8861031a0654108860304c6369c57080611ff62ce20c5c1a103a6062c86787710e9e369c13c838780062b3213cd0cf0ee21d3c1c683dd1b4e471c26b863901fe10540018bbf08be3f145e541d3817235120c5c1d30315098e31c838d04923d943cb41d3a19e1dbc3ac8d7d0ee21d3c02e83dd0796369c280838d03a600cc2ef8193092a218412486030799074e566838717d1062e17080330bbe062c0e9879f04f20ebc13141d38ee20eec3a78da71669062e17083dd0176062c3cf834104f2074c6f18ec10a1608b467f41d383a60ebc83c42e180ba30248e58be28217042c1e182e10342433c3b787591afa1dc43a78009207e0f741e58501071a27044de83d316910b8608582e107850f4e01985df032621841e6c41b08961cea170c1a1079a0f747ea8b2b14f629f417043cd87ba068486783ab0ede35f400183c91f422b1a1e4c7730da200b479383c8879744c486743c382160f0c81f8b9a87931dc43b7874f0eb20e3c74783988787042c5cd8d4304b6068400183ab17f62c9c01985df07761e7c31586cd0e9a414c1c7822109fa1a942ad43bb805a0f743b8876f0ee61d3c3ac86d1071a0e3c81790791e9e143493f43af8c561b321c4c16508f90b462d282928217068408582d1075e33d2168c1e919f9042e168804903420e248e384d7219e1dd43bb87370e360eec5c189c1137a169408543bba19e1dbc8e383dd075e30d41ec90c91d2a31ca1d7c1d7219d0b460d08389219e471c16d82d115b10b6e3b986d1005a3c9c16d438983d233c21c3d209219d0e160eb83fc831700cc2ef83dd0ee21dbc3a78d7d0eb20e3c1c68193031621821bec24b0d5621f2168d0cf0ee236641688d9115550b4686787711b321dbc6c882f51aea3e0c5718ac321f62c3213cc5a51615098e0168d951e9e30da0f3c5b3230906860f38cb281d300cc13140a98b2e00cc1ee90f7015240748fe87710ede09e47d88d7d0eb211246d4839701d20b440d0400b8016121207bc00b01ed03ee00580fa81d7002c0754265801609921bdc00b21890d3e0058f308697002c708434780163672192c00b07a5033600580cc803f002c00f41e783ce3a4c19243398b9a335a0e0c3dd20aa37d40e08337882a131c21043338b4a0f746c8920d0e561cbc22287510eea0e343eb83f6850b0f747e4834b1be9098e13b83e683cf079c17b828516e6098c28e83391605079e0f382f7066e0ccc1a38407131e0f945ec4347868e0f747e485a51846059c6f9834b8b42131c1238cf8868f465c2ab8ddc866f0be45b641e7866e079c1428325068e147458143478a3a0a1419cc3dd1bea3f24263824716090cde0f3832504c714741428afd02da0f941318ac0864b0bdc5b941e785ee097419c832508c202c40bb8f770b9621747d2832103ce22442df8883066e483c6e8432598d20c5c44283251b9214641a585bf11220b4c4438dd1249d0ce617b825d06660ce417b834707ba32ac5b987c11bea2f4c264843319950d1e6358e7c86730f745ba8cad19aa1f045ea8df51b461cf427e84330af2372463490db030e23ba199c2f704ba49a2196c2771b3502a605490f685ef32cc17b831580661ee217cc3dd05f10c1e20e847685ef0bdc5e9430584da476217bc28504c60bda181c3d900b90bee31e832485ef0f8414282f705f60f5c7a68145213a31a401b85c305f2308c0528317085e095c65782ff8e5a425c387926085ef0f8414282f715ee329c65a920d089a111c6348433196d0bde17f81e905ee1334657921906810bfe17c8cac85f72bd417cc1d71f7d0bde1fa82f5085a31a217ac44d05e30c5c172c2a50ed90a8e0168579111e18ac366804f04420a8c154826908a2419c373875d2232160c44942e38ee21dbc3b9874f0da247ac1c642e187ba1dc43b787730e9e1d643688d9e85671b3c368877305320fe2142ccb3005a1ee4159828517a50b6e02487710ede1d3c3ac838f22320eac74742d18e2a1e0c21a42c7a3d60c1c8f742c5862a091a159ccb3053e429c1168caa85630e3c315874c853f169465542998e9e401c7d8428f9fa6440a146c59d21510a2e3258f0c850b000c659426380121c7a130c255171d092615886b8848f19541ea8601038209161e68628846f17e473141c980ba2f92076c0b1004a3dd409e85cb039221dc0768f41058a0352114cfdf0d85083e1ea8f54841b3a1405341e7867222420eac515050904de09b81491bc904de6fd8c68824313243304111880e3002071c3dd06823f2c1cc40d18cd61f6203bca8118ad018e667810318ad01865788b351606113c566404d82ba052c60e401d8e1200d45c3401b8bc2174a00bc44724190046122855a8017002c00b804d00c21fbc40080110d26200c2f5848705a21a6a008c00b002e01343f7829f1001002e008851b0016018434e8110802320043ff800b00c21a741c48385100e161c6b587e88017018c00e801b001600443fb804d0fde0eec040806110021a5c00b925700ee1fac16385fb00be22f203bc04d0fde018406880e30bd601da068c32701a101de02687ef00c20e241c3877d0bb60c9c31987ec80c701340308389070e018c3f780770c0e17ac3be85db0c661fb419387eb0606374203bc01d0036002c00887f7009a1fbc144806110061a5400b80e30fd60acc2fb807681c7) (q (ReplayFast.packedGroup 6 0x2e489182a3039a0a62151c39303420bc4151430380ba2fa2178c151027e05fc72283930756218a151c39303420be409f803b06060bc41518e31176a3fc45df42f188a60bc2181c03b027e0be41c981a102fe39141eb831707560c0c1518df91b9222aa181c03321d90a8e61c8ff118bd0a661c98071057509460a88868815314bc054413f80e20e4c09f81ffa2460aea040c0210101062e32f82ba81030f640c28080827f02e401d813f03fe062c60d8c9d04b60afc89188831936462c161418b827e35140ff813f031600b405186a3000a096c01d82511776464428c8e0c84a321241c784fd054507fe09f8c91031604fc0ff8299014a00b418185d919f62f8c8a9826904a10c0e01682f788a60b6e0a880a5062e1af438687b683ff0a64052802d0d760b6a09fc18b005a0f740ff813f1e0e10743aa874d205a0bce397875907fe0e6209fc04900760e4c1d5813f18ad0b6e372875b0ee24a143cf41ff83fe062e01d839303160b6c593903f1a890b6e21482db207e159216dc3ab1176107456c42b398ba40fc56d418b85f2062c639803b09f60acc79f82f517c630dc01980a51dcd0ace6788c350f1a13246794299807631420c5c03b03162c2a128c31704a108be82391028077170c01d41d18caa14e4056412180e20e4c15d803b024201c41c982bb007607440388393057609540ffc1ff045e1894639422f807630d20ffc3dd056636520e8c25505f2062e569862515c504860908ac717c23654367874f1e0e2ee2090c1cd02423e843729045053214d2090c2f315a6074478340a987260eb4125822f10f900ee01d81210152062c20381ff18121b0460341ff8cbe062c054803b017235620c5c0a9024201c41c983d9055a0aec81f83dd0ace33c2054c1210076062c05484070726049c48c83a9117d02a632f80a883ef0b6c0d040a98242062c01d807107260aec08a817b015207dc26384d503fe02bc1bc8aa083ef04541ee83f90cc21dc40c6874f03ee369c54f80ae81530bdc0548d0285ef472c6a6418b824201c41c983d9055a0aec1c983d9055a0c0c17b412180e20f741c981210576169c0c580710726048415d8333202e2cd20c5c12100e20e4c18c4121866600ec1c983ad06760484199803b0726062c6ac4121866600ec1c983ad02420cee0938746824305ec199803b07260eb4012818b10c6056465080b104aa3fb46ff8c111abe063409043378b5e3532199c03b004a0ccc3518393075a0df2199c0710726104c18cc2bb03420c0e1ee82db90aa3f52088c05d158503562328324807702e418c8071072614bc15d817b004a04447a582db022a090c70a910d001e00ec2e08f4101aa14b428b928885b72cd417a8af104aa0c54566411180e20e4c29782bb05b60ab40bd833301720c0c08882811f4209dc3728d7d10be3ec43b784710681044615683d902210b6e05c831905b62c3c02e849915990cce05c8071072614bc15d8333055a0f6467f805d09323022199c0b906320b6c59a40a9839a02a218cc0b905b601c41c9852f057605ec18c825500920e4c1d588631a8a056464b4319805a1ee460042db80e20e4c29784130575027e1fa809e85a348e43ba42bb862a038c15d42c780122e0a15dcb4900060be45c142b182062ee2137cd9904ad098e02e8c0081c702e4030c061062a038a0cac2b1114d038e07181951802000c12f83d706322cb20cacc0100060b4467b41298dea393a077c26d0675038e07180ef04b606840ca865507ae0ccc094909d01d609bc3b8874f071e13f415d83c71e15065632a83d7032a0604115826f0eea1cdc13182db19e909be880905d19e503be1eb8319058e09bc32a82c70af213f47fe81a1005a03bc081800317710b1e1eb82c70caa0cce1998b08858f068432a8ffd0329098e2d2822d210906560ca86cf0da21d3c3b9838d071e0cdc1a04195805a36547a78c3481c7038c0ca826283a70d8c6f5419584b60e040d0819503a613b417c8cf909b60d9c45841d384b603ac094cbe113d6279c0e98129093503ae010806b1f520fd42e180371c6a09fc72b82d5042e03ac02f419584b60652131c0e304c640fc137c003158d098e1eb83190329074e5f0826f178d06568bf8b2f113e2c22071c1a101c6096c0e940e388da3ff40ca80e303a506567fe846d092e0eec1a0879f098e136c13181948577388c71a8fab1f3d0a761eb806b08b60fd419242798ade2262071c00301c6136c2688c0e81c700b41ee83410c72038c3b8876f0ee60eec08186030a3e1d3c3ac86d122f227741c6902f0a1a0b1a0e9c46d03a60f7426d84d119f20eec7df41d387ba18e41a081030ee21dd43b7877307761d3c3b587590da245e41c6902f1b2a143483a8cf90f920d9c33285a10f86074a131c02d08da0f741dd83f909b6000c5e082bf02ba040c051847f05762f320cac5a519f1042e6cc81d880c306841318195021601845cd4263821601845d0421185fa0b0a0e9c29d0d31018603081a1032a074a0c9c193077a43220c9c17501623e9443540618342074c03081930066135c86780e30ede35f42c28d7e83270f74863876f1afa064c3ac80330bae135c1e580e322be218428082490c06106c2258fda80c3044403041958a160f2a0c5c50b024e0eb445f406187ba06840e984d7238e433c3b8876f0e9e35f43ac818b0112) (ReplayFast.packedGroup 6 0x6c4262432f86ca0cba07dc41101f6110a1b5cb6102a22d5a084c109084210947138cc085330a649558bd086730dac19c868f0d26235a19cc8b70d1622e2084c3390212331a212c4d3099632fa210c4db0b9a133c669441b834a04f220bc41709961354675441799f6133c6744405899a13448eb436b91a6234434688b48117022c197c95312860cbc4b4433186d6255c49d833112890dae47e88f9065e23da19ac60d06d504460888f0d0d5d0cae195866912b10cae1958335065e2542195c93d065625021a4c3491729022e045894d064e25720b5c405172205ac5aa440582da059c62442bba0460aec5c8440183ea2e521ffc6dd0e3246c21f4c9030d06241219ccd5706710f9e01583ed20a61b8c04743e5800a1a8a1eec63d06410f4e27e9068833b067c0ce43cd99f2135467843cb8e461bdc02543c9857e2ed219ece0f09921cf2043c02502ea021a188c2cb06210a864418885064e221a14dc64505360d9c0c682a106790b760cb816105b90a3e0e280f90f4908d611a91488463135c5b94225851e14fa0cfc19b09923f820cec02b0992440c7f087710ee60b8c0ce819f0e9e1b441c69053082e08c41128fd087871e9c04c43bb8012338a101c5c104050ebe3b8874f0465086610c83a48733008c10c801e872f44f476e439590ee43821c9c2bf02ba23d21c3c4db09a2347a17cc2f9178d0df667c8ce90f1e33aa1a4cd2f1a7a1e3c69a4341969e2d345a88507226215fa19dc15718e50cce0b6915686530f8c2b34319a46a321a18ac31702b2428491a873e8607141c02c42e185c230da17cc62517710bae5e18be30c4a2ed2170c0a318e90b7626991ac858335ec03442bb82b22d7a151c3d5059617f432b84928533065c1f4428582ce055460b424987aa1ce42bb401f80de02c400f41c183822c8c110cf9d160d07fe5cd81f7883a2d5a0e0c22d046a33b20cac5a11ac1054e2ce8d02827f05b456d413ba2022ce2090cae902ae1c9a070c16d17f503562128f7c817b19e4276408d88de1cea028c55f01a9013e3ad9082806b013c2ce8034809f220401a403b82762fea01ac13f00a20e4c01a82bb011a04840168049039a00ec1ee839303ee06540e084fd20f2013c1108231044a0eac1e485550f3e146c31590830e9a1d6c3b0838d0d761bac0a980e1017a35fc6d489c1069107de024877d00760f741c983ab16920f240d8915307ea1d7c01f834104fa131c9088ef31aca0dcc194830f2009070636686d10c5610120c5c5970b422ec2090c035024200ec0c58b9c824304840468393006a0aec02880490efa00ec1ee83ab13860f241a0928f098e2e8c32a8379015a1adc0be87050cb62d5a090cebb0241062e01d920b1735048601a8120827f00ec01a8b9e80a300d40288035011a00ec004831516910396050903a806b0394046803503e903961c981a1027e01d416e83dd005a0e5c30286d70db6092436887511b2641e41c6838f0462039495884010a1a47ac3bc413f811a0e5409f80750db61b6437087510ee20e341a08b2708de1db209fc075011a07d474983950db61b643a88771071a0e3c3cf841509fa022414484ad0fbe45fa057c17d015e1f3a09dc009164d031e15f8167018d023617c808d05f204ec09f8fc9031644ac03a86d70db61b443a88cf11612293c958418b8382195443d413fa54604ec17c813f072606840c5853119e1062e1ee81c10caa115467c413f82760be41428be119e23cfc1ee8cf3099237d209dce9305f24a8c181412180762e82088c64b0d5d038e6f89102815305b4720408d80762e0a028cab10077014409083d701523d3401d808d01c60444751838682230e4c03880a90076405c15d40e3872601c4054803b031502a6090817901c502360388393027e00ee090803b01c6018670d800707ae118476840518242038c84e80e300e20e4c028825503fd014609080e302f202a42b18051011a118401d807107262b0c5da802d2246018427782e3251e33e2054c051011a0e4c088830301520a8c0d040a9811a0144071825517c1014609080e3213a023407180710726014405482ba80a300ec12a805124462af2028c051158d0236090807107260a642b1808d1c8a04ea046c2990ac601c41c9808d0277448c030408d872604840718299027605e40198461007613bc67c808d03ee168416041f782f207da160cc39161a0b8c3cf408d899e0d0401983dd0ee21dbc6be8759011a1294430413b827604840718179053211841c98071057613bc72282eb0b6a43bc59742999d76126467b41f7883213840d4902b01ea15ca090d12302420c54071807107260aec12a817103ee3d2c05c8c0883ef038c038839305760954090831503ee2b2427b82e083ef0c54071807107260aec12a812117c600ec0288bba82430f741c9829903ee0a642978121062a038c01d825502e23d2c09389190d82219c0b58bbe8533048418a80e300e20e4c15d825502e23d2c05c8c008243448c18a80e300e20e4c15d8255024213dc60080e300e20e4c15d825523962f8209fc6c10575038e05c80e305820c6414c813f00e20e4c15d8ff1192d038e14c82f9027e0bc418c80e3066640fc0048bca8667000c55f40e3827e0be414c82f1072601c432f80e286330be414c8c7285e339140bf8ae31e962bc2151c1cd00e20e4c7a980e28533))) (q (q (ReplayFast.packedGroup 6 0xd9407d8e4501a503ee07d841302fe0a5c576825115b903ee5b287bf03b103be00580c3073616840778b8518ee104c0bf8251187103be00580c307363fc45ce40d396ca0c5c01a88ad03ae2e2a061c00b1a4a0164061800b073609545ce40c38016030c6968c8922de19140ac91931726104c625841d23ee199c23d40c380160e6c061836501a62e9464c841318b6054415f80ee81a709b418a8c9281870164005839b0b42030c67d8ba51932096c3518005062e464472540c380160e6c2d084d50c8a0f84061841301a6472463b40d39e96096c498893303e6372449282a91246426c193891e81870f845b2844d1fb502860ab9156809f1f2c16980d3065d002e00580198b460fac332826d0469002e00581af19cd002e00581af003201640d7800b07aa3b340f5400b835e339c0d780590016098402780a1015345bc2298c8681430fac37883b70e5e36ac72091f7190d013e0a28f4b0575002e02c81af001601c400483eb1d562c7c683802d2326321c0d2804f088a3c8c0b580791e0a1b7c050872f059d013e0d2876d1d663af43708269014201e404e8145078a106a005c00b035e199402c804307e6013c20b8ce9088e16c2027c0430cca19e48c8867511a9002e0d78059009e002c06180199fe22e3a005c059035e013c00586650cf202a467083eb00da07540b99205034a1e44912801901f630cc1ab816700f223fc4758d6f0dad075663880cf08a60b92054c05907aa3b340d781ea8017166c3be86650152002c061cb8104aa104c7228c7118660394583400b87e6010c0368679055615d47f8919106e62d7c5ca86750a320c5c8c589550d1e1a5c4af895b0ade002a054c575204209a49208c84809f06bc02c80a90186013c5c08ce904aa104c6388c330e621152027c3eb0012013c5c88d07163e09542098f4b005a31240a282f6809f0fac223804f04aa104c3988e411f061e22027cb87009e2aba061c1af0152016433c837d00e20fac004878f1a0e2c7c0169193190e013c2228f2302d601e436f82f30dad013e7598fb10b0a013a054c59b0efa06bc1f580590cf207540548293170233a412a8413208231c4619851501850a4e1f582ab2042462c134825b1d722e42054cb951a5e095420984cb0e6202a462641d5835e0164038857520420aec03c878f04d20c6436b41af80b219e42d0830d0cea43ac3e58f0f03aa06bc3ed8581075625cc4ba868d12c1089e2d087750f663a5a0ebc31f0f75075633a8f0f035e183a072c2bf08a60b6c18b81510f6e1c441e5870c80b301640eb80e5084233aa0cdc293164103960eb805901ca168c332843f0cf20d940cd8f0f03aa25aa0cdc93921d624d2072c22703ae01645ef835d1c8a2c1c0158bdf07d610fc6ba8ecb0e5606340cd86bd01ca31c21aecbdf224233a2113c1d700b219941f582270b4610fc11ac2351b21089e02c81d71702360c5ef41d780b2112411381d71c8a16841ae836507922b2c14bc22d052e386482e43c98b4209c44378f110e690d765f283491619075e113835d0792075c60243c986ba01642d082710502226a1aec05919e6089e26783df08a219e4224822702fe19942d083df099e0f6402c844311421dc46cc874f071a10548fb82571fb62f0c1898445089638248db82a307920d744a7422788ba016422182268803133c1fec40107f911262248b9d00b21124231846f9e1201d2231cbe51b062e12224c4cf07be1144224445d899e0f7c228c5a10709112602c84491705112e4bb87cb224d11262d083df099e376a0ebc1d72025089e2d0921717c5016602c83d91fe23d2c81f8dc5028a05c4224822717ea312c6448b210056028a113c3eb044e114458f844b15ad089e5f98bb7044e2f1222ac0a5085d11461f5802b05ee3ee460b42f785ee112e22384cb10810bde17b8c868893016412d85a1111d02a6223884080b301640548b8e88770fb413b911d093a3b2a054c05901522e7433285a1099e0f841ea844311421dc46cc874f071a0e3c20a84fd23ee095c7ed8b43062611140b992ad200246dc1518493168235b421d44438b422284200c7711b3235d202cc78500b10cce7a480c680b30e6c692867901520e6c1ea83390cca0ccc5fb85070b3625ec8a7919300b22f145db817308c23ddc2e5832086670e6c20083eb0cca166c199443b857e253a1cdc5a120c50ce631a866f0f961172054c0a9073602a469280a90f1e348a199c2771aea08d63da858e815302a41998235061a2e72199c0a9046a0c342d083e10666360c602433389aa0cca186c5a1227d08d633c90eb0cde1f2c7878ead0b7e0ce418682a6815308d4054839b97222d1c8908b92815301d436e8dab01522c7c3c78b20815302a415c8bf4815302a415c8bf2846b08d429781f515624a3c3b8876f073636647c18d7516950e6e5a6834980561ee21a0c02b04ee419a11ac679046a19e42d0839b068108d61a48235163e2c847558aae868310ec1f083fd0ee21d3c76e8341156d10ee2a881f4868307d41a08ba9174e274c4e7819c87370e6c26784d5180a3a7c6a943e987d21a44343890687bb0f7428c806f064910d61dc85328867050c61e41538b2e054a090c071024104fe0b3813e80c305c4030413780e204da07dc00701f508de3068236885b118c7b644278a723942212c379111110862d1889e8823) (ReplayFast.packedGroup 6 0x323c229920c83c713940f0828500b1078627286550a7200dc0368023022a4584736817d1b9e0d2c1d484ef1fd207e41b8837707e6103c2a28344817b3bc4230817307e613bc05e415983b607840f140d9806e01b4011811522c239b41a583a923360fcc81087bb055e084c0d585431c2636fc84980d902b217046b483a483c7348c6428d2702ae36320f0c1a508d21eec21483a91a46349c623859f083a25ba0edcd8317e1075e5cc832916a1053e742901a817b343469e859f029d016632a83d50c02091479c405780ae02f467b405780b202f40618ce7038e020c02b41d59aea2f9a061c059017a33e406181d519ce482c584805d19e22f8401581d721da31ca0eac059017a030c6738e45241633c20e3c4d1195506be6558b09020630d20cbc60b0745053601a8ce2818702f4061923d1705030e67380bd829a098c05e814d0186169487a8b2c8187053402e8c0100b2030c05e814d032e05ac0ed41979aa2065c2d28e4507be061c1d38ba1035e01d4446827107721b7c36b90af0f6635f428d8527094616420d7c4e51c8a2e8403a82710dbe1b5c39b8d7d052a149c7a18361031a325c73c82b52001065e1ef85671a9905368e580bd817a34a2062c0c50e820cfa05ec1d5017a0534061805900ba065c0e381c3053206bc2e1836310e21f1c069884a838f0f5c0bc825f010906be6c48af8832f01740d7819704ce0d8c4438e6910d906be25d8b70829b016406180bd03aa01740a6909d05320fb40e340bd817a06ba0ebc17f07ae13942308fff224e194c7d280b106bd06be6c48b1c817b030c02e80bd1c8a2e3a061c1d71a8a01740eb8c01035e016406184c903ae076e6678229081906be02c80c303ae06bc02e8c01044a2cb20d7c0590186075c0c381af03b300f41d38e3d085201dc2d288c8835f0e5c6a64011835e00420ebd1cb018502862d780a08187030c69141d580ba2fc2061c05d17e201641f684470185071e761826b0dca02420d7c6b706a21ab20c3c0351a2505ae2688cce82cf00d45c4415f89a22dca0accdcb063603720a6c4bb171d04a60ae88da81a747fc58e40c384d63aca05ec4bb17e10286285921280b333cc6a491cb1a49013e01083a7056d0136274833d119901062b4826b0f4500760208ef28033007400c800b009a330467585a306d247b2026c01d001619e402784db0b42056200ec019001600741ea805904b63ff40268cc118960d9c8058cc102ba40fc5908103191202840ed8cc1031a063c5fa80030f763422050c1290e2d013602c801d04b60f5400c804f2016096c7fe903f06ce013426d8035014e1ddc38d81e303c206340508aed162e063c3dd8aca8143040c60e8c411fc61eec5de40598032349400e8019017a013c050816102ba2d6495684fd00b1028600c80a1009d02f600c800b199602840b0814b16c902861068b9c80b316841f09134803b00640058679021213ac00e903f04b6013c0618d2d164201640438c4b02be107408183670c8a1d2202cd03f164245bc64480590716312a02cc14d060e3e0478a401d801619e40848019003a013c02c8d2d1726058c7fa86df0dba1d1438c8dab0c8a0e246d7841d088a312c058829a80b3002c33c810909d6030a027c00b0032332a00ec00b0cf213ac0848019003a39bc0c38367120223ec87583e9120a0c241bf834d0b0e23ca00ec67902122ddc6608cd318d216841f080a08033002c33c805903aa075c1ea801d00320e040e980bd08c205e42e182a30cca013c1c98c32817b19e40e983d509a619941f5804f18e2033c12691f4803300740eb83d503aa134c02c800b0cf2199400c838103a6013c05e8b80809f19e42d1896b0cea3bfc31a804e817b19e40e9838108c202f4069401980b2075400e83eb0cca134c0ec801918e1034e4b386350f96092200ec1d707aa07542698059001619e41b3801d04b63ff433283eb01a6000c3518085000a05e40b58c3b038e31ea069c3d504b61e4c06981790026370c43b90e1124d034e14c81c3047d00760ea80590016075c1b383d509a619e433280d300da0024001816704a2007455783f3035e07ca128c00902c201e436e87192362078c0c68e290f7630ec0818b1083e70dec5aa810309da259c6ec88e882cf000c1b384d31cb6059c0f98b5f23e21e2c8fb41f387fe01e20b3c18d03221eec63d40d380b207540eb800b0cca0d9c1ea867903e614bc2cd80d30672059c0c681971c522d1c1818bb681a7034c5a38b5f062e21cc126c2a50f31034e0699193178908fe1ea8793121507ce0fa912d168d076622981910645075e0ea80591a460594322823e83ab002c02c8cbc82b313b40ac41af8c6a19bc31b832483371ea4192416b80120fcc81087bb078609ec83982d701f2358c154906f0a92093202cc00b0b4219e4276805882cf24341ca896a82b30e040e9896281f70fcc021866507be133c3b782270b1a1d9c134851b0fb641341d240d385ba05847418716818716844664059899e2332005c0590016030c06980fb19d6056412a8791244a2e4c625831306ca059c15f8dd682b333ac2d18159172639140cd4159991233ac0aa80790dbe1cbc0ec40fb8016034c06183d500b23fc47668b9323263222069c00b00b2034c12a8b9d00b2030c06980ef001648c467940ef87aa3b32069c0c3001601641cd80ef0b6a)) (q (ReplayFast.packedGroup 6 0x42bc763840b1d350106165870505860bf42df86b08073019c28491248037008c08a8064802f00e400d801700163cfc0208e4500b307e45c140418036005c0058f3f007201041ec84f7055a13ec21480590b42232202ccbdf19d231c4226911c808300e45c18041002e168401c80170cf2006c0058041079a3cfc6788be107c642540b78c348083339c01cc017007216d444f40398036005c0058f3f0b4600e47228281087e097448a4039802e168c00d800b1e7e00e41ec82ad050210fc214924d126d00e600d801700163cfc0ed8b8e8037006c02c8cf68037101c02c801b00723914600818703b2010202ccebb003500e601c8b83080e07e2020c3291a9900e600d80170b6a38ea00dcce71a52006c2038bf08037005c32185ad0081005e00b8f3f0036300c00b8059003633e479f82810141006e0648e4500b2005c79f801b0ac60f6427b80bf055a00e4067805f05d60be47ce8c06819f00e400b81b700b100e6064801b07b2005c79f82ad00b2158c05f84f71c8a00e402f82810142033c3bf8cfc819f30d4312877f18f1028613585a5113500e6064801b07b20ab427b8e4500b200e40eb803305c230d47838099a15a1d5201cc3e30b4a078200dc01709c6032401080cf003604cc01e83f1074e42ec1d083350071006e05080171e7e0324271801b0132391402c82f9006a2fba067c0a10192391400b80991e7e033c0a982f9181216a460340a1802e138c064802103ca04cc01e83f1066a05a4050403981b200e2050c0a102a70324722809909f610a402c81531191028602c80c91c8a026405085b3066d028621488c9014201da0f2c0590192391400b809909c6006c0f283e319e231cc4ce8c3483cb0f8c0f085af030d078601a83fb0ee21d3c6878f071879075e6728c6f0c4a30c2064c01701922e8c79f8d83180503260eb80590192158c05f80171e7e053402f8b8309f233d42ce901b0ee21d3c5f081e109f60e320f0cfed20b21dc436c8cf11f1a31ca02fc03d07e20cd4271805e83af07a402c40c98192005c5c18f3f03f106de01a8f3f17d9032602c8017019206dc2dd8ba11e7e30046a8818707c6138c01e83f1066a351422d81e71dc635341d388a5074210e421b85250a46384c2138e792185032600b8059036e2e8479f803508da03240ec8d12836f01642d78e3a8193353460083e303cd01666738059002e03241ec82ad09ee391479f8d2308520a0492581b70c4a16245e241b7982e2edc1f783048193005c0648f3f17f234fc13591ce8193005c02c8e451a46026406780c882d30e9c85d8039215e036633683710a8e1ad2064c0c9188d033e271817107b606a481587d1060103263128c84803705c41ed84670352006c40640998042485202fc3a7114a017c857408b8d661adc1a186210115017e21c84370a461494709828b036d0046288801080b32e3c00b8f3f03b5006e07a84bc802f015c00d83d909ee3d340108e4500b2026402f9021002e03245f18cfb18ea114c88e40c98b4a478a00bc01719e644845f0405f807a0a043dd904103ca084c02f401787c20c1400b8c928133015c00d83d91e9a051472282ad09ee02640648cfb186e115463a40c999c602f617a8c728133015c6ea805900360f647a681451c8a0ab427b8099015300d46874099817a0bd40548098817b483405dc44d088e31fa054c147145a28a424d409985ea27c44fa849a80b3015c00d83d91e9a051472282ad09ee01646758c711866033c05480c880b3015c00d83d91c8a0ab427b8d23188e321402ac0a52199006e02a8b830036015402b805901322e742b180bf017a2d5c05d814502e611545b040bd8ac602fc0be80bb938602b45d1409980aa2e7402a805924362e6a00dc0551706016402a8057003602645ce83d51746139432a81e1224e2d5c5b080a506d610ba04ccb9d17462e7c5cd80d90b6642448238b568037015402c80570132006c05d8ba906522d3205dc65507aa13948938b9f16922d842d9827121ce415a00dc055173a015400d80588133075c5d7401b87c22e7c5a48b9b0b6609c444e8b61205a006c0fb4059971e015602b80bd017601540f58cf90ac602fc04c84e503a2051402c409999e6158c05f8a5119e205a404c8c3480ab015c02a81eb19f213941ea8655224e464c63941eb817a0f840f880bc80ab02ec05e805519f2036467984fb071a1d443b98cf519e213248bd405583d6036402a81f283d70b7c27385a5119901562d28df7204209a48ad80551a8502ee02b80bd017607ac67c84e5048907ae05e80bb045207ac02b83df047e300c2d280751bb61b5c6be8527093a1bba11fc3d50ac602fc272865503a2449c0a280730dae360c8bb8bc6845302f405d8057045208fa122c3e1048d08fe5fe8d4b07c60892114c05707be08948918d4e844b139412340bb817607e66c18be082df33c48ab816f067502ee05d81ea83e7350478e8c5283d7360c5fe41e38b4a376a05dc0bb017905be92187d28177169490b8d8317f5006e08a8023017601240b787d301624a7c5f58f410c4246542d288cb10b2234400d88ce817b339c05e80571a5613941ea8655224e07aa05ec0bd03b6015c0f18a6914d634b404c8f1d1895026608a91611cda153c43c80370132097477c41e39a46056622383eb241902f669281db02b2015c1f580bd03c6) (ReplayFast.packedGroup 6 0x2345bb917518d102362cb8053a04209a41148ba3173a089c450404b819a02340738ba1039a018c62b8f1f1c0a056c36f86db1e721c8c36886f70096081402940cd803a016c91680b90b9e2e82046c05b011a02ee75d8cce811b00d47e68ebb1a2501de22d8e0b03623f3427085c902fa454c01f8feb01ea07ec6ef80050436037202dc01d00b601dc1a4808d0176096c7fe8bfd22f2440427e87710ee6102437a86d1020200645e040bb9fe22f4a046c34900ee016c00e80bb019a44043b887730dea1b442e1808d0203040c7a78001023102ee1eb80bb1b8a018404680cd017203945e540cd81723032046c0b9177d01de00e805b00ee0d240668bd304b63ff408f825b02023ff415880cb02ba02345e3410184b63ff45dc40cd8692082a05dc0b917b102360bc88d880ef0f5c7f8817f0ae213846e28df9082a0184320838d0eaa1d3c261872f00ee491c8fb8bca80ef0f8c748405b950a0d245a4401d817200d404680cd0efa007402d8077017606846ea81431faa1dbc08086a3004a3e0c62040bb80b6007405d83e104b60f6404286a3004a1eec810827b00860fcc157919b00d6045c0da812d22cd045e274833d0852231c0ec87428177016c00e83e10176007400f40bb842e050c7ea921918bd007e810827b07e6010c8cd806b004a03dc00f916680ef1df404680cd0172016c00e825500ee375401a80bb0202104c7a58145022e472463f4117806a132481981d91829040601a920b1a3901de04680cd0efa0aac1b982d7008646448cd80b9003a045c3be808d019a02e402d83e104aa049202dc01d006a016c03b8d190342345c1ec825b0d4613448bc9101010a001401284fd0eee051461f871b02063be410a4077a04209ec13483f300860abc3dd805b003a00d4104806b00ee06d4740810107b2096c042812d82720c94084812d0ef504268828375021213ac44541019aaa3354394910080ef01ac07b80d9004a040202dc01d07c200d412a80771a32345c63e84131e96114c61f814500b501de810826905560dcc16b80432322095400e83e1006a082403b8101022f096c88282468203355464e810f18b901de12a84131aaa49cc64e401d806a040400e80770342045c06c83e100fa320203bc101003a010c8b280d907c2049200ecfcd1fd600741d58429000a22ec3518076820300d40bd82031a320f6412d86a3010a001401281008407010c8b2803502f603646a2417b9f9a3fac1f28d18803f010c0128175016209d4101801e81ef010c1f987bb078603e410c80f6822f00d487d81b90f7610cc0d0401d9fd600148a9827d03620fd46e2817b077a045c2e4801c842f30bc1178cd883af0f8c7fd818d20e2381c07f86e51f76117a066c0cd011a0d240eb83e1042e098c13582670ee21dbc3a78f071f062ef2135cf4b028a05c413584c9088e40cc0ec8bb284d72ef43128bc884c7104c43a826304cf440c7ea8bd684c71dc43b78fc51f062f2210bcebb241630320eccfdd07f1075e0ec81d717a6050c5dc41d78416076443a83e103ae3f543b88fc5178d075e1f081d684173aec60041d983b2082c7a5817105f1082e0ec83e1041639c4816420b8b2e30020ecc3e108263fb475d81d881bf00040818118819b0d245fd40a996f242045bb408d811a3aec3be80cd01be351405483e10416085c19e8df4842f085c0dc87db047f09a49224217a3263242105c20b1f9a091c2ba8fcd07c200646fa8075098e1b7c10b872f23ee327a066c08d173603341f0803516e62e247ea876f047e3e0c5ce423f837a0612066c08d019a2e6a0dbc3b317123f3411f40cd87c200d40e68b892392099a046c3e1011a07d480d859d0ee240b436c8073019a11cc39d40cd83ea0a345fd408d973602341f08b49019a2dca046c3e1169206dc3a7838d137a27040ce8b9d0056098c046892084c71dc41718fc504c5099e5b082658aea2dca131cb571fda2d82130c437077d009e3bd83b30706009c837425f9b9a0e7a128c035155a360c56241a582e613840d4902b0eca37e20abd19315d60694235813f02ad09360c78f6084933204065ce4f254a1bea013c3d507e6010c036845b086e0c942ae84f10fb612cc0fc83470196035401383d0848f0ecc11f424587e6010c0368265086e4804837423f8556093c83782d705aa3caa0f9c65503e508a6272821786f2010c7e682ab23221864780421389ca02b41bc9256841700d403a86df0e5e47dc63e8153834a054a0cac59d032907e622d843709660d3c32b848a83ef06a48db41978c1a065a0f9c37909ca1acc35b8eff0e0a0caa0f8c59d00322eba0f5cf351d3a15520afc15f173905ae0b58d4881f7029c2d080fa83cf3e6461a41e5a3922f0a02bc5ab00ad05a68a9827d02d1055e0ab807883c3039c55c41db864218ec1ee4125a392325a06bc0d704ea049436241d9a3922f2a0ebd1c918d106de3728340830b47245b0416fa3ee2d820b4c1b1212e003c01f83f508ce0bbc54b87d10ba210420abc6df0e5e054e129825704d20c4c04b809d001e082a099c1031879036612d83d90d4602140128184819f0f8424640cd868235f43b78fd4819345c47e5917a8143191c285856b072102061f883a7215e00f41cc406787ea00dc03683d91f1e3ea471a8f4d010209fc72b8e6d042e0332032c44d02ae36b47c6405f807a)))) (q (q (ReplayFast.packedGroup 6 0x18c2e181af023e01f41a48bce80fb01f41c081d310a1018e003803519c6007402b829d000e01643be919b00b606bc08f806300fa33e41c081d30b42238203ec3d50caa0e741158415028a0e343a987570df21b540f3406380b232aa02dc18104f23ff202cc45b02fe15c4277841507c233e42d0902c80af015c00e800700b2018c02d8b8309f2073c0538cf880c70ae45e7405987c2001c02b8035003a01640318b7f034230c427c815b1be6136c67c4063800e007402b805908b60f541fa806d064a15741f0877d23361eec021859920820e9407981af097207e442b885b082a160c8164059806a1df4916805916fe068463784f90292083467c405988b60f541fa806d064a15748cd87bb0086166406a81f90749015e003805700b1016e5a284f9073633e202bc3e1000e007422d80350efa382c3b185c900ae2dfc27c887b2309015e22d83d507ea01b4192855d00a2408421b835b1e6e19c472b827f073a08742f782370aa61dea00ec063003a001c03e8cf100ba025c202805b07f21dc43b7874f1afa3c1c02b80b3187202ec87f8c2280af016c02e80571f8a2f0a059c17521920ef4076409781660174655809703ae2f8204bc05d012e3f543b88fc518e501f60038cf100c60074003807d080a0f841fc87710e9e3c1c3b780c91f0630e2064c3d921920f841fc87710ede03247c18c7681930f847e2407d80c6001c03e80b39956050c61a407d80c60074003807d07c221d41a481e480fb47ec1f0807d1955018e031800719e1015e02b8c77142e286c0ce405780b6067c68080570cc5018e0318007016502ee5f2822f176902ce9058cf2812f0f8c5f040959d7633da031c035000e018c1a48be080c73f34671401d800e00745c18cf1083e32aa02dc3e307be0722013c01919f10076003801d170633c40b6807301c633ca00ec0071706007401a8007004e339411f9020804f00740038f1d07c205348108269186a3fb48ec8c72803b0164003c77d003a016c01385c300c6001c7f880b2800f1df400e805b004e018c2e180c9012a025c0d08035070e001c6908d1d188605741b38e552201001e0d085c307ae0f842cb80bb205a11840bc8fa3082a001c80440978192018c2e18e1b02fe095400280b91baa46446a4818904d2026c04b87b10356131c0f780dd032a033415340dd825e3f6a066ca871ac902563be801d00b6009c03185c301661df400e805b004e03242e18e1b02fe13941bc800509ea49440fd80cd012a048c18582a6819b46441bc92571e020c3c77a40c980c6170c71880b3834200d405940bb806a3aec1248c4281670eac08f813310a5018e1eb806d00860fcc81087bb055e0af413d806304b63fc4042808d038a03e46b1906f05ce102483980b309e2087c19240b38a920aa2046c6a3000e0f5c12d808520420a74029919b048a09cc2bc84890859018e1f982bd0b8602340e6811f039a0fcc02182af0a323aec0319077109d023605980bb204209a41f982bd0b86033404680c8819b0334046c08d1d763522066cebb1a92043c63240c99d76329205dce31017502ce1f982bd00860abc3dd85c3009602cc123828e81674084134822918d2473c61780e519b1012e810827b07e6010c157919b0b8638c414e803f08ae137c1b7811f0096014e278877a8097359430c8e790621009e02d801d0efa012c0138053006a02cc6ea80c9070e0fe43b886d91c4200d400c8b8c8193375401a82c5171102ce0298027019202cc00c8fc72202352a064c02700a600645d183e1039a19540af83f90ee21dbc3bb874f0e360e341c7841509fa3c2c38181450f7606340ee810316ae4ab40f64053804e014c0d08dd5019200d4112801901de464c64140c9804e014c0d08dd5019a0eb406e8ba3173a133c5cf80c9036d037632a84e506f21adc3598eff01ba0b241e040dd89ca05f491390d109e9033600c8075175a03bc0788b6a80eb0f5432a84e506f2084c21285391cf21acc0be86191dea0f1421a848b0a9a10ac15385d104fa19da029c02700a601d4059824709da0ecc8378cd107aa4a3c3dd8771081e1eba03ac01901660f8466882ab2316090482a80751bea105436d84c70ea23cbc1f9919b07aa01b48be856f1ce60c9429184810476154a059c3e10589014e0138053048e2dca054d12316f1014e013801900a608a45b9405387c22df45d6857520422dac1349272804f014c05484f9004e00d42dc80cc815300d45c4802780a6466c0138245015202cc27c816100e61b6c37b8161041a316406f8f1e8167466c12283d500da0fd422d832501aa02cc139856f22fa131c066c3e11be902a602181cd0152033407a87711b320374363825281eb029c5d140dd9b3205ba066c3d50caa060c11540a9a3360f5403683f508b60c942ae8051092e11b491680d5016609cc2ed856f0bba45f426383e107f21dc46cc874f071a0e3c280912923ee095c39d89af0c5a100c22c405388b60f5402981a11c161d8c2709153007e377c245827d073a0a0a029cfcd16e613e403a86d90ee24a3c668404b8efa007402d804b00a6039c5d082391a91014e0298ebb030d0236113928e80a7014c046824701522dea029c08d00a602a41f98ef120420f84134820080a72dec114818b00a502a666c83df02d637d2046ce93011a091c054408d9d2609941f090f70ede) (q (ReplayFast.packedGroup 6 0xba007c01d000e068400b903f00be01cc5c48007002e090c03b8023022a385400780e90a3609dc6ba88130e5613f43a88553071a105406d4077800e005c00e903f03fe01d604c838c80e7001c00e8017207e017c121807500e62e2203ac023022a02bc0be8e1505b2003c7994073806600741ea8007002e40fc0d2807316a635d488e8277062e024c395812b0d7901ce0198007003a005c81f80a316c1017e003801d002e40fc5c48a41173d00760f480b919ee001c2038a85017233dc02f81cd0172001c0248073174212b462b80210b86061c6a2801d047a05940ba812709fe219a039c0b9000e2e8401082bf006a344c11e872080bf017c0038407150a00d402f80b9000e01cc01080751a2608f42ce8d4c80eb001c02f8073004200d405c8049095a344c1f1823d09fe44d2039c0b91741017e05c8007002e32c202cc3f1074206641cf4039874e01a4089824302e600e402f8ea50a4a0b0202bd253000d014e00380171955014608a83591d69012e32a84e50915010661a8cf3021e31ca01fc4d11a2100c614091e2805f35d46b8807e804f08c45cd401f973613245ce401d999e35142278c96802709b49068235094e3d82003c1e9000d00361ea806b07e2116c192855d00a205fc27084ef01fa385c1304007803e003400e8027000e015c1eb817908c2096c009813d1f4a3fbc1aa913903b5003601a80071626001c006801f004e00c457d802f03c2058403986d90ee2039c09d402f80b22ac457d83d507e60dec01780730db21dc48808b288063009c00381bd00b100be0b0815d154900a618b818f04de1b947eb8001016a095a013c77d000e0074006801f004e2ba40148afb062e01d456340298b8600d4014802f15ca2c5c0878ad4805f170c1f9804320421eec1e1827b063e0b5c07c82c320de0e94173804104b6102483982a08053170c01a802f03422b9456a814b062e028c8fb80a500520bfa017c08d009640841348b2d165e190c76b4027800e0414558401f800e2c9c01f8031001a0074003877d003e2bec013807707c200bc863876f00a63a840678b38805f165c0174077804e1df4003800d006200fc57d80770286033c570407788ce3fec7ba81bb06423fec0ba80b1004a171c29580d680a7033c5664027806200fc003801d001a2bec12d808702862b6200fc03500ee009c00f80cf1631007e03b804322ca007c0678558803f010c8b2801e804f01dc01a825b07b2021c3518027010a00140298ad51dca2c5a029c06f23360fcc3dd902122ce0abc0da81390212014c19240778342010c8b2920b15fd00fe003803f164d016604a8ab0807f00340038afb083e2ac2017c02f159900c6006801d000e00c401f8aeb062e2bf402c8ac900eb063c13b82590239016601a8b1515d60c5c06c87bb166a0c7c2cb88ac807f001c03e8ae880630034003803115d6464c5594031806200fc20f8aa6807f135c1f081d880632aa48c98c68805f165c26c8b38801b0074003802f001a00c42e18060806349dc018400d800e0074017800d007e170c7f8804180823aec578404181722ce40878ae0807f0034017801d000e1df45588a85059a3a4c88a803f23262bc201fc03f23262bba01fc0750032464c579400d805e116c270800d02e606a40fb8419034602dc3e88301098212fc1e3843c801b02e4006401587e2097a006c02f003a001c0068ff107ae05fc2b882f10b8637e420a8ae10c82054405282bf062e0312006c02f003a001c3be800d15e22ae4920826922a62a12006c015001a01643c38ab0802b0f540368fcd1c161d8c8a983f5007e0d6c0288ddf096900361ea84e108b601dc0be8c551eb637e4327825108460f5422d83f11c2e03542ed8015064a143c279800d22a900561f88e17064a176c00a87fb026a141c0204059959e2a9c0a88aa4805f00bc003805781722cb2018ca85156100be00e800700ae00bc7a581710826158c02c8b3115d6043c159402f80ae007435180051fd63d2c0b881450826158c0e6800700b22bac56482b3014a0afc13b80a3246a00c401786f30e3a1d3406082071dba043203ec3e1239101667a5817108262ba43128ad880af0074003805900ae01ec03e8ab280af016402b846b012e2acc55a822f1549025e04b815680b3015c02c8fcd02d1015e558805701362cc457583e101e1026e02b80979d562ca202bcab1024200d42558056812b360c563407da4162ad203dc3e103ea16748c240599fda2ac409f8057829e07d2020c1f5156d009e1ec806b07ea01440dc82ef1efe027200ecb09000f001c04a800700ae009c003801d00b2010402b83e100f6025c02c8041000e007403d865507aa46fc02080570386007402c80070b8606bc08f8cf300fa41ec4258bc303222f3a03dc6550efa05fc272848f082a0e343aa872f03a2448c0ea4041800e015c0138007003a015c02c8041006a338c1f0807b012f10541c687510ee60fe403ec1c719e501ee32a807d02f201ea03ec6550e06123c78584c707a501ee03583d500fa13f41c787510ee60fe4263848b00f6467a03ec06b0af201ee03d80f68083007432a8059000e015c3be817f1c3a095420984e509de00141e2809b055e0bec13f804105d20cc405683b280b3001c02b801d00b2009a031c3d508c205dc0cd8a5680b30f841628b8280af015c003801d00b2) (ReplayFast.packedGroup 6 0x6200ec3f108b60c9200dc281087e244200cc00700323fc46198bdf005e33b200cc019000e02e469d4019800e14146944015800e348a009c00719cd00460038cbc801f001c5c7400b800e2e3c7228cbc800f07a400780190016001c0098009002233c47fa8f830dad004600980070016002400c800f002200541d3824f0a4a148c83783f3006e065c00b801d0ac602fc00d8439086e007c3ce856d1ef606fc3ed822306a6110409b820d19f2044430b85db1e6e192c232863e803f006c00980070016002400c91f9001e00dc27d8cf100ca31cc11f809e8037001c005800919e500560f4801e802707a40058007002200541d3906f0862003c00c801b01f60fcc01b819703be134400e800900da0f842b180bf18e633e432a8063186a056c70291570dae1d9c0099244802b006400d8015003f00d400383bb0015006e0f4800f003200d4003800b001201b40388011003a158c05f8cf319c629441fa845b074e093c8378523086e0d3c00d820d003e33e200dc14502b63d6c61a4019800e002c004801703d232aa009c2690b0e12bc3ed400b801e0064009801b09a20f8400581e317c1006e007800b0032006c2378be48037001c00c801100360e9c01e83e100160fc41d0851b1e262f8200fc01d07aa00442b180bf04ba1afa00dc03500162f742d28030803301ec0074013801e004c00f8011000e090c00c83a7001601245e9803b003601a40708bb901fe01e420e8332803f003c0088007003a00641d3803d032e002c2b180bf17a600e49544019802214bc00381a103ea005a007c01d000e003c00480170032007c03380210b4a0132010c01d07b2001c7a681450012005c0338011009e338c6788cf3017a051c8648c348033001c0078009002e0f840088019003e013c2e1909d01d601042d28035007e0e1200fc00f03d20b1c0034019800e003c0048017002206840278b72801f002c00f800f00322f845fe80158b4a0b44847400f800e004401083a7007a0fc41d0851b003e006400785a507c209b400a4021806a002c5f6401f8016001c00c801717a5006600e800b000e40fc5a440158ed2394a008c1e90021004e003801700162f4a008c00b000e01248918614801f2f84005c00b0022007c2d280148017360c00f85a50022002c00781cd07c6001c0098b83029a008401e83f1074e229421c8cf102ca00a463980811c05004e008801f0b4a167467a40119b06003c003801d207e002c0088b9d09b22e6a008c007003a40fc0078167007a007c2d0859d07c6158c05f83f1066a2e7c12183a7114a0e8421c84370a462e8c292836f002619b408885410c2e07ac79b864b08ca18fc18e81851735003e6c1801f0b4a00440078015804e002a008c00b001e001c00e903f225a2e72007cd83003a0f5400f85a10b4a16742b180bf000e003c81f8cf9073a137c32a85390922060467a814d007a0fc41d388a5002a10e43ca8010801f007c2d28b83003e16842ce800b006a0f8c00e801907f21dc43a7800f0719007e011801f001607a41f191f907f9008e6c1800b0066002c00f8023004f44b46794023803a0f5400f800b039a158c05f800708b6008c013806b0042011401e83f1074e065c45283250872016c7014045829a00ce1388d751c663992013c01f03d22e0a011d12303d233d200fcd83003e001c00e903f001607341f1802707f9007e6c1800b006a0f8c89183fd0033001c00e903f039a158c05f815f0a06270c5cf8b89074e007a009c00704860e9c01e801d0ac602fc1f888a5074210e421b852306de0bb430c855b01a20442005cd830016004c003801d16e640fc14f401380260064003801d002e40fc5ce91211735006600e80130032001c00b903f00462e8c00e83d5000e005c1bc927b09ca19546e78e790d660d6c33b85d10c6e10ac0254023803a0f540098007002e40fc0f8837909ca19546e7912716ae16745d4810f16cd004e003801d002e40fc00980890b4200cc5d18007002e090c1bc84e324f6495c13481a700460b0c2148007003a005c81f81ff10fe228c10288128047001c00e8563017e008c0284033800e007400b903f013208ca009c5a10025007e01e8058802700740038017207e01d4007c415073a2e8a005c00f0016007c6658cab07c6004a00fc00f0016001c00e903f16e5002e0058033000e007400b903f003e0e9c034925d085207fc8608947057e2d5a00fc3e3000e007400b903f0016007c039400b800e00cc01e801d002e40fc0448563017e01141d380690016044c08d8ba30caa0de493d84e50d660d6c33b82870dda17444788046808b001c00e8017207e0f8c022805308022e8a029c01d07aa001c00b865506f21394893808a808b001c00e8017207e2e72019c007003a005c81f8033003e0f8c1fe4033800e005c00e800b207e2e745c48ba3006610ec0f9400f87c6001c007803d07e201141d383a100ae2dcc003801d207e146c1f18e3f00a5015e1f88007007a0e9c1d085250a360cd400e8563017e005c12182c106da0a9c13490be808b003c0228007003a02a481f8cab1f3a3332022c3e3000e007400b903f00be00f41f883350ac602fc03b8023022a015c0d680450f7a0db40fe84c700e70ebc1fb405f800e005c01e83f1066a02bc003801d002e40fc02f877f16b5017e00e8007002e40fc5cf802f8a0e))) (q (q (ReplayFast.packedGroup 5 0xfbc01e878100021c4c94d4007802609c4003808900220d8c01782bf0502225c1088894800f005c003802b0041001e009832d1b2d001618980268007007c0148009004200140018033000e004400e80e6800f00240108007004600b4749800d001d001e7e685750f7600c401c818d062e47dc08784530e5a00bc38785c3026205540074003800a00a40038003004600440048021006a003c00ec01d0b8600e4065802e806b00241f9802102c201e436d86f70da21b7c39787230dae0f543be803723ee00e401f802f00760afc43280c6800f00a40028ff1001e49dc8c98038800b00a401a80050066001c00187ad0045001e00a82550072472417a83eb0089001600486a304b60014012802f0086001c008404384aa3fac0254035801e00a401a80110006008c02180151fea1b7438c8dab0dbe1cbc12b825304d21f6c0c6801502c6464c01c809f0062041c1da4035806a0052022c0231f9a00c201ac52123261b7c01c872f02a500a602e8035008a003c0098049002200a401085c301d64274023404b8062043c01c40299b2236d4399826d045a00a2024ce3104aa104c023c0310072043c0174007823e00ec00380aa806b01140078047002a004c024803502b200c2024c013004208b402380111b2209b46da87330051011e00a801304aa104c01c8055005d01162378012803b00442e1801c8083001c050403f88c201bc19280d5041d00f67e286e51fad00d681f80668037042c372400b8016006c007402986c60a4200dc01b049a00e42e181cd003b047c01d802f02f20074094401ba13a006a013c3ef04ee0964048401d87ae0b2c2fb85fd237d006e1f780390033052c014400b802a002c008400d87ae3714030802f014600e2005c00d0016003c00c801f0042006c7f890ef0025006e01090ef0efa007400d803501061654061401b80c2006c272803c8037009c00d8032807b05fc1eb837909ea07ec92881cb1b8d00761eb817f0ae237e480f86410bea00f421585d10baa007201ed26f006900761eb817f0ae237e42fa851709c201ac2b08659003a0de427a83ab03f649446e381b3061e14ea003c007249900ee00380d28073001c6424037800e298201ac00719dd00ce0038d288063001c692402f800e311a013c0071a55008e0038d048043001c58e401f800e2fc200dc50b0b2900360038d23000e32f4006800f00330f5c6e2400d800e003c6938007003200347ce8bde801b001c72280190382006c00f802121de001c3be800d19d610fc1f34021800e3914110401f800e39140e0824b0766007a00dc3b1000e092c0e080070035007e00389130b26167c67740198512) (ReplayFast.packedGroup 2 0x59400840018022001c3238193000200e2003c033004a001412d903f106e021c0a28021002200ac1f78277011e1b9438583cf007100160098005002e35d4010872f0dd23ac2002c0890012001c05981750162119c7fd8141031a0012004c3ef001200e400c80108013004c00b80390042006c7584001889a)) (q (ReplayFast.packedGroup 1 0x360c007400187de001400080071e9605c48e48038800f00cc32390d48003000400283ef08da09dc0038021207e010401940078056366c04740018002) (ReplayFast.packedGroup 0 0x6000400a80010112360c00540018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25185 : (runProg 6 (evenMask 217) (s25185,get4 s25185 0) p25185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5927 := (m.poolC false [43] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6275 := (m.poolC false [12, 46] [58] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h30 h34 h36 h38 h44 h55 h72 h82 h85 h94 h98 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u22 := (R u30 (R u21 (R u18 Z1100 18) 21) 30)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s25185 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4036 u8 8) u72 72) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z872 65),(R Z6203 u104 104),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u57 Z2067 57),(R (R Z7155 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z295 u72 72),(R (R Z4793 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1197 u85 85) u119 119),(R (R Z6641 u44 44) u108 108),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2365,Z7367,Z2365,Z2365⟩,Z3268⟩,⟨⟨Z570,(R Z5174 u120 120),Z570,Z570⟩,⟨(R u91 Z1423 91),Z6789,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u34 (R u18 Z2551 18) 34),Z7679,(R u34 (R u18 Z2551 18) 34),(R u34 (R u18 Z2551 18) 34)⟩,Z3433⟩,⟨⟨Z715,Z5954,Z715,Z715⟩,⟨(R Z1656 u94 94),(R Z6974 u104 104),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R Z2805 u120 120),Z3718⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4472,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,(R Z6264 u104 104),Z989,Z989⟩,⟨(R Z2140 u44 44),Z7185,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R Z3102 u108 108)⟩,⟨⟨Z406,(R (R (R Z4828 u8 8) u36 36) u72 72),Z406,Z406⟩,⟨(R Z1248 u72 72),Z6700,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2389,Z7392,Z2389,Z2389⟩,Z3297⟩,⟨⟨(R Z614 u108 108),(R Z5443 u22 22),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6858 u104 104),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u55 Z2613 55),Z7795,(R u55 Z2613 55),(R u55 Z2613 55)⟩,Z3491⟩,⟨⟨Z747,Z6018,Z747,Z747⟩,⟨Z1814,(R (R Z7019 u44 44) u108 108),Z1814,Z1814⟩,(R u55 Z2867 55),Z3799⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4712 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1033,(R (R Z6323 u44 44) u108 108),Z1033,Z1033⟩,⟨(R Z2221 u108 108),Z7260,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3158⟩,⟨⟨(R Z480 u2 2),(R (R (R Z4863 u8 8) u36 36) u72 72),(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R u18 Z1327 18),Z6733,(R u18 Z1327 18),(R u18 Z1327 18)⟩,⟨Z2432,(R Z7463 u104 104),Z2432,Z2432⟩,Z3323⟩,⟨⟨Z669,Z5601,Z669,Z669⟩,⟨(R u30 (R Z1526 u22 22) 30),Z6884,(R u30 (R Z1526 u22 22) 30),(R u30 (R Z1526 u22 22) 30)⟩,⟨Z2675,(R (R Z7818 u44 44) u108 108),Z2675,Z2675⟩,Z3601⟩,⟨⟨Z771,(R (R Z6075 u44 44) u108 108),Z771,Z771⟩,⟨(R u101 Z1893 101),Z7052,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2932 121),Z3858⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4755 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R (R Z6604 u44 44) u104 104) u108 108),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u101 Z2311 101),Z7287,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3210 u94 94)⟩,⟨⟨(R u27 Z515 27),(R Z5008 u120 120),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1387 91),Z6761,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2465,(R Z7652 u104 104),Z2465,Z2465⟩,Z3380⟩,⟨⟨(R u30 Z685 30),(R (R Z5713 u36 36) u120 120),(R u30 Z685 30),(R u30 Z685 30)⟩,⟨Z1606,(R (R Z6925 u44 44) u108 108),Z1606,Z1606⟩,⟨(R (R Z2748 u85 85) u119 119),Z7850,(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩,Z3651⟩,⟨⟨(R Z801 u8 8),Z6106,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u55 (R u37 Z1961 37) 55),(R (R Z7111 u44 44) u108 108),(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,(R u57 Z2948 57),(R (R Z3980 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4292,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22),Z6210,(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22)⟩,⟨(R u57 Z2080 57),Z7160,(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z300,(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),Z300,Z300⟩,⟨Z1201,(R (R Z6650 u44 44) u108 108),Z1201,Z1201⟩,⟨Z2374,(R Z7372 u104 104),Z2374,Z2374⟩,Z3273⟩,⟨⟨(R Z588 u44 44),(R Z5210 u22 22),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1427 91),(R (R Z6822 u44 44) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u34 Z2558 34),(R Z7771 u104 104),(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3441⟩,⟨⟨(R Z722 u94 94),Z5970,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7002 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u55 Z2824 55),Z3742⟩⟩,⟨⟨⟨Z88,Z4548,Z88,Z88⟩,⟨Z995,Z6273,Z995,Z995⟩,⟨(R (R Z2165 u98 98) u108 108),Z7196,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u1 Z417 1),(R (R Z4838 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R Z1253 u72 72) u120 120),Z6716,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2401,(R Z7426 u104 104),Z2401,Z2401⟩,Z3306⟩,⟨⟨Z618,(R (R Z5467 u22 22) u36 36),Z618,Z618⟩,⟨(R u30 Z1503 30),(R (R Z6864 u44 44) u108 108),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2644,(R (R (R Z7800 u44 44) u104 104) u108 108),Z2644,Z2644⟩,Z3519⟩,⟨⟨Z754,Z6034,Z754,Z754⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z7027,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,Z2872,Z3816⟩⟩,⟨⟨⟨Z141,(R (R Z4733 u8 8) u72 72),Z141,Z141⟩,⟨(R Z1037 u82 82),Z6339,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u37 Z2281 37),(R Z7266 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3179⟩,⟨⟨Z486,(R (R (R Z4872 u8 8) u72 72) u120 120),Z486,Z486⟩,⟨(R Z1357 u82 82),Z6742,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2437,(R (R Z7468 u44 44) u108 108),Z2437,Z2437⟩,Z3337⟩,⟨⟨Z673,(R Z5634 u120 120),Z673,Z673⟩,⟨(R u27 Z1570 27),(R (R Z6894 u44 44) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2683,(R (R Z7824 u44 44) u108 108),Z2683,Z2683⟩,Z3619⟩,⟨⟨Z775,Z6079,Z775,Z775⟩,⟨(R u101 Z1898 101),Z7063,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2936 121),Z3862⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R (R Z4764 u8 8) u72 72) u120 120),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1148,(R Z6610 u104 104),Z1148,Z1148⟩,⟨(R u101 Z2320 101),(R (R Z7300 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3234⟩,⟨⟨(R u27 Z531 27),Z5041,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1391 91),(R (R Z6772 u44 44) u108 108),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7661 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3388⟩,⟨⟨Z689,(R Z5748 u120 120),Z689,Z689⟩,⟨Z1626,Z6929,Z1626,Z1626⟩,(R (R (R Z2777 u22 22) u38 38) u53 53),Z3666⟩,⟨⟨Z807,(R (R Z6142 u44 44) u108 108),Z807,Z807⟩,⟨(R u37 Z1971 37),Z7115,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2954 57),(R (R Z3996 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4312,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z954 27),Z6222,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u121 Z2106 121),Z7167,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3074⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R (R Z4811 u8 8) u22 22) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1222 u8 8) u22 22),Z6662,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2379,(R (R Z7377 u44 44) u108 108),Z2379,Z2379⟩,Z3281⟩,⟨⟨Z593,(R Z5330 u36 36),Z593,Z593⟩,⟨Z1446,(R Z6848 u104 104),Z1446,Z1446⟩,⟨Z2578,(R (R Z7777 u44 44) u108 108),Z2578,Z2578⟩,Z3447⟩,⟨⟨Z728,(R Z5999 u104 104),Z728,Z728⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R Z7010 u104 104),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,(R u55 Z2831 55),Z3750⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4616,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u18 Z1003 18),Z6280,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z2170,Z7229,Z2170,Z2170⟩,(R u121 Z3136 121)⟩,⟨⟨(R u65 Z437 65),(R (R Z4852 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6724 u44 44) u108 108),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2414,Z7431,Z2414,Z2414⟩,Z3313⟩,⟨⟨(R Z642 u5 5),(R (R Z5490 u22 22) u120 120),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u30 Z1510 30),Z6869,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2648,(R Z7805 u104 104),Z2648,Z2648⟩,Z3525⟩,⟨⟨Z759,Z6040,Z759,Z759⟩,⟨(R (R Z1869 u104 104) u108 108),Z7035,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2876,Z3823⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),(R (R Z4740 u8 8) u72 72),(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R Z6468 u44 44) u108 108),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R u37 Z2290 37),(R (R Z7272 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3195⟩,⟨⟨Z501,(R (R (R Z4898 u8 8) u72 72) u120 120),Z501,Z501⟩,⟨(R u91 Z1378 91),Z6749,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2444,(R (R Z7473 u44 44) u108 108),Z2444,Z2444⟩,Z3353⟩,⟨⟨(R u30 Z677 30),Z5656,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1586 91),Z6900,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2693,(R (R Z7831 u44 44) u108 108),Z2693,Z2693⟩,Z3635⟩,⟨⟨Z783,Z6086,Z783,Z783⟩,⟨(R u101 Z1903 101),(R Z7074 u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2940 121),Z3868⟩⟩,⟨⟨⟨Z247,(R (R Z4773 u8 8) u72 72),Z247,Z247⟩,⟨(R u55 Z1158 55),(R Z6618 u104 104),(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨Z2333,(R Z7335 u104 104),Z2333,Z2333⟩,(R Z3259 u119 119)⟩,⟨⟨(R u91 Z548 91),(R Z5091 u22 22),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1398 27),Z6776,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z7667 u44 44) u108 108),(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,Z3410⟩,⟨⟨Z699,(R Z5760 u36 36),Z699,Z699⟩,⟨Z1642,(R Z6938 u104 104),Z1642,Z1642⟩,Z2797,Z3690⟩,⟨⟨Z815,Z6169,Z815,Z815⟩,⟨(R u101 Z1995 101),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2976 121),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4436,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z977 91),Z6246,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u34 Z2126 34),(R (R Z7181 u44 44) u108 108),(R u34 Z2126 34),(R u34 Z2126 34)⟩,Z3096⟩,⟨⟨(R Z348 u72 72),(R (R Z4817 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1228,Z6676,Z1228,Z1228⟩,⟨Z2383,Z7383,Z2383,Z2383⟩,Z3289⟩,⟨⟨Z605,(R Z5432 u22 22),Z605,Z605⟩,⟨(R u30 (R u21 Z1456 21) 30),Z6853,(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨(R (R Z2593 u82 82) u98 98),Z7784,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,Z3472⟩,⟨⟨Z734,Z6010,Z734,Z734⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z7015 u104 104),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R u55 Z2863 55),Z3757⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4680 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1021,(R Z6318 u104 104),Z1021,Z1021⟩,⟨Z2214,Z7233,Z2214,Z2214⟩,(R u121 Z3144 121)⟩,⟨⟨Z455,(R (R Z4857 u8 8) u72 72),Z455,Z455⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6728,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2427,Z7458,Z2427,Z2427⟩,Z3317⟩,⟨⟨Z648,(R Z5583 u120 120),Z648,Z648⟩,⟨(R u30 Z1519 30),Z6875,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2660,(R Z7811 u104 104),Z2660,Z2660⟩,Z3572⟩,⟨⟨Z765,(R Z6071 u104 104),Z765,Z765⟩,⟨(R u101 Z1889 101),(R (R Z7046 u44 44) u108 108),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2921 57),Z3835⟩⟩,⟨⟨⟨Z182,(R (R (R Z4747 u8 8) u72 72) u120 120),Z182,Z182⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z6582,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z2299,(R (R Z7277 u44 44) u108 108),Z2299,Z2299⟩,(R Z3206 u94 94)⟩,⟨⟨Z508,(R Z4906 u22 22),Z508,Z508⟩,⟨(R u91 Z1382 91),(R (R Z6757 u44 44) u108 108),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2451,Z7480,Z2451,Z2451⟩,Z3373⟩,⟨⟨(R u30 Z681 30),Z5691,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1596 91),Z6912,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2698 u120 120),Z7837,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3642⟩,⟨⟨Z796,Z6091,Z796,Z796⟩,⟨(R u101 Z1941 101),Z7079,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2944 121),Z3881⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),(R (R Z4787 u8 8) u72 72),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38)⟩,⟨(R u55 Z1168 55),(R (R Z6632 u44 44) u108 108),(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R Z2353 u38 38),Z7339,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3264⟩,⟨⟨(R u91 Z557 91),(R Z5128 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1403 27),(R Z6785 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 Z2529 121),(R (R Z7672 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3417⟩,⟨⟨Z706,Z5851,Z706,Z706⟩,⟨Z1652,Z6942,Z1652,Z1652⟩,(R Z2801 u120 120),Z3708⟩,⟨⟨(R Z825 u72 72),Z6176,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z7151 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2980 121),(R (R Z4024 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R Z4040 u8 8) u72 72),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨(R (R Z878 u82 82) u85 85),(R Z6204 u104 104),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u57 Z2070 57),(R (R Z7157 u44 44) u108 108),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4800 u8 8) u22 22) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1198 u85 85) u119 119),(R (R Z6642 u44 44) u108 108),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2367,Z7369,Z2367,Z2367⟩,Z3269⟩,⟨⟨Z576,Z5175,Z576,Z576⟩,⟨(R u91 Z1424 91),Z6790,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u34 Z2553 34),Z7682,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3436⟩,⟨⟨(R Z718 u94 94),Z5958,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1658 u94 94),(R (R Z6975 u44 44) u108 108),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u55 Z2811 55),Z3719⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4500 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z990 18),(R (R Z6266 u44 44) u108 108),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨Z2150,Z7190,Z2150,Z2150⟩,(R Z3103 u108 108)⟩,⟨⟨(R u1 Z408 1),(R (R Z4829 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1250 u72 72) u120 120),Z6708,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2392,Z7394,Z2392,Z2392⟩,Z3300⟩,⟨⟨(R Z615 u108 108),(R (R Z5450 u22 22) u120 120),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1496 u94 94),(R Z6859 u104 104),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2623,(R (R (R Z7797 u44 44) u104 104) u108 108),Z2623,Z2623⟩,Z3495⟩,⟨⟨Z751,Z6019,Z751,Z751⟩,⟨Z1815,(R (R Z7021 u44 44) u108 108),Z1815,Z1815⟩,(R u55 Z2868 55),Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4716 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1034,(R (R Z6324 u44 44) u108 108),Z1034,Z1034⟩,⟨Z2222,Z7262,Z2222,Z2222⟩,(R u30 Z3173 30)⟩,⟨⟨(R Z481 u2 2),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R (R Z1354 u82 82) u94 94),Z6736,(R (R Z1354 u82 82) u94 94),(R (R Z1354 u82 82) u94 94)⟩,⟨Z2433,(R Z7464 u104 104),Z2433,Z2433⟩,Z3325⟩,⟨⟨Z670,(R Z5604 u120 120),Z670,Z670⟩,⟨(R u27 Z1559 27),Z6885,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2676,(R (R Z7819 u44 44) u108 108),Z2676,Z2676⟩,Z3602⟩,⟨⟨Z772,(R (R Z6076 u44 44) u108 108),Z772,Z772⟩,⟨(R u101 Z1894 101),Z7056,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2933 121),Z3859⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1145 u85 85) u94 94),(R Z6606 u104 104),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u101 Z2313 101),Z7289,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3211⟩,⟨⟨(R u27 Z518 27),Z5024,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1388 91),Z6767,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2471,(R (R Z7653 u44 44) u108 108),Z2471,Z2471⟩,Z3382⟩,⟨⟨Z686,(R Z5734 u120 120),Z686,Z686⟩,⟨(R u30 Z1620 30),Z6926,(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2753,Z3661⟩,⟨⟨(R Z803 u8 8),Z6134,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u37 Z1962 37),Z7112,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2949 57),(R (R Z3984 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4300 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22),Z6214,(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22)⟩,⟨(R u121 Z2093 121),Z7162,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R (R Z4806 u8 8) u22 22) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1208,Z6654,Z1208,Z1208⟩,⟨Z2376,(R Z7373 u104 104),Z2376,Z2376⟩,Z3275⟩,⟨⟨(R Z589 u44 44),(R Z5221 u22 22),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1428 91),Z6823,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u34 (R u18 Z2560 18) 34),(R Z7772 u104 104),(R u34 (R u18 Z2560 18) 34),(R u34 (R u18 Z2560 18) 34)⟩,Z3443⟩,⟨⟨(R Z723 u94 94),Z5994,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z7004,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,(R u55 (R Z2827 u53 53) 55),Z3743⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4568 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 Z1000 18),Z6274,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R (R Z2167 u98 98) u108 108),Z7197,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1254,Z6719,Z1254,Z1254⟩,⟨Z2404,(R (R Z7427 u44 44) u108 108),Z2404,Z2404⟩,Z3309⟩,⟨⟨Z631,(R (R Z5468 u22 22) u36 36),Z631,Z631⟩,⟨(R u30 Z1504 30),(R (R Z6865 u44 44) u108 108),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R Z2645 u119 119),(R (R (R Z7802 u44 44) u104 104) u108 108),(R Z2645 u119 119),(R Z2645 u119 119)⟩,Z3521⟩,⟨⟨Z755,Z6036,Z755,Z755⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z7028,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,Z2873,Z3818⟩⟩,⟨⟨⟨Z149,(R (R Z4734 u8 8) u72 72),Z149,Z149⟩,⟨(R Z1038 u82 82),Z6340,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u37 Z2284 37),(R Z7267 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3186⟩,⟨⟨Z492,(R (R (R Z4879 u8 8) u72 72) u120 120),Z492,Z492⟩,⟨(R (R Z1358 u82 82) u94 94),Z6743,(R (R Z1358 u82 82) u94 94),(R (R Z1358 u82 82) u94 94)⟩,⟨Z2438,(R (R Z7469 u44 44) u108 108),Z2438,Z2438⟩,Z3339⟩,⟨⟨(R u30 Z674 30),Z5636,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1580 91),Z6895,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2687,(R (R Z7826 u44 44) u108 108),Z2687,Z2687⟩,Z3620⟩,⟨⟨Z776,Z6082,Z776,Z776⟩,⟨(R u101 Z1899 101),Z7065,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2937 121),Z3863⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4766 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1151 21),(R Z6612 u104 104),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z2322 101),Z7301,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3240⟩,⟨⟨(R u91 Z541 91),Z5072,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1392 91),Z6773,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2485 u104 104),(R Z7662 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3390⟩,⟨⟨(R u30 Z690 30),(R Z5749 u120 120),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1631,Z6931,Z1631,Z1631⟩,(R (R (R Z2778 u22 22) u38 38) u53 53),Z3668⟩,⟨⟨Z809,(R (R Z6143 u44 44) u108 108),Z809,Z809⟩,⟨(R u55 (R u37 Z1972 37) 55),(R Z7137 u104 104),(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,(R u121 Z2973 121),(R (R Z4000 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4332 u22 22) u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z967 91),Z6224,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2112,Z7173,Z2112,Z2112⟩,(R Z3075 u44 44)⟩,⟨⟨(R Z326 u5 5),(R (R (R Z4812 u8 8) u22 22) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R (R Z1224 u8 8) u22 22),Z6663,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2380,(R (R Z7378 u44 44) u108 108),Z2380,Z2380⟩,Z3282⟩,⟨⟨Z596,(R (R Z5378 u36 36) u120 120),Z596,Z596⟩,⟨Z1447,(R (R Z6849 u44 44) u108 108),Z1447,Z1447⟩,⟨(R (R Z2590 u82 82) u98 98),(R (R Z7779 u44 44) u108 108),(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,Z3449⟩,⟨⟨Z729,(R Z6000 u104 104),Z729,Z729⟩,⟨Z1765,(R Z7011 u104 104),Z1765,Z1765⟩,(R u55 Z2860 55),Z3752⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4660 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u18 Z1004 18),Z6284,(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨Z2188,(R Z7230 u104 104),Z2188,Z2188⟩,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z441 65),(R (R Z4853 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6725,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2415,(R (R Z7454 u44 44) u108 108),Z2415,Z2415⟩,(R Z3314 u120 120)⟩,⟨⟨(R Z643 u5 5),(R (R Z5504 u22 22) u120 120),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u30 Z1512 30),Z6870,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2652,(R Z7807 u104 104),Z2652,Z2652⟩,Z3545⟩,⟨⟨Z760,Z6054,Z760,Z760⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z7037,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,Z2878,Z3824⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z4741 u8 8) u36 36) u72 72),(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22) u53 53),(R (R Z6574 u44 44) u108 108),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22) u53 53),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22) u53 53)⟩,⟨(R u37 Z2291 37),(R (R Z7273 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3196⟩,⟨⟨Z504,(R (R (R Z4899 u8 8) u72 72) u120 120),Z504,Z504⟩,⟨(R u91 Z1379 91),Z6752,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2445,Z7474,Z2445,Z2445⟩,Z3357⟩,⟨⟨Z678,(R Z5659 u120 120),Z678,Z678⟩,⟨(R u91 Z1590 91),Z6901,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2695 u120 120),Z7833,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3637⟩,⟨⟨Z784,Z6087,Z784,Z784⟩,⟨(R u101 Z1904 101),(R (R Z7075 u44 44) u108 108),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2941 121),Z3875⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R Z4774 u8 8) u36 36) u72 72),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u55 (R u21 Z1161 21) 55),(R Z6619 u104 104),(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨Z2336,(R (R Z7336 u44 44) u108 108),Z2336,Z2336⟩,Z3260⟩,⟨⟨(R u91 Z550 91),Z5108,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1399 27),Z6778,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u121 Z2516 121),(R (R Z7668 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3412⟩,⟨⟨Z701,(R (R Z5783 u36 36) u120 120),Z701,Z701⟩,⟨Z1649,(R (R Z6939 u44 44) u108 108),Z1649,Z1649⟩,Z2798,Z3691⟩,⟨⟨Z819,Z6170,Z819,Z819⟩,⟨(R u101 Z1997 101),(R Z7146 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2977 121),(R (R Z4016 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4456 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z979 91),Z6247,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u34 Z2134 34),Z7182,(R u34 Z2134 34),(R u34 Z2134 34)⟩,(R Z3099 u108 108)⟩,⟨⟨(R Z349 u72 72),(R (R (R Z4822 u8 8) u72 72) u120 120),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1229,Z6688,Z1229,Z1229⟩,⟨Z2385,Z7384,Z2385,Z2385⟩,Z3291⟩,⟨⟨Z608,(R (R Z5433 u22 22) u36 36),Z608,Z608⟩,⟨(R u30 Z1457 30),Z6855,(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨Z2594,Z7786,Z2594,Z2594⟩,Z3475⟩,⟨⟨Z739,Z6014,Z739,Z739⟩,⟨Z1797,(R (R Z7016 u44 44) u108 108),Z1797,Z1797⟩,(R u55 Z2864 55),Z3760⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4684,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1022,(R Z6319 u104 104),Z1022,Z1022⟩,⟨(R Z2217 u108 108),(R Z7257 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z3149 121)⟩,⟨⟨Z459,(R (R (R Z4859 u8 8) u36 36) u72 72),Z459,Z459⟩,⟨Z1307,Z6730,Z1307,Z1307⟩,⟨Z2429,Z7460,Z2429,Z2429⟩,Z3319⟩,⟨⟨Z665,(R Z5588 u36 36),Z665,Z665⟩,⟨(R u30 (R Z1521 u22 22) 30),Z6877,(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨Z2662,(R Z7812 u104 104),Z2662,Z2662⟩,Z3574⟩,⟨⟨Z766,(R Z6072 u104 104),Z766,Z766⟩,⟨(R u101 Z1890 101),Z7047,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2929 57),Z3840⟩⟩,⟨⟨⟨Z183,(R (R Z4750 u8 8) u72 72),Z183,Z183⟩,⟨Z1137,Z6590,Z1137,Z1137⟩,⟨(R u101 Z2304 101),Z7278,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3207 u94 94)⟩,⟨⟨Z509,Z4908,Z509,Z509⟩,⟨(R u91 Z1383 91),Z6758,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2455,Z7482,Z2455,Z2455⟩,Z3375⟩,⟨⟨Z682,Z5692,Z682,Z682⟩,⟨(R u91 Z1597 91),Z6913,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2699 u120 120),Z7839,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3644⟩,⟨⟨(R Z798 u8 8),Z6098,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1958,Z7081,Z1958,Z1958⟩,(R u121 Z2945 121),Z3891⟩⟩,⟨⟨⟨Z290,(R (R Z4788 u8 8) u72 72),Z290,Z290⟩,⟨Z1180,(R (R Z6637 u44 44) u108 108),Z1180,Z1180⟩,⟨(R Z2354 u38 38),(R Z7362 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3265⟩,⟨⟨(R u91 Z558 91),Z5141,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1404 27),(R (R Z6786 u44 44) u108 108),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2537,Z7673,Z2537,Z2537⟩,Z3418⟩,⟨⟨Z708,(R Z5859 u120 120),Z708,Z708⟩,⟨(R Z1653 u94 94),Z6943,(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R Z2802 u120 120),Z3713⟩,⟨⟨(R Z827 u72 72),Z6186,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z7152 u44 44) u108 108),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u121 Z2981 121),(R (R Z4026 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4044 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z898 18),(R (R Z6206 u44 44) u108 108),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u57 Z2074 57),Z7158,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z297 u72 72),(R (R (R Z4801 u8 8) u22 22) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1199 u119 119),(R (R Z6643 u44 44) u108 108),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2369,(R (R (R Z7370 u44 44) u104 104) u108 108),Z2369,Z2369⟩,Z3270⟩,⟨⟨Z577,Z5177,Z577,Z577⟩,⟨(R u91 Z1425 91),Z6792,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u18 Z2554 18),(R (R (R Z7769 u44 44) u104 104) u108 108),(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3437⟩,⟨⟨(R Z720 u94 94),Z5962,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6977,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u55 Z2813 55),Z3724⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4520,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u18 Z992 18),(R (R Z6268 u44 44) u108 108),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z2162,(R Z7194 u104 104),Z2162,Z2162⟩,(R u57 Z3111 57)⟩,⟨⟨(R u1 Z411 1),(R (R Z4835 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6714,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2395,Z7396,Z2395,Z2395⟩,Z3302⟩,⟨⟨(R Z616 u108 108),(R (R Z5460 u22 22) u120 120),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z6860 u104 104),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2630,(R (R (R Z7798 u44 44) u104 104) u108 108),Z2630,Z2630⟩,Z3512⟩,⟨⟨Z752,Z6028,Z752,Z752⟩,⟨Z1817,Z7022,Z1817,Z1817⟩,(R u55 Z2869 55),Z3811⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4720 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1035,Z6337,Z1035,Z1035⟩,⟨Z2276,Z7264,Z2276,Z2276⟩,(R u30 Z3174 30)⟩,⟨⟨(R Z484 u2 2),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R (R Z1355 u82 82) u94 94),Z6739,(R (R Z1355 u82 82) u94 94),(R (R Z1355 u82 82) u94 94)⟩,⟨Z2434,(R Z7465 u104 104),Z2434,Z2434⟩,Z3326⟩,⟨⟨Z671,(R Z5615 u36 36),Z671,Z671⟩,⟨(R u27 Z1565 27),Z6889,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2677,(R (R Z7820 u44 44) u108 108),Z2677,Z2677⟩,Z3603⟩,⟨⟨Z773,Z6077,Z773,Z773⟩,⟨(R u101 Z1895 101),(R Z7060 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2934 121),Z3860⟩⟩,⟨⟨⟨Z191,(R (R Z4759 u8 8) u72 72),Z191,Z191⟩,⟨(R (R (R Z1146 u82 82) u85 85) u94 94),(R Z6607 u104 104),(R (R (R Z1146 u82 82) u85 85) u94 94),(R (R (R Z1146 u82 82) u85 85) u94 94)⟩,⟨(R u101 Z2316 101),Z7291,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u55 Z3219 55)⟩,⟨⟨(R u27 Z522 27),(R Z5025 u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1389 91),Z6770,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2477,Z7654,Z2477,Z2477⟩,Z3384⟩,⟨⟨(R u30 Z687 30),Z5736,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 Z1621 30),Z6927,(R u30 Z1621 30),(R u30 Z1621 30)⟩,Z2764,Z3663⟩,⟨⟨Z804,Z6136,Z804,Z804⟩,⟨(R u37 Z1969 37),Z7113,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2950 57),(R (R Z3988 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4304,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z941 27),Z6218,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u121 Z2100 121),Z7164,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R (R Z4807 u8 8) u22 22) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1210,Z6658,Z1210,Z1210⟩,⟨Z2377,(R Z7374 u104 104),Z2377,Z2377⟩,Z3277⟩,⟨⟨(R Z590 u44 44),(R Z5309 u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1429 91),Z6824,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u34 (R u18 Z2561 18) 34),(R Z7775 u104 104),(R u34 (R u18 Z2561 18) 34),(R u34 (R u18 Z2561 18) 34)⟩,Z3445⟩,⟨⟨Z724,(R Z5997 u104 104),Z724,Z724⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),Z7008,(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,(R u55 (R Z2829 u53 53) 55),Z3746⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4576 u36 36) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u18 Z1001 18),Z6275,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R Z2168 u98 98),Z7198,(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u57 Z3124 57)⟩,⟨⟨Z429,(R (R (R Z4845 u8 8) u72 72) u120 120),Z429,Z429⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6722,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2406,Z7428,Z2406,Z2406⟩,(R Z3311 u120 120)⟩,⟨⟨(R Z639 u5 5),(R (R (R Z5469 u22 22) u36 36) u120 120),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u30 Z1506 30),(R (R Z6866 u44 44) u108 108),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R Z2646 u119 119),(R Z7803 u104 104),(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3522⟩,⟨⟨Z757,Z6038,Z757,Z757⟩,⟨(R (R Z1867 u98 98) u104 104),Z7030,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,Z2874,Z3820⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),(R (R Z4738 u8 8) u72 72),(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R Z1039 u82 82),(R (R Z6466 u44 44) u108 108),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u37 Z2285 37),(R Z7268 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3187⟩,⟨⟨Z496,(R (R (R Z4885 u8 8) u72 72) u120 120),Z496,Z496⟩,⟨(R u27 Z1376 27),Z6745,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2439,(R (R Z7470 u44 44) u108 108),Z2439,Z2439⟩,Z3351⟩,⟨⟨Z675,(R Z5648 u120 120),Z675,Z675⟩,⟨(R u91 Z1584 91),Z6896,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2688,(R (R Z7827 u44 44) u108 108),Z2688,Z2688⟩,Z3632⟩,⟨⟨Z777,Z6084,Z777,Z777⟩,⟨(R u101 Z1901 101),Z7067,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2938 121),Z3864⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R (R Z4769 u8 8) u22 22) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u55 (R u21 Z1152 21) 55),(R Z6616 u104 104),(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨Z2329,Z7304,Z2329,Z2329⟩,Z3247⟩,⟨⟨(R u91 Z544 91),(R Z5089 u22 22),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1393 91),Z6774,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7663 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3403⟩,⟨⟨(R u30 Z691 30),(R Z5756 u36 36),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1640,Z6934,Z1640,Z1640⟩,Z2786,Z3670⟩,⟨⟨Z810,Z6146,Z810,Z810⟩,⟨(R u37 Z1973 37),(R (R Z7138 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2974 121),(R (R Z4004 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4424,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z971 91),Z6236,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2117,Z7179,Z2117,Z2117⟩,(R Z3076 u44 44)⟩,⟨⟨Z346,(R (R Z4813 u8 8) u72 72),Z346,Z346⟩,⟨(R (R Z1225 u8 8) u22 22),Z6664,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2381,(R (R Z7379 u44 44) u108 108),Z2381,Z2381⟩,Z3283⟩,⟨⟨Z602,(R (R Z5427 u22 22) u120 120),Z602,Z602⟩,⟨(R u30 (R u21 Z1449 21) 30),Z6850,(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨(R (R Z2591 u82 82) u98 98),(R (R Z7781 u44 44) u108 108),(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,Z3463⟩,⟨⟨Z732,(R (R Z6002 u44 44) u108 108),Z732,Z732⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z7012 u104 104),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R u55 Z2861 55),Z3754⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4668,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u18 Z1005 18),Z6290,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R Z2193 u44 44),(R (R Z7231 u44 44) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u65 Z443 65),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6726,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2418,Z7455,Z2418,Z2418⟩,(R Z3315 u120 120)⟩,⟨⟨Z645,(R Z5538 u120 120),Z645,Z645⟩,⟨(R u30 Z1513 30),Z6871,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2654,(R Z7808 u104 104),Z2654,Z2654⟩,Z3546⟩,⟨⟨Z761,Z6066,Z761,Z761⟩,⟨(R u37 Z1879 37),Z7041,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2879,Z3825⟩⟩,⟨⟨⟨Z177,(R (R Z4745 u8 8) u72 72),Z177,Z177⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z6578,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u37 Z2294 37),(R (R Z7274 u44 44) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3198⟩,⟨⟨Z506,(R (R (R Z4900 u8 8) u72 72) u120 120),Z506,Z506⟩,⟨(R u91 Z1380 91),Z6755,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2449,Z7476,Z2449,Z2449⟩,Z3359⟩,⟨⟨(R u30 Z679 30),Z5662,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u91 Z1591 91),(R Z6909 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2696 u120 120),Z7834,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3639⟩,⟨⟨Z787,Z6088,Z787,Z787⟩,⟨(R u101 Z1939 101),Z7076,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2942 121),Z3879⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),(R (R (R Z4784 u8 8) u22 22) u72 72),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u55 (R u21 Z1163 21) 55),(R Z6620 u104 104),(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨Z2341,Z7337,Z2341,Z2341⟩,(R Z3262 u119 119)⟩,⟨⟨(R u91 Z554 91),Z5116,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1401 27),Z6781,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u121 Z2523 121),(R (R Z7669 u44 44) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3413⟩,⟨⟨Z702,(R (R Z5784 u36 36) u120 120),Z702,Z702⟩,⟨Z1650,Z6940,Z1650,Z1650⟩,Z2799,Z3694⟩,⟨⟨Z822,Z6171,Z822,Z822⟩,⟨(R u101 Z1999 101),(R Z7147 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2978 121),(R (R Z4020 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4464,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z980 91),Z6258,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u34 Z2135 34),Z7183,(R u34 Z2135 34),(R u34 Z2135 34)⟩,Z3100⟩,⟨⟨(R Z350 u72 72),(R (R Z4826 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1232,Z6690,Z1232,Z1232⟩,⟨Z2386,Z7385,Z2386,Z2386⟩,Z3293⟩,⟨⟨Z612,(R Z5437 u22 22),Z612,Z612⟩,⟨Z1489,(R (R (R Z6856 u44 44) u104 104) u108 108),Z1489,Z1489⟩,⟨(R u55 Z2600 55),Z7788,(R u55 Z2600 55),(R u55 Z2600 55)⟩,Z3488⟩,⟨⟨Z742,Z6016,Z742,Z742⟩,⟨Z1799,(R (R Z7017 u44 44) u108 108),Z1799,Z1799⟩,(R u55 Z2865 55),Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4688,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,(R Z6320 u104 104),Z1025,Z1025⟩,⟨(R Z2219 u108 108),(R (R Z7258 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z463,(R (R (R Z4860 u8 8) u36 36) u72 72),Z463,Z463⟩,⟨(R u18 Z1321 18),Z6731,(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨Z2430,(R (R (R Z7461 u44 44) u104 104) u108 108),Z2430,Z2430⟩,Z3321⟩,⟨⟨Z666,Z5591,Z666,Z666⟩,⟨(R u30 (R Z1524 u22 22) 30),Z6878,(R u30 (R Z1524 u22 22) 30),(R u30 (R Z1524 u22 22) 30)⟩,⟨Z2665,(R Z7814 u104 104),Z2665,Z2665⟩,Z3579⟩,⟨⟨Z768,(R (R Z6073 u44 44) u108 108),Z768,Z768⟩,⟨(R u101 Z1891 101),Z7048,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2930 121),Z3841⟩⟩,⟨⟨⟨Z187,(R (R (R Z4753 u8 8) u22 22) u72 72),Z187,Z187⟩,⟨(R (R (R Z1142 u82 82) u85 85) u94 94),Z6600,(R (R (R Z1142 u82 82) u85 85) u94 94),(R (R (R Z1142 u82 82) u85 85) u94 94)⟩,⟨(R u101 Z2307 101),Z7280,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3208 u94 94)⟩,⟨⟨Z510,Z4939,Z510,Z510⟩,⟨(R u91 Z1384 91),Z6759,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2458 u44 44),Z7483,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3376⟩,⟨⟨(R u30 Z683 30),(R Z5703 u120 120),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1598 91),Z6917,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2732 101),Z7841,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3645⟩,⟨⟨(R Z799 u8 8),Z6101,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 Z1959 37),Z7109,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2946,(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨Z293,(R (R (R Z4789 u8 8) u36 36) u72 72),Z293,Z293⟩,⟨Z1182,(R (R Z6639 u44 44) u108 108),Z1182,Z1182⟩,⟨(R Z2355 u38 38),Z7364,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3266⟩,⟨⟨Z560,(R Z5155 u36 36),Z560,Z560⟩,⟨(R u91 Z1421 91),Z6787,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2541,Z7674,Z2541,Z2541⟩,Z3420⟩,⟨⟨Z710,Z5879,Z710,Z710⟩,⟨(R Z1654 u94 94),Z6945,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R Z2803 u120 120),Z3715⟩,⟨⟨(R Z828 u72 72),Z6198,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7153 u44 44) u108 108),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2982 121),(R (R Z4028 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4048 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22),(R (R Z6208 u44 44) u108 108),(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22)⟩,⟨(R u57 Z2076 57),Z7159,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z298,(R (R (R Z4802 u8 8) u22 22) u72 72),Z298,Z298⟩,⟨(R (R Z1200 u85 85) u119 119),(R (R Z6644 u44 44) u108 108),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2371,(R Z7371 u104 104),Z2371,Z2371⟩,Z3272⟩,⟨⟨Z582,Z5191,Z582,Z582⟩,⟨(R u91 Z1426 91),(R Z6821 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u34 (R u18 Z2557 18) 34),(R Z7770 u104 104),(R u34 (R u18 Z2557 18) 34),(R u34 (R u18 Z2557 18) 34)⟩,Z3439⟩,⟨⟨(R Z721 u94 94),Z5966,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7001 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u55 Z2815 55),Z3739⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R Z4540 u120 120),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u18 Z993 18),Z6270,(R u18 Z993 18),(R u18 Z993 18)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z7195 u44 44) u108 108),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z415 1),(R (R Z4837 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1252 u72 72) u120 120),Z6715,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2398,Z7425,Z2398,Z2398⟩,Z3303⟩,⟨⟨(R Z617 u108 108),(R Z5463 u22 22),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u30 Z1501 30),(R (R Z6863 u44 44) u108 108),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R Z2642 u119 119),(R (R (R Z7799 u44 44) u104 104) u108 108),(R Z2642 u119 119),(R Z2642 u119 119)⟩,Z3517⟩,⟨⟨Z753,Z6030,Z753,Z753⟩,⟨Z1854,Z7023,Z1854,Z1854⟩,Z2871,Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4732,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1036 u82 82),Z6338,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u37 Z2278 37),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u30 Z3178 30)⟩,⟨⟨(R Z485 u2 2),(R (R Z4869 u8 8) u72 72),(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R Z1356 u94 94),(R (R Z6741 u44 44) u108 108),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2435,(R Z7467 u104 104),Z2435,Z2435⟩,Z3327⟩,⟨⟨Z672,(R Z5621 u120 120),Z672,Z672⟩,⟨(R u27 Z1566 27),(R Z6893 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2682,(R (R Z7822 u44 44) u108 108),Z2682,Z2682⟩,Z3613⟩,⟨⟨Z774,Z6078,Z774,Z774⟩,⟨(R u101 Z1896 101),(R (R Z7061 u44 44) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2935 121),Z3861⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4762 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1147 u82 82) u94 94),(R Z6608 u104 104),(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨(R u101 Z2317 101),(R Z7299 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u55 Z3231 55)⟩,⟨⟨(R u27 Z528 27),Z5028,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1390 91),(R Z6771 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R (R Z7660 u44 44) u104 104) u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3385⟩,⟨⟨(R u30 Z688 30),Z5737,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1622 30),Z6928,(R u30 Z1622 30),(R u30 Z1622 30)⟩,(R (R (R Z2776 u22 22) u38 38) u53 53),Z3665⟩,⟨⟨Z806,(R (R Z6141 u44 44) u108 108),Z806,Z806⟩,⟨(R u55 (R u37 Z1970 37) 55),Z7114,(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,(R u57 Z2951 57),(R (R (R Z3992 u8 8) u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4308,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z945 27),Z6220,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2102 121),Z7166,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z3073 u44 44)⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R (R (R Z4809 u8 8) u22 22) u72 72) u120 120),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1219,Z6661,Z1219,Z1219⟩,⟨Z2378,(R Z7376 u104 104),Z2378,Z2378⟩,Z3279⟩,⟨⟨Z592,(R (R Z5317 u22 22) u36 36),Z592,Z592⟩,⟨(R u91 Z1430 91),Z6826,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2568,(R (R Z7776 u44 44) u108 108),Z2568,Z2568⟩,Z3446⟩,⟨⟨Z726,(R Z5998 u104 104),Z726,Z726⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R Z7009 u44 44) u104 104) u108 108),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,(R u55 (R Z2830 u53 53) 55),Z3749⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4584 u36 36),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u18 Z1002 18),Z6278,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R (R Z2169 u98 98) u108 108),Z7199,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6723 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2407,Z7429,Z2407,Z2407⟩,(R Z3312 u120 120)⟩,⟨⟨(R Z640 u5 5),(R (R Z5470 u22 22) u36 36),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u30 Z1507 30),(R (R Z6868 u44 44) u108 108),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2647,(R Z7804 u104 104),Z2647,Z2647⟩,Z3524⟩,⟨⟨Z758,Z6039,Z758,Z758⟩,⟨(R (R Z1868 u98 98) u108 108),Z7033,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,Z2875,Z3822⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),(R (R Z4739 u8 8) u72 72),(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R Z1041 u82 82),(R (R Z6467 u44 44) u108 108),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u37 Z2287 37),(R Z7269 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3192⟩,⟨⟨Z497,(R (R (R Z4890 u8 8) u72 72) u120 120),Z497,Z497⟩,⟨(R u27 Z1377 27),Z6748,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2443,(R (R Z7471 u44 44) u108 108),Z2443,Z2443⟩,Z3352⟩,⟨⟨Z676,(R Z5649 u120 120),Z676,Z676⟩,⟨(R u91 Z1585 91),Z6897,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2689,(R (R Z7829 u44 44) u108 108),Z2689,Z2689⟩,Z3633⟩,⟨⟨Z778,Z6085,Z778,Z778⟩,⟨(R u101 Z1902 101),Z7070,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2939 121),Z3866⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4772 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u55 Z1157 55),(R Z6617 u104 104),(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨Z2330,Z7334,Z2330,Z2330⟩,(R Z3258 u119 119)⟩,⟨⟨(R u91 Z546 91),(R Z5090 u22 22),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1394,Z6775,Z1394,Z1394⟩,⟨(R u57 Z2490 57),(R Z7664 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3408⟩,⟨⟨Z698,(R (R Z5757 u36 36) u120 120),Z698,Z698⟩,⟨Z1641,Z6937,Z1641,Z1641⟩,Z2788,Z3689⟩,⟨⟨Z813,Z6158,Z813,Z813⟩,⟨(R u55 (R u37 Z1974 37) 55),Z7139,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,(R u121 Z2975 121),(R (R Z4008 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4428,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z973 91),Z6245,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u34 Z2122 34),(R Z7180 u104 104),(R u34 Z2122 34),(R u34 Z2122 34)⟩,Z3089⟩,⟨⟨(R Z347 u72 72),(R (R Z4815 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R Z1227 u8 8) u22 22),Z6674,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2382,(R (R Z7380 u44 44) u108 108),Z2382,Z2382⟩,Z3284⟩,⟨⟨Z603,(R Z5431 u22 22),Z603,Z603⟩,⟨(R u30 (R u21 Z1455 21) 30),Z6851,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨(R (R Z2592 u82 82) u98 98),Z7782,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,Z3470⟩,⟨⟨Z733,Z6006,Z733,Z733⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z7013 u104 104),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R u55 Z2862 55),Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4676,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1014,(R Z6317 u104 104),Z1014,Z1014⟩,⟨Z2207,Z7232,Z2207,Z2207⟩,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4856 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6727,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2421,Z7456,Z2421,Z2421⟩,(R Z3316 u120 120)⟩,⟨⟨Z647,(R Z5555 u120 120),Z647,Z647⟩,⟨(R u30 Z1516 30),Z6873,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2658,(R Z7809 u104 104),Z2658,Z2658⟩,Z3550⟩,⟨⟨Z764,(R Z6069 u104 104),Z764,Z764⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53),(R Z7045 u104 104),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53)⟩,(R u57 Z2917 57),Z3830⟩⟩,⟨⟨⟨Z181,(R (R Z4746 u8 8) u72 72),Z181,Z181⟩,⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22) u53 53),Z6580,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22) u53 53),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22) u53 53)⟩,⟨(R u37 Z2296 37),(R (R Z7275 u44 44) u108 108),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3201⟩,⟨⟨Z507,(R (R Z4901 u8 8) u72 72),Z507,Z507⟩,⟨(R u91 Z1381 91),(R Z6756 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2450,Z7478,Z2450,Z2450⟩,Z3372⟩,⟨⟨Z680,(R Z5670 u36 36),Z680,Z680⟩,⟨(R u91 Z1592 91),(R (R Z6910 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2697,Z7836,Z2697,Z2697⟩,Z3641⟩,⟨⟨Z790,Z6089,Z790,Z790⟩,⟨(R u101 Z1940 101),Z7077,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2943 121),Z3880⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R Z4786 u8 8) u72 72),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u55 (R u21 Z1164 21) 55),(R (R Z6630 u44 44) u108 108),(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R Z2351 u38 38),Z7338,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3263 u119 119)⟩,⟨⟨(R u91 Z555 91),(R Z5117 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1402 27),Z6784,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u121 Z2525 121),(R (R Z7670 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3415⟩,⟨⟨Z704,(R Z5849 u120 120),Z704,Z704⟩,⟨Z1651,Z6941,Z1651,Z1651⟩,(R Z2800 u120 120),Z3696⟩,⟨⟨(R Z824 u72 72),Z6174,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z7148 u104 104),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u121 Z2979 121),(R (R Z4022 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4468,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z985,(R Z6262 u104 104),Z985,Z985⟩,⟨(R u34 Z2137 34),Z7184,(R u34 Z2137 34),(R u34 Z2137 34)⟩,(R Z3101 u108 108)⟩,⟨⟨Z352,(R (R Z4827 u8 8) u72 72),Z352,Z352⟩,⟨Z1238,Z6692,Z1238,Z1238⟩,⟨Z2388,Z7387,Z2388,Z2388⟩,Z3294⟩,⟨⟨(R Z613 u108 108),(R (R Z5439 u22 22) u120 120),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z6857 u104 104),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u55 Z2606 55),Z7790,(R u55 Z2606 55),(R u55 Z2606 55)⟩,Z3489⟩,⟨⟨Z744,Z6017,Z744,Z744⟩,⟨Z1813,(R (R Z7018 u44 44) u108 108),Z1813,Z1813⟩,(R u55 Z2866 55),Z3773⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4692,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1032,(R (R Z6322 u44 44) u108 108),Z1032,Z1032⟩,⟨(R Z2220 u108 108),Z7259,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3155⟩,⟨⟨Z475,(R (R (R Z4862 u8 8) u36 36) u72 72),Z475,Z475⟩,⟨(R u30 (R u18 Z1324 18) 30),Z6732,(R u30 (R u18 Z1324 18) 30),(R u30 (R u18 Z1324 18) 30)⟩,⟨Z2431,(R Z7462 u104 104),Z2431,Z2431⟩,Z3322⟩,⟨⟨Z668,(R Z5594 u120 120),Z668,Z668⟩,⟨(R u30 (R Z1525 u22 22) 30),Z6882,(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩,⟨(R Z2670 u36 36),(R Z7816 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3598⟩,⟨⟨Z770,(R (R Z6074 u44 44) u108 108),Z770,Z770⟩,⟨(R u101 Z1892 101),Z7050,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2931 121),Z3854⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4754 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u94 94),(R (R (R Z6602 u44 44) u104 104) u108 108),(R (R (R Z1143 u82 82) u85 85) u94 94),(R (R (R Z1143 u82 82) u85 85) u94 94)⟩,⟨(R u101 Z2310 101),Z7284,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3209 u94 94)⟩,⟨⟨Z511,(R Z4957 u22 22),Z511,Z511⟩,⟨(R u91 Z1385 91),Z6760,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2464,Z7487,Z2464,Z2464⟩,Z3378⟩,⟨⟨Z684,Z5707,Z684,Z684⟩,⟨Z1603,(R Z6924 u104 104),Z1603,Z1603⟩,⟨(R u101 Z2734 101),Z7843,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3649⟩,⟨⟨Z800,Z6102,Z800,Z800⟩,⟨(R u37 Z1960 37),(R Z7110 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2947 57),(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z4790 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1196 u85 85) u119 119),(R (R Z6640 u44 44) u108 108),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2358,Z7365,Z2358,Z2358⟩,Z3267⟩,⟨⟨Z565,Z5171,Z565,Z565⟩,⟨(R u91 Z1422 91),Z6788,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u34 Z2547 34),Z7675,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3432⟩,⟨⟨Z712,(R (R Z5927 u44 44) u108 108),Z712,Z712⟩,⟨(R Z1655 u94 94),Z6973,(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2804,Z3716⟩,⟨⟨(R Z829 u72 72),(R Z6202 u104 104),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z7154 u44 44) u108 108),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4032 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25185 ok25185)
