import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s31120 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109964250382376) (lf 57349) (lf 57349)) (node (lf 26941055082509) (lf 990890333708189708) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609976533143) (lf 9445471633052583362572) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443416757) (lf 122059079008326) (lf 16443416757) (lf 16443416757))) (node (node (lf 1206980094170578948) (lf 7822131139562495524888) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1564857) (lf 15972810803) (lf 1564857) (lf 1564857)) (node (lf 141302345490653) (lf 7305649321597894688782) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358887647) (lf 129749620490300) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 204809) (lf 9150611967044938924060) (lf 204809) (lf 204809)) (node (lf 95509714830349899516968988) (lf 1071933684510195720) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1908841) (lf 7231862351899992031258) (lf 1908841) (lf 1908841)) (node (lf 3326241) (lf 8560289170271767347292) (lf 3326241) (lf 3326241))) (node (node (lf 55528088969251) (lf 9298023806540972556346) (lf 55528088969251) (lf 55528088969251)) (node (lf 127556839325892) (lf 130849266171912) (lf 127556839325892) (lf 127556839325892)) (node (lf 1144045712696787118) (lf 127554355527716) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3318163))) (node (node (node (lf 1204359) (lf 878304193998700596) (lf 1204359) (lf 1204359)) (node (lf 11142328850567662002214) (lf 16577052686) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14967087323) (lf 882782497342455820) (lf 14967087323) (lf 14967087323)) (node (lf 141303956185273) (lf 129757271130206) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7600842271574514024582) (lf 1008923974476415000) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3825639465) (lf 135802974158908) (lf 3825639465) (lf 3825639465)) (node (lf 59930430971973) (lf 7231916388498450808846) (lf 59930430971973) (lf 59930430971973)) (node (lf 8658067577) (lf 1071964470836330564) (lf 8658067577) (lf 8658067577))) (node (node (lf 1946378253) (lf 1035937876733116456) (lf 1946378253) (lf 1946378253)) (node (lf 17114325167) (lf 792718200033984520) (lf 17114325167) (lf 17114325167)) (node (lf 136904835899561) (lf 140747824168986) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359031) (lf 9445804950002544263272) (lf 3359031) (lf 3359031))) (node (node (lf 125906229469349) (lf 123159531028564) (lf 125906229469349) (lf 125906229469349)) (node (lf 1053962173398139018) (lf 122052099571720) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 8657936465) (lf 8191237164420267802660) (lf 8657936465) (lf 8657936465)) (lf 3441009))) (node (node (node (lf 4630814725) (lf 1035935129564659776) (lf 4630814725) (lf 4630814725)) (node (lf 4362477613) (lf 135800021450778) (lf 4362477613) (lf 4362477613)) (node (lf 1567320846287667228) (lf 8781541968785162420236) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 17114816731) (lf 8707746005082144538672) (lf 17114816731) (lf 17114816731))) (node (node (lf 12147957907) (lf 8412471988117571960860) (lf 12147957907) (lf 12147957907)) (node (lf 12416524441) (lf 1153057307581481030) (lf 12416524441) (lf 12416524441)) (node (lf 130307766132933) (lf 8191237152325639897102) (lf 130307766132933) (lf 130307766132933)) (node (lf 1157564759124213952) (lf 990900775847329862) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 2080595983) (lf 7084387488397454164012) (lf 2080595983) (lf 2080595983)) (node (lf 565315) (lf 90165322481672) (lf 565315) (lf 565315)) (node (lf 16040943843) (lf 8560172040397571784730) (lf 16040943843) (lf 16040943843)) (lf 3260741)) (node (node (lf 15503532199) (lf 1144052858850623612) (lf 15503532199) (lf 15503532199)) (node (lf 14966972559) (lf 1153049056546455560) (lf 14966972559) (lf 14966972559)) (node (lf 2007251) (lf 8707908128071660404772) (lf 2007251) (lf 2007251)) (lf 3391869))) (node (node (node (lf 11208351879) (lf 126458871177318) (lf 11208351879) (lf 11208351879)) (node (lf 1482931) (lf 1112511164757819428) (lf 1482931) (lf 1482931)) (node (lf 12913288357382577635406) (lf 8781695091172493295628) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 141304224719085) (lf 8707854091473201627184) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 954862087519223940) (lf 7822284264148849655836) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 33539064504349) (lf 1112518865231642718) (lf 33539064504349) (lf 33539064504349)) (node (lf 57731273482311) (lf 1071934784022380558) (lf 57731273482311) (lf 57731273482311)) (node (lf 3293453) (lf 8781713137456840015942) (lf 3293453) (lf 3293453))) (node (node (lf 999886538786652302) (lf 1144037462198173740) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630279) (lf 15972810760) (lf 1630279) (lf 1630279)) (node (lf 138554371817644) (lf 8191345245313766752282) (lf 138554371817644) (lf 138554371817644)) (lf 3293521)) (node (node (lf 89464347826477860678582308) (lf 120958292295688) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7852433477) (lf 693631312455745548) (lf 7852433477) (lf 7852433477)) (node (lf 8121131061) (lf 14764703804) (lf 8121131061) (lf 8121131061)) (lf 878296495806578716)))) (node (node (node (node (lf 155655) (lf 1144021519011135528) (lf 155655) (lf 155655)) (node (lf 59927477723173) (lf 1112516660705427468) (lf 59927477723173) (lf 59927477723173)) (node (lf 1108007568553853078) (lf 108861046964236) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 974951) (lf 140750776959046) (lf 974951) (lf 974951))) (node (node (lf 10537246853) (lf 1008898685708599320) (lf 10537246853) (lf 10537246853)) (node (lf 1564851) (lf 1112496871911751728) (lf 1564851) (lf 1564851)) (node (lf 17181712606) (lf 8560027918612425900046) (lf 17181712606) (lf 17181712606)) (node (lf 140204578824383) (lf 1062977062656868412) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 32437673631771) (lf 900814494748737576) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523358271) (lf 9529573384) (lf 8523358271) (lf 8523358271)) (node (lf 7047274537) (lf 8191093043734633545754) (lf 7047274537) (lf 7047274537)) (node (lf 3375401) (lf 8781695135152958406748) (lf 3375401) (lf 3375401))) (node (node (lf 55528894341157) (lf 1144037463137697850) (lf 55528894341157) (lf 55528894341157)) (node (lf 876623) (lf 999906875724562440) (lf 876623) (lf 876623)) (node (lf 8657952877) (lf 7231916400593078714404) (lf 8657952877) (lf 8657952877)) (lf 3457381))) (node (node (node (lf 1335435) (lf 1135014320561684532) (lf 1335435) (lf 1335435)) (node (lf 105015240155279) (lf 999897533097164814) (lf 105015240155279) (lf 105015240155279)) (node (lf 14967070931) (lf 1071933684510588940) (lf 14967070931) (lf 14967070931)) (node (lf 1121531563521933496) (lf 130857453863016) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11812323468) (lf 1135030261601239064) (lf 11812323468) (lf 11812323468)) (node (lf 4362543129) (lf 990899682174271556) (lf 4362543129) (lf 4362543129)) (node (lf 59930162274341) (lf 8191147080333092323342) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304359002361) (lf 8707854102468317904964) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 51129237069837) (lf 1008923975550156840) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362575929) (lf 84667764260872) (lf 4362575929) (lf 4362575929)) (node (lf 1117020816129425576) (lf 8707655920994969059354) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3522871)) (node (node (lf 125906229436549) (lf 138553499123836) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449747535) (lf 140746078945288) (lf 7449747535) (lf 7449747535)) (node (lf 8657903665) (lf 8191246171619522560036) (lf 8657903665) (lf 8657903665)) (lf 3391859))) (node (node (node (lf 1351813) (lf 116561655914580) (lf 1351813) (lf 1351813)) (node (lf 11879702701) (lf 1112518860668239898) (lf 11879702701) (lf 11879702701)) (node (lf 121510733455517) (lf 1044912086343876620) (lf 121510733455517) (lf 121510733455517)) (node (lf 9372081034554964132026) (lf 8191246178216592326704) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14295670931) (lf 7084324429206577840156) (lf 14295670931) (lf 14295670931)) (node (lf 1531963) (lf 140746078945331) (lf 1531963) (lf 1531963)) (node (lf 128108474179749) (lf 9445615749340171108366) (lf 128108474179749) (lf 128108474179749)) (node (lf 3252619) (lf 1071965570347958342) (lf 3252619) (lf 3252619))) (node (node (lf 6375596047) (lf 900825490133614636) (lf 6375596047) (lf 6375596047)) (node (lf 1728707) (lf 1062939679260966920) (lf 1728707) (lf 1728707)) (node (lf 7315742821) (lf 891797393983979546) (lf 7315742821) (lf 7315742821)) (lf 3211591)) (node (node (lf 15503581351) (lf 135799081369608) (lf 15503581351) (lf 15503581351)) (node (lf 14430150867) (lf 5682236762817187397644) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 107763951239216) (lf 2023603) (lf 2023603)) (lf 3359103))) (node (node (node (lf 891803995751956615) (lf 139653010710654) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1482805) (lf 2023484) (lf 1482805) (lf 1482805)) (node (lf 140202833862871) (lf 9445804899425009385484) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445872513900345131228) (lf 8781650074967428808752) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10671562903) (lf 9150449837458353291292) (lf 10671562903) (lf 10671562903)) (node (lf 68723570860061) (lf 1112519965414375528) (lf 68723570860061) (lf 68723570860061)) (node (lf 108203214782563847118798886) (lf 8707854072781503954958) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244303) (lf 1062970465587003472) (lf 3244303) (lf 3244303))) (node (node (lf 4362330141) (lf 1144037462332391470) (lf 4362330141) (lf 4362330141)) (node (lf 127008023060679) (lf 96762392346632) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523735147) (lf 9445723842328297963546) (lf 8523735147) (lf 8523735147)) (lf 3227993)) (node (node (lf 101716705222821) (lf 130849870561288) (lf 101716705222821) (lf 101716705222821)) (node (lf 14295916741) (lf 8559982881516640485388) (lf 14295916741) (lf 14295916741)) (node (lf 7852564565) (lf 15972810812) (lf 7852564565) (lf 7852564565)) (lf 864776899690758172)))) (node (node (node (node (lf 548883) (lf 878307491996762156) (lf 548883) (lf 548883)) (node (lf 130304007577765) (lf 1112519959240359948) (lf 130304007577765) (lf 130304007577765)) (node (lf 8120868889) (lf 127552744914956) (lf 8120868889) (lf 8120868889)) (node (lf 2023655) (lf 15838576720) (lf 2023655) (lf 2023655))) (node (node (lf 1171471) (lf 1008905282778464280) (lf 1171471) (lf 1171471)) (node (lf 1564823) (lf 135801497845808) (lf 1564823) (lf 1564823)) (node (lf 15772459235) (lf 107761669537806) (lf 15772459235) (lf 15772459235)) (node (lf 9445881518900173848766) (lf 8191246189211708604484) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 85232590957989897410068490) (lf 900822191330246696) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8523341871) (lf 990869989521211400) (lf 8523341871) (lf 8523341871)) (node (lf 8121032745) (lf 107762474844186) (lf 8121032745) (lf 8121032745)) (node (lf 3359023) (lf 9445804943405474496604) (lf 3359023) (lf 3359023))) (node (node (lf 88255274414894044026257412) (lf 1008922877649125440) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1695939) (lf 1153029265336860680) (lf 1695939) (lf 1695939)) (node (lf 7449944145) (lf 8191147092427720228900) (lf 7449944145) (lf 7449944145)) (lf 3424615))) (node (node (node (lf 1597603) (lf 1116999922454822970) (lf 1597603) (lf 1597603)) (node (lf 131404458745999) (lf 1112519959374577678) (lf 131404458745999) (lf 131404458745999)) (node (lf 16846119067) (lf 8560172032700990390284) (lf 16846119067) (lf 16846119067)) (node (lf 8389615723) (lf 140753461313646) (lf 8389615723) (lf 8389615723))) (node (node (lf 10109185075051814371347) (lf 7084261378811794538524) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 8120639513) (lf 108863664291910) (lf 8120639513) (lf 8120639513)) (node (lf 107598678076773038304034852) (lf 891790796243042318) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 141304358969537) (lf 8707863109667572662340) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 6241624093) (lf 8486529186987256873000) (lf 6241624093) (lf 6241624093)) (node (lf 96718788228421268288241712) (lf 1062934181702746120) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925227) (lf 990876586591354906) (lf 1925227) (lf 1925227)) (lf 3375425)) (node (node (lf 8412526037914533249156) (lf 1117019164847833190) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302181903) (lf 1071977664975962120) (lf 5302181903) (lf 5302181903)) (node (lf 13577380159482921549872) (lf 990882084149657636) (lf 13577380159482921549872) (lf 13577380159482921549872)) (lf 3408249))) (node (node (node (lf 1006706695) (lf 126457260105830) (lf 1006706695) (lf 1006706695)) (node (lf 106114751766697) (lf 98417297031204) (lf 106114751766697) (lf 106114751766697)) (node (lf 139103053717661) (lf 8191345237617185357836) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727329366109) (lf 9445624775231123537968) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12147957893) (lf 6862999529118679597084) (lf 12147957893) (lf 12147957893)) (node (lf 137451705688242) (lf 999920075568562268) (lf 137451705688242) (lf 137451705688242)) (node (lf 134705543946405) (lf 8560181040999756775438) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227913) (lf 8707854103567829532742) (lf 3227913) (lf 3227913))) (node (node (lf 86441664369572064459407374) (lf 963880282963492908) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1459221260487139394) (lf 491528) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8389500973) (lf 8707755000186771390490) (lf 8389500973) (lf 8389500973)) (lf 3162443)) (node (node (lf 22542605918217) (lf 135800021008392) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698569875) (lf 7305550241306580729868) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 122057602613296) (lf 1859795) (lf 1859795)) (lf 3473791))) (node (node (node (lf 1188972293469052932) (lf 1117019164512288870) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 12416622757) (lf 1466448) (lf 12416622757) (lf 12416622757)) (node (lf 140202699612375) (lf 8559982882616152113166) (lf 140202699612375) (lf 140202699612375)) (node (lf 1139548161054703836) (lf 891820483057057852) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14429642899) (lf 1026930676673052700) (lf 14429642899) (lf 14429642899)) (node (lf 35738221912093) (lf 639588113840177160) (lf 35738221912093) (lf 35738221912093)) (node (lf 131407277777063) (lf 8707863079980758712334) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162395) (lf 1062971565098647632) (lf 3162395) (lf 3162395))) (node (node (lf 158333969612828) (lf 1008911881727377460) (lf 158333969612828) (lf 158333969612828)) (node (lf 7896134315035445444742) (lf 1062946276330831880) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8523735087) (lf 8781713113267584204826) (lf 8523735087) (lf 8523735087)) (lf 3244381)) (node (node (lf 828759099802173604) (lf 1112473779751305228) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 16443416773) (lf 6493992581253686394892) (lf 16443416773) (lf 16443416773)) (node (lf 16712114405) (lf 120959433146436) (lf 16712114405) (lf 16712114405)) (lf 1026927927893983260)))) (node (node (node (node (lf 1204357) (lf 1144021519279570988) (lf 1204357) (lf 1204357)) (node (lf 129754184655012) (lf 806229005224329230) (lf 129754184655012) (lf 129754184655012)) (node (lf 1794139) (lf 7231916387398939181068) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943288) (lf 127558113624156) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10671480967) (lf 123158725328920) (lf 10671480967) (lf 10671480967)) (node (lf 2023575) (lf 1112519961656279088) (lf 2023575) (lf 2023575)) (node (lf 15772442787) (lf 122055320911886) (lf 15772442787) (lf 15772442787)) (node (lf 8658083965) (lf 9445624786226239815748) (lf 8658083965) (lf 8658083965))) (node (node (lf 8043618172539944263818) (lf 954873083440300072) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17114341567) (lf 1071934784021839880) (lf 17114341567) (lf 17114341567)) (node (lf 136904835915977) (lf 122056126218266) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375413) (lf 8781713150650979549278) (lf 3375413) (lf 3375413))) (node (node (lf 125905692565667) (lf 1144037463540351040) (lf 125905692565667) (lf 125905692565667)) (node (lf 1794243) (lf 1044943972181000200) (lf 1794243) (lf 1794243)) (node (lf 7449747505) (lf 990882084149493796) (lf 7449747505) (lf 7449747505)) (lf 3244397))) (node (node (node (lf 2483101701) (lf 954870336271843392) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176731410574) (lf 98416625942554) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1567320846287716436) (lf 891789697402585100) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16980599019) (lf 882802289357127728) (lf 16980599019) (lf 16980599019))) (node (node (lf 10403111059) (lf 9150296715071022415900) (lf 10403111059) (lf 10403111059)) (node (lf 16711622837) (lf 999907980940656710) (lf 16711622837) (lf 16711622837)) (node (lf 130307497681093) (lf 1071934784022216718) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304224555201) (lf 9445777908613570691140) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 121506572230797) (lf 7084360466799689891884) (lf 121506572230797) (lf 121506572230797)) (node (lf 140750441922744) (lf 792723697592205320) (lf 140750441922744) (lf 140750441922744)) (node (lf 13355992209000642732130) (lf 7305793443383040573466) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3547567)) (node (node (lf 3154452519) (lf 1117015867252473942) (lf 3154452519) (lf 3154452519)) (node (lf 14966972615) (lf 1071978764487606280) (lf 14966972615) (lf 14966972615)) (node (lf 111830139851395718072385586) (lf 8707854084876131860516) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3539321))) (node (node (node (lf 1543626759) (lf 138551888470140) (lf 1543626759) (lf 1543626759)) (node (lf 864788446912544936) (lf 98417297195044) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1135028616763703452) (lf 8560289126291302236172) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792889672658288700) (lf 1062946276331094064) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 810733705035399300) (lf 7084387479601361141788) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 35738222026797) (lf 1112518865097424988) (lf 35738222026797) (lf 35738222026797)) (node (lf 9003056068993060733092) (lf 990869989521752078) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178765) (lf 8781650087062056714310) (lf 3178765) (lf 3178765))) (node (node (lf 122608365592731) (lf 1008922876306948140) (lf 122608365592731) (lf 122608365592731)) (node (lf 954873085387358340) (lf 14764703752) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 139104127639725) (lf 1044919782925271066) (lf 139104127639725) (lf 139104127639725)) (lf 3178833)) (node (node (lf 57727649128485) (lf 107764152565768) (lf 57727649128485) (lf 57727649128485)) (node (lf 5704933445) (lf 8559928838321111941132) (lf 5704933445) (lf 5704933445)) (node (lf 2007157) (lf 140749300564016) (lf 2007157) (lf 2007157)) (lf 878307490654584856))) (node (node (node (lf 1155211) (lf 1144050657881211000) (lf 1155211) (lf 1155211)) (node (lf 1098979476296319140) (lf 16577691740) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9371954918371161194702) (lf 90169483231246) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 115457138711704186634747966) (lf 990900775847247932) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1253401) (lf 1008923974744850460) (lf 1253401) (lf 1253401)) (node (lf 68723570810925) (lf 76971182751752) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076870068535266394310) (lf 9445795893325266255886) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178785) (lf 1153049056546455632) (lf 3178785) (lf 3178785))) (node (node (lf 15235063971) (lf 1117015864970772532) (lf 15235063971) (lf 15235063971)) (node (lf 128106595147973) (lf 120952453562376) (lf 128106595147973) (lf 128106595147973)) (node (lf 140203773452463) (lf 108862657576996) (lf 140203773452463) (lf 140203773452463)) (lf 3162463)) (node (node (lf 1044936280432255142) (lf 16577036300) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 103367511432038389123694614) (lf 8117306059743079727116) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549845) (lf 130855037943876) (lf 16980549845) (lf 16980549845)) (lf 878307491057238046))))) (node (node (node (node (node (lf 155653) (lf 1026927928699289640) (lf 155653) (lf 155653)) (node (lf 33538393350157) (lf 1112510063635562508) (lf 33538393350157) (lf 33538393350157)) (node (lf 1108007568553951430) (lf 96766418878476) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040562678857908) (lf 127556637229126) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1206988890263601156) (lf 7895918115857467949080) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1515687) (lf 15973376110) (lf 1515687) (lf 1515687)) (node (lf 140752589668572) (lf 738668409583337486) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358887615) (lf 999920069864292412) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3825410057) (lf 8412490003615593103390) (lf 3825410057) (lf 3825410057)) (node (lf 4362592315) (lf 1152998479010824200) (lf 4362592315) (lf 4362592315)) (node (lf 7047274597) (lf 7305649328194964455450) (lf 7047274597) (lf 7047274597)) (node (lf 3195173) (lf 8707863122861712195676) (lf 3195173) (lf 3195173))) (node (node (lf 29140078370853) (lf 123158725607482) (lf 29140078370853) (lf 29140078370853)) (node (lf 15570903238) (lf 891820483057057800) (lf 15570903238) (lf 15570903238)) (node (lf 1144045712428351662) (lf 129753378816036) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3342687))) (node (node (node (lf 1335431) (lf 878307492533633076) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122137102) (lf 882803942785318926) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832853203) (lf 990868890009960460) (lf 14832853203) (lf 14832853203)) (node (lf 1153058410315284712) (lf 130856782774366) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 11879440525) (lf 9298122867041077215256) (lf 11879440525) (lf 11879440525)) (node (lf 3825639449) (lf 1112497972765573188) (lf 3825639449) (lf 3825639449)) (node (lf 59930430971941) (lf 7305703364793423233038) (lf 59930430971941) (lf 59930430971941)) (node (lf 70926889590849) (lf 1153029265336959044) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 4093878299) (lf 1117002670025932840) (lf 4093878299) (lf 4093878299)) (node (lf 17114325151) (lf 84666422083592) (lf 17114325151) (lf 17114325151)) (node (lf 128108474212521) (lf 7231916395095520575514) (lf 128108474212521) (lf 128108474212521)) (node (lf 3408183) (lf 9445804952201567518828) (lf 3408183) (lf 3408183))) (node (node (lf 125905424130181) (lf 123159665246294) (lf 125905424130181) (lf 125905424130181)) (node (lf 1695823) (lf 127550328799240) (lf 1695823) (lf 1695823)) (node (lf 8657936433) (lf 8707745998485074772004) (lf 8657936433) (lf 8657936433)) (lf 3457393))) (node (node (node (lf 1155205) (lf 1116999922857476160) (lf 1155205) (lf 1155205)) (node (lf 4362477609) (lf 990890334647713818) (lf 4362477609) (lf 4362477609)) (node (lf 123709890978005) (lf 9445624755439914237964) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816699) (lf 8781532981377116962864) (lf 17114816699) (lf 17114816699))) (node (node (lf 14295441555) (lf 9150341751067296202780) (lf 14295441555) (lf 14295441555)) (node (lf 16711622825) (lf 135804450734160) (lf 16711622825) (lf 16711622825)) (node (lf 130307766132901) (lf 8560172033800502018062) (lf 130307766132901) (lf 130307766132901)) (node (lf 1157564758855778496) (lf 999907975236288582) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 4228112411) (lf 900822191598682156) (lf 4228112411) (lf 4228112411)) (node (lf 581699) (lf 990882084149297160) (lf 581699) (lf 581699)) (node (lf 16846282987) (lf 8707745992987516633114) (lf 16846282987) (lf 16846282987)) (lf 3293509)) (node (node (lf 11745419427) (lf 9150621013826612281444) (lf 11745419427) (lf 11745419427)) (node (lf 16040714383) (lf 1071986461069115400) (lf 16040714383) (lf 16040714383)) (node (lf 2007219) (lf 8781713118765142343716) (lf 2007219) (lf 2007219)) (lf 3416479))) (node (node (node (lf 13355835527) (lf 136354475827320) (lf 13355835527) (lf 13355835527)) (node (lf 1532083) (lf 12013928496) (lf 1532083) (lf 1532083)) (node (lf 12913148743045081579550) (lf 9445777877827245113356) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 141304224719069) (lf 8781641067768174051376) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 954862087519273092) (lf 7896071240443822080028) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 68723570860085) (lf 1112518865902731368) (lf 68723570860085) (lf 68723570860085)) (node (lf 61029942616135) (lf 1152999578523009038) (lf 61029942616135) (lf 61029942616135)) (node (lf 3326221) (lf 9445795924111591833670) (lf 3326221) (lf 3326221))) (node (node (lf 999903581552459926) (lf 123158725509166) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12027736550504854511682) (lf 17180917768) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1135037413930598572) (lf 8560280126788628873242) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3342673)) (node (node (lf 97318121824421) (lf 135804450734088) (lf 97318121824421) (lf 97318121824421)) (node (lf 64327672045637) (lf 7305604284502109274124) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566565) (lf 14898937916) (lf 8389566565) (lf 8389566565)) (lf 878297595318222876)))) (node (node (node (node (lf 286727) (lf 878297596391964716) (lf 286727) (lf 286727)) (node (lf 59926403915789) (lf 1062947927746248716) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120885333) (lf 9395896332) (lf 8120885333) (lf 8120885333)) (node (lf 974935) (lf 14764703824) (lf 974935) (lf 974935))) (node (node (lf 11610988677) (lf 1008900884731887640) (lf 11610988677) (lf 11610988677)) (node (lf 1466535) (lf 891809487940640816) (lf 1466535) (lf 1466535)) (node (lf 17181712604) (lf 8707601871202370748430) (lf 17181712604) (lf 17181712604)) (node (lf 9445881521099734106334) (lf 1071986461069115452) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 85232590831888008332066826) (lf 7084360464600666636328) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341807) (lf 792711602964119560) (lf 4228341807) (lf 4228341807)) (node (lf 8121032805) (lf 8707601877799440515098) (lf 8121032805) (lf 8121032805)) (node (lf 3408169) (lf 9445777921807710224476) (lf 3408169) (lf 3408169))) (node (node (lf 88253503491431971867082756) (lf 123158725656640) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 647179) (lf 1044942872669356040) (lf 647179) (lf 647179)) (node (lf 7449976913) (lf 7305703376888051138596) (lf 7449976913) (lf 7449976913)) (lf 3539301))) (node (node (node (lf 1597579) (lf 1144021519816441908) (lf 1597579) (lf 1597579)) (node (lf 131404458762415) (lf 1062927585371848718) (lf 131404458762415) (lf 131404458762415)) (node (lf 16846151899) (lf 882782498147827724) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315186360) (lf 140753058660456) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1441934) (lf 9298275989428408090648) (lf 1441934) (lf 1441934)) (node (lf 8120705081) (lf 999906881429028932) (lf 8120705081) (lf 8120705081)) (node (lf 107598678076773038304280644) (lf 8560081961807954444302) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304359002337) (lf 8781641078763290329156) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 51131384569883) (lf 1117015864165466152) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362575921) (lf 990876586591076360) (lf 4362575921) (lf 4362575921)) (node (lf 1049465172316979368) (lf 8781442897289941483546) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3522875)) (node (node (lf 6641602578041397330052) (lf 139653010751614) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436465167) (lf 999920069864292360) (lf 5436465167) (lf 5436465167)) (node (lf 7047094321) (lf 8707755005684329529380) (lf 7047094321) (lf 7047094321)) (lf 3424627))) (node (node (node (lf 1613957) (lf 117661167542358) (lf 1613957) (lf 1613957)) (node (lf 106114751783081) (lf 12013830180) (lf 106114751783081) (lf 106114751783081)) (node (lf 139103322218709) (lf 1062926485121794060) (lf 139103322218709) (lf 139103322218709)) (node (lf 2072701) (lf 8560181059691454447664) (lf 2072701) (lf 2072701))) (node (node (lf 10537345157) (lf 1008900885000323100) (lf 10537345157) (lf 10537345157)) (node (lf 67624059232283) (lf 140749501890640) (lf 67624059232283) (lf 67624059232283)) (node (lf 134706081079493) (lf 891790796914212878) (lf 134706081079493) (lf 134706081079493)) (node (lf 3547567) (lf 1153030364848586822) (lf 3547567) (lf 3547567))) (node (node (lf 52228882915343) (lf 1008911881190506540) (lf 52228882915343) (lf 52228882915343)) (node (lf 1859779) (lf 1071946878649925640) (lf 1859779) (lf 1859779)) (node (lf 8389501035) (lf 8117459189826991996954) (lf 8389501035) (lf 8389501035)) (lf 3227975)) (node (node (lf 15503515783) (lf 98415820259336) (lf 15503515783) (lf 15503515783)) (node (lf 14698586323) (lf 78074720927756) (lf 14698586323) (lf 14698586323)) (node (lf 2056419) (lf 108863462883376) (lf 2056419) (lf 2056419)) (lf 3383707))) (node (node (node (lf 1188963496369373188) (lf 1117018065000661092) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 93091568025198314593337380) (lf 13154803780) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123710025162911) (lf 6051225688587089690638) (lf 123710025162911) (lf 123710025162911)) (node (lf 1153060609606975724) (lf 8707908134668730171440) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10268893319) (lf 9298023790048298139676) (lf 10268893319) (lf 10268893319)) (node (lf 35738221977645) (lf 1153057309863182440) (lf 35738221977645) (lf 35738221977645)) (node (lf 131407277777123) (lf 8781641049076476379150) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260687) (lf 1071977664975962192) (lf 3260687) (lf 3260687))) (node (node (lf 4362330137) (lf 7084387492795500675124) (lf 4362330137) (lf 4362330137)) (node (lf 127007083520135) (lf 990888681219162120) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449960495) (lf 8707863086577828479002) (lf 7449960495) (lf 7449960495)) (lf 3277145)) (node (node (lf 128104984289445) (lf 140754065293320) (lf 128104984289445) (lf 128104984289445)) (node (lf 134705007206597) (lf 8707556834106585333772) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852564533) (lf 17180917820) (lf 7852564533) (lf 7852564533)) (lf 878307490923020316)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109964250415148) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577741) (lf 1153019920293822476) (lf 130304007577741) (lf 130304007577741)) (node (lf 189121772027928) (lf 129751768203276) (lf 189121772027928) (lf 189121772027928)) (node (lf 2023639) (lf 15972810832) (lf 2023639) (lf 2023639))) (node (node (lf 9961593097067773902854) (lf 9297969744653746339864) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 2023615) (lf 1044931877552939056) (lf 2023615) (lf 2023615)) (node (lf 15369789603) (lf 108861181181966) (lf 15369789603) (lf 15369789603)) (node (lf 9408965512754617893054) (lf 8560181070686570725444) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 102815008792731) (lf 900825489865179176) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575611) (lf 999877188910170120) (lf 12953575611) (lf 12953575611)) (node (lf 136904835916005) (lf 108861986488346) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440943) (lf 8707908159957497610334) (lf 3440943) (lf 3440943))) (node (node (lf 88255274414894044227608580) (lf 1008923977160769600) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1794255) (lf 108857020432392) (lf 1794255) (lf 1794255)) (node (lf 7449944113) (lf 8707655926492527198244) (lf 7449944113) (lf 7449944113)) (lf 3441003))) (node (node (node (lf 7158066364012550996100) (lf 1135014320964337722) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855780697969049742) (lf 806234503587856410) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 9224371956933029675162) (lf 8707745985290935238668) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 882802288551755824) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237139) (lf 7822131141761518780444) (lf 1237139) (lf 1237139)) (node (lf 12953526453) (lf 135802974240838) (lf 12953526453) (lf 12953526453)) (node (lf 130307766132963) (lf 990869989521588238) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358772929) (lf 8781650085962545086532) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 51131384569869) (lf 9150611973642008690728) (lf 51131384569869) (lf 51131384569869)) (node (lf 141300197744817) (lf 1071941381091704840) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449976939) (lf 1044919782925107226) (lf 7449976939) (lf 7449976939)) (lf 3408193)) (node (node (lf 8412526040113556504708) (lf 1008923978502946900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449862223) (lf 1153042459476590600) (lf 7449862223) (lf 7449862223)) (node (lf 13577380159482652917808) (lf 999889283538616356) (lf 13577380159482652917808) (lf 13577380159482652917808)) (lf 3424633))) (node (node (node (lf 1543577607) (lf 126457260564582) (lf 1543577607) (lf 1543577607)) (node (lf 11879686313) (lf 882803944261713956) (lf 11879686313) (lf 11879686313)) (node (lf 1135030266232520916) (lf 8560280119092047478796) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 68726792364093) (lf 990888681219424304) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14295441541) (lf 7084360458003596869660) (lf 14295441541) (lf 14295441541)) (node (lf 1126004372998078618) (lf 1044956071842349148) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9003074085041039229124) (lf 8707754993589701623822) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260681) (lf 9445723866517553774662) (lf 3260681) (lf 3260681))) (node (node (lf 87421577519247) (lf 123158725492780) (lf 87421577519247) (lf 87421577519247)) (node (lf 1459212463387459588) (lf 13153894408) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13429788191944845590572) (lf 9445624763136495632410) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3195211)) (node (node (lf 26940786663433) (lf 135800692178952) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043744303020015894674) (lf 639588118269378572) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859763) (lf 127555160834096) (lf 1859763) (lf 1859763)) (lf 3539327))) (node (node (node (lf 106507) (lf 1135033563021803622) (lf 106507) (lf 106507)) (node (lf 134702591025317) (lf 974928) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610245099679) (lf 8707556835206096961550) (lf 122610245099679) (lf 122610245099679)) (node (lf 1153060609204256988) (lf 990899676335603772) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10671546503) (lf 1117002669220626460) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311917) (lf 9395339272) (lf 68723839311917) (lf 68723839311917)) (node (lf 128108608413863) (lf 8707908115977032499214) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195163) (lf 1071978764487606352) (lf 3195163) (lf 3195163))) (node (node (lf 158333969612824) (lf 9298023803242437673012) (lf 158333969612824) (lf 158333969612824)) (node (lf 8486430125394151096454) (lf 1071953475719790600) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076833839) (lf 96768029491236) (lf 61030076833839) (lf 61030076833839)) (lf 3277149)) (node (node (lf 8560118009301034123428) (lf 806234502648332300) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1098999269653364932) (lf 7231862344203410636812) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114389) (lf 122058944790596) (lf 16712114389) (lf 16712114389)) (lf 1135014318951071772)))) (node (node (node (node (lf 1335429) (lf 878307492130979886) (lf 1335429) (lf 1335429)) (node (lf 129754184654988) (lf 738668407637180430) (lf 129754184654988) (lf 129754184654988)) (node (lf 6376104027) (lf 8560081960708442816524) (lf 6376104027) (lf 6376104027)) (node (lf 141303956283625) (lf 129757136912476) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11745222791) (lf 1135017067461705752) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361316282518) (lf 107764152565820) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8634112179769926238370) (lf 127552879132686) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 8658083961) (lf 990899676335702084) (lf 8658083961) (lf 8658083961))) (node (node (lf 8043618171440365453450) (lf 963880282695057448) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325103) (lf 1152999578522468360) (lf 12819325103) (lf 12819325103)) (node (lf 136904835915945) (lf 127553684439066) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391797) (lf 9445804944504986124382) (lf 3391797) (lf 3391797))) (node (node (lf 125906229436579) (lf 9298276011418640646208) (lf 125906229436579) (lf 125906229436579)) (node (lf 1925315) (lf 1062958370958917640) (lf 1925315) (lf 1925315)) (node (lf 8657936489) (lf 7305793448880598712356) (lf 8657936489) (lf 8657936489)) (lf 3309933))) (node (node (node (lf 4630585349) (lf 963877535526600768) (lf 4630585349) (lf 4630585349)) (node (lf 1450033) (lf 882803943590625306) (lf 1450033) (lf 1450033)) (node (lf 1567303803656110108) (lf 8117459182130410602508) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 16980599003) (lf 8117450194722365145136) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161207443) (lf 7084306414808068325404) (lf 14161207443) (lf 14161207443)) (node (lf 12953526441) (lf 1112511167039520838) (lf 12953526441) (lf 12953526441)) (node (lf 130307497681061) (lf 7305793436785970806798) (lf 130307497681061) (lf 130307497681061)) (node (lf 141303956119745) (lf 8781713136357328388164) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 14832345229) (lf 900818893063749676) (lf 14832345229) (lf 14832345229)) (node (lf 140750441922736) (lf 90163980304392) (lf 140750441922736) (lf 140750441922736)) (node (lf 16040960235) (lf 882790194729222170) (lf 16040960235) (lf 16040960235)) (lf 3178821)) (node (node (lf 6912548903) (lf 1144039664711090276) (lf 6912548903) (lf 6912548903)) (node (lf 16040714439) (lf 1153043558988234760) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 8781641061171104284708) (lf 2023669) (lf 2023669)) (lf 3187075))) (node (node (node (lf 2617368583) (lf 139651400097918) (lf 2617368583) (lf 2617368583)) (node (lf 434227) (lf 135800692539428) (lf 434227) (lf 434227)) (node (lf 1135030266232471708) (lf 8707863078881247084556) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304224768237) (lf 1071953475720052784) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 954848893111255172) (lf 1008908581581832220) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 35738222026781) (lf 1071977669606621276) (lf 35738222026781) (lf 35738222026781)) (node (lf 9003074083391570215076) (lf 999877188910710798) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195149) (lf 8707908146763358076998) (lf 3195149) (lf 3195149))) (node (node (lf 122606218043535) (lf 1035951071141085228) (lf 122606218043535) (lf 122606218043535)) (node (lf 1026930679425286276) (lf 14898937864) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104127590573) (lf 1062934181703188506) (lf 139104127590573) (lf 139104127590573)) (lf 3211601)) (node (node (lf 31338833158153) (lf 108863664209928) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132995625029) (lf 8707502790911056789516) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389599349) (lf 13153894460) (lf 8389599349) (lf 8389599349)) (lf 109964250251288))) (node (node (node (lf 1171595) (lf 5829873772398985314328) (lf 1171595) (lf 1171595)) (node (lf 466983) (lf 15570108467) (lf 466983) (lf 466983)) (node (lf 8265145767599913156766) (lf 6493992582353198022670) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 115457138711701987074490430) (lf 1044943972181000252) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1677910025) (lf 1026943870812586012) (lf 1677910025) (lf 1677910025)) (node (lf 68723570810909) (lf 990868890009567240) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870068535266394278) (lf 90170288537626) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211553) (lf 1071986461069115472) (lf 3211553) (lf 3211553))) (node (node (lf 15235080355) (lf 1135030263480287284) (lf 15235080355) (lf 15235080355)) (node (lf 127556839325892) (lf 122052099407880) (lf 127556839325892) (lf 127556839325892)) (node (lf 1144045712696983758) (lf 11006509092) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3211615)) (node (node (lf 1044936280432255140) (lf 882803942651101196) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 122609976631495) (lf 8560027917512914272268) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549813) (lf 140750642741316) (lf 16980549813) (lf 16980549813)) (lf 878296496611885096))))) (node (node (node (node (node (lf 286725) (lf 1116999921246863400) (lf 286725) (lf 286725)) (node (lf 59927477755949) (lf 999897532962947084) (lf 59927477755949) (lf 59927477755949)) (node (lf 1108007568553951382) (lf 9395732492) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 991351) (lf 129755660517446) (lf 991351) (lf 991351))) (node (node (lf 1206988891270258698) (lf 9150296712871999160344) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1515671) (lf 15972884590) (lf 1515671) (lf 1515671)) (node (lf 15101313244) (lf 8117306060842591354894) (lf 15101313244) (lf 15101313244)) (node (lf 141304358756543) (lf 1044956066809086012) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12349284502) (lf 1144037461258649630) (lf 12349284502) (lf 12349284502)) (node (lf 4362592303) (lf 693632409685573640) (lf 4362592303) (lf 4362592303)) (node (lf 57731273498665) (lf 738675006653104154) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227941) (lf 8781650099156684619868) (lf 3227941) (lf 3227941))) (node (node (lf 55528357437477) (lf 1035937877941076026) (lf 55528357437477) (lf 55528357437477)) (node (lf 15570903236) (lf 107757508788232) (lf 15570903236) (lf 15570903236)) (node (lf 9372022478413690945710) (lf 130852890460196) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3391845))) (node (node (node (lf 1597575) (lf 109964250480692) (lf 1597575) (lf 1597575)) (node (lf 97318524477583) (lf 990890333842407438) (lf 97318524477583) (lf 97318524477583)) (node (lf 16846135515) (lf 1044912086343712780) (lf 16846135515) (lf 16846135515)) (node (lf 9445854497302812360888) (lf 140752387571806) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1163404) (lf 1026943870544150552) (lf 1163404) (lf 1163404)) (node (lf 8120639541) (lf 107764152664132) (lf 8120639541) (lf 8120639541)) (node (lf 57731139018789) (lf 792711605111881742) (lf 57731139018789) (lf 57731139018789)) (node (lf 8658067521) (lf 8191345268403510935620) (lf 8658067521) (lf 8658067521))) (node (node (lf 6241361947) (lf 1135017068535447592) (lf 6241361947) (lf 6241361947)) (node (lf 1581121) (lf 882790193923571720) (lf 1581121) (lf 1581121)) (node (lf 136904835670185) (lf 7305703371390492999706) (lf 136904835670185) (lf 136904835670185)) (lf 3424567)) (node (node (lf 99517413499013) (lf 126458871218278) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436465223) (lf 129749620490248) (lf 5436465223) (lf 5436465223)) (node (lf 7315529777) (lf 8781532974780047196196) (lf 7315529777) (lf 7315529777)) (lf 3482023))) (node (node (node (lf 11074117765) (lf 1135014321366990912) (lf 11074117765) (lf 11074117765)) (node (lf 11215908654132681343016) (lf 1112510064575086618) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 139103322218715) (lf 990868890010124300) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250171) (lf 891809488611885104) (lf 16846250171) (lf 16846250171))) (node (node (lf 12147990675) (lf 6641602571436743295004) (lf 12147990675) (lf 12147990675)) (node (lf 16711622809) (lf 135805256138832) (lf 16711622809) (lf 16711622809)) (node (lf 134705812644037) (lf 8707745986390446866446) (lf 134705812644037) (lf 134705812644037)) (node (lf 1157563659344150720) (lf 1044943972181082182) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 6375596059) (lf 1008908582655574060) (lf 6375596059) (lf 6375596059)) (node (lf 1614019) (lf 999889283538255880) (lf 1614019) (lf 1614019)) (node (lf 1126030764565946594) (lf 8781532969282489057306) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3342661)) (node (node (lf 15503515811) (lf 9372081032898448162936) (lf 15503515811) (lf 15503515811)) (node (lf 22549241934) (lf 1153051255569743880) (lf 22549241934) (lf 22549241934)) (node (lf 2056439) (lf 9445804912619148918820) (lf 2056439) (lf 2056439)) (lf 3441021))) (node (node (node (lf 13355901063) (lf 138553499082876) (lf 13355901063) (lf 13355901063)) (node (lf 1466531) (lf 16577331248) (lf 1466531) (lf 1466531)) (node (lf 12913288357382577569822) (lf 8781713105571002810380) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 141304224653533) (lf 9445723854422925869104) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 2080579607) (lf 1008911880116764700) (lf 2080579607) (lf 2080579607)) (node (lf 33539064438813) (lf 1071984262045827123) (lf 33539064438813) (lf 33539064438813)) (node (lf 61029808365639) (lf 8191345238716696985614) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162383) (lf 999920069864292432) (lf 3162383) (lf 3162383))) (node (node (lf 999903581552459918) (lf 1026943872020545582) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12027664488512300269574) (lf 882802288551657480) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 138554371768492) (lf 8707854079378573721626) (lf 138554371768492) (lf 138554371768492)) (lf 3539287)) (node (node (lf 128104447402149) (lf 122057803939848) (lf 128104447402149) (lf 128104447402149)) (node (lf 121510330785989) (lf 693631313797922828) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566549) (lf 15570108476) (lf 8389566549) (lf 8389566549)) (lf 878300893853155356)))) (node (node (node (node (lf 548871) (lf 878300894926897196) (lf 548871) (lf 548871)) (node (lf 59927477723149) (lf 1112518859728715788) (lf 59927477723149) (lf 59927477723149)) (node (lf 5839167513) (lf 120955675049996) (lf 5839167513) (lf 5839167513)) (node (lf 2040055) (lf 14898937936) (lf 2040055) (lf 2040055))) (node (node (lf 11611119757) (lf 9297933715856727310360) (lf 11611119757) (lf 11611119757)) (node (lf 1466519) (lf 891809491229130800) (lf 1466519) (lf 1466519)) (node (lf 6913040483) (lf 8781388847497343172622) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099734106302) (lf 891820483728162884) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 85232590957989897477251082) (lf 900818892795314216) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228341791) (lf 882783596853706760) (lf 4228341791) (lf 4228341791)) (node (lf 7047258153) (lf 8781388854094412939290) (lf 7047258153) (lf 7047258153)) (node (lf 3424553) (lf 8781713149551467921500) (lf 3424553) (lf 3424553))) (node (node (lf 88255274414894044227608610) (lf 1026930679088971840) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 876635) (lf 1062957271447273480) (lf 876635) (lf 876635)) (node (lf 7449976881) (lf 792723699739787300) (lf 7449976881) (lf 7449976881)) (lf 3359079))) (node (node (node (lf 1335443) (lf 878307492936286266) (lf 1335443) (lf 1335443)) (node (lf 131403519221903) (lf 1112518859862933518) (lf 131403519221903) (lf 131403519221903)) (node (lf 14967070875) (lf 8117450174931155845132) (lf 14967070875) (lf 14967070875)) (node (lf 2056315) (lf 130857722298476) (lf 2056315) (lf 2056315))) (node (node (lf 1441932) (lf 6641539521041959993372) (lf 1441932) (lf 1441932)) (node (lf 3825541145) (lf 1112516664463523908) (lf 3825541145) (lf 3825541145)) (node (lf 107598678076773038304280612) (lf 8781442890692871716878) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304359002305) (lf 9445723865418042146884) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 4093878285) (lf 1135030262674980904) (lf 4093878285) (lf 4093878285)) (node (lf 8657575997) (lf 999883785980035080) (lf 8657575997) (lf 8657575997)) (node (lf 1117020816129196200) (lf 882790193923850266) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3309885)) (node (node (lf 8412526040113757855906) (lf 1035953272043389028) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6375989319) (lf 1044956066809085960) (lf 6375989319) (lf 6375989319)) (node (lf 8657707057) (lf 8781541981979301953572) (lf 8657707057) (lf 8657707057)) (lf 3252619))) (node (node (node (lf 13221798021) (lf 15034024131) (lf 13221798021) (lf 13221798021)) (node (lf 11879702697) (lf 16577232932) (lf 11879702697) (lf 11879702697)) (node (lf 123709890928797) (lf 1071933684510752780) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889492541) (lf 8707755012281399296048) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12147990681) (lf 9297933718055750565916) (lf 12147990681) (lf 12147990681)) (node (lf 11585104751533025091634) (lf 140746079264848) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 134706081079461) (lf 8117459183229922230286) (lf 134706081079461) (lf 134706081079461)) (node (lf 3178761) (lf 8191345269503022563398) (lf 3178761) (lf 3178761))) (node (node (lf 52228882882575) (lf 9298023798844391161900) (lf 52228882882575) (lf 52228882882575)) (node (lf 1613893) (lf 1153011673150554120) (lf 1613893) (lf 1613893)) (node (lf 8389501029) (lf 8191246166121964421146) (lf 8389501029) (lf 8389501029)) (lf 3260743)) (node (node (lf 8486285992611741450374) (lf 135799215603720) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698602707) (lf 639588116927201292) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 11811815472) (lf 2056403) (lf 2056403)) (lf 3408255))) (node (node (node (lf 1188972292462395396) (lf 1135032463510175844) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11363716799950966136882) (lf 13289021510) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 123710025097375) (lf 693632411967373326) (lf 123710025097375) (lf 123710025097375)) (node (lf 1153060609606975708) (lf 8781695110963702595632) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429659287) (lf 954873082634993692) (lf 14429659287) (lf 14429659287)) (node (lf 35738221977629) (lf 1071986461069115443) (lf 35738221977629) (lf 35738221977629)) (node (lf 128108608643271) (lf 9445723835731228196878) (lf 128108608643271) (lf 128108608643271)) (node (lf 3326223) (lf 1153042459476590672) (lf 3326223) (lf 3326223))) (node (node (lf 1297071879068287000) (lf 1008908583192444980) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 127008023044231) (lf 999895880608120840) (lf 127008023044231) (lf 127008023044231)) (node (lf 8523735143) (lf 8707908122574102265882) (lf 8523735143) (lf 8523735143)) (lf 3178845)) (node (node (lf 128105521160357) (lf 806222408020246540) (lf 128105521160357) (lf 128105521160357)) (node (lf 14832804037) (lf 8781343810401557757964) (lf 14832804037) (lf 14832804037)) (node (lf 7852433461) (lf 108864805060676) (lf 7852433461) (lf 7852433461)) (lf 109961632899100)))) (node (node (node (node (lf 1106053) (lf 1116999921515298860) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 1153057303689166860) (lf 130303739076749) (lf 130303739076749)) (node (lf 189124053745688) (lf 130851279847436) (lf 189124053745688) (lf 189124053745688)) (node (lf 2039929) (lf 17180917840) (lf 2039929) (lf 2039929))) (node (node (lf 9961593105863866925062) (lf 9297996766251510611992) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1368215) (lf 1044931878560006192) (lf 1368215) (lf 1368215)) (node (lf 15772475619) (lf 9530114062) (lf 15772475619) (lf 15772475619)) (node (lf 2105473) (lf 8707755023276515573828) (lf 2105473) (lf 2105473))) (node (node (lf 6862900449933387776138) (lf 1008911880922071080) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575599) (lf 1044913185854963720) (lf 12953575599) (lf 12953575599)) (node (lf 128108608659657) (lf 10335420442) (lf 128108608659657) (lf 128108608659657)) (node (lf 3457327) (lf 8781695136252470034526) (lf 3457327) (lf 3457327))) (node (node (lf 125905424130211) (lf 1117015865776078912) (lf 125905424130211) (lf 125905424130211)) (node (lf 1925327) (lf 990900775847247880) (lf 1925327) (lf 1925327)) (node (lf 8657952849) (lf 8781442902787499622436) (lf 8657952849) (lf 8657952849)) (lf 3178861))) (node (node (node (lf 1089541) (lf 1144021520219095098) (lf 1089541) (lf 1089541)) (node (lf 1071961176731410598) (lf 1112479278249050138) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1810525) (lf 8781532961585907662860) (lf 1810525) (lf 1810525)) (node (lf 8523833403) (lf 1062946276330930224) (lf 8523833403) (lf 8523833403))) (node (node (lf 1269907) (lf 1008893188418813980) (lf 1269907) (lf 1269907)) (node (lf 12416622761) (lf 990900781685899334) (lf 12416622761) (lf 12416622761)) (node (lf 128108474425541) (lf 1044913185855340558) (lf 128108474425541) (lf 128108474425541)) (node (lf 141304224751841) (lf 8707908145663846449220) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 10537361549) (lf 9150620980841263448104) (lf 10537361549) (lf 10537361549)) (node (lf 141300197695665) (lf 1153006175592333320) (lf 141300197695665) (lf 141300197695665)) (node (lf 8255283307) (lf 1062934181703024666) (lf 8255283307) (lf 8255283307)) (lf 3440961)) (node (node (lf 8412526040113757855876) (lf 1117015867118256212) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6375989263) (lf 1044957166320730120) (lf 6375989263) (lf 6375989263)) (node (lf 13577380158383141290032) (lf 1071946878650286116) (lf 13577380158383141290032) (lf 13577380158383141290032)) (lf 3449251))) (node (node (node (lf 2617319431) (lf 136352864755832) (lf 2617319431) (lf 2617319431)) (node (lf 12953460909) (lf 891811143516471332) (lf 12953460909) (lf 12953460909)) (node (lf 1008927827197329564) (lf 8707854071681992327180) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 114852675792889672658419804) (lf 999895880608383024) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14295670937) (lf 1008905283046899740) (lf 14295670937) (lf 14295670937)) (node (lf 137451504287898) (lf 1112516666074136668) (lf 137451504287898) (lf 137451504287898)) (node (lf 9003074085041039229092) (lf 8781541969884674048014) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293449) (lf 8560289158177139441734) (lf 3293449) (lf 3293449))) (node (node (lf 105014032031887) (lf 1026930677746794540) (lf 105014032031887) (lf 105014032031887)) (node (lf 1459221259480481796) (lf 13288128520) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104127639781) (lf 990876586591518746) (lf 139104127639781) (lf 139104127639781)) (lf 3260747)) (node (node (lf 57727112241161) (lf 1466376) (lf 57727112241161) (lf 57727112241161)) (node (lf 1744981) (lf 8117206980551277395980) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 129754184122416) (lf 1728691) (lf 1728691)) (lf 878287699444989976))) (node (node (node (lf 122891) (lf 1144040762276560998) (lf 122891) (lf 122891)) (node (lf 16443187381) (lf 2023504) (lf 16443187381) (lf 16443187381)) (node (lf 140202699612319) (lf 8781343811501069385742) (lf 140202699612319) (lf 140202699612319)) (node (lf 2089087) (lf 1062957271447273532) (lf 2089087) (lf 2089087))) (node (node (lf 14429708439) (lf 1135017067730141212) (lf 14429708439) (lf 14429708439)) (node (lf 68723839311901) (lf 792710503452475400) (lf 68723839311901) (lf 68723839311901)) (node (lf 131407143526599) (lf 8781695092272004923406) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277083) (lf 1153043558988234832) (lf 3277083) (lf 3277083))) (node (node (lf 158333969596440) (lf 123158725558324) (lf 158333969596440) (lf 158333969596440)) (node (lf 8486466154191170060422) (lf 107756703416328) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826438291503) (lf 11006345252) (lf 69826438291503) (lf 69826438291503)) (lf 3293533)) (node (node (lf 1044931881915957412) (lf 1112479277309526028) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1761367) (lf 7305649320498383061004) (lf 1761367) (lf 1761367)) (node (lf 16712114357) (lf 127556503011396) (lf 16712114357) (lf 16712114357)) (lf 1144021518205829148)))) (node (node (node (node (lf 1597573) (lf 109964250431534) (lf 1597573) (lf 1597573)) (node (lf 129753983254668) (lf 738668412200583182) (lf 129753983254668) (lf 129753983254668)) (node (lf 6241869851) (lf 8707655913298387664908) (lf 6241869851) (lf 6241869851)) (node (lf 141303956283577) (lf 130856648556636) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 11745353871) (lf 1008922874964770840) (lf 11745353871) (lf 11745353871)) (node (lf 1515577) (lf 108856349261875) (lf 1515577) (lf 1515577)) (node (lf 1876069) (lf 129751902421006) (lf 1876069) (lf 1876069)) (node (lf 70927023808577) (lf 999906875724660804) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8043618172539877081226) (lf 123158725460008) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325087) (lf 738675003700232200) (lf 12819325087) (lf 12819325087)) (node (lf 128108608430249) (lf 129752707727386) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473717) (lf 8781713156148537688168) (lf 3473717) (lf 3473717))) (node (node (lf 99517413531813) (lf 9372062987713613070400) (lf 99517413531813) (lf 99517413531813)) (node (lf 1925339) (lf 1153030364848504840) (lf 1925339) (lf 1925339)) (node (lf 7315726417) (lf 882795692287361060) (lf 7315726417) (lf 7315726417)) (lf 3285391))) (node (node (node (lf 2483134469) (lf 123158390112320) (lf 2483134469) (lf 2483134469)) (node (lf 4362477615) (lf 891811142845382682) (lf 4362477615) (lf 4362477615)) (node (lf 1567320846287716380) (lf 8560181039900245147660) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16980598971) (lf 8191237171017337569328) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161240211) (lf 900812294920142876) (lf 14161240211) (lf 14161240211)) (node (lf 12953526425) (lf 1112516664597741638) (lf 12953526425) (lf 12953526425)) (node (lf 125909316706469) (lf 882783597659455502) (lf 125909316706469) (lf 125909316706469)) (node (lf 1157564759124410592) (lf 9445795923012080205892) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 120956816408716) (lf 1008905284120641580) (lf 120956816408716) (lf 120956816408716)) (node (lf 1153027620231119024) (lf 882795691481792520) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906726115) (lf 8117450182627737239578) (lf 15906726115) (lf 15906726115)) (lf 3195205)) (node (node (lf 6912598055) (lf 1135043460572610680) (lf 6912598055) (lf 6912598055)) (node (lf 13893165199) (lf 1062977062656868360) (lf 13893165199) (lf 13893165199)) (node (lf 2056437) (lf 8707863092075386617892) (lf 2056437) (lf 2056437)) (lf 3219847))) (node (node (node (lf 4764852231) (lf 1135023667417153620) (lf 4764852231) (lf 4764852231)) (node (lf 483379) (lf 1112510065246175268) (lf 483379) (lf 483379)) (node (lf 1826911) (lf 8781650055176219508748) (lf 1826911) (lf 1826911)) (node (lf 141304224768221) (lf 8191345257408394657840) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 954862087519273106) (lf 9297996768450533867548) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 68723839311931) (lf 1112519964609069148) (lf 68723839311931) (lf 68723839311931)) (node (lf 9003074085041038983332) (lf 1044913185855504398) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244301) (lf 8781695123058330501190) (lf 3244301) (lf 3244301))) (node (node (lf 122608365592719) (lf 1117015864433901612) (lf 122608365592719) (lf 122608365592719)) (node (lf 8412670170696942895236) (lf 15570108424) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 138554371817700) (lf 1071941381092147226) (lf 138554371817700) (lf 138554371817700)) (lf 3244369)) (node (node (lf 57727112224777) (lf 5369126920) (lf 57727112224777) (lf 57727112224777)) (node (lf 6241820741) (lf 8781289767206029213708) (lf 6241820741) (lf 6241820741)) (node (lf 8121131109) (lf 13288128572) (lf 8121131109) (lf 8121131109)) (lf 878288799225069596))) (node (node (node (lf 1269899) (lf 900805697581842456) (lf 1269899) (lf 1269899)) (node (lf 93696104730989123072213014) (lf 15570231400) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9371954918371161129118) (lf 738668408241160206) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358985967) (lf 1062958370958917692) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1677910025) (lf 1117015863360159772) (lf 1677910025) (lf 1677910025)) (node (lf 68723570745373) (lf 1044912086343319560) (lf 68723570745373) (lf 68723570745373)) (node (lf 9076843046387410583718) (lf 6493992588950267789338) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244321) (lf 1153051255569743952) (lf 3244321) (lf 3244321))) (node (node (lf 1017911383462019235) (lf 1144037462735044660) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 13490503876) (lf 127550328635400) (lf 13490503876) (lf 13490503876)) (node (lf 1144045712696983726) (lf 120957285662756) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3244383)) (node (node (lf 1417261) (lf 891811141905858572) (lf 1417261) (lf 1417261)) (node (lf 122609976631447) (lf 8707601870102859120652) (lf 122609976631447) (lf 122609976631447)) (node (lf 16443547861) (lf 13288210502) (lf 16443547861) (lf 16443547861)) (lf 878297596123529256))))) (node (node (node (node (node (lf 548869) (lf 1135014319756378152) (lf 548869) (lf 548869)) (node (lf 33538124849165) (lf 1044933529236733964) (lf 33538124849165) (lf 33538124849165)) (node (lf 1108003719927611542) (lf 107761535320076) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1040503) (lf 130855172161606) (lf 1040503) (lf 1040503))) (node (node (lf 9887652997285959254020) (lf 900812294651707416) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 2023609) (lf 882803945067020336) (lf 2023609) (lf 2023609)) (node (lf 140752589668572) (lf 8191093037137563779086) (lf 140752589668572) (lf 140752589668572)) (node (lf 140204578824415) (lf 1062971565098647612) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1269787) (lf 7084324435803647606824) (lf 1269787) (lf 1269787)) (node (lf 4362592287) (lf 738668406630367240) (lf 4362592287) (lf 4362592287)) (node (lf 8121032807) (lf 8117306067439661121562) (lf 8121032807) (lf 8121032807)) (node (lf 3309861) (lf 8707908158857985982556) (lf 3309861) (lf 3309861))) (node (node (lf 55528894308389) (lf 1135030263882940474) (lf 55528894308389) (lf 55528894308389)) (node (lf 745551) (lf 990899676335603720) (lf 745551) (lf 745551)) (node (lf 7449976937) (lf 140748495257636) (lf 7449976937) (lf 7449976937)) (lf 3424613))) (node (node (node (lf 1204363) (lf 1116999922052169780) (lf 1204363) (lf 1204363)) (node (lf 131403519221927) (lf 1112510063769780238) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832853147) (lf 1062926485121630220) (lf 14832853147) (lf 14832853147)) (node (lf 1153058410315284664) (lf 129757942218856) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11812323468) (lf 1117015863091724312) (lf 11812323468) (lf 11812323468)) (node (lf 4362543145) (lf 135802840023108) (lf 4362543145) (lf 4362543145)) (node (lf 64328745918533) (lf 8117360104038119899150) (lf 64328745918533) (lf 64328745918533)) (node (lf 8658034753) (lf 8560280149878373056580) (lf 8658034753) (lf 8658034753))) (node (node (lf 33537051025421) (lf 1008922876038512680) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362592317) (lf 891797393312530440) (lf 4362592317) (lf 4362592317)) (node (lf 1117020816129425608) (lf 792718202181648410) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3473719)) (node (node (lf 125906229502117) (lf 136354475868280) (lf 125906229502117) (lf 125906229502117)) (node (lf 6376005711) (lf 130849266335752) (lf 6376005711) (lf 6376005711)) (node (lf 8657903697) (lf 8117459195324550135844) (lf 8657903697) (lf 8657903697)) (lf 3539313))) (node (node (node (lf 13221601413) (lf 1144021520621748288) (lf 13221601413) (lf 13221601413)) (node (lf 97318524526761) (lf 1062947928685772826) (lf 97318524526761) (lf 97318524526761)) (node (lf 139103053766869) (lf 999876089399083020) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846119099) (lf 8117459201921619902512) (lf 16846119099) (lf 16846119099))) (node (node (lf 14295474323) (lf 6862963500321660567580) (lf 14295474323) (lf 14295474323)) (node (lf 9150449853405299277976) (lf 135805658841168) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 134705812644005) (lf 8781532962685419290638) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195139) (lf 1062958370958999622) (lf 3195139) (lf 3195139))) (node (node (lf 2080563215) (lf 9297996777246626889772) (lf 2080563215) (lf 2080563215)) (node (lf 1630403) (lf 1044925280483049480) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 9445615755937240875034) (lf 1941613) (lf 1941613)) (lf 3162439)) (node (node (lf 11745419399) (lf 98415686025224) (lf 11745419399) (lf 11745419399)) (node (lf 5839167571) (lf 1153052355081388040) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 11811651632) (lf 2023651) (lf 2023651)) (lf 3539325))) (node (node (node (lf 13356032135) (lf 139653010145291) (lf 13356032135) (lf 13356032135)) (node (lf 1466515) (lf 1466428) (lf 1466515) (lf 1466515)) (node (lf 123710025195735) (lf 9445795892225754628108) (lf 123710025195735) (lf 123710025195735)) (node (lf 139104664527069) (lf 8560289146082511536176) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10268893331) (lf 8412580074508629049372) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860077) (lf 1071984262649856104) (lf 68723570860077) (lf 68723570860077)) (node (lf 61029808136231) (lf 8560280120191559106574) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211535) (lf 1044956066809086032) (lf 3211535) (lf 3211535))) (node (node (lf 999903581552427150) (lf 1117015864568119342) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12027736546106338197510) (lf 891809487940616200) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 8781641055673546145818) (lf 1957999) (lf 1957999)) (lf 3211609)) (node (node (lf 128104984289447) (lf 130849266098184) (lf 128104984289447) (lf 128104984289447)) (node (lf 14832804051) (lf 8117261023746805940236) (lf 14832804051) (lf 14832804051)) (node (lf 8389566517) (lf 15838576700) (lf 8389566517) (lf 8389566517)) (lf 878304192388087836)))) (node (node (node (node (lf 286739) (lf 878304193461829676) (lf 286739) (lf 286739)) (node (lf 97318390243469) (lf 1071955127001006092) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120885273) (lf 122055186694156) (lf 8120885273) (lf 8120885273)) (node (lf 2089207) (lf 15570108496) (lf 2089207) (lf 2089207))) (node (node (lf 774704907278172292) (lf 1008901984243531800) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1564839) (lf 1112497971423395888) (lf 1564839) (lf 1564839)) (node (lf 15504023779) (lf 9445471634152094990350) (lf 15504023779) (lf 15504023779)) (node (lf 9445881521099733975230) (lf 8117459212916736180292) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 85232590957988797898440714) (lf 7084387486198430908456) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8523341883) (lf 78070694395912) (lf 8523341883) (lf 8523341883)) (node (lf 66527500738601) (lf 10335256602) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457321) (lf 9445795936206219739228) (lf 3457321) (lf 3457321))) (node (node (lf 88255274378863047984037892) (lf 1117002671636545600) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175328519692063621130) (lf 1071964470836232200) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8657952873) (lf 8117360116132747804708) (lf 8657952873) (lf 8657952873)) (lf 3408231))) (node (node (node (lf 1597587) (lf 109964250529850) (lf 1597587) (lf 1597587)) (node (lf 131403384938639) (lf 1071955127135223822) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569883) (lf 8191237151226128269324) (lf 14698569883) (lf 14698569883)) (node (lf 8523849851) (lf 140753327095916) (lf 8523849851) (lf 8523849851))) (node (node (lf 1204243) (lf 6862900449926877265948) (lf 1204243) (lf 1204243)) (node (lf 8120639529) (lf 1112519962998456388) (lf 8120639529) (lf 8120639529)) (node (lf 107598382910851810972958756) (lf 882783596854083598) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 141304358969569) (lf 8560289157077627813956) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 6241361933) (lf 1144037461929738280) (lf 6241361933) (lf 6241361933)) (node (lf 8657575985) (lf 1044919782924828680) (lf 8657575985) (lf 8657575985)) (node (lf 1117020815994978472) (lf 891797393312808986) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3350935)) (node (node (lf 8412490009117514285188) (lf 1117018065336205412) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7449731143) (lf 1062970465587003400) (lf 7449731143) (lf 7449731143)) (node (lf 13577380159482921549904) (lf 9445624768634053771300) (lf 13577380159482921549904) (lf 13577380159482921549904)) (lf 3375481))) (node (node (node (lf 1105927) (lf 125357748936804) (lf 1105927) (lf 1105927)) (node (lf 12953460911) (lf 1112485875990003748) (lf 12953460911) (lf 12953460911)) (node (lf 139103322218653) (lf 1152998479011381260) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889361469) (lf 8781541988576371720240) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 14295474329) (lf 1008901984511967260) (lf 14295474329) (lf 14295474329)) (node (lf 104466155454618) (lf 140754065293392) (lf 104466155454618) (lf 104466155454618)) (node (lf 130307497435301) (lf 8191246159524894654478) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211529) (lf 8560280150977884684358) (lf 3211529) (lf 3211529))) (node (node (lf 52231030431759) (lf 954873083708735532) (lf 52231030431759) (lf 52231030431759)) (node (lf 55531042021381) (lf 11811553288) (lf 55531042021381) (lf 55531042021381)) (node (lf 7315693613) (lf 8560181047596826542106) (lf 7315693613) (lf 7315693613)) (lf 3342663)) (node (node (lf 1384489) (lf 98416625664008) (lf 1384489) (lf 1384489)) (node (lf 14430134419) (lf 7231763265011608305676) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 120958090969136) (lf 2056371) (lf 2056371)) (lf 3441023))) (node (node (node (lf 1188972293469052934) (lf 1144039662764933220) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11363716797751741530148) (lf 655411) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 140202833862815) (lf 693632413309550606) (lf 140202833862815) (lf 140202833862815)) (node (lf 1153060609606910172) (lf 8781713125362212110384) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10671546515) (lf 123158725361692) (lf 10671546515) (lf 10671546515)) (node (lf 68723839311925) (lf 1153057310265835630) (lf 68723839311925) (lf 68723839311925)) (node (lf 131407277777095) (lf 8560289127390813863950) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391763) (lf 1044957166320730192) (lf 3391763) (lf 3391763))) (node (node (lf 158331687895064) (lf 9297996781644673400884) (lf 158331687895064) (lf 158331687895064)) (node (lf 8486466157489772093634) (lf 1044931877552914440) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449927727) (lf 8781695098869074690074) (lf 7449927727) (lf 7449927727)) (lf 3195229)) (node (node (lf 128105521225897) (lf 806229005090111500) (lf 128105521225897) (lf 128105521225897)) (node (lf 16443482325) (lf 90169349013516) (lf 16443482325) (lf 16443482325)) (node (lf 16980582645) (lf 13153992772) (lf 16980582645) (lf 16980582645)) (lf 109964250284060)))) (node (node (node (node (lf 1138821) (lf 1135014320024813612) (lf 1138821) (lf 1138821)) (node (lf 96768634421388) (lf 693632411363393550) (lf 96768634421388) (lf 96768634421388)) (node (lf 189124053729304) (lf 140746884644876) (lf 189124053729304) (lf 189124053729304)) (node (lf 8658034793) (lf 122060555403356) (lf 8658034793) (lf 8658034793))) (node (node (lf 9961593105864873598986) (lf 1008911879848329240) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 2023591) (lf 1112516663121346608) (lf 2023591) (lf 2023591)) (node (lf 15504007331) (lf 120955809267726) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841401) (lf 8781541999571487998020) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8043492070650799079562) (lf 9298023796645367906344) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575583) (lf 1062927584632881160) (lf 12953575583) (lf 12953575583)) (node (lf 128108608659625) (lf 120956614574106) (lf 128108608659625) (lf 128108608659625)) (node (lf 3309873) (lf 9445777922907221852254) (lf 3309873) (lf 3309873))) (node (node (lf 99517413499043) (lf 1135030264285593664) (lf 99517413499043) (lf 99517413499043)) (node (lf 1695883) (lf 999907975236206600) (lf 1695883) (lf 1695883)) (node (lf 8657952817) (lf 882795691481989156) (lf 8657952817) (lf 8657952817)) (lf 3195245))) (node (node (node (lf 872488965) (lf 109964250579008) (lf 872488965) (lf 872488965)) (node (lf 1071953480082833550) (lf 12013748250) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 68725718556701) (lf 9445615748240659480588) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114833147) (lf 7305793455477668479024) (lf 17114833147) (lf 17114833147))) (node (node (lf 1728659) (lf 8412426952121298173980) (lf 1728659) (lf 1728659)) (node (lf 12416622745) (lf 1112510067527876678) (lf 12416622745) (lf 12416622745)) (node (lf 128108474425509) (lf 1062927584633257998) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304224751809) (lf 8781695121958818873412) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 14832345243) (lf 6862999537914772619308) (lf 14832345243) (lf 14832345243)) (node (lf 106115624272048) (lf 11006148616) (lf 106115624272048) (lf 106115624272048)) (node (lf 8255299691) (lf 1071941381091983386) (lf 8255299691) (lf 8255299691)) (lf 3522881)) (node (node (lf 1368103) (lf 1026943874704900182) (lf 1368103) (lf 1368103)) (node (lf 7449731087) (lf 1062971565098647560) (lf 7449731087) (lf 7449731087)) (node (lf 958563) (lf 8191345250811324891172) (lf 958563) (lf 958563)) (lf 3473785))) (node (node (node (lf 4764803079) (lf 136352865214584) (lf 4764803079) (lf 4764803079)) (node (lf 12953460905) (lf 1112497970618089508) (lf 12953460905) (lf 12953460905)) (node (lf 1135030266232520860) (lf 8781641047976964751372) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658419772) (lf 1044931877553176624) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14295670941) (lf 9297969746852769595420) (lf 14295670941) (lf 14295670941)) (node (lf 35738222026805) (lf 1062970470351863900) (lf 35738222026805) (lf 35738222026805)) (node (lf 8707908163813707907236) (lf 9445624756539425865742) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326217) (lf 8707863110767084290118) (lf 3326217) (lf 3326217))) (node (node (lf 122606218076303) (lf 1117002670294368300) (lf 122606218076303) (lf 122606218076303)) (node (lf 125908377215173) (lf 655368) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307900350637) (lf 999883785980477466) (lf 130307900350637) (lf 130307900350637)) (lf 3342667)) (node (node (lf 26940786647049) (lf 135801497583624) (lf 26940786647049) (lf 26940786647049)) (node (lf 6241820755) (lf 8190993956846249820172) (lf 6241820755) (lf 6241820755)) (node (lf 9224480056518695862450) (lf 130853695766576) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 878296495538143256))) (node (node (node (lf 221195) (lf 1135043458626453624) (lf 221195) (lf 221195)) (node (lf 16443154597) (lf 14765416540) (lf 16443154597) (lf 16443154597)) (node (lf 140202699579551) (lf 9445426598155821203470) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023726687) (lf 1071964470836232252) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 14429642887) (lf 1008922875233206300) (lf 14429642887) (lf 14429642887)) (node (lf 33538661785629) (lf 76969840574472) (lf 33538661785629) (lf 33538661785629)) (node (lf 131407143297191) (lf 8781713106670514438158) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522847) (lf 1062977062656868432) (lf 3522847) (lf 3522847))) (node (node (lf 11208532131) (lf 1035937877538422836) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 108856349261832) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411994799) (lf 107763145932836) (lf 131407411994799) (lf 131407411994799)) (lf 3342685)) (node (node (lf 1044936279962468516) (lf 12013633548) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6376054855) (lf 738667310071709708) (lf 6376054855) (lf 6376054855)) (node (lf 16980549861) (lf 129755526299716) (lf 16980549861) (lf 16980549861)) (lf 878296495940796446)))) (node (node (node (node (lf 1138823) (lf 123158389964846) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 12013649934) (lf 1433647) (lf 1433647)) (node (lf 6376087579) (lf 8781442889593360089100) (lf 6376087579) (lf 6376087579)) (node (lf 136905641238713) (lf 127558247841886) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13892837519) (lf 9298113859841822457880) (lf 13892837519) (lf 13892837519)) (node (lf 4362543157) (lf 108859637678140) (lf 4362543157) (lf 4362543157)) (node (lf 59930162520133) (lf 130851414065166) (lf 59930162520133) (lf 59930162520133)) (node (lf 8658083905) (lf 1062957271447371844) (lf 8658083905) (lf 8658083905))) (node (node (lf 1286173) (lf 1026930677478359080) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 10334978056) (lf 17114325179) (lf 17114325179)) (node (lf 136904835899593) (lf 130852219371546) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522869) (lf 9445795942803289505896) (lf 3522869) (lf 3522869))) (node (node (lf 125905692598437) (lf 9372081002112122585152) (lf 125905692598437) (lf 125905692598437)) (node (lf 1794187) (lf 120952453726216) (lf 1794187) (lf 1794187)) (node (lf 7315726385) (lf 8117450188125295378468) (lf 7315726385) (lf 7315726385)) (lf 3375473))) (node (node (node (lf 4630618117) (lf 1026927930309902400) (lf 4630618117) (lf 4630618117)) (node (lf 3288703017) (lf 1112497969947000858) (lf 3288703017) (lf 3288703017)) (node (lf 12839492372788973043740) (lf 8707754992490189996044) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114816747) (lf 8560172052492199690288) (lf 17114816747) (lf 17114816747))) (node (node (lf 10537345171) (lf 1008898685977034780) (lf 10537345171) (lf 10537345171)) (node (lf 16711688377) (lf 1112518863621029958) (lf 16711688377) (lf 16711688377)) (node (lf 134706081112293) (lf 8117450176030667472910) (lf 134706081112293) (lf 134706081112293)) (node (lf 1157564759124410560) (lf 9445804930211334963268) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 1302559) (lf 9297969755648862617644) (lf 1302559) (lf 1302559)) (node (lf 140750441873584) (lf 891802890870751240) (lf 140750441873584) (lf 140750441873584)) (node (lf 16846266603) (lf 8191237158922709663770) (lf 16846266603) (lf 16846266603)) (lf 3227973)) (node (node (lf 11745435815) (lf 1144050659827368056) (lf 11745435815) (lf 11745435815)) (node (lf 16040845519) (lf 1071984262045827080) (lf 16040845519) (lf 16040845519)) (node (lf 2007267) (lf 8781650068370359042084) (lf 2007267) (lf 2007267)) (lf 3375485))) (node (node (node (lf 10134610055) (lf 123159664312331) (lf 10134610055) (lf 10134610055)) (node (lf 417811) (lf 999897534573559844) (lf 417811) (lf 417811)) (node (lf 52232909938719) (lf 8707908114877520871436) (lf 52232909938719) (lf 52232909938719)) (node (lf 139105067180253) (lf 8560280138883256778800) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 954862087250788484) (lf 900825489059872796) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 33539064504365) (lf 1153042462899437660) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892455) (lf 1062927584633421838) (lf 1892455) (lf 1892455)) (node (lf 3260685) (lf 9445777909713082318918) (lf 3260685) (lf 3260685))) (node (node (lf 855771350710796430) (lf 1135030262943416364) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1026937276495052932) (lf 15838576648) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307833233580) (lf 1153006175592775706) (lf 130307833233580) (lf 130307833233580)) (lf 3260753)) (node (node (lf 57727649128457) (lf 7986610184) (lf 57727649128457) (lf 57727649128457)) (node (lf 7852499029) (lf 84671790792716) (lf 7852499029) (lf 7852499029)) (node (lf 8121131093) (lf 655420) (lf 8121131093) (lf 8121131093)) (lf 878294296783290396))) (node (node (node (lf 1155085) (lf 1008892088638734360) (lf 1155085) (lf 1155085)) (node (lf 1515699) (lf 15839158380) (lf 1515699) (lf 1515699)) (node (lf 9371950412022486253726) (lf 7231862345302922264590) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358985951) (lf 1071965570347876412) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 3825410057) (lf 1144037461124431900) (lf 3825410057) (lf 3825410057)) (node (lf 95509714830349899919622172) (lf 1062926485121237000) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9076870067985174806694) (lf 738675005310926874) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277089) (lf 1153052355081388112) (lf 3277089) (lf 3277089))) (node (node (lf 1351717) (lf 1008911882130030650) (lf 1351717) (lf 1351717)) (node (lf 127556839325892) (lf 129749620326408) (lf 127556839325892) (lf 127556839325892)) (node (lf 1076488969238724782) (lf 122056797306916) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3277151)) (node (node (lf 33538393350181) (lf 1112497969007476748) (lf 33538393350181) (lf 33538393350181)) (node (lf 118211661586583) (lf 8781388846397831544844) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 120959567364166) (lf 16443547829) (lf 16443547829)) (lf 878307491728326696))))))
set_option maxRecDepth 524288 in
private def p31120 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x308e6119075074a41da611cfff08420e8c240904918460e941d78e12a0ef38542d18e10a0eb41d476385ad1dc541d62d185a51d95308e6118ec707523b82611c58d0b4a3b225f0cd3117c204946114d31824204bc698507383be01ba838c6cf0db71ef436d506f833e07d2836c32f1bd541ae1a483a0a0d30d14026835a9ff701f47fd47738ee61e743a050678c820b3a832c6830462160282dc31720b6059a831c6db0f7a1b3c830c10100d52f9e096812302622f9a82fc5cb0a8613f42c2505d870e193c21e42d384c60b4a82dc285066d4166326865319d9415e2eb902306960e823c8c7b50f2141561e485d68f531ea42dc4ff99ff223aa829c043026a02d40705051824604c46aa504f823e048c0988ffb1aa9413601181aea097048c5f250498d0211f423c815b0c26101a823c3ad1c1941163ce86d2a08700fc25086c8a0830404037503f828a40f6080816ea07710ec038d0030eb501be038800100dd40e61ee8fb6a06f3ccc15e8291066d40b61a2902d08a540d61f583e5204540be1a2902ea06703a479950318dbe40140ba502f80960d7a816c3eb07ca40927dec6131f7940ae36086bd057e0cda814c73d0df50b4613182d08de31bc43dd86f8a04f1cbc3805025a0460e827ddc6131f75408e2a185410bad40861958170a03f0acc19b501d8362406e138829aa0333b6476483b31d853b661d483a71db1405e07c80daa02b1a042c050138bde19c2808c63d05a1403e1a585d6a01b04040ba500b847602a2804c2bd066d1b8e39786e28f2b0eac649438b87160e1c0908794880f1a04210813b090211542038478a00f19f42c050058f3a1bfa801c7bd0edd101e1f38406a003184c2034fff847602b223ec4210d02120423e4ffd868a011c264835a8ce701f405a86729ff702d421681169ff302344a64ff7806e020a7fac6130c1e11fa7f9c6130c1e11e22e9c28b0ba613ea30fc61f0bad3f0e01b806c8deb1e7437a479b846616123cac7950f361eec3c086f10dc23f0a7f8c26704ca00ca7f7c4ef06f20dca38bc7810e2d3fb63b18777078a0e1c21d4feb804e00640474fe980960fb41ac4fe783763c927f2c7810f353f8e026835c9fc30b040824f9381e21012347c60f063e3e4a167c60f0d1d09e61318279059e01240cb80b500653f7e31786070d3215c433c4fcf84c63f3a7eec06b0dcb1b943dd86cc8eaf1d5c1c74fdb8e7a1d6a7ecc03f1faf020c7eac3c51fa71b8c39787629fa30ae406c4fcf863a0b3a313c60d0c4d149630685248da31eb436847978f7a1e5a7a4c60d1e913f3603c80a88e671ccc1364fcb858a3d227e4c2850502057a3e4c7cb0f913f1e03c807b01513f1620f814b02153f0e040800302153f06373873d8f7a1cf27dfcf3d0db13ede1a08f71807e3edc04045258a4a3dc27dec0f51f770f242034fb98682020c7dbc3531f6b1b8c39787449f671d2c3d686e88f8f1de43dd87588e6f1cdc39c87c69f63070427e4faf8966175a0b2c16504d93e4630682c31f213eb63068f909f5717343364721864215fa38fc1e104fa1c8438446cb8d961c7a136c25b04d93ea630786370d151c3e3d2870e8e6b1cd43d9c7b50f653e9e2fb866c82cb1c6c3d8416182c20a440b24fa582de3e8e36d8fa18f7a1bea7cfc5fb0cd93e762fd8f8e9f371b2c39b433d86320cf27cccd630242314a7cbc60d0bea0ae43124f95891e13f2399c7330e371f0c38d4f938c861a3a386c7b50e191e363e5878c9f2317bc31247a38f4a1e8a7c7c6370cd93e36131860f0c86175a7c5c26104f10b3612e82cc8d1b1e343e58708847318dc3464237846e0a3c11c41cd82ee0732339c427022d19be33985bd0cdd3e2645d890b05c2243a7c3c2630c7a0b527b6c60d0be23db27c2c5f70ce2172c26a4f8384c60b3a7c0c5f90ce13dae13e87210e6113763068f6a89af18440e2849709f50cfe26b85bf09b90cee19f8281067507de1608105052a07da7bfc281051e07da7bec5fd09a53dee16081f89ef30cd4199829a8f331e6439fc7ad0e7d18ae15f862a8ecf1cf43de87669eef011c1ad4f75844609f438987b50e490dce1a383729ee718347b8c2c30c551c562de85cd07e519ee30383110cf6088c3e887a50e293dbe16081fb81da04120fac1f5050607ea7b6c2c30c51227644e88a69ed70b143144929925624a42058926913b2284205889c9ed3072424784fa9ecf17c43114f6581ea11dc19184050b9a1a3a364c0830dba1b2439f83549ec70acc19c4f618dbe3d7e3ce87729ebb0d0425483549eb70d04254804106a93d6629d8f590062006c0be84fd099e15ec1af855d0c8217e41e585d69eb307140e1857e9eaf00e40ee806c9eab14ec1d047078f021c1a7a9c4290bad3d4621683a08e0b00f4382808380e6020a7a7c0411e9b075c7a5c05700d93d262f78626812b01d404a4f478f861ea23a3c7bb0e8d3d1638187bd0d9d1c863e587209e87017404a40cb864618dc0654f418db23cfe3dd86e49e7b1eec3784f3b8de61ef43734705831e1b743d687048197183c23786ab0d1d02fe05f80cb00653ce61df85829e6f18440e0829a9e6b0f0c05041a3832a068c0194f33857a0412798c60f0af23cbe0e484fe926b140c28689349e5b140c24684ac9e5703b420241ef83de079c14d4f2980ca0dda793c29f05ae0cc2792c48d09d1) (ReplayFast.packedGroup 6 0x445a89bc3dd0f5944d606c860101b544ce01f8201094a020c898cfb506a944be29f853d0bad44b606c80db0c023e2a895c26b043e137c2bf51298c9610e2893c3f706c91d5e3718756a0f71b74368907aa24b411c2eb853f0741444603d83c30a76130c8885123898240e2890c49d06a9447e1a283a0a23b1744202511b839e01b288cc53b1fdd43ee1da90faa22f0ae43135115816e0f4a889c02d035d3ece2679068831709ac7d98f4281c7062c13480dd81c6006406e5111896e4402887cff720e23f0a886c00b0e09442e0fe855ea21300dc0ee90d5213a3f0a2aac4b909960d5c82384590aaa0e82883c42f0bad44168388082a2071e3c3aa84aca2031574835c6670cbe411c83585d6a1ff0c6c3c250fd8a7608442af50fb8296024a2dcc4cf207114e62dc853892370fdc48d50f98cc2175a87bc6650ab943d637386db010943ce325855ca1e31b6404350ef809a133c1af50ed89be09aa875c6c50d8618dc3494faf897e3eba874c48f09f5439e354866ca1cb0e542af50e387921012870c1cf01ae06b286fc53b0abd437620e810ea1b7106c21d50d98dc6020286bc7470e7543562528354a1a706141aa50d18986157a867c4630efe1d32866c5f90cd9432e3a386cca19313042af50c780761cfc85450c58086038223cc68108f1430e07780f30065430679f8092a17f1bd43758092a17b192c2a950bb89de0dba7a8c3bf1ea142e62fe84d4a16f42741aa50b581b617fc0d390b3856e3e2a858c6cd0e8e0d9225bc179096d42be1ab80de8ed71dac3c750ad8a1a01b2855c1b9044142a61ee8352a14f05dc01950a5883a04323e9c3e90bad1cae39587d2a1470e3421e50a1897a13442eb50998be2144c24784d4a0cb1bbc3e744e389c609aa82fc05100d5417605a8116a08700dc040503980960fb41af5019807e0d4a808c3f70f81401e1bc90849fdf0eec277857e9fcf01440494fc587760dc225bc4b709d6126a13ec7a304f93ede02880949ee30ef403180a09eb302d406d4f278c860c7c1684f25829619e476cc00901251f2e27783728f87018c39c47c180ba0d923dec0510db23cfc04a47bb87263d62203c3bf080d1ed62e2905e8f5b01cc7b847ab80e640e23d4c34120851e960398fb68d930d04364479d878641923c9c13120b91e262a190068cf301dc7e246098c123f9a30cc6091e4913a630484e886a70d041a9435186820d421aac34106a90fe630583f88c0f181430c43678c0e19e2088c0770221043e03b810e821b01dc086436386860d8a135c34306cd042e03b810a812f01d404b425b84b609aa137c25b04dd024e03a809286cb0d0c1b2478786063c9a040c073010102160398084810f01cc043478584c640423c0d019074a3b6239cc3bb1fdd11f61df847c8e571ce439546f78e721bda2dcc7b50b711bbe3da86ee8e5f1ed43c346ed8e5e1bb2392c7bd0e49004e3de80128e071ef438147798f4a1e223b5c7c30f5102c63e180b08ed31f0c3e047558f861e12388c7cb0e211cb63c0872c8ea71e743b547518f5a1da23a5c7ad0e951c8e3dd87228e4f1eec3bc45b98f5616e229cc7930a710e3e3aa838e8e4b1d4c1c747238ea20e3a13ec72704f91bbe392827c8d8f1c8c13e40b18dde02c2009c6c700253d0e1d880751e853f2e3068fca9fbf0c447ef4fb18c223ec27c9c3cf1f2508e630782389fc70d147f14f958c223e527b2c60f1ec93d9e3068f668c5718343154f698c223da208cc07d0231045603e8114823701f408d411d80fa04721bbc34706ed0dbe1a3836e9e6b01ec79a40a180f60282794c3471e511a2e307868a85ab098c16a46938c1e1a4a08bc07d022d0f4e1a483d2811f01e404746298c1a18a2312c60d0c49188e306862286b30d141ac46918c1e1a4227ec61109f93cbe3088f2e89ff184427f44f98c2213e227dc61109f50dd61a3837486e30d1c1b8449b8696126a1afc34506bd0d761a2835c86b70d141ad417d84ca05f2795c6131e55100e3098402880b184c20244098c2610222e9c345213117262e485d29edb14847b64f77868a3dda84fc3d508a91dfe3ce877ea13b1cf4367509b83d606ba84cc04d07d613441af509787760e82823c425208d42561c98454a12708940e65091896a13142eb508f868a0e0c1ad4fe9868a3fa2846c3c3211708b42bf5089809206ba364c03f041612a43644fe987063fa2843c4df0a551a3634681e0a10b0d147f446d78e5e1b5a841c20b1ae942062fb866aa0ff0e1c83ec653087941ee02b8fc29cfb015c83047018e0239f46ef4f4784fa16e47a387229cfb0e942d28e7c836b07b414d41ad836a006c0d650798bee19c2827c3cb0865412e0a9829aa08f108c2eb5013807e1b22380c7012026411c38090131bf9406680c83ad075e3bca809c3a5074e169476b4fa1825a412a394c27d0e721ca2611c6c120261b0a380cc2300f61c041d28fa120a2055c8274fa18e02308c83d832b1f411bce3de86f29f430e9483c8fa116ad411603786ffa08a1bfa83dc3a520f2194c7085079874a382a83bc02d01bd41d615d83369f430e1c5cd4ed182ea1dbe7d0876e8e031c046fe4b9b887a1dbc08087bd0df605d2380cc230b4a16ac7688edb065604c47ff8b9b020205d438086ff0e5e1e747f686d307aa0f740378e9503ae010c1a2835f099236aa824c37d0a55)) (q (ReplayFast.packedGroup 6 0xe7c95dc0eb01ce00ca95cc355256f3f6c1e252b5807601aa959c03f01054ac61d580949fbb0eac0288fdd0129431613082672189294e01d803914a53c9679e8f3f076a3c92957c4b3208d450601f9140a55b03c401952ab873a0e4c954c4eb0afd4a9e27a8376a54b2fec2548c5e881f268c44c840f134d4a8e1d58096a5430e742ae51c78bc2471a94fc7b30f4126c6288850913613ee601f8fb8a53b0e741c9929b8c22183c2bd529980724a5e028806ca52b049c0424f3b80ca0dca4dcc04901b126d61cc839f051a01a47f846799e7619e244ec89d136726cc4dc840d136926ce208840f13654a4e28a8f948e0f012406e80db04c21c1a4d7d2930a1a14444d752939246142c48f50c180a2430436c52919db2042a947c129083a042a946c6532517107421e528988360e9c3925287883a04948d7528580ba09aa93fc6db1e7e49fc0405283807e48ca940cf5f088115263b9843e871f15342a4838ea4ff0004049527d80ae0d9293dc3dd078a3f6c1a95279807e020293bc1c909f549d62168118838700cc7f881c3053518ee31c863b074149ce1628104a4e30c441b3526f802a008c0d950138682404a936c31305a519662f284370cb149ae3178366a4d30bbc13652678f8e1182932c53b0ac1498e31b82ce9ebb106c21e42ad8dba1b6c39f8f5d055a0d52930c421077e0e82908c04d2421497e01e820b01053ce63408f38a4bb083c047525b825e482e90583c4a4b314c48b9c64b0ac10ab602b86cf0e9201ac036826b055a45ca8adc53b22b60e82387c70f0e3946fe8df905ca4a7123407f84ad83c2494c2565257884211ea92ac39d0abd494e3aa870aa4a30e7422a5221a4422d4239ac6070e6a0cc2927c48108f149361f4912ea44348841be524b808604ec0475249a42a0f12923c53f0a7a49161f887d2a453011c10984c1245148861c192211bba377c6e3922f007248fc6ba5243885a490609a905ca47f011c26481eb06be083c0d680d7011d48f609f923b85a2047291cd22b20c14886910837ca46f3f5491a52219bbe0e0c6ee83a5244237841e2875b0db6301491ac037246704bc0405221a0720e946029221246300dc7eb522f874a48b673e922b81620f12914c08f06be11442b24479877e11e2913d0c10d99489620e843a871f0e3c7af8438a44718342945221899213046ba820b1bcd487e26090dea43b0134264835ea43714fc29e83eb07ca175a90cd0c10eb1485e0a086c787561b1c1e252158dda1d8a363c7591e7e3f9a058c6d70ec5004e00980b10d8d480e901826aa42719942295177899e45da908c4cf211d483e3c2811ca41b1d2c3ae520b9fa60202904c071088111ee1e0847aa40f44548115205883a1c92901c5051e950dd61a38493091e00cc1ba837307723e4a8e5c347239548062168166a3ff069c06e50a9807642a28fec53b0b01460622a8459090218e433585f70bf6460407051fb80760ec47f38fc19f820d528fcc1571ff5473e1c9809f20b942d602390b48e8717fc8e7470781660a6a0c7c3550e861d1438386d7031e002c03651f7801241828fac3831eed47ce16886450741470620e810102de1bec37e86f30da2042c00191c09e8b3d140c751f18072462a8f7c04123d547b601d91eb87ba47a68d7877306a5479e36b806ca3cb0fc41f491e3a25e157a8f0c48f0bad477e2158429236d47760e1817ca3b710748d751d980ba0ec404951d7a35e1db43b88f3d0e7e042c0018352a3ab05248e9c3b500ba0fdc231878323a31bb48ae50b5816a414c85a808ea39f069c7c551b1820246c28e6c6810af5472e1dd9024a393046c8a78116a38f0a9430351c5852a08d28e1c45708aa17e431c85d6a383002403551bf863a046a8dec7530e993dae7b58330a3771bfc0b751b9886210bc8dbc4b90996175a8dad0db22ba1bb43bb51b382823f9a8d8c05122cd46be1ee843aa35b071424b817ca357106439151a9893a1c123b3c3530ece104a8d3c5f709a946961d98722a34744c404351a186360b4289bc12f226d467e1178231053546761f3912ea33702848ccc15b232f057414d5195879e40028c9c137232302d408d518f806e46368c28e7ca31739f402b90b1875a0fdc858518981c2054c8a151878742046c32282d0a30b1b3c36d904287fb0ff41e951818842012401680b7036209dc062912f08aa460422c5183816e0fec1e95181890218e43354191899240e2057c0af001e03841348190a2ff066c0195017815e405a8bec145083e042a8bdc05f00c20a6a271c3af09c5412e0aa904aa2a702d48a9905ca2f3046c0aa8784a2ef08440d65175a25e0e828a9c11b02aa454a8b9c1bb0d1a18228b8cf2708fd1bc620e814102161bc40b7516f883a050485f810aa26f0d0c89b516d804606c28b5d0231ea145a6340848aa0e341c473e513b868e44ea8b3c14922ba45960b79163a00a1baa8b0c6cd1e7e45727acc1371eb1457e033829aa2bb0ed40a48092a2b70d2c880515980ba0ec40a081211e83024c7a08080a2af199c1f78458a2ab14ec7a8c07d1ea1454e3c28458a2a3116408d914f863a1e128a6d1150bad452e26790fca29307747a5514780960fb48a2c0db01c203a48a1c2b70209417e080905ea28344c4040513f893a42f23e5c3bb0f9544f610a8045011d44ee29d9096a273080404151178bea) (ReplayFast.packedGroup 6 0x409297ec3a52461423e025908ea5f70e9491552f980ae449a97bc43b23cf0e9c471cf5f11c546967ea90428e5702d408e4635876a024a2c1d1e70e8915f61e48402861f106c8d242cd861e18d4166872b06cd0e562c183950af94bd605a8114a14f0d1c03390a6a24f0eb48934be78bc618cc2a6865697c32f9c5f045dd837a15bc30c450f8bba143c1578606a5e71e8c2d852f180f201ec05252ef8bb6144430352ed8bce09b2975c7370cad4ba615992e78bf63e2a972c6b7057e3d22965c44f0cdd0c6e03e92ca85a70c6c16952e1863616027b9c029002e445c7b981b09f1f17bc7c750c18756430482145f58bea4b82971c31706714b8615c8628a5bf0ae42fa8f8aa59f0ec471a4713859e15ea377c6ef0e260882965c31b1f0507de1a3834903ed1e0e3548f488ddb1bb43c1526da4863ac2913c139011d44e601e9138a42713cc0e6520380c600ca8e8c3b5259546060aa80b5230d457e1958131201945261958174a25705f4019414787ea0dda038c0710879016602c814701254366913806aa09b005482650cf8046135c1b950cb8072452284fc3af12b13d2e02b8f4b2196138a84bc131204141de7b08084a0d3133425d85d6861b097418687289f7f05249624f6f8786018c27a83729e5300ec3ad87590eba1cf43a386d124060d52745c10125b53a1e29d926120ce0e82740c4c31ceb085486f4e3580ba3cfc3a3912b012932de808805d23a21d3a1b2c05707ee433c1b24c27883a04940854c1d8262106c83e4b7f825a021a4c8c03b06a51dae24684a10a6a1dac30c495980ae09aa4a6c1d700d923f625c84cb208e114a47cc11f213d23de01b812f231923a61a987730871239e07a840491ab130c2b248b5887a229686c87768e1f3efc04046e588421204909444586f241a21d1c06522bd08e646d88e505ae23520c1c04706bd039e11c92cf0cce17dc073844502022dfa073c5ef0bee17e433385fb259e039c11c866307460cb42ec81830dca4b544ca841113211b962f785f70bf2199c2fd92cf01ce08e433183a30bb2060c372813b0e1e2532444c02d0036037a387c04920ee06ca372c95d082225620c1c8a5114e22440c1832d112d060e152833b25aa093c12b823b1116223c44481830372143c38743a3874603e409d90391866047c222832d02ea1bec36d8081006e2e321d1c0f9088a047c19681750df6401436d875f24f20e8c372421b811a086a1d1c3a30b5a04ec60e46e58276312a1d1c3c507460eac1d483a50b4e1b9409d8bda8dcb028c6328c3f18be13bc03185291ede0dda222c11f207204ec09b8e75184e34d493c86dd0dbe1b44802817502de1b9409f814502823a1c65b83c116fe377c95a804f0b2a02841168e8a8473039c96785fb0cce17e42fb866301ba03e422a8421084e40e411c88e71d0e34d40a288b50242309c2228173200a1d7c9608dde888b2dfc2228dde91cf17ec2de88b511ce0cb44b892d524da24f4172896c91cf16f417682e105ee239c4bf80eb05a5239e96a926d128922d62fc85ef0b8223f447b8f2b081623e211cce751d62350c11c832d028a239445a831705791c3e0f0870f04dd238e3af83c491c3048c0968bea8fd30c5c0b182850671039e2fd85f9089e039c06e46e5865e38d228ec347212d111619781691c6a028c65b805107563f9c37292b481cf113c96785fb0cce17e42fb86632072039c73a832d088a39d40758239057a237a222d2cf0cc617dc33385fb089e11142fc903901ce39d419685c30b7603ac244837d070a0af41a383b90a3a08e446988bb11ce1fa40c383a11b4601248c04239825a048c61990531a85039e2f786630bee199c967844f088a17e481c80f901ce03ac244837d070a0af41dc851d25be08e41b48528847308e47408ba500763ca437e86d120c2014466f91f91ab6048c47488e10816238a794c17302ea04fc091905d1ab508e61dc85951e5214a42778239178611fc01d813f02e61bec37e90050de61b443af9061078a0024028838719ee47e46b8812302154b7e1968f291bbd42ee09092789e53165429484ef1d153a2603183bd06e126361dd90ba81cf17bc33185f70cce17ec967844f0bf2039c07582bd1e52237c744812d024626342978c5f20a635b2744c98d0a5e3a22794c32d25bd0af615e833883ef03b480040eb85220a0408240e78bde198c2fb85f90bf6113c2df82c11fc23dbc14a80e901d6039c0708043009207dc0f8824d0a4e3ca427f8f3501493ca61b883b90911147628e8fe11ede3ca296fc52f135e3a2296ec3ab1fa94b6e02883ab25b348ac035516d802a45b296bc13f1e694b5612a833aa5a70e941e252d1805a06c2967c6630cce38ba3e0c3b10f814b361d583c4a597052c7f34c89840e021a069c0d318fe32242508c8a81a7034c25284a919e5034e66284a31985030e06980c300654b26202889c9363428449bc04d06bd0bc617882f705ca25aa464c9371272231416b88c8927324dc16d82e11271251e1068946924726c4491850712414b1e1089264a58b0144913806ca58708346f252c1874e0f124c7c4ef0afe08cc0318941880a0dda49bc8c7126e0bb44a0494d9826251e1038d82927f263c4a6893f05ae251a4c7c98f12820b8c49c498f85ba0bbc49b498d931e26342878912a16f00ec85b92b4a57f077449452bd8732))) (q (q (ReplayFast.packedGroup 6 0x3d6c4c883dd1b1d394610f8394880f16847328f5b0e7e1d7420393cf0789101e1e283a5151e101c7284e65a6aa362a13bd3cb2776038c9e68063008a01ec1a38ff127023a0c01d83c3069a4ecc1fa840107f609dc2ce85a102021d9c1ee8e5f1cca13bc0da8681232e15ec9d2839484ef0fec20083f500c6011403d83471fe23a0c21091cb007604043b383d504ee17dc9d653d1a4f6373a13bc045027609dc07080dd005a3f840d853cda796038c9e6440788fa056c20353cf870e0e9472391ed023e04948fc8d24a79b4d546e553cb81c62d3a940d2810e814ade95b8f5aa78b191416a53c3828a107c232525389ce494a9ddc0e31ba94ece1b8837709de0e129aac03b245d1c0627b83768b8f02d40b144c78eb61cf485440e3a766038c74185a50c1a171c2dd8297050e18441a68abf098e07c426d85ab0a522b8a263c03b02fe1664969875b0eb21d749aa873d0e8e1b444c883550bd24eea071d3b3098e038c2d287009b4f42a46d34dc1807639f2380d3c50e02018c1de8dc103ae4f0c3a286d7208137062cc803b1b72370c2d593cb1b811c0638083c4a78b1d7436893c50eb61cf48548db881c7169407141fb9f26038406d82b703f5038e26393b301c64b0408085ad1c42360c0eb806f0d9e1cf44c883d5084238bc09d848108a9038e01d875b0eba1c0c39e86d113220f546c181d700de01b407c800b249604ec0fe80e2a78f086492553c583ae4102263c5a5098d4f060bc849aa77f048c0809148898f131c2cc8e2c898f01149d9803b07864efc2d685ab278a4b041e283a5278e1c0403184c727824f2e277837727930fd49d1c1012745131e1a3807b00c63fc49c083c31e1e3c1c34084ef072a15ec1bb822f073a10041fd829b239606d426353c7878600ec7818f131dae04041ee806309de051c3b353c180760d3476d838502020f7403193c106e14f163ad873d278742a470d53bf878601149d9803b00f64efc96085ad0b564f0c789924b027604041e28701068e018c277837707ea3e4c3b3803307aa065c07053c3807601ec1e28701068e018c7f881012786120471753c380f6108428e8e2f08f20fd41fd876720460f543318452a7830fd43b353bf8eb61d8c39e902713220f546f3832b22a204040ba93bd824634729ddc3a500ae256403693b983a6440a9dbc12302e94b5e02792d6a76b13bc1bb53b38b4a2d7a9d8c347077a46029d7c6870c914eb609d8458a74b408c1ce84c784e2188426393a4a32304d48c85103891a440c27453ab8ce21afa8cbd19f1e6a4dd48cb53a99ebe476a9d3c3f301bd471614891c4a74b06c401883a10aee14a29d1c3dd0ecd4e8634084810d854e7e1ee8dcea73b098413281b0a7370e941d38e48a733099c13080dea72f000c6135395808249ea7edcfdb26654e4e98e8beaa7233d6c9c7c73f0eba4b4a9c6c3f708c54e0e0a29382a3af0f7420e812523ad4e2e2ce858b1cd94e262cc85ab1e394e1e07a8162a70b00b40d55383824640829c0c15d26ff08c47b8501b80f604dc98e80b501c2054c0aa901a9d070ef4741537d9f2600ca9bcc41d26f14dee0ba876f08814de6092843a839b412c04e81cc836b07940da40b9817204729bbc42708b14dd627881cc88c7051420f8462a6e702d409a80daa6a301dc9a85371885a1caa8e1d1c307414bd609a92f4a6df04b40b8533f8a764cfa8c0c4272301464e2139192a2ff0cb40b841a9835245fa889c01922254db60f4827103594dae08e8267017a44ba9b4c2071af54d9e395813ca6cb1074094843ca6c73cd4010811ca6c30e742b04e838c22184c03183769a63047c0968d3123f23a0a7dac0871f6a0d4a9aed35d1b094d7e20e841b16594d761038de8a6b718441bb53598aba0e742295357875e49f29aac3a51e53015c7945179878208b429d9014a0bb02d48bc905ca6a70e9c9a8c41f0e45138e02b84e2a6074c0c21e534f84ce098c08d49b981de03a44dc534d87ba3ee29a5c3c102ae092405051078862441a9a4c15726394d1e1d3927aa30301ec98e813723014d161c283729f1717fc7c553438b7a172c26c52238c22488a9a0c2b325c54cfe277908ca41700fc905533d8bee136299dc12d22814ce61aa93379fb64b028b7c64b0ac90dd62e383749f7f04948b746f1824a1bc21b2c3ad06c932de1d88cb692730ed47df42f185e224e285ad0b503054cd601d90609ee73d9c7b952ef8d424bba808c3b120212dfe01b8b7ea52b083494a5083841a420a4dac28b13694cce02090d4a64b00e486a50d184224342953c4992649177628185dca50b0ec4942460987764a9a282c5050c114cc635a8fcaa65f011c1ac44b78a8212da7c9c6131f254cb63098376a657109c28e53299fb60d52993c41b08c54c963228544a64715c423247c78f8e119286ec12904bf097c12e90dc8e431c842bd5321807e40661d5927a9fc713247f148f9a03223e493c531f808e023a98ec1370ce54ad602b92b4a6370e944ac5319894a450298bc4c3035d4c561628626a6270ea41e2531187720e82863c0c10065429e86386dca037429c80d530f80a24572986c04f20c14c2e09787aaa6130e84807c349201d4586028916120c1454609d80b5084e45449205307807649ea982c2150ac54c0e1c383c4a60304d48fc52ff8a020e0a812c5f30c45110e1a283e50886) (ReplayFast.packedGroup 6 0x38341568dfc88bf503c2a7810f14aa127c2e38f71068201cc01f80830db214cc2b387810e461b7c80286dd0da21c7c9a88073061e1d1c6ef8a5726ae117c3394a57a7ca3b0238fc03f1cfa3b0a07dc0fb00d5171e01f8341045a384c11680830db201cc2998e0d0b8e0c3c98e8e0a893f503c087854f14aa00fc04186dd0da20f0424f940f0a9e1c7c087803f2026127404186dd0da229545388a751bbe04b4114822503d61b843968fb91cfa37f49f68249035a4db4134829b1f82100470a848124ad171e70985330b8d295609f85010476377c01f80830dbe401436e86d10d9229bc539816c8e3f1b240878d7a855b00fc156416d825a040499a904102da014c02a82a7064e1c7a339c12d2079153e08783d9841a377a165c7470db1056e7d18080821f043c0ad82cb074a2d52165d40d1fb1056e087940f007e0d341de8e8300c61b249f8822d09de3cd49d9839501ea0c8c23b8f6502c610142ea81ef281a404c041849d0db614a43ad8621258207345a2410f8a9e503c364803f0b1608ec280808327aa043c36d875b0b424b040ad81eb059608b4809849d00924e749118143078600fc04185a10dba1b441a6837d0a5e0f6424fd30d01410f6601f80830db61d6c9608e091c0218848cc42cb807e020c11d85010b164f54703415b807e020c36e873f1b5a36a43398daf0d020e54278815b08fa369a0adca5514ae05740ad829b1ef218849d08da6828701849ba410f8a9e404c24e940f069a0ef4741806327c607ac08792131ee2050c27793b3072a14a407a832308ee3d9431084050baa0a6a0a1c10f1ee204fc2c5803f01061b6c3ad92c10dbe401436e873f1f720f541a3806300f601247f88e83020242a40b78d31025a048480d8d36821f404c24f84a70b1608b401f80831d061b7c80286dd0e7e1b4436c8f3d1f720f545418a851502040499a904121520f647ec800900a6015470e8049070e406c6f48d1f025a042c0ba810f02860a9c1658f46a7c700fc2a780830db61d6c960940f00c63a0c1de86df200a1b743a8858b20261274364834d0ce63dc49f184ef27660e541fa80f5064611dc52f810103de10549fbc6150a514f8e09f8dbf02ae04049f18d0c8ce708b49fb454f841a153c9aa8ddc8a9f504c0f5820d03fa503c1a683bd1d06018c2a792131ee219cc277825927660e547b280f514ce3de2339c58b041a37a22a7c22d0b16153c04e86728a9f00fc36e873f0a9e0d52339d043246a047c0908e1d0ce6347aa0ac6b5222d504e10686c91ae9504698e8cfa9f83193419683008f7b00fc1d58fc10f7a020aa07c07f014950361068b50a75716ec2e2860f2755502e09981271aa9502621983a09b0b082c6c2479989521e629fbd3f71b09501e277898d1e7615ec39084050b9a0b3aa02c5870b123be2a01c5cd0cd150061d1840106ed436602890d8a7ff183c1ca53fd883610e29fdc4a90942360200dc02d003603829fcd31d1ab92dee20d8b7aa7ef12a480953f58c1a183c36147cb877613bc3e58f3b27d607ba9f9d10702394fc62c58b60a7df1e1479386c0a7db0f747054fc1807e0eac7db854f1f811f2e1dd84ef0f9614b479d80670c420a6c9f5c22b0d060e529eac03f27a90ab61d682aca29b411c8a648f98db61cf447c53e980c60dc27dac03f08a6115c1ea811f1f694dde09b9376a7cf01fc05653e5a63a35229f1c12102dd4f8609f936e88b704dc22d53df874e3f629eec5ab1c4d4f6e1d28fd88b8f38349a88d14816702cc2e353d986261e128bed04b1ee11c3e090870f22f94f5e1a58179006545f6090917ca7ab0e9415653d385660a6a9e8c3a71e314f3e1ee854921514d461d99350a79b15e429453cb87aa2642263c4c725814f2613880dca73f483489350178eb64b022d1c653025610f20f9c1bf03e5038e07180ad0b4637323ccc3550f32154a2d1c5a316ae384480b8e0d1bbe0cac0808ed11c15405e7068ddf0656010c01d813b273e1b3c36986f30e7a40141a983d522a2405c68a53bf8786018c9d9539f820238346ef832b00764e7c68a931d22a204fc1ea817320520d4a9bdc65326f54e7e091939ea77704fc98e53a587923cac06c5017828a048c80b917c9da330740988ed0a73f0514035816d00121bec379917ca02f405c0b652b78bfa0fca2d1c5a3260234522d1cb570b464adc3a09005277e377a9cdc51506ed4ade8548e0aa56b465c36945a396ae377c19581230b461d048cbd0052019168e09d84211c222d5c01d835307aa115424085a31c293996092841d23d91a461fb884a8d1b0c6434842778092406a071c0ad2776038c13b858b1bad09de07193bb279609dc346806300760f0c1a692b51cca0e9c9d983f502021d9c1ea83dd0086465c72e4e6580760d349d983f5256e4ce496084a90eb61d6439e87271322118c1ea8cfd22a2399295bd2b71b214ad607193bb279609dc346806300760f0c1a692b527360e9c72e93c927654e6e01d93d0a56b01149e580e3277609dc346806300760f0c1a693b307ea04043b383d5232f04ec0fd468da736159c8cb83c50b3a1d6c39e8f5b0d1a362a8cbd39b0ace05fc1e2939b0b3a372c346c03b0eb61cf41aa875d0da21d643a3805712b24ad403684078a0a06ec07f868c84ef4f2c9dd80e304ee101c031803b07860d349d983f5278e04049cf87669ccb)) (q (ReplayFast.packedGroup 6 0x151c2c4861b091611ac2348f791ee250ac114829b0c4214bc35f849d0992192c84185528c3700dc0e1941701021b7c7af86e11fca012ca0b8ddf041a186c776928d1abd186e03183bd06f20dcc27993e908020d1c03d8ff11d063de4342864b0aa612741ad41c380c60ef41bc837309da13cc9f48401068e01ec0258ff11d0602d40ab934b006650ac0be84c90385139601b86c1092213948c7803700e614cc2c3861a8cc70404209461b8dba1b4436c8ee71dde0c3c006906089cb00dc3608491090a0ef41bc93e91f261394a0b861a89cb377c09680811bbe159c36f8f5f0b1213948c4461b890a012c6ef813d041a07ec46583e9049243aa272c34700c6012c03d83bd06f20dcc27684f327d23fc474189f3052203d47b8824f16ea186c9f793f289230d1c03d806300963fc41de8e83210a0fb481c837909ca1d5c210911f0922460ca0284210902114c331942e8eaf42141bc85330b0e01cc6ac8eef0242107c38783b3010200443ab46c1821e37ba342c6c50d821884342829aa31f48d470551899dda307477a50eb91ce3dc224ac49509f53d662ff85d693e7018c1de8e831ef227cc3108b75a1d61b0c11483231ee12d1e0878b8493e7412c14d82290141139605a931d026e46247ac43af81462dd427283af06c227cc8c78af30b1641c42c88bad177a04bc1e2875b211e1b6c2678081007a2d1a8c7c04b075e463c579858b16be13041af83c507aa0fa41f8875b0db6400c95781fd2192159432592530f52020401e84411685494e0f58a7324a54abe3d48084a45b10641e0911ea31f40e426089f496eb2dd44f984e517f716445ae4b758ace0d8427289f313ea2fec5ba935115e52dd627289f3075e463c9168fd916e948b61d7812d1faa02128c7c4e515e5413624e92b8a09312fc9574bfb809207ac10890d1140f130c29e81af02ee13fc82449f58b162d7a4f9cb5709cb028c1d7904d2866139482683af06c2463c4f9908f099e27d42c88bfa93e7012c1b0823b098240e41af835b07aa0fa41f88a0724420ebc4f989f5807248b24f9cbf913ea27cc1e28131225e1d6c2ae9003286d281e280821103d643445039253a44644ba8cdc0b50279463e826858b18251396272904d286a301a838c3611fd141366058ddf025a463a7e1c0b701c11eb61c9845889cf421481c84c907051396051935500760d3402b83af068608ec6ef9071209a043c09687ad24f2450436c86dd0bd21d1c36884e312b23f0c03584e709ca03fca1384aca0e3377c01d8057075e0d0c11d817f20e2151c605812d0f5a49e48a086d90dba17a43a386d109c625647e1925300d541c6605810f1c2141368388bf6940f29cc0f58a0683870f04024936d035e413488981770386466aa13c34d284d50e60ab80a088f710b40ab847aa86f192c2205435875e50ce01b922ca863015c3ad87590eba1cf43a386d106aa4c6c036849d09be073c294542f8c76175aa16c6650ac950ae12680a0a8530ebc1fb92f90cee1d343bf8460a84f028c838cdef16ae377c6058041025a41c493c5425885a055c08b542382ae4dc27a5c03903ba3d2a9eac64d27a9507e01c941ea1af435c27154218ca61102a0fce7d04164412832c32920c950763ad92d29913049c6445353883e0514090807307661c3c04080110db21c9c9a9856908c9322601e8c88a23b135c0be911d06ed4dd624885450b7a13524fccd770416301a3becddb040e35da0e1c07b0452070a231c3f7028a118c20f81230ef61df4379874b26ea042a4f8c9f113de0a6a4fbc9f913ee0a6a99ec34b0736158499e855ea8370ea41d38c5ca833048c612530981d244b27d5c65f0cce156498449418b823eaa2e4c5d50b9225021b1c3f706c54dde01f873d26ee0d52a0bc121025e35527dac42109023ed252aca5525a534c60978d309f6b19947da541388d610129d9ce05041635e2841d08327655036097812116554fb637386e90e7a1b44856d0ad06a94f962fe83f30ba2136269ac121025a34d29f1c50d11794f5619682fea7a7480408d53b3928e379a9d0c3b721b13b660f481e30535309e0a08ed9184d4e760878e1aa6ef12742b25369a6d2377a9bac009224d4d5e0e181c705354d465a88207166d42ce09987aa81b7038485980daa5870ea47ec52578c9e3d7218ed193263a0c7416887850a7e1572909c3a51fa945be96f80dca29f0e7422c5087893a421a831c10f16bd40761da90d8a03704840b64fd3830a41027e0d16f26053ee63a286d720c13d1e32d85d69ca34b046434e358eb20f126d7c4df1ca1369e18c8580950b0ec41df8e3495034b7c06f4a57844e295a53ec13f022929ee308860d0a5929ce1308265035529be39f875d2599295e115829a94ab3f4c94147bd9e8615bc94247a9825a04bc5bc46c980924e74011805f2039171e08f91f88a9f4c748c9914f26ed0f6613093d282db418c040410f821e05b41ec87a8821f05b40878e0e82db043c0b6845f8b3a2d720b6c10f08be153c2e387a90476162c01f808327aa1b7c80286dd0da21b2411d8e0314fa29ec6f28f71027e05b238fc06303c613dc84945c7821e117c01f87a9093e326a2a7c10f08be1ea42c5821f0f7a326c1168e28893f4b74041445f821e167496142ad8242346a087c10f16ae043ca07854f093e117c11d8501007e020c52a85c71ee2) (ReplayFast.packedGroup 6 0x85489e8089036527ee1328261008a08540d5426780f609941338347240527c629d926093db492404a436589820de41ad403586ca3ffc01a49e1874a3f5489c49db807650c24eac4c10ab9273e1c391e886cb0d94046808b139709fc146826104ce42f22e7c26304ce04549a7809907323fc21b2c035047602ac2e7804314960d942e7803500f2099413389cb0066013c03189d514a6075c03686d10eba4b4c53649cb84fe0a2c01a823b0b9e07c44ea89cb149607fc53349cb8ff6075c11d828904fe0cdc52889c7865620422e7c365006a08ec145827f04ca098402280ab0b9e06cc0d581f90986271a2e7c23b042a173a4e3c035047602ac2e7c0e314d50d96533803506ca08ec144827f066e011c146826104ce29fc10285cf011a42f22e7c5cf0b86098c130893f02da19c21b2c365006a08ec144827f066e299c1958a4b03fe08ec145827f03e227540eb826304c2241c0468f8886cb011c10a8a2282db0fb4895403594c605b401a836491d701e41a280471fe10d961b28a1e8d27050409092cd0eb649fc3ac4365a81e0d9224fc037093d0d964fe8f3f13961a4c1d5836513c201444ed8fe686cb1a4c4e389cb11d604d434989c7148e273c4fd8a3b008e09fc14692cd0eb6400c51c810506ca1392475c9f1139e23ac4fd8a3a91d7290c52385cf0b86098c130931f04aa19c451c86530262237446b82d711d5272e4e589c78d2627b41d5924907563f9c4e3469387561a4c5078a0113df27bc4fe454ba0060eac03a8125083a1c942a5843c941f05041d58043242e2784092841d13de1be43b6816f087603e41b24a0b9e7e27f63ac92cc93ef0eac0a08fe70dce400c0288075024a10747df843d0022152c39246938d26272e13f828d04c2099c09d90ce806b05b4145828904fe0a344e5803513ee27f450f4a05a5ba02124fec121028243044ea49ef9e7e3cf46134035939605b401a49ed827e098c13389ed13de052408e842d140927c6144828d04c6099c08a9201269d00d61318035232628da01aca0b13fa287c4e389e107564b34097875b0eb21b6c79f8081010a000401a803d03fa4574049813f13e2283c511c26504c2133c0d94a0f84c628cc9b88a5e941727f45078a0b1402286601b8e8a94170eac13186c7246e282a507ca23143228944f68345246e0ea41d38a2f22aa28a2505c9ef027e05249b88a0493fb0a2c144827f051a27dc50f932114ed272e531816d04c6099c10989cb143e485c51b86c7026a29f24edd15d027e276a4fdc03b14324b3496d80430eb603e439e93cb2731272e4e583ab24962784966875b0eb2010c3798f3f011e309c09a89ce93e3098c133813f0282052451d90eb1555276e1318267148643ac56845c9807640621b2c3d5273105b603d826504ce05b41b285c9068a276c03189e5809600ca4edc26313e227944e389db28460e944e78121009609fc1468105078a4e643ad83d507da400c91289e093e3012c145828904fe0a34131826104ce27ec1d2870f140a508c4f88105273203641ea83ed023e28041e2841d207527ee1a2807b00963fc4027826313fa2ae401b9423203628f2387c3a5286517261b2816d14c629ac2e489d526aa29b22e4c2630b92464c03d8289051a1a4c087870f045a3dc40b18421227629fa387ca83068e01ec132826700c600cc024870e93b304848d2470fa586292c1038a668d270a2c144827f051a27da2e4c28b051209fc14682630b92280450289c713f6508c73289f08b93098c2e489d915562aa4a11812f246a28ec36f841d1ebe10ec1ea827f051a0984082813d01b917262e482630d2627944f09423025e4a0c4e793a90dbd1a4e985826315a22b5ca118a430242410c36c86db0e8e1d6c349931315b51a4e8bc853b15be423426f931b0b4e2ad499f8ad28b931724554810f1401172613185c913b22aac4fd923528461b7c51d8f5f26ca194c54d45c985160a2413f828d04c61724a11810f13e239944e345c9821e28121b2c0a314c505b6531918f0146494c144828d08ba058c51b89d5083e05140048a0102da0d944fe416d88ba173c14485d5051a0ef40318f71045a09241278693141e001c50585951426199420285c90aca1afc28f8e88801300dc3878121001205b2946c3a7246d494e05189d5074e0a2c144827f051a48dc4fb518f93aa298c8c78a77074e0a2c144827f051a48dc05189f6a37708b41e1853b0afd463e1319192a3131d7c960512b827643123c3c29f05ae1ccc3c350eb885a0472867c043217b041406c5083a3c6199c2b24eef80c60ef41a3807b27d20dcc7c984f32255352e25f912496f704846a54b7589ce340a248c063077a0d1c03d8490968f04044f9c1dd00dd232e5bd8b7889234fa4867937c861f3cac1bb40078b16001a0e1c75b0db6410c09681211a59001e1d780071bf901ce24e90bd08a5001e2488af91bbe001c039810f170a0de40e1908516522e7c32993650eee1b8c94a400797422d1c0038b9f210a0de4039c5871745001e106812d00e614cc60e876d0eee0c3c3718007010d1b068dd806e8d0b018c1de8e8303c607a446544e582625082248cc0b0d821394248868491974664a154757827e40f2342c5871c1d186e1248f70892300dc24881c3282e02043708fe500c60ef41bc837309e64fa4200834700f6012c7f88e830a66)))) (q (q (q (ReplayFast.packedGroup 6 0xf2484846ff89961bfaa2bc1211ad1515647985111179514e1ac84d8a8a330346e782011af92dee5bd8c3aa89f0c6416749a1934223ba616cc55185a12a45fc4927924e22faa26c39f073200ca4fcc9f91bed3e667cc944d025e2fa2a26c1251f312bd657a8c1b03ba2fc23f6c7ed0fde00caa25c5cd0ce11e462a687910b61512624288eea88f08640475445a88a048c0968bdea88b30140908d0e91c323846f35443a88626a60988de69343268421b89a8a887379c0918d64a883038c055492d9bb604c46f84927924e10dc4965419862a0cda18bc31702c51c0603383bb0e0131b60928c6ca7a73e846ef4d3384aa492a156c2ad28322fa24e1c20d1bed26b64d68d33024a3a124d6c1310246358a1ecc60f06320f62499c49d0a1624ca49ad3d302290e061a283470a020e04427850310a524ce402850d10d524c649889351266270a490c58b1e11247e490891f0a1226b248fc91f1243140c2868920a87f08343298a50a18f0c4c1684ea19d42390c2c58e389d4316942c68ea081a30344863543da4ee0dda8e9c1490836474aa1dc543074150d601e8fd6a647052420d83ab0dce1dec9918096a867406400092d8a8631ddc813816ea85f055c7b8542b87e226c2a13d1b7207150861df9408a82f0ee4a04c421068a01e409d903907da2b4422a93ad090218ec840540582961b1a80ec14920394fa63909262a26300ec8988ff6a713188c7b385ef0ab940c691a812f2061152e1d581411f7e024c008854b0dcd06760ce88d68d1718fc34549cf87ba273c93d520988421994372845707aa4e227aac03f0266468a7a3c07b07863d520c9d209078906360c6912f0cc212fc2b2418d8abe158425f84b31e8d00160c9800503194abe9f48d8f255e2d0a9f4d3e91cbe075c5d653e983b207745b54463875a118a9e5cd6b029231ca46cc3f10305124e249817c915725ec16b89968b9717442e584329147400c3cb88d88f3301043cc4499806205f42e885cb093250222dfc5d10b7e0fca44fc8ab113e102c45149338a1224ca46ec8dd0c0d24c628885070a1624c228dc51b1f611e862b687a086db3e4c019836d01ee10229d4c5710f430d9c2d987918f461f42274c5b30f421e443d984e90b6e181a9cfc1871b0145d67c182d1016a10c48c346ff868a477c8ba46f1824a1bc40a0800302de1bfc82f51f3885a49048c8815923e54e661f891e293df0eac4f7538ba3b248549695389823e1e929bec03d04163f5a9b6c53b077e447a9a7c3d5286d405e36d9016a67b049481f532b807e4d4a2aac3930aa945be046916ea53f00dc8c5501580ae40525f3c2311e6925be94b86cf0e7a4c9246ed29f0b651cde35282dd06621cdc5f348d7856a4b9a468c5791ed10bf613082b505350bde34f89c085cb0b9416f82f905ee2372172c2e511a20bf44b742e585ce0b9446b496b85f20b9c4b541658bc205948e3531185b20bcc175896ea5df0a0c14a8104a5b34b0490a915c8d8304043604f4d80723d32952d2a52573075c957c1df1b014a965be81d916753ede34e8fb68b9f01f42e752998402291a94ac3452679424e0f19092828707940a152838b4a4e2293fc5a5271549d603e932aa16b04d485a50eb897643aa8dfc0b5237d460e2149182a32b084446a498f855e4bba078c0f123291dae1dd898e894f129c3b5518780fa461a2aac3450aa902be00180aea4bb18fc1d04fa39f4649e2929c11f23614926107924a9c6b0e9c71a5225816a04d4216920d827e045a901c13f2481062e02e8681077e16042bd821f09be062a56bc3ab15ad2b7e1d6805715bd00361da80751e7e1c8c006915ca403238c21d51e983fa3f6254dc75b15361d624a6c039129947862678e81211d463e10a924a9a9712cc6a5477386aa1dcc21e5129808e0d92875c17921a713d451e50cf8146038a860c1d7253142f61bc87caa14700ec368873f21a64a5a81ac0391d153d1601c8f45252d406e39c801506c940561d292d8a02308542af4ff18e4208ca7eac57b0e42419a79dc04b06c9255e7b39025205d254679d90e2929f253c4ab840b12a13ef633a84609f7310740a591d2938b1a9c4e2499b8d361a7c34c899a938b1a944e24fb78d2e265a732d2a5094212945fe4d9787da45422bbc57703921252613c13121b52b7e9cf83c495b702d48a34ad7878a48348084ad3893a060a0bac32d02e92b460c1931f0ab6116255cc1830aba2ad61ea9128955700ec7454aa9a6ce49d2552c42d00fa0d1c9884a9b8de63cfc6134a83a436447a53fc3e907a529f6214842b073a0efc34092650abe15ec33091e094ef42a401d80511f7129b603c932f14d740d451d4a6780760d5252fc1c5092e13f2529c14123b1294604286e10dbe3f947af88d9a146154a469c2bf0be21aec31348c99192080c1008d96919338cc1038d8885e3232417888d911a20b6446948d985d60b7c46c4a439486265434f89be948f081c6e34a438d4e1a6c4cc4a3d8a7a126a23ecf57213a4cca23cc42108f23ef423e4a3b868a498251cc66524c928de0948080946701440a08fbf00064362517c3a5246d28a6022925c8c6b014431a4a258be6189a511c0351549192618c83130c91287e03183bd06e527ee379810a81130a2c13f89fb0112130c0fc4a0f87563eda500c3bf2029099610881eb098606b2044c26504c2) (ReplayFast.packedGroup 6 0x3b2c1cc802f22b247649068d5e81cb039470a4169811a20b43f5943b05c20674411411b9006144443540e5868a007411f8dd901ca5234051811b1722332409a92171a8d046e11f8dd901460d1c0b48cd7163600ec9c7811a82d30d1c0b48b9d007629bc08d4169875608fc6ec80e504260074a46938f023600ec925813517662cd454d92d2823708fc6ec80e504260e6c1aa849d0abd039611f8dd9068a028c0728a2902d204ec09a811a82d337ac11f8dd901ca28a410780a3068e05ac0b482e7026a4b341d58a9b1aa64d5459a42e7823e33e466b905925a604d43ad8c7720064a2a0b5c23f1bb249240724169868e00c400e8f0f1da62ecc01d859d1e1607ac9c79121035d046e75e8b9119923ab44fb8d4681cb37ac3fd834701ca0d141be881281cb039411f8dd907360e44124808d1e4e160408d87e30fea15c40b58f22823708fc6ec824904aa0394793811b07220e6c2c080a3068e05a40b58ee3271633e20b5c58b1c61046e1c8839b0b02206c42385711c6103966f5823f1bb2028c1cc802f01ca0b9c046811b0f3605ac3f581231a4105ae16d82dd05ae1fcc3f292e71f920adc3ee816b0fa91e6e017839902360d1c41687e7024605a46a9938b18ed0b9e00e808f05ce203c41682f30f3620ca173c01d011e1fdc06687d70ff21f644e382e705b20b7440b42e790220b9c42247f9901605ac40882e7259621123fbc7f710220b7c41147f785b20b5c40647d98fee0b643fc47d78fb20b643eb480b82d620f2072cdeb003a4b541278257011e2084072879b1ad1039600e808f0f36039440788330aa238ba072cdeb01ca205c3fdce2f0412361a072c2e710161fec40687f703724b7c066881501ca1f5a410c01d268252cc913866f1ad2203441482e7104135a66b4880f05f220ca6b4c2df05c6205a072c605055e263c07287b8938f19bc97381391f911e6e09d866e8a47184414982970c1e1e6a11fc59915de16942d5823b006a0e6c1cc834b068a00ac1c889c71d723afc75e823f1bd60cec0ff832b1022148c41b49c7868e38242d28599138e08fca698f22847f08ec1a283471bd60cec195883706fe08ec01a859915de0cec6f5832b106e0e6c1cc834b00560e447888dc5047e148e6b4808d22023eac28a943b1e4e16da11fc39b0abe2044291823f0ffd3c461cd84c32021271ea6889c729aa35a611d8599067637ac2d5839b07320e44017832b106e02343f58123026235a47888f0b02364724793855d0a2a16daa6ac3a50b4a166411d839b0722038c7918cf9078a4b3c3ac49c7847637ac19d81ff138d53462cc85a529aa534479154d5a9a2534e2d2823b07360e440718cf9259e27f2a68c0410b322bbc01a839b069600ac1c89101093a4e3c1aa4aef87360e4457754cf868e3822909d21324f153361038dea95df4a6c57754cb868e0d141bd4f218b56166479041f7909607dc3ed543b8fd620b41748844834b0f0403d842b2875065e0cb81a5006546f68de8412a993360410582091849531e03e84272275531622980d708ad530e0989256a98300ec99c54bf880a2a9480054bd8b4e3762a5dd4a51f2a15eaa5cc6110c1a248aa5bc3ad12b1435e86b83548d6f1adc31254b592c21a6c4ae498d86f22632a59cfc925c552c631b85ef0d5219aa228c451219952be31e86708e3b36041088ef684b7096c38e8f2ca95b1c6c13754ab8d4a090c198541381ea504a83cc55b20f152a62288f80a5db0c14198517b87460dda3f8d17b01410a8e15192ec861b1f7c3f281870fe10396072830ca94f18440e4829aa94b15ec0e48580a647133c2af5289923a14244d25057807a081c04146ed94be13f41a580328ad3106c1d5807526464a242b58569012e1bb423245b78a7615ea258c3e707de415a257c4af0b6e12c2462c2e31189528e29d83c32536403c8238f46a9430e7c7a3549f84024d32a4ed281229d526e212863b08b1470e1f2904723850dbe309861106dd52661ea8416a92f1d6c0fe93768d4726fc4e086a313314f0627a93c0a92b411c1f29023223d524e142828102cd0e7e211839f0726352aa48d1df26d9523e32d8661201d063e01d818e9417010c09a88e7a91a02aa3b9c28f050207e230cc5610abe192c24e877288e711cc47341bd837a15d430c40938756282c0495259a0061c9492c843ca91b084c0475219875640641e28001243148be01c922ea91710b408b548980ae01b4284931aa5ef106c97b5487870a3dbaa42c3cd08e210caa41c3fb06ed4a061ce9157233948262409208a147014485186e92561019e03384f706e511261e18448a05b194c85483dd25011126226844908a240b24b7c1dd12dd5206109924aa20b00f488290ca88870fac22151e5899e4794877524d8bf24932a3fc04b06be460c37f547d870a3a22a3dc53b090a280424554798d52498a312c2bf0c4951de18c906682330ce4971831302314ab62f9931481ef03dc956471d8ef21c72a3ac68b1f521582a39c3d515a551c61d583a917b951be32588b4a8db11341f9546b88960fcaa34c21321c9519e0ee8938a8cb07ac0d65463a59e1b62a30cf3f2365517e24e800490a3141c42853459e7e38d24cfc99b138a267a487c063077a4d120b2c2a502c9242e131826112160b8c487545d843e4ac2a2dc03514e1516639c801506f226342a1835906b6)) (q (ReplayFast.packedGroup 6 0xbc7a491171f9609fc83593a6814307940b480a101ca1a5c2a3806b07360d2c1a3830d06423cc42af852921fe0674353886b10e220c4413848d053e0b5c2f584aa864301ac36584e2861b1b2c03584e302d203940f280cb00d60d141a4860f0c6e3ebc1978a8683cb1b2c3ff816900d60c340f284e2861b1b2c0b487ff01420c84931830d03ca210a186c345069220f4234883b081620e40b5c5f928d505a636580e500d605a4365806b061a1ffa050c6cb00d602843ff816b061b1a94403416b80d6032c36580a10ffe05ac30687fd068a17bc34f823d10122a1c2ba416b8ffe1a9c40240a18d96039403580a102d312a41cd85210ab9028603586cb0142098c79387850c7a0a4c80785ef09c5028605088d700d6032c07286cb02d60d140b48ddb0fee0cb4416416980d60d140b441e585863d220b4cddb065a05a20b5c345042e0c343c5879b1022205446b869d10323c9c40787f71bb5028607281ed03ca130c065834b068a00c400e802507220d1c3de80ad042a3a0404481b309fe492c7cf80ab0b8a18dc0509199090e218440f816b10d11f56196832f1c651ef6261839b0ab91e6e1cd85608f170e6c290855e8d97032c19d44ab89561e2c365826c81cb039434bc06b01960d142d485a71c71189e30785758c6e403a186c8c9184230640ff8bf285ff215c42c869710b5091e2f884d882d715d46fc40cb81960d146fa806b0b4e0d146f740e5868a37d2065c06b07360d141c880cb154e4a6c2ca8aae81970d146f780e5073601ac0b58213019615741a2839b0722165461a82550952144c124857e81970d14072806b02d6084c1cd90d128b60d2c015839120d6156c2ca8c3504aa0d146108bf307360e4418082ff0196160487f82470fae1ffc0c3883e81970e6400e802f0c6e3c9c86687d701c2032c41e430180d63e7c96f863709c50bfe03587bd104505aea2d839b0ac20d242af8faf0c6e0e442ca816b0b0216dc289824f09c505ae1a28df881cb03941a28dda81cb0d141cd90d101ca36741cd90d1068a0d1c6cd83a502d648c459e416b868a1df2072c06b0722516c1a5839b0056189c8358207007a434407282ff065a05aa17fc39b0692157c3cd86371f5d05ae04186df200a1b84396864b00fe156c0b5830105fe4dbc13482c9027e0c32072c39128b60d2c1cd802b0c4e41ac103803d00fe434496f85ef201e18f431b812d010e1b8436f872d200a1f543eb80e50ab64f841864627873643442b0855d097e1f64035801d005e1f7428f92df0c4e0b1454080d9089a2132324c39b07320afc32483388fbb095425447d980d60d1400e8349005e122c1f987d9262a2a023ecc8630d4221923ebc06b05ae1a7c35388351f1e20c23eac64b00d60c043dec69f0d4e20ac7c788268f37206434d881489c7138c34f86a710f1032e0659366861b0e641a293670fd635dc128830c89c7211c34d884289530ca442286a110850ca635386a510ed05ae1cc8345005e047c0b591c91ce604a4696416b87320d14017811f0266049c8e48d3c81cb01ac1cc88190fc2204434d936725c60afc40a406b868a37ec0b5806b0f36533a035d45b01ca0e6c035855f098612742b08329069600ac1c884e313d62d3483594cd0951138e194803f073601ac2af849d06aa1d1436b8e7d299d039607284e3160600ec631816b18ce28545098347299e01ac1cd83490722157c2b09295093a41a431b94bb21ae31a2271c16b299e138c3cdcefd26aa2f12271d45b0f3601ac01f94cf0736157c24e83550e761d1c3de84e30b222ea23dec06b252a0e6c2b0855f06920e441a38aef20d218dca5d8e308f3705aca67806b07360d2c01583911df22f045758f1f145e15848358f0a895337ac7aa8bb282d70d146fd84a9021e05aa254c16b00d603941a28031003a30dc3cd849d094212a4631909b18011e6e1a280e5186e2c0c01d83550e8a1b5c1a280e5186e533c6e08b02864f0fd48b842e79e7e1d1c3de423fa0f62dfa07dc1c109fd01ae6f580e5068a0d1c0358035047e03ec6ec82e718863a6466b812d26424504087849d064d0b9e035823f01ca07f46f5834505ce30dc664812d14090b9e173832981ca305a173c12d242508fe035823f01ca37ac09680ad03fa021436c874707360d141c8834705ce3a645c883af26363afc26f908a85cf021436e873f007e0d54087849d010a1b6c3ad86df1ebe0e6c1a382e714aa4c0c8798ee285cf00d4193935513d60b9a193c39b069600ac1c8834715823b8c8808ed285cf0e6c1a5802b07222f148808bb2847f03940358345068e30dc6219355160505ae07280ac80d70394627806b281d03ee072900a80d707f40728c4f068a3a8c01f8deb025a021c36e86d10e7e01ac07180fb15962b3c1cd8399069600ac1c88355093a05ac04e855d220243fc9b3416b83fa039462783451d4600fc09680870dba1b4439f806b1bb20cac36f9005004a0e449f080a080d70d1475180e5189e00fc5658acf068e3b2c1cd8399003a00ac1c8802f075e2ea477f805706a60d54087806b045a0f5424e8efd01f2037c2ae915b1f3a47f207dc1fd01ca313c1a28ea3007e37ac09680870dba1b4436c8f3f15920d1c7658acd25aa1fac1958329064e376412982490fbe1f8c0dc816b19c60ebc5d48f7500ae03ea0b5c3451d460394627803f068e) (ReplayFast.packedGroup 6 0x140430387b70f4608da0cfc1bb10ae00ac0f286b3106e0aac35588590bb61a541308849033e140430387b70f4607cc11bc84f0a9a08da0f9c1bb10ae00ac0f286ab10b2176c359883705561a5428086070f723e6c3d8876906960d242fe8f8d105e18cc16e85eb0cae09042a38813064218aa0cfc8590bb60e6c1a58345068e3ec442985070c0e1ebc3db878d0ef207cc42785fd1efa13640cf856083e70d1c1a58fb110a615342ee8f2d103a05fc0f942618fb6104442b423786960d1c28085271e6203ec40e8567047a16c20f2c06b0d4e20dc12b82bb067906ee0dd885b0d5e07943138858837700ac16181bb10b21ad47a441bb8056096c429856d0c96079434c862f048e1aec42788370a9a178c281830924d61f343e887550ed21e8c79686570caa16bc02082f5139d00ae1a38801046e215c130885903ca1a5435d86af106e216c15382430c5e0c2415784f90056214c2b6850903761e849358edd25a61f3c3e8875b0e1a1e8c39e81e11eb616c2157c23710ae098442c81e50d7620dc357885b061218bc4008243054e1a5415794ab0e621f247ef8367103a15b42f68852855f20041308859046e215c0f286bb106e1abc42d862f06120abc41286210a02090c34a839b006200740128391005e0d1c17982f525be1adc40987ed034e0234427852b0a9a17b42c0881d0ae217a463293db1dc10abe15385e705de1ccca554261846e215c00e802f26621ad4180941501bd08de4008031003a185428882370a5e213c1308859055e01ac353869b106e216c18c8f63104a06c49cf42af8d2a1aac287885b09f21ebc282885284c3213c288839b0c9607944c7854d0aba1ee47cd82610d6620dc1818f27105d098642d84f90056214c2b68f1c846f08dc03581e50d36216442d85f709c508de40086150d2a098441b86b90d66216442d85db131e18bc3d787b10f921da47ef881d062a093c42c8031003a009401782af0cae151c2a880e3015a204c04682370fda17f432c8848846f0d2c1a284d30a5a08cc2788236855f21641cd8031003a00940178337056602ac056882501c60bec2b0808d0fd9098634a8801055e14441a583490486516c13088590bee1aac42d830902d61ee47cd83310bbe523c2eb865d0bee17144128321295e204c16c882e8bbf0e6c1c88611253629ec574856d10a517162fb82d705d620bc409855b295d05ae30385df02d62122130c325055e18541a583490c96263c34b86bf0f621ee438d8f9b060620bc3218f8d04c217f4412884905de17123c1c345069217f4a3641f7881610440fb46278bde189c13f87828e8718dc2f790e68d970a1c149833682d70d141a4816a89f30d2c1a3802b09f11b269ae8c148a0b1e342b685048c030d141a4860107e50c860d383208d6f0e6c2ae87430ac11a7e01f91a280570e6c00e802b004a0e440178347294a1bb42bd432186960d14190426186960d241308f588d2f183430786be8a43038c74f42478a42091a07dc34b068e03ea324c285052a07e2123c39b06960d1412385f1033e1584269462b83ca1a5442b882f104a0b8c0b24303854e0c0c16e94aa8bdb14040f2869506960d1c79785130ace213c3c883668bd70c0c16e8330848f0d2c1a282468bd30c449d44329851a0ca22e2c5ed04d91626179896a8aeb1a7c4e24525875a4e3228dc03f06a91116264844489ff010c9b944ad80c2424a0a1c22f028512ae2f786b688e70f3423940678776019a0f2c64b03c912a694e87ba839b02640e6418b8762062a253c3bb280d123629984a688f301843644329850a5002186c48108f10bfe30693aa85430e749b54289826245fa12dc34b068e146a0f2c44d03ca215c350806a83cb0c3415f860d05fe0d2c1a3864906720a241478319062607948079117105620d427f85d90be20b8c42d8525101221d4437882b0a9a0a840c3825a861b12a418683291046179c03588372996149428f85010a321ffc41f88410542061c0dd854d091a12b42cb91028653445c25442ff865201ac33a8345068e0df417f432980d60ca425583010b12445c2e288290bda18ac469857510b1171634c806a8aeb149428c85748b131a6442e457580d61a644368829100e21cc15081870ada1414a56878e89571a644324329861a01ac34c8844861b01ac1868328889b0d141a3837c861b12ac18688590a3e532a186c4ab00d621b42ba830110ba17a442c94cb0a4a140428c8807222e21cc1538243037620a4246818703c212b418687088603007401792ad144a3f441a28349089a0c022bac6a510c9138e307863728b6403a26dc5f9068a0d241f944a9895201aa255c6a500d50cbe0518cc4864317fc26d430d8f1a162428243018be60fca14fc34b068a17c426d40e5a10214a2050c06b068a02842d08dee8143028407241e587360e440b4c3151b4d046e60389c31bb503961a28df6819724cc08d40a18d9607940b480a1039e0d14065881101ca0a7c6ed81ff1aed0a7e018801d262d032e14f80cb01590a7e0b480a100d60e6c1a58345042a0c04411830d0aba12a42f8829f09b10c361a2855b107e061c6bb430180d60e6c1a5802b0722098496f84a909c6156c180860f220107961a281e4853f20dc28f84a882d30d140b481e5819637220b4c32f00d502860b480a10bde18341cd834b068a00741a4802b0722))) (q (q (ReplayFast.packedGroup 6 0x42549549046889b084c90f444b8eb21d743a386d129110fce8b4847e87370c643569262830b46ec90f84df03fa06121ccc0571e7e1d1c9588daf26350e4634094ba870346643f842cb859646521b3c0e70cd50d2e01d875b0eb21cf43a3835526360df48434349827e10649204347808a084c86881eb1d02281a1a2c421249d0cf692583ed027647fc81c432183fa0c82198c21724a90c8651c8dd8861b42141f6813b207215545684309803a437c932807b045a0f0c8dd8f47292218ec7ca91b7052a0a0c147842f03ed0c0e05892c0860304cc83e42fb803a14ec1e1807b29424402176d24d0ac90b662e0843285970f0c29d8265045a08440f5858104b218dc3568f9e8583007405a89e48383070428b8f94856b4c7c06b8182855f14f488f85be854b17f482a42a38276492c03c842701b10a7e304817c82cf42747ad40f3865a048c47240d9803a02d40219191022e46fc0b3949301d203cc89a827901b109861308c791af60e941e287590e8e0a7c67d93011afe4be459b429f803a35ec1d283c50eb21c9c3ad900304c231e41a18361008601e45268a4b00ee107409285250e4a46bc21d8d7f0a6235dc1ea83c106b2060c1d0842b085209b6848838284c70404822900c84c335ec9c58cb7027e050412dcd7f248633ea123c247271635ea123c13f02825042121c13f0292522c6bf424180ba0ec47df800322b1072e00e8137084e02d48e491bf263a010c8c38457239e11b4a49930902cd071600e81c5039600ca11ec5131f2908de00e906724ba0b3a10dc9af1f2a248a0fbc1630fe107ce87a8a52837b4ae473381df03ba36420c2d31b05963fda0b2c03d26a50286129906e803b113400e4025825a0834042401d804a21240c2884d003a028434a839b07221aec35786b5106e216c42c8309037a3db4400824303e6214c2bd856d0a1249ac3e8816525e507ce28984f8837b007405086b510b21abc42d862f0d7620dc184839b068a0e442ae884f0a9a06f475a81f304b6200412185ed103a16042b88eba83e7216c00e839b068a0e44429857b0ada3aea0dec5010a0613e4429418583ee215a065c24f0d7d00be0a48568804b00942fe85f3005d009601281f304360074050839b068a0d241a3900f030a19fc201884b019643dc0de8e9507ee3ac2065c02506960d240c28f8d105e007405081f30436403c32e88590d2a0e6406586b1048e1abc41b8801298a090c41285e70f0d06160f9821b201e216c11b84f90a02061428980ca830b009400e80a10cba216431681f3086a1a541cd834521ee00bc42781bd171a096c2f188010caa1f143df872f0f9212bc7ef818503ae207440982491c8108de012885b03e60074050839b068a0e44429857b0ada2e3c11b90f7037a3aea11bc56d003a028401281f30436403c32e88590d2a0e6c1a280cb048e20042848eb702ca3aec2b084c31b4a075c2d88e430f3e09243e48fdf1039059600e83450a8e1544750829f102609540d388371cee0bbc41240cb83e6009410d900f019605920f9c01d07360d141c886110c1e4a6c429885b0ada2aba0b2c857086a007405086950c5a197442c85db0caa1f143d9898f100207cc30391c70562209406a87da81970094065844b1099032e42b83450696151c7be85010bfa009400e80a10d2a216406585510f06204c3f78321104a0bec0b2421b803a0d1451140cb803a02841cc834b0692216435e94c51f1a18aa017c025003a0d14017821b01962ab40de421b805e00942938611037b00740508345109e153442c85f90cba288c807402f804a0074050839b21ee0d141a483471d2a215c427850b1d6a00bc18684030d223ac2012c01d01421a541cd83450692136c01283f30c0215742f9885910ae213c412850b02ca0bec17782f90fde20dc0de881283cb3b6c6798f1315ae3bda0dec255043506ee18c82bf0d620ce20cfc1bf0afd032e1a5834707023ec4065419d847651020b5cb31175e27bc58b40fb989a0ebc61c401d889a0072035c03514b100c68288dde805f14bc07d8526805708f49764025868a0d2495b401d909a00ac0dd8857033e007415882a50fb6209406a9143109203b4205884a803b215c42d869b00d607cc00e883704ae1ae415d88590bb6181c3d787c91fbe506440e401d90ae216c34d806b03e60d2c1a483250d7e05ac3d787b10f721e3438d8f9b03ca067441782630c7a007441285fb0bae0a4c3c2401d833a20bc31e885b073600c400e8025072200bc17682eb0fda204c22790ff20f2160440e884f01f606f4429419d85ae0b64412819d10250796184869b06620904409819d104a1784136419f805606ec42b81f303ca1a5435586b310b220dc2ed82ab0c0e1ec43dc871b1f3608dc0cf82b5058220943ed82ef054508de11d8253049a204c40e82f325d907ce1a583470a02141c7d88852833f00ac0dd885703ca1acc41b839b06960e441a3819f03e63ec47bd8853037e141c2bf881d047a15bc73641f3805606ec42b81e50d6620dc15586ab10b2176c34a834b0692140430387b91f3607cc11b84c3097e07c47c681bf105e207411e85ea846f00ac0dd885703ca1aac42c86b3106e176c15586950a02181c3d8871b03e609843db87a3068e08dc40982411c9a16d45b889db25a509862a38551102608de1909269104907ce42b85db0556) (ReplayFast.packedGroup 6 0x74c31d826104862cdc5af8b53074a2d44104865302624b340c9875b07aa2b4c45142438d8e485c9178cfb026a02d412147879a02490c6d047799a16490c6de4769a4da350a130c63b04c21da42d287788f0708b42574779969e028c58447698c762d7c130d22f04c11d561ea84e48e6704d405a8731a37e1552397c3bf253a3fca392d2251ac9149e848848d830623643e942e786564eda0e9c2e725a61d6c39e81d30122017496c89ef012604fc9aa848d1eb605ac9218bb683a70b9c0e983a5272a149a386cb170cf30ebc5e14527a5a61d7436887590e8e1d6c39e823b0a4e159c59b840780ae00ec80a931b00da101c1aa45278e1a0ebc1a4d35516950b9e173867883a70d24969875b0eb21d743a386d10a4e074c02e92d913de024c09f9355091b2d149218b1c83a71cf407183a5068631ec5838c8b143a286c02b803b202a264498d806d06aa03e41ea83db03a6123427f860118d51c36646858b19150d261a482e7a5a61d6c39e935505cd0d266c785a51b710b9e7ad8bae85430d2415082e70c672bcc9178bee85cf0e941738d8107060f143ad90030a4e028c176932f07aa4de4917863285db48bc5c542e784260e9417382ed008e130498f835f0d771594321c11f07aa190a176c0a316a648bc1a742e7874a0d34969837d01460b9c9ca82ec85cf1d7436880570076446c17346b7a5a601049944077823e084c1d28343141631c403b841d24b119fe66192171416350232cc9ef0c67282c597434f98fe27bc5058d00864f282c58242ed960e27bc5058b1c85cf1d6c3ac873d0e8e0d54843826a85430d241508bf915f600e48c58e7d18a21b343a3931b09be0b9c62b853b077e46ec9678bd485cf0ebc1738bd4854300d403c82130542437c1768d8115aa2eb401c918b26aa3c04a488ea685db084c93290df0bee127401a80a30a7601e422684b30cae0bb46cf8b8723e23a92176c679008216c499c863325a50a861508d811e122eb401c83af1cfa0d3c67342a1842600d432c80a30cfe0a845c389e305d90a8610983a5006a1adc01c86bb008e1304864835f28d2159492a85f9196e040473e90d90d9a04fc0a0874705ce359c3e08add1e0a0c9c15046bb9d561ae61a78e7c8d6f084c6cf8a5d05d919fe1098cbf144e0bb602384c121920bb41af4659814616c49aa938b0282282c59545b1a6aa2c4213ec27d0b61195e1df856d0ca918ce3ad87590e7a4b3c1aa83bf008236da1a7c2e70d990d261a783490c7602b403c83a50c6636041c186570cb24cbc1e283d50eb61d7480186d1087604c46e38f4d16f918ce03c853b074a0f143ad90030c66011c26089d515720d7c325841908360f549b681930262378a319c6331b1248bc5b24633874a18cc1e2463b9afa48bc5ac4351843e4aaa1a4c34f06a20d2431d922f15e518ee5ff859917e10d261a48d81245e2d721a4c3490c7648bc5a7463b874a0f143ad90030c6618ec02384c106be0f5433f8a0b26022d446138b5a8cff4de458f4349874a0f143ac87470eb6400c1a48d891672011c26092f906be36441ea93790cfe33f21a4c3a5078a1d8c813875b200618cc02384c106be0f543598b3b26f22c740989097069210ea359c3a5078a1d743a886d10eb21d1c080931b00de105c26f81cf27ed1ac66868dbf0cff4c0450543519afa373c1d283c50eba1b447a68b58869f19fc34b92d30eb21d1c3ad873d200614ec1d2927b07ba0004020835126f2449c1a781311bc6176c67f46af89d628f234bd35516b119fe1d2867f1b02010493d8e188c0f33ac02e938b25b2181c782467f874a19fc34b939526aa2ce234bc67f25a60e941a593950b322d2a1a5c75d0da20d3402b803b22360d2a348c32b20d919fe33c867f26aa2daa33fd2d30eba1b447a78b588cf34d545a146598832106c9b68e670c762ed232bce3f0c762e2a32ac3bf25363d4c1d046438c96064a31dd2d301623d32319cd770eba1b447a68b528c5f04c4636434f893a0d3ca1b855c8c5b04c40928b228c5713fc82982b725cd189e3258f5c8c0f04fc0a092431acd180603b92048bf702dc53f45f3874a3f5a0cbc56d0865007600e8196834b00740d245ed803a526a2f4c01d2185179e00e935681ef007407b45e3803a47ca2f0c01d2575034600e80d08bbf00747a3436d803a0db22eec01d22e9176e00e91548b8b00744f845bf803a352a0d4c01d035116d600e91808b5f007489240c3803a030a2b8c01d1d0d15b600e863a8ad300749304555803a461a2a8c01d22d5152600e8f5084f3007413c41a3803a068a1d0c01d074102fe00e80be80670074019452f8d021212296c3a523d24ddca0e439f87ba0d4210bc2170abd0cc600e8f47073e0cc204fc01d2302027c98e4527874a4e5228bc54906a1144e33c90fa898b0fac26281828a1f421422783828a0b19946ec45039e4e0e5227cd03b2599138e7928758831714ec0c540718c9e01c496644dba4b21b9a269d0bf214911261ea92f6888746dc84742d58c8e0b521adc01d0ba60f0c03d835b06b212f4224844323850bee00e853b1e8e0f0c03c89f105f60e7c275855d21ee4fa42db444fa072492c842851504924ffc22744af8c224ffa22ac53b078646ec94d84eb05f5113e914813b207242141f68249098a12d428a8395089e411c22c86370d5619aa227c45524a2)) (q (ReplayFast.packedGroup 6 0x1d6c3c586790f7a149424e94c11be9149689e85250f7f04d468d47bda6aa3aba3c5c78b1bed19e61d292d30eb6400c1a18215227a130c08f85250f7a19e47ae47bda6aa04d469f47b98f721efc3de8bbe8f7f0a1c75d47bd874a0d0c89e84c325a61d6c09a852516651ee656f93551d65131626280a30b16169473146b38eb61d643dc875c898b13147838bad26aa484475344c58d662d641d78035098a121470d87bba27a0854264893711b20fa42af856523c614fc22886cb27e91ace7868f05227a2ec49aa8eab21de12142be810107ee033c45042e78d66091c1738c15000e169460147b98e7a1d1c36884068f0f1edc58046b38d66091c1738c0d078201ec01a92d30eb6400c3c387b7875e02b23d9d15f1bcd1e1e5088c6521de0f541f483f126f244bc5f6842d223d1ace12382e70d66091c1738af28d674d546034633875e2d82262d3551be10b9e26282e7014649fa173c3a50c66132449b83d5078a1d6c80182e716b24de4272930116450b9e1d283c50ec6409c3ad900307aa0404173937909ca4c0468742e781464c046f08dcf05ce345a319c0a30a8e433c2c585a51c85131626286331bea1acc9088bbc8d6713143198df5014604041c18fb3265e3c1c1ea86b28c67131431983c100f60e945a984c9126e0f543c38baf078a1d6c80193790bc62cc23c3c3d5042a44f408f8b59032619e632588d48c6719e431946b3a5a61d6c3b19003204e4de498094431bce45246944679899224dc1ea86b28c6704046fb837d09864b4c3ac875d0e8e1b4498d806f09be073c2954525a00644f408f8601083a14c421e864b26091316262935525a62eb43ad83dd20064de49808b2e898b0f0403d935525a60a1c3ad84c320060e342f18298871b44f408f838d0a624c14325843d16b10a661d28343163e18045ac415f85320a4c0af8ff486630f0c29d845506610d9e11d840686634a6c198432f80f61712123c1d30c6507c69aa8af283a7074c0f8832f048e02441b38cb7259a48bc3ac8f3f14a60a8c5964247874a0f143ac87270f0e48bc123832f0cf23fa42628b130a4a0a8c58244c587860e941e287590e4e48bc01a8b5b0a4a365c4e884c48f0f0cbc1238d810f0e0e941e287590e8e1edc01a8b0713a61eca3dbc03525f2321c53087b3878613123c3c3a51b420f143ac874725f22cf2186c07906191316262804700f204ec1f6903903f617b425a9091208e4452227c03505f61134055432f848e0efc197844f281219e2227c45d006a36043c3844f0f351e1e96687591e7e294c8ec813f0f0d1ae60518c90865f01e42b4832f048e1ae433c83a50f651ae601a8d810d72113c0518c7e8d7301e42b483a50d721ece1e2875b0f2e1e86298813b24960fb481c914f03fa44fa35cc5a51b110cbe03c85c5048e00d41978eb515c60e0c536432f806a01e42e286b90b5a1e84227832e8f430efc03c85c52812390235cc7b109020efc03c85c528123af2123c7a1048e017496c809105464e2c0a0935516590d9e02e92d901224e2c0a082a31a11091e3d083672722091a1b3d38f006a1ae4020835307aa01e42b485430b8a10843d893ad09020d9a35cc07900ba4b6435c47a18f424e442a390cf18f11ec61df84211fe601e42b48543027612c492847a18f424d545ae47af8a7643da3d0d355008604ec1a4948d01462c5a35ccd830b8a35fa1a4c035288202ac17dc53b05f60f0c94d41f183a60d240f84679a45e2d4a1a4c58b069219e435c922f0f411a4634892cc8f432e3c96687591e7e294c6cb8b328d73369496687591e7e294c6cb8d0c8cf30d242a38679245e2d8233cc3a5191a36941e287590e8e2d2c97c8dbf0f220f0409d86788693162c9c8834883e3074c0f887a10f5e1ec46c186b916bd1ec61d28dc31d762f0c01c810121b205046cb8d708f5f07c49aa805d25b22edc210938b027e05049208b308f43074c3d081f08d7300e435c47a382760fb456847a1a9021e6e04880aa8d23485452941f183e21a449178b5e8cf301e481c908507da0e0c25a86788f170ebc071469183e2322c6e183af0b32364a33cc5ed0a890a1e33c80e283e30a1c0f88691245e2d748918b528d6f1e6c842469180821adc969849d0eb61cf41a983d50cca04ec8a790f68aaf1a446ec832d1b8d07c63c5924b0f42084c19d81f109122d4c3d18dd916de371c2ab8b6c8f471a444c5879ba2460e0a2abc32d09820fdc3cd818283e300d45a981f10f222c220f8c2130aae47d40f881828f4301041a6821306fa4b4c3ad873d06a60f54021813b01561e840fd848913460fdc5ad47a188424eb42ac87908f174d5492582130f160e0c84287a08f17084c3d191230072462c3c585991c791e8e89187a283e313040f847a3842600d409d80ab0f2215648a79281155e166454447a19d7216b471f478b9d7e16b47214287850e1e2a3cdc57d13251e4603c878f88420f041d0478b806a492c109878f03961e2a3c7d24b18f204ec210807907820e844e9878d8ab25272143cd8126aa448c6bb41f1a4360a1c14b81f124451e2e9698763204e35cc6bf8cfb270635d2150c2090ca604c445141d38542074c319476991c63072392c9ef012604fc3b4463b80ba4e2c96c89ef027e3c649218d7081b3036498f42618246378a121c05d25b23c0c96987591e7e294c39291d883a7) (ReplayFast.packedGroup 6 0x4d496c89ef0c8648bc1a78a350d62152c6844643964a2cb459989d10a975244847444b8b56164401a807906c2112c6c48a4f1b2a423ca488ad71b21112e2d580790b2200d41b08dc9169e29946eb908f00725244225854a8ae7118c70c44a1a71e4cca1b3c07f06c201da12fc25f142d0c9e03f836100ee16741b3807f06c201dc1938baf074a3ca4969436780fe0d8403b8327074a0f143ad873d06ce01fc1b08077074a0f147948b5e873f4f24383436789420e7a193c46300fe0e941b0857300ee0c9c1b3821301462c4479485910b4e4b046758ced19ca14ec86f8391877e0e421b3c07f06c201dc2d58dce864f01fc1b080770ae60e941e28f290c86028c1b383268c8701fc1b08077074a0f143ad873d26663ca4321813506ce2c7a321d13d0b562ce22b9c36100f201fc048805d00ee282c96c85910ae602ac10986431762359c01d93ed14a5190e93290df093a17dc30a8bab1ac205048fd461583160b9c33645b18086239a2b9c05d0b224b641a68079074a0f144f78f290c0e2c8c596862d0a760efc0c583a1166a1064038454ba5823742231c07f06c2140403b442b93aa101e46c83e3877e0b9c32b866d09d647321cccb0b01c62d921a5c3d521690b9e1df82e6848710ac1d041e5878250e203bc24700ee0794121829981220292143cf2726e1090e123807703ca30441d283c5048e01dc0f2828704860a643ac87470eb6400c1a5839909be4c6c579439983d608ec264852b126e1d5491042998eba1b443ac87470eb61cf42b3817f05322bc45e785a5080d0a663ae86d10eb21d1c3ad817f15e6151c39e85670532301a121c287048e01dc0f283a504862bc45ed93550a762f3c4ea90ef0c960f540c981311799090e3ae87510eb21d1c143824700ee07942b3817f069607ac1658aff26360f8c26f8c33099214a449b861504850d2e123807703ca02b2143c24700ee07946064243820252620f2c24303ca0e6402e854b050e2d7468d86c725b204fc9218e1e850f0a1c91f8287048607941cc8a29023e0d2c09a805d0a9634448168b1e86972d446ed834b25a50e661438399014648fc64d4399814605fc2b3823b19222c2435992d2850f090c0f28287073216946e94399874a0f143ad90030992060c1ea84e50b4a371a1b3c3a5078a1d6c8019286850f07941d283c50ace05fc2d2875d0da21d643a3875b0e7a2d3c2038dc884870794121828700ba4b641b3923f1e022eb42d08f0b0d020e644fe43678b4a373a143c6971be1090e1218e19247e02ac26484b7006a0a1c53c8de1091a118c0d28e16850f0f0c0c183e911b201e453c8d17091a408c21883a08487079412180a30b6232fa121cdf10a8e038c2d28ca683cb0d9c1438243012215cc0f2938b13de04fc9218d6c8ae70d9c1438243227a27bc3df4367850e090c740805d074a0f1404989ef0eb204fc79f87471e864a1410f84df1a3a490497a8393073a3c9c2c2424384863c1c02e92d91e02176c3488d6285cf10ac2a183a084873a041214287874a00d414383670ae60b9c679853b227a133c8778643260915ce1b38035050e15cc6798cc3227a4b4c08f875b026a400c8ed8c708ae7159c0bf8e81198a2c5c1f1d2d30eba1b443ac87470eb61cf402b84070076264498d835500da0f8c9dc4367806a0a1c1b380a30ae619647358bbd25a61d8c81387b28cb314ec10a93228ae70f0c26483a5078a1d6c80184b71d02379c0c183d526f201e4098843b25ee10641d0854300f2123457085e314910d9e01a828701460e941e2875b20060d9c29d85df042a44f420c811f22e610f21b3c0e31bed0d1e813915e850f0a1c6748e8119cd0a1e143834723c23c1a1a3ce81096e13246f3818315b20f0c03c88d907d2123481181a507423c0c21884631ac90a1e14390cf1d510a1e7408367175901de123828700ee02941a385728c7751cc27245739936017470c854b0b16017433c8d6f27164b6409f8ffb1e290d1e173858b068e15cc02e854b0c0f01743038b8f1a8a1b1c96c813f24863aca303c05d27164b6409f93551666490c5dc45738b16181a1a3c58b193d01de1238287014a01dc1a382e7098a3c7467989ef0b3235b47358525826a28a2262c4cf23e90e365e18cf71ae2015c04992d9027e490c78c434780ee0b9c9088f0685cf48fc0554077868e0e3417381e5227a19643de92d301562b5c03b875a85cf0b9c26283a506864b4c3ac8f3f0e8e327403a805d13de024c96c8f43250a35ac09f8573235649021c6c347071a0b9c6738ad71e010e367818ad719d10d1e1a3838d0c76149432cc659162919e667a89ef026a35ba31dc2e70a4b2c5c9c5813f248605aa262c63b19ed0e361a38bad05ce386a1a3c45d00ae0d1c9aa838d05ce19fa1c6c72519890d1e1a38367a6aa3a9a1a3c2e726aa3aa2173c34701550a1e12382e7050e1e1c12382e7050e015c96987590e8e1edc8938c5c850f0a1c2c5828706ce028c2d28b7286cf4b4c3ac874725f2028c2d28dd085330d9c0714287850e028c1c68525098a0a642cc8b708533121414c4525871a0a1c051852524223c72292c48505322f0a1c6c287071a13169088e26871b4b4c3ac87470146121414c92f91c410a6601a87ba850f13143dc852516ba0a641438df6853344f426192d30eb6400c1c68135053114961d2834325a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfbc8ce407780ee1bb40ce8c07033a07c2250c13f02824e4a23fc3ed208e481c88f435b80f601341ad42878d2a122203bc28706c201dc2c884e0850f067460684a100ba06741d289ef078a024c96c8759027e3cfc3a38f430f824a1410f83f509be303c5ef828708fd12860ce84a1179512b6218924489430d8403b819d0942164460a836100ee0e941e287590e8e256426f850107063ca402b819d0a0646ec256859d0d2112b60c2804909be12b411683c306c201dc28080351e721c343a4848b211a1cbc2a0924506b11c3634387b48b4710742d146ed830a0d8427346b987ca43ba32cd223248d17ce2108a828b0b006496842438a7e090a123c1c50dd906160c282470cb113860ce8c14830b061427092fb2195140e0ce80ac88ff0efc23f839d0b09138625082478e1e091a176c4df0a060472123cb370e1e17ca0c2c361048e06149aa82ed1b0213840c2940f021e516c5a483af14aa2d2c22a8b4285db06149aa8185007e0e9493d84e1281e043ca2d83af1fb2081c5ae8b59033a2d7c1988b80830b1c3c59b84e1007a0bb40c28df50d7207f410587870e1a38623c3c3a524b6516c1b08ad519ce3c1c1d783091e110616176803d030a1c3450c8b588e1b4b74919418585da138438685f30f1628bc3c38e1b030a0ebc70e478b945e325a2f9c03d26a217ca386c2ed007a0e941e2875b0db648cc6f842ed8e1a41c4176470d8d721c3450c93508e1b1ae410581fd006a0674386878b243e1c3c5af478b8f461c3c5c6470d89c21ae4103820b0f16448c387870c8f470cc4648478b99220ebc73b42218f3e1c44110478784164bf23aac2071fb11d3e33a91fc8e4b49ec62b4707a4f62f5210bc53b042d13860ce84e118061384383872509c313844f084e10e1e2cda3a4c19d180d1c9601e8a470be51c1e3878b388d7300f42f946b38cc21572358cab5205d1a5e1fa8fbc8d23449c62d4659833a2fba29cc6db2465144e099925689c714ec50044e186c2091a250c19d15e50d6e1e1835b09420e0a262d0b11e9912862e984b7099252541af446d81c6372222bc4a52671112e11d832b0676244a1e3c59d0b2239ba1b3c4e32581097e02e8512833b097c09d83c7033a074e51481ca833b097c1e3931d027e365c0ce83a503a60f143ac8f3f0e8e4764650930116ca4be471e41d384be0f1c98e813b084e46fc8c981d300f2433c15185e30f0a0d9a1e3c25f027601fc1b083c708da067412f844b078e128422b836109ce372222bc36100fe115a1e3c44b03a6097c09d807f074a0d8426280a31452091c68e8c9d23661ba436883c6898b074c0ce8dd48943015c0e9825f249604ec03f8361069a510401d8a2904a6091c280837f067e247c26f931b0e921d3c39e86d72159112e2258035033a097c925813b008601e425084c5210a0fb481c84e10146275c2c58b73078617b429c8631834e3f0c850453986c201fc97f824689c3097c09d807f06c211b405544c586c2097c09d807f08da2d92250c1d304be04ec03f8361288211b651484578b3a091a225c1d316bd06762d2819d03a6097c1b0844b09ce37da225c361033a074c12f807f048e14047f48df6833b074c0ce436788da115a0e9c25f0276010ca46913d006a0d9c22581d3149e0c346c441d384be00d40e9836708961284231813b008652347a58dc90f460c3494e8a98894304ec021948d1c7e2a5c18644638276010ca4689d7061a2d92225c25f027644f403f83610b56091a1b3c25f027644f4021948d00f201fc1d28361048e112c79485ab0b224b0425083668897097c09d913d06c201fc12381d3008652341a784a116710d9e6c885c51b290d3e2d58b5c83a7097c09d913d06c201fc28081d2864f16b45e3425f8896028c2258463064e0d3c1b38c970d72028c12f43c79b06432c5af425f898a0e941e2875d0da21964514811f026a0e941e2875b0de6097c3ac874720060d0c2ce8b17145631cc2c8927d26361074300937909c210f431885e5078e14e232cc59d162e432c64544c5874a0d841e2875d0da213140518c7921962c22225c32708c60d841b3844b0ae6131432c859d1ba919662d5836688970d9c1d285ab078a112c6b945738b5637221a7c5730b3a0d3c70d8573069e0c9c231804300f20d8432c948d026a1a449088df08d230e941b08691211e00d42c886971656359c6838a45007252440ee89391ac11a5e52986e90da235f48658b588d232e1c69e8d9f0cff00e40a0867983ba4b1232cc34f0ae616442d585a71cc6376465b818b1cb915ce1a785728c87010c03c835f091a0f542a0843b0c0f10641d045fb93de350a1c6c13f071a04d468e438d9a3a3fec710434f80ba0d9c2c8834f01220c9c23183a506c2181c3cd820f006a0f1496c89ef0eb21d1c3e083f50c86423c98f81350b3a01e41c68d6b14920b9c85084290bf5190e4f78a29026a3442303c367069e017430392d9012627bc09f859d0ef1181e1a7805d01220c9c23183a506c20f1496c809313de48bc3ad813f0c0e423c24e8643026a2c8c150816a8c87190c1508b508c8705ac7fd8bb68c0f2e249218b2488971d7436890cb169d0d3e02e8091064e118c1d2836106ce16441a7913d026a02ac1e292d913de1d6422592110c0d112e29d914b259e0efc69f434f80ba164401a8091008601e41b0844b291a) (ReplayFast.packedGroup 6 0x189e1df80790a7613044ea88d90c220f8c500809b11d50b660128ddf065647bc5c2805700720b620cbc0250a761524018806d00f20efc1d0842908324a6c173804306c226d47d7855d07c623643de87be80bb0bec3e0804300da14ec3e4802505f61f0403c806d0a76189c02e84c113aa325481783c30bbe0fa40cb47c9826a282c2e783c30bbe4a6c218842f1f5e157431590cd0bf21e742eb85dd0f8b4aac04e92f48c4f0bec3c580251bbe14ec0188e0d004a1c3c6bd8def004a2d5c0eb8f4f031e1b3c24e90030c4e15723e0d3e70a591efe64191ef19791ef60128d15004a294c3739003235e37ba201d2590df50bee0128dcd004a35ec29d93e70a5a01e42b480251c1a0d8401293e70f7a14b429d80790ad21efc5ab81d70bbe108c201813b0086272c17d81f50706246a3dfc025161e336c262c05709891ef69f387bd0bb602440128cb70546311a3dec53b27ce14b403c856900bb0094706805d004a1ef487d86e90e964be45ab47bd804a34523a7c39328ee16023a4c49d0f5d19fe7b988548cab195481746598e4e0bb232ac56d248916c6173865485db0f0c09f809d0e9e11920c5c03d22b101b60128e0b004a062c03685b10cfe1d248a582ed0cb21ef43dc86d90e8e1f041fb8e0c8f7b34147dc8db28cb3452c29d8025077e1964a3187b9807a28dc68a42ed8b62176c0c5806d0cfe1d248a58cb7016a01741d8853b004a36cc01e812f24663d0436c813f1e7e1d1c9678f4305da4a1233fc5b128b601b4012836124221ee43dd867f1c1d19e601c86788cff009433f8d7b00ba00948ae86e90da2432c5ab467f876200945d08d570cfe36ca3ddd08f0972012c29d83bf253652ec343924507060d623dcc3612422024401287b9141631223dcc5db004a02445058af917ee185462347b5996e311a3d9ca850dd9185601c94668b6300946f787b300da024414c8079042616c450590df24ca047c24e864b0bee185401286ed0dce400c39e8f5d06aa00ec5d046ed80ba00948ae8a531aad01b60c5802506c21bb4a2d806d1cae1edc66e406d8dda516c2a3806d004a0d846ef87b322961ed43dbc1f7211d1ed60128c830f6a2c3a0fbc3c3045a14ec94d91bb00f6524404c83a51f2a0a5414181f68f6b081c88247b383161d260128dcc8ddb151c03680250e91062e0128e0f0dda00942d48cb71c2a062c70647a3a48a0d7a3c5c0251c150d8e1d683628ddb151c376806c8e9344dc6f746ed80fe3ffa32cc0251af517569a1852087a310cc24c83d1006514862e584330b821362281c0b7016a10ca254c5cb074111e603e80b500650e7e355926286133fc42bf42f5874a419a16cd2b520c1098e0ef81310656098a13fc55d048f15b416c866c80db01b429041af894a07740c7409980fa46e41d0406d8e9206bc04c806d042614b2036c02506c20c2403641b1a54a371a04cc52d0bbe010c0d8853b078600941b081f508fa02648478247253652ec340827f026a196213fc361078614eca5d85df0c8212e402184330baa02dc254944d00c23e5404d857e848f377c29d83c30676155c483855b074a245c485827e813300940d8852d08fa07d46ef85df008614ec1e1807b06c20dfc281808d117a00c405a843105ea1e742ee92f501320274123857e85eb0cec17a90cd0c550bd6489892505ea22f213fc5df0a760f0c03d929b0c2252eca489066836314ec1e1807b06c2012429682150bbe1bb413f837f2536157c93284cd097652ec2b685d70e860f2c1e6894e82f3040444b40d182f2012403d847927ae06c406880c501920e7a3c3c04901be466c1cf472f9182142c46146598b9e46e2308c1830aba17e432c450383ea242423ec61116ad0f1e2ed82cf02aa2f9c0e7c021022906be1e3852103fa00941b0830900da0094281406d804a028c6158c4915f2015c036847d17ed01b601280a318562be401d8057188a31241b0837f045a0f0c8fe91bb14be01ec0248ddf02621cbc0d781b30aca073c32586371f3e01b48bc86cf188e400c7ae472f8092297c0e08f9504b206ac0e281bb018a51521e3c3c70e5e1d260128e108e5f07f401286ed1bbe3734387c1ff1af51bb629d93228cb315b433643c7878e14860128c94878f00941e385208c67475c5f543c7804a2d5c02b83c71bdd184695c8e5703ba36321e3c1fd0a76157c24e83c71b9a077c7074583a5722bd213fc27f051607e4539452d804a302a184d45b0146312c8dd86110611140e0518c4a878f00ec2c18354874b0a3c7ca8720864f167449041858bda26c2012c3a5004901de1e38e6a804b4b4c3ad81850db601dc0128b50830b140c5af818504220c9c87784cf28b614b40f58659219114b61938361211d141629d8a3907863f542ef4327864e0e963878076864f2d4c03b832707330244a07432780ee0c9c83183990e5d0c9e1d28077064e1414319940e8a0b01dc29686670cca197c01a81850a7643f486884bb29462c6c2d38b14864f0e9437683270a0a2dca193c0770a5a19942cc83268ddb0e945a780770a5a199401a81850b5616b45e08b1b13d644421d2c6ed1be21d241d2923700ed1d265a986eda6aa1bb45ac43998b4a0e62397c0e3162d1c362d68f0a8a0b01dc29685990b2a1412376ca5500ed1a460968de689c304fc0a0931d1a850bb61c9821f05d907c62d68e2a833b)) (q (ReplayFast.packedGroup 6 0x3a241fa8477274630ba215c13f223e11d46f181310d81103620d83a7048308b47b882ed0efe46220c0c12915e606041208bcb007240621edc03912de2f2a120c53b179e0eac0288241185e0f6c6188fef043e27b21edc0511eae169c3668c371e7e5174271424180a20eac29d87b918623fbc10f93450129060657981290302090480d83bb0a764a6c01a8bd918b2014496687591e7e4ac410f857f0b0213d43439245230646dc81742419796077401c83ab24564a5a0c0c41b074e04a480d8af300720eec29d929b006a4b043ad875920063cfc393818117b2014496d91d1012a2fa410f80990b02157433a864b08c210349fe4181a5821d74368803903ba4a5c5e54129825201746ff412986c64c2c0c0836304820f6c2158129007a0f0c03d805d0a96111c89c86df1ebe08040eb803d0a763f5c887838700161c1424e8ded0d622752223c53b1c6e392430b85db088d152e01a805d0a763a4c55e8e4b1daa44e4a4885db0dbe353c7af90f326c910ae1ed83630302090403d85ab0a0200d402e8a8f1c6e152c72443db86c60604120805d074e10aa0edc2011fad04a602e803d16ce44e436d875b03b6527c960812883b744e436e873f007a43540ed4241807a1e8c1ed930b0a760f0c03d805d0b8e48cc09786df1ebe185c74891791d3239c4120864f26ca34e230bd11f13aa1064a3745c7806a171a1edc7a307b608b402e85010cb237b48848617009e38040ab8f348cb300d43db45c780ba1edc74943db807a01743d18b9722f22e7409785a7139e04a65cb85db02510c0e4e785c7024a2f8a17dc41b074e08b43dc804f25823cd432c875883b744e436d875b007a14ec9608b970a9216ac09440b187560f1405890c083a30c0c860418180ba0bea094c53b164e2e0c5cc89d502521074a37414f83ba4a5a0a6c0510f71004e1a0803900a201d496086c70eb61d740a6814f0e7a1b444c88355252e0f6c0ed81d10302004a3dcc3031ead0a7e380829e8b8f171c4e7442b885650d23dac5ab18f6115c65446f98df61be43798f3f25211ece4f792cd1fb633f22b1c5d50ac615b431347a3807a1e561d3925a8eab1d5474244578082115a3c9c02909311e2e22b8de28e570a1489646ed893a3f0234fcd791bba07fc6e5467f82460d9a26fcd7909be302232bc53b0a3a0eec2ea855d0cb6189e1e88433079a1c0230cc5ab2979185e25291411bfe04a4689452d9f2a0e5226fc2071bb9115602e8dfc888f04a4692442b8402372a1b1c05d18110bee60487951bba35e401e82071fad0b66095836685970e9c1d58cce84bf1ebc51c849d03fa1a7a11bc75b20064ff20f9c53b077e29f41d0418b8aca4954907406d884e177a02ec05d0316084c0f98e8100d907ce02e818b042607cc036d24b00d907ce0c5805d014600940f98c8300ba516c0c580a3004a113465e80410426499403c90df0bee14ec259865719b6377c11b8cd90262106c30c41f383160174109926500f2437c2fb945b0a7612cc32b844d004a07cc0c5805d0146282c0c5805d0426499403c90df0bee516c29d84b30cae127437686e70e7a299c0128b56846f062ca40805c83170174a2d802506c214ec0c5821104be08dc5e9807b045a0f0c8fe826b00da28e42b883a521f909ae22a82ca846f009402e818b2296097c10883610a7608dc0368c4906f628e462786170cfe15a43da423780ba08dc0c5425f80ba062c8a5945b004a377c1cc823700da43f4963849d0976133432f94a3267632f211bc53b21a107ce6ce8b8523e23a720c5c52d03e601b40c5807d00ba516c012853b073208dc26089d50bb6097c11683c32376177c257856d09d610bc2eb85f9205d097e66d929f161d08de0f980251bbe04b41cc818b00ba0b648dd824109be4da411b86d90e8e097c1b187ab1d39090611681570481097e02e80251dca2e7c66c83ad00ae43b48dd4241877e10b48fe8f270e5507ce296818b084e177ca07418b804a062c5f28d05007a07cc6aa87b90dba1b4473e8b2883e700946ef818b17ca3414103803d00ba516c29d8fa1010e1b6436e86d103e631bc22a8b29219635620f9cf3f0f65062e0128c0b00ba14ec12083bf2536062c0128ddf20a201b4a2d936903e6325411691bb22f247f426f84eb0d0e097c260804b0f45097e01282370db21b7c3a38f5f1c162d5c70a80570f2609aa0f9c02526d207ca120c18b004a302c0128ddf20a20174036853b26d2090464a807b078646ec26f825f09822754025911f06be15b4827425f804a08dc36c87471c1a52dc5ab4241804a097c1208ee4831700940c58c0b0a7615a403d83bf004a377c0939369192a4b3c36c8087007a35ea11bd2b3010e00f46ce418b804a377c7d0823718160d8402e945b004a4da40c58c9503ee0bea11bc0251bbe3e8402e945b08aa302c0129369192a062e012825f031636ca0fbc22d078647f42ef807b0a7607dc3d7855d046e111c191835f002a3cd217dcdef1af64c6470742d9a81e2f4a12fc25f1e4a000c878405d80ba1f04740918f00d9065e0958be480bb009429d82fb00da1e2c3e0807900ba298c5488d8d16d200e40cb8e55077e0b9c2a483a10062106421491eb1f5e10ac71c4197804a01745b491f11b19017617d87c100f21e2c03680250a7601741df85490742106401881970c4e0b645a091ed1b39) (ReplayFast.packedGroup 6 0x146c3a286e3256607f42b0850509ea41aa00bc3bb006a14ec94d825f063607f451c926521be199c32f877d003e12e48db8201208e0f94013801728a60f4c1b487210e250c6e1dd853b253600d40ed8ff70db21b6c79f875b0636007c96694c718d60024643431b84be00d40ed94c718fe340450791d1043e185c6d0425f806a076ca6383bb0a760d3412f81fd24ca437c333849d09b2146c8a0848f0e7615fc79f821f141e31ac0938c7c84bf00d40ed8d81298e04a46358c7d024e097c2d38c8e829f0524096917e805300a402e814f16a908061dd853b227644042659046803f14ec2e284210b8e185c013801f099612e418d8200829f00a4579800b006a053c190c3310302029a0a7c14f281d08062a5865f275d053e0058029006a3a0c2ef81db084a108c0a78035040216aca138b64840300d45c58b6f236e1ebc2d68bc0829f002c01a81db0052531c0a7820116de12948a081271b8d08061009013093a085a0a7cb210b562cba014c14f06c6053c005803506420cc405384ef077600d42db853b0e4215c400f837707ea00a433a9119043e531c29c8c0f074e0f6c02889ec87b70e9c5e4841f08c10c86052800b1d0600d42ef84250846509c005814f06423a0c01a81db0bbe109421183db0b5630621edc035284e30c2190c443029e002c19094c707b62fa4a028bd88643053c005803503b6160c30f85a7094a16ac190818e8c3f306c30f81ff1849187e0c7849d0f5e16b463144438886053c0058035182207745e583ab00a200e494b86cd1e7e025410f8617181d110e0a7800b00f61714607414f8016053c01a832f8662503a0a7c65900ba053c01c83a709be3f5a0a7c65900160cbc0a780a7006a017403d85df0b8a10942118abb08863a420a7c32f0cb200e4005803500ba137c7fb86dd0da21a5c0a786af03ba187c94b849d211e32ea357c05d0f763a4a0a7c039199e053c76a469780f617140fb8e90865f1964005805d09be3fdc36e873f264a3b54197940e8cb3002c32c8697014d15c629d929b074215c482487ae8d2f002c32c86970d5e1ac494c81dd0c3e1d2430c46b1a532177c2118425006a0cc47418217006a12748db861f03ae38fa357d29927bd1a5e00586592532002c32c8035066201ec2e281bd0d2e187c24e90391be51a5e03d85c50d2e44cc6e846979cce0804898849d0f5e16b478b4659806a076ca07461fa21a443a30bc5c70b8a007c0138421077614ec94d91fd0afe1a1c27a854b0cce132c2fe838508a611a47e245c78b8a00a400f8027077614ec94d855d0cce197c869854b8842175c1fd8fc507a60f941c24539877614ec94d911909de08ac2db832906ee1a1c0f78a5707f63ebc29486af0c3d11d6660901b19dd076e1dd853b2536531c03d91bb045a4cfc0ed85df09ea3dc48fe84230b5e440419184cb0857058c07a947c8017002c59b800b085635f2223c75b0db642ea215c00b17de10ac005805d1af110ae05680a5048348d41168f71027e10aa094c05122621434887400b801604a45ac41db877614e20c0d33f281d04a614c8181088e0e9c005803d025251447eb4129888e076c120800b0252325c1dd853b00f608b47b891fd027e19d46f8911f083211be1d387c70789090699b932483b7060450c84470302002c094854b08ea09040ed87c31be1076e1d3803d03b6397a120c47500f60e9c1dd853b08de447c20c82408a9704a40c0800b088e152ca2893de8a970e9ca07933f0ea9111e0c08a19088d11d6673901b197d111e0948181001602b4223854b03ba171c64b83bb0a7601ec11691791ee247f423a911f0b4e3ab22e3cce5045a3dc409f8d310d81152e25291410b4e385c64b822d22f23dc40ab9456888f0eec223846f2036339c7808539845a177c7b8847523f911be65f933f1d4d111e1dd834d281e08b499f8f7123fa3c04206c47728f9002e00580a485db49148c1400b830204a4005844705da10342d58b4e85db106c237803d05da0e9c0ed8b6e85db106c1d382ed0a721dea237c3a700c60eec27785b706ee19d41fa8461a4ce0f12005c181007a04a4005844708c211bc1dd8b5d09de16dc3408b4f0b5a2d8a237cb6d176a08043e1934d17111186741807b077600d429d822d23764cfc8fe8f7109ee2ed42378157233211d4919812f165e0a7488f86df0db610745c58f5f0eb6118445a44478252060422380ac89c711dc1bb4447845a3dc409f844688c308ec8a086ed04aa3c9c09e88cf11ca236c1828736888f00f4919842b825e0bee36f90052079002e0c08129001602b4741807b077614ec1168f71027e0bec1168f71077647f403d803d0a7645e423a911f24661b7439f93330b4e2e4217dc03d006a48cc09786d90dba1b7c79e873f200a43540b88b89223e106445a8de30c960b742ae90a501322cb2005c181025202b40ee807b007a0eec29d822d23fa3dc417d911f083211d46f18133040e22d4887864b001646a42ae42fb877608b48fe8f7103ba14041c2947b1d12247423b825312a6081c6f14181981a111c20d83a705f604a40c0806307764b043ac8727182213bc21585b685db08b41768f70888f04a40c082fb015a01ec1dd853b045a4cfc2c08f7118b211d423b911f28f910ae34b837685f706040948af3015a077401c807b077614ec11682fb1ee216042158501070a))) (q (q (ReplayFast.packedGroup 6 0x478a118c00b1d06018c03c913b077600d429d802d04be041a016c079227610bc2188e83077614ec88c84ef1f5e08c492a855d0b6e0b4404683c700f244ec046853b0ab61984016435796ca2dbc22b8b6c820f04d408341f383e60d9a04ac095038f010405540db8ada091c21985030cc20f2c06d41af89de09fc0e38308812b06bc0058079077600d474180952922069489d80630a761234197c4f50c1211c42bd4095801601e489d809500c606bc020827f03ea121403c8047077644ec03183630ada19042de85cb04fe3a0c01a853b025252942bd8561093202341b68e8906ae0f4435e833b148637640eb8927065d0f4626e916e86c70eec313433183ea02341b1833b0aae22ea0d7c00b00f244ec04a8063035e09fe1dd84ef0b6e0ddc3209484835f002c0218095008201e489d80350a7609fc0d2830f06ce07f4198892d035e26b21b3c55f1f4e4d82198c1f506620d8e95c81dd1ba50cc60fe833b066212740c7808d067622ec30c87d51c550cc62ae866d0bde023439788bb11861a9c715430f801601e489d83bb0a761a042db84f50b6219842ae85f10d7a119ca3e427f80c601e489d83bb0a76175432b827e84bf026486f808d008e10bc218842d091a140c3048f2b0e5652fa10bc043026a023a083ce8300c60eec083825e837b155c48a4107885e10c42168503008644d4a2691ad061d02560058035008206041dd853b253601e489d842f086210b40838095042e12747d781f5037a0cc42fb85fd0ac207f41b384251be20e14492843712310cc60de800b00f244ec1dd853b253600d410b8041220e123c03c913b085a0eec29d842f06120a542028700837b002c10b81bd0016010403c913b08620eec29d929b006a10bc10b8faf0302097ea439106842f002c01a8041030202541dd853b253601e489d855d066214ec005855d023e01e489d803506c506061dd853b253601e489d804701320d7c308855d0bf200a40bd8135005902561dd853b2536002c03c913b085e10c421681070082106401a81810abe4d8424e8faf0bee192c883848f0afe087ca438095042e0d9c8518cb303fe329a0c0c3bb0a764a6c0058079227610bc020803503020f441ed84f504bd109695c81dd1c7d0d9e0c781dd06cd0f6e1dd8309052a52fc3804367831e4ae41b392ae87a3060400583bb0a764a6c03c913b008200d42ae833182f60cc48834367952a2a4c65580131ccd05ee1dd84f5093605ec1844181801601e489d80350a7602340c0855b06c700b4198c5f90c550cbe30c870d1cbd00b61dd929b086219b4883879d09ea126c3c2857f005a027408a4181801601e489d83bb0a764a6c01a855d0302521c12fd107037b17fc2fe9052829700e40c7933903790106005825f006a0c8408f8079077614ec94d821322764d842b6855f0bee19b40f980a3026a01040a58b89161a0d9c592414b80f244ec01a83bb0a764a6c10993610ada157c2fb866d03e610cc1e6870107960c8408f864b01461064023932f07a2013c1b5857f0af6087c33a832f07564ac437386eb20061dfc21e8b2b1756052c232432f960a2c4c0a2846e808310cc1e6849d077610641a680410a424464277821f06ee013c1aa873b1e7e4ac48f58b1084bf002c01a8321023e097a190c079077614ec94d821322764d842b6855f0bee19b40f980a3291a4c7c7f58015064210cc29083cd27690c862fb83bb2536441c24786090e421e1449a80f50229097e01c8035001601e41dd853b2536084c89d93610ada157c2fb866d03e6192c051841904be025421983cd07960cbc88c901b09de1f2c10f822b0b6e0ddc28f839f009e0cc41908cbe865f002c03c913b006a0eec29d929b04264d842b6855f0bee19b40f980a30c96097c04a8433079a1c041e5803908321754023932f07a2013c1b584850afe15ec10f8743065e0cc64d98fdc865f325c190c43d0ee23d7c368875f1eae4b0423a40958a764a6c01a8099085e441c7d7848f0afe087c19083ab00a2025437386e920061b447ab8eaf1eba3a9a190ccbf19820c6e8f38f5c84bf00d403c83bb0a764a6c109913b26c215b42af85f70cda07cc24e834d04be1484219911909de1f2c1e683cb045616dc28f8377073e013c4d990b684bf14ec109855f093a00e41aa873b1e7e00d403c83bb253644ec9b085f701461064883848f0afe087c10b8a0f192d085e325851704030f5431540178646498a005c017001635ea00bc00b08aa002c00b8c0a83ef013c1bb401783ee005c0534181877614ec94d84bf0966441c89d40178302005a0fbc017267e02b20edd45b03b504a632a855c802f005c056406d876a4b1200bc0170016302a00bc00b16ae002c00b82071bbd005e0058e0f002e00f404186dd0da2077494b8c94802f002c1168f71027e005a014c0990d66441a00bc03d01061b7c80286731bbd002e02e8035001600a400b8bf5065e01740148017167e002c6c0806d1b3604a42d58d8a82532fd401a84df1fee1b6c3ad8129259a3202094c07b0b8a07da036c05d0052005c59f800b1b022fd426f8129190201ec03685c51a0600246d440178052005c5f7401f80764fb200bc03500160c840148b370052002c00b801f014e36042ef8423084a3a0c01a8217236e009e2d58d88803f002c0148017014e00d403d85c51d060eec29d8217093a) (ReplayFast.packedGroup 6 0xeec89d8423011600a494d85bf0f5d022e04a8d810016004c01a8027011502560058013012a2d7403c85c5006a009c2d58b6d08ae00d42314095812a002c0098035004e02aa04ac00b00263a0c01a830d0016004c01a8027012a186404a800b002600d401381f11ba502560058013006a009c3d78a39093a07f404a81dd031e15ca04acdf5147207f43d7849d006a009c03c85c50295009e03c913b0776171429d821324ca4a6c51c906b09ea3f52009c05d0026009c6bc402d8c8e0b42013c0350016009c2ed8071012a00b40d7412ba36e437a04ac013004e002c01a807101290266741800b00f244ec21482e7077614ec340830f0af646dc27a848c812b3604045c5ab1ae5009e0138013166d009e0058079227610641dd8013006a14ec013911909de00a410f929b005a0104109832124ca063408f864b079a10bc1bb804f0116321468394051b6d022e21e876d1ebe3cfc3af92b11ca10106016817b035d00b603c913b00c600b413f4027802635f401380410116002c98f811f00f244ec20c801324ca192c21e8f5f0ebe4b34728408b8016009c02080790776011c86f80131b0244ec01a853b00c63a0c051809906c619042b6848504be1862020c0131b0216ac0058213002635ca013c00b008202ac013803500cf018c005807922760eec29d8043020e158a013c00b002601046c080270b56363a013c0670016004c0208d811416009c3da85ab0f65009e0138d8080cf018c005804100f244ec1dd80350086041c32b824705aa023496a84870aae07d448a897f11ca265c17481b0808301e489d821321be085c2ea4029877614ec2778fd480270104009805d16a9004e020805d1bfe002c01a801300e214ec03c83bf074210a420c82e70bb600a4020805d01164a6c7d7855d07c619846ee809500ce16b4704406780ce349204acca30b5a335a045c00b00ba01040098035011601c629d8079077e0e841738213253607ca009c0290082017403880951bfe002c02e853b002613044ea81830c960f5470080b1846e4b02009c05d192638040e88a8d1516004c71b407180ba0104014800b0426437c24e80711d9a333430a8ecf089a530474740718016084c932864b00ba0104014807101b60b2c09880b1199e485c6a6412980a24b6206dc00b0187084c10b40b191c63d7204acc931c06053470040719cf232c46f18a9f153a01443dc8e7b002639c422680b11b8d004ea028012805301740208b550052002c01a80790a7601c404a89d50982101a04ac071001600a402e80410146372c005803500f201742d58abd292247d2038c05d008237fc03881d700ba002c020803501461a7c0148ddd0bbe10a403c82e708320f0c29d809525363ebc2ae864b02620cac5cd409583ea0dfc484808d026222f2038c05d0016010405180291bba00e42ef85db0832391c71b8d25025647aa014c04100ba2d54038800b0082017401480350bbe172c04a80a30117022c6e54095878601e429d84c1253604a2045c5ab1c0500a6038805d008200d400580a30d3e177c1e180790a7610c404a81d701b6022c55b80990b5608c43088ecf0f8a00a2045c5df086210641e1853b0262022c90f89d50462192c061408b806a14ec2d5929b1daa026404540db8016177c20c83c3006a017429d8e791bc62a8404c92c10eb6400c55c4095806a2a3c7238dc71c920264098808b8892060a038c05d00822d5402e80411bfe14ec02e800b00820f0c2ef80a30d3e01c46e581d7011610646f6813103ae063c24e855d0c9610f47af875f25823802045c41900f239e47388de3031e4b0424e875b0aba400c3258043087a047c06d407180ba01042ef841900e22e545bb8b83026247ba038c0410016177c217843100ba00d4051869f08320f0c29d803900e24a6c1188faf21be1574325808b012a075c19580c31d9a4b042d687611da61c5c330824506a2441a061c32b026210f43ba87770e2e409c1229021043e04fc79a808d039d02567238e4902620c6a045c64b1cf239c410088e880e300e4020800b0bbe10c402e80a30d3e14ec0fa837f00e2022c0eb832b08962424489879d011a407c86388bd121a0b84488408b9c9638dc252814a80e339c43c58e7a808301040e340679bb204ac0384041801601e40338e8305ce00d40209491091a01e489d8063077614ec19740418016010404a806700f244ec2ed806304fe07d49c08e8308520b9c20c80350a762d6448784f709ea46b42eb830f0676122c1c28e8908020a6c1b39389011a09d416380c31342156c4d78b8b135a47ba033c0410016022c03381af012a2d441a78b6b16422c2c16c8b6c835f01e489d83bb0a7606bc88c406781160104005803502f60604033417b80f244ec2178431077614ec277929b1faa3ebc0bd855c80cf022c04a804106ae002c1c280670b5a0db2033c3bb06de019c03c913b006a14ec18484f5220e198495093e50bfe414a1b6cb911782115c5dd42319e4e4b84168417b8cc205ec88341d98b56371a045c00b00c60254020807922760eec01a823104fe07d4045804706c616f4320856d090a0db412f92af03620cec31181d90d46193c7db89bc83b32f040ec8dd886db12140dec25f067606f212fc53b0f3a40aa045c00b00f244ec031827f1d060eec2ea838500ce3a2450f8499079a0db421985bd0116)) (q (ReplayFast.packedGroup 6 0x92c8444023803e06ac02e8013004e1ab4255800b2296196c29d80492976022c1cb83c3004506ae00581ab21f903de2f080f7081d06ae0058211035602920b4c1331169007e02e801303f2009c005801f095605a403c833b229643f412b837f093a065c0ec833901120a0c10d402383f20dfc01181c5a972086c4919069016e07120b4c00b00ba004c0fc8027003e029419d83c300f614ec108822d02d23d8c2c0825724c606b40ecc53b097613342d8408b8382092c1ca401f8a76002c00f9011011506d64d3898b0d3a26aa045c08b0159025680880ac8117007c87e800a803f017400981f9004e002c29d84bb099e133400f85b103b601ec0458f9103820dfc42a88510045022e29d805d002607e400584bb099a007c2d8807b03b602a4005805d002607e4013855b0a7612ec266801f0b6201ec0ed84cf04b2089c1bd81d880d3063c0f88094803f004c034801f015501a629d83c30bbe0bd4a5d401f80ba004c0fc80270016133c1bf801f1f220704045865f2376078c29d820105220a4c1d2806920d20e5c0da408b890e262c4d289a70a0e1a9c76f401f8016133c009837f00ba009c2ad849d0a76053412c80a30456089c9318f9529760e4c3c2808904363e5c7d680190116524c08e8de316ee32c4738801f1a5d080e05b90688403004c0e09263049a0e52045c1f1011614244c282df12ed07e601a8ab083e74f5c92241ed819216120edc53b00f216c20eccf670436008a0dac0b7034506ae00991bb038205320cbc28f06320c54296418f9bba372c1018c08812b39ec0ec8dde804f002c013821524c902267628b991daa53047494027815a4b1c0054023a81e30f2009c00b0026008ca2d83bb09de16dc31b853b0e424a6c26190eb004e0ca434081b50a52445c2f7916d2906175a013c3bb0a7613bc39085b72536130c88c90eb24c60e7ca3c86ad279a063c0f681b507fe45ea011c0130a76002c261855c8027002c0138013011202b2009c0270026002c87583bb0a76008c04a8fc720d502560058013004e14ec04a930501590256005802321d61334823913b0bbe3f32013c013004e076c052406582d2065a011c3bb0a764a6a00fc051003e4742009c00b03e6004c01180890156002c74184cf00f244ec10a83bb0a7615842b69069079a51f2011c00b03e61334009807921d60eec29d92c728b64a6c2b685d71f4e02dc01182710352041c1d14023801601e426683bb258e15b4a2d90eb0a764a6c2eb913b079a133c04a83bb0a764a6c0228215004601940d58ed9049a1a0c8fe41f3802639d400541f1929224ec16b894283a31b1429786be803300649c241818ee60aec0c041cf839e26f43538996839f1a943508994838f1a644cc41bd92be24f4171894482ab05545f341b18c264d6a0a5c0b5029506be0d788ab130d06be0d782ef05c625fa0d7c96d05ba25c20cfc50d0a1624aa0cbd4a5046616020c7c6c50cfa43e20c6c87d11e61044476417b82f6377a0c0c64903f23cdc0cf4013802602b20bdd40b032e31120b6c6df200a4dba0a6c259045a02920a5d107022d04ae17288cd118a231a084c8df0d4e23ca083c22b23fa1a0c7ce40db8e5e14442868900813321ec4598411117102561c28370805300a449f858912e60b7c4c040679336267c2ba86a113390106020806712f60bac4cb406785f20bcc4b84041927a257c177894a80530c94988893e80270294005914b077608b47b891fd0646004c215800b077608b48fe8f7122961032009c00b0e3e0eec29d929b28b608b47b8904b042207a412c833523fa0c8c15e815307b2055c167914b0e2a1e1a005c01300ba37f400580790a760eec89d80290b8a108c013804109de16dc39080950ae101060098b57005214ec1dd800b004e0104033852300db05b418640678016011c0148e8304ce0c32020c013001600a4013853b24ea01e42e2913b00ce0b546bd804108fa07d41c280391a2a24440848c9500da3832020c47d03ea04ec0204067802629c4014800b027601e489d853b24ea0b540098ddf004e11f40fa8041070a3a0c1dd80790a763dbc488906b05d22492020c3851179009ea2d80268053002c03c913b0052406c20c80130082084c86f926500ce516c24e864b173e2e14190811f07ba145a020c0792276010413f8063035d01061dd853b09de1c8403c913b085a10bc0208095851a0a2c3b540678026002c03c913b0052406c20c821324ca516c3258321023e37bc9e78e0a8053004c5ab80131af6019c01480aa8117242448982eb1219019e045802900ce018c00588eb008e3a0c009847d03ea01e489d8031012a0b9c04c84290256155c19d808d11750256005806300f244ec1dd8363090a19042b681bc80cf004c0148a7108fa07d403380990aae0cec1c2891280cf004c045800b0062010c0148a7100f2018c03386570661022e0458a0b0015022e0058079227600a4031808b11d60602045c043020e04d42e74029802635ec01c800b28b6028c03c83bb042649942b690df2276004c29d807101b610cc29083cd0796011c997836306d612142bf857b049a1d0c0148e0d076a05244d990d880534afc66e401380ba00a4009800b01160254009800b089e022a04acded29020d22045c00b0026520404585ab005201746e5408b80ba380c014c00b00f2004c2e280350a76) (ReplayFast.packedGroup 6 0x2c03282130aca132c34a9475035603cc312818080cb01940d0800928b602a434a800b0b1e2b1407d4065834219dc05480090016151c2c78ee71892106c0d5871d00ca377a0d5c69528ea159407989c109961a8431289be81f706ac90d90250ac2073c34680fa835723f49ac41a1815202220bcc2111bbe36d4032c03d00c902a605480090d2a002c2d6801f0b2a009479d8e4e81531a5400481a10912002c08981ab0b2a448c26080350d2a25040548a4304ae09549118023296a478c36485f9030502a634a89410c96130401a860d222e17bc9728fcb23c609940fe8213015230a4580832d02f106ae00586950012044c2608565091203ea0d0c00b0b2a169c71441818d321a6c4de416d899e3e2a089c68b1f522752054c11317022ec45a5841b026602a2089c3a7246103ee12a80f383020bdc4cb40a9807a22d2004c00901523832058c3b7236502a6004800b0b2a388a004c0090152002c0798e1281530684a408009034202a46ef832d001602c40b6811301f607f401f812d010e1b7c80293bb26dd044e0d08009015202c40b6800b1bbe06ac08980fba76203ea089c695001619dc6ef832d025a4eec2449475014e266447f890502264d044c482df12f905b60058ddf03560ebc19693d3038207f40e28c0b007e05b404341c5827e051430d8d488383002c6ef81ab0cee0cb434a8287001651d44cc87e9120a051468a40b1801202a46ef8c0b016232520d5c32d189a04b493c86df200a4dbc09f814527f1068600486950016121c6ef832d03420cec0d1864f132e3ea44cc86771c25068e77585971ca5068605480090d2a121c0d08e0b04261a5400594750682377c196841b0262495c3b681a30cee0ecc43389990e4615ac1278968834704c40058ba702d2028c67041a1815200246ef832d034231140968b9f24f2465c36f41a1a616302a0b4c149261e458c8bf40f38b2e3732054c0091bdd029ea3a8960801316b40538009001616540548c1f02d2492c34a800b0676009472783bd0912371c04680f30b6a34aa0b4c695195a05246e3833b0aae0a8c09d81611a56048c45840a98b2a02a405180bd80163052054d481001616545ee81490d8e2c02053c695090e00240058595014e01ec0548e631b8e0cec2ab864f132e3ea452185ef0cda15b41de80251c9d02a62ca83a7078a1d6c80180a318ae530c61440a78b2a02a405e8e63195a05240538dc6817b0d042ca81690179029e09880a7051105a61d383c50eb61d648018f3f261e33aca618cb8817b0e9c5c08b0117622c6419681310426106c03a8149080605c2054c3a7198e3aac0a48b8f1fce1bac80282891ced0026a0780a9017a16541d3800b001204b49054009804a39fc5c083bd0012053e2da8d36817b1654a0780a9001600945c78e9700120ef42da8d448163053c0968fa28153165400580a90016387401f879481530e9c7559237171d029e3b79256812b163c70740898016384a032c64f02d1017682b8f610a25008e87793230c72433200fc01f0046383a013c4831485008e2c785a91cb5007e2d686190b2a39b2009c02d1f0601f41d0400b803e008c005801300ba07e41358e810159008e00f800b1d02029c011801f0016130c29d802721ee434419d40278a76009c1df802301520194340833a804f02a400f800b1d02008c013801300ba14ec9ec81a10d5a01940fc80890cc212dc32d85d7012a0e4c05e80b08343008c054833a832f3a0c8be4195a4fe01da0c7c39d0e9d060635281c682f7184c152414d87720ca2083c07d058101a6214806881ef141c27440d19d0609da05dc07d0bc502c682d811c812b02546f640a98046002c00f84c30422465413290e5020e3d8c00f800b098608448ca90e50d5a093c8fe4089852e0222053d14b014d025604a82cb1d860ed46654095831e30249598fd90db23b0c6658d4902f63c92045c5c12591008e005801f1d02008c0534089852608cc257406981760ff2011c00b003e3a0410881eb0299007e009800b2422022c044805d00260dec00f81f9004e01a435684ab0046196c332864b001614ec0248391032e52ec1cb9075038a3b147498ecf1daa0f74058408b8026007c02e81f9004e01a4356853b078652942bd84fd001652ec94d879d0046060406840898016008c29d808880d314ec011800b00d20252044d011015101c69f188f080d3008c02e801303f2009c00f865b001601a404481c100e202ac03c853b078615fc101809b034501c60388abc811301a403c853b0026007c1c8805d03f2009c0058049099e127432d866501160f0ca5d837f01121d0c0e2408b804602aa038ca8f0b562aca034c53b0026007c02e80270ab6002c267802300e20684045879d0f0a0dfc034408b804602a2038c53b0026007c1c8800b00ba07e40138049099e1274011865b06fe0224053807b0786071435494ba8047017400981f9004e007c32d8665001614ec8a5802300f201148088071093a0dfc04480f7038a12ac04540f78016452c009802306fe01740fc8027003e1994038853b2022011403c8195038209349f584af072a3b643a1839f01ed022e02e80130046002c8a581f9004e007c33280710a76404424e808906fe011403c82110cb609640e282270d6a08f49444023801608440098027003e14ec0d586ad004643942bd91fd14be)))) (q (q (q (ReplayFast.packedGroup 6 0x4d401c8a291b0105ee0058051259a1b1c96c875d027e1b447ab85250ef103fe07f8a0b19ed03fe0058de7145a04c485a83d507e20fa42a892f719e102c666a800b19a501d6a2d8075004a344c2ce8d1f0112346a03ad45b004a01d464983ab01623772044c3791eee12d49978079131a0224173817a80eb03fc1d580750163194c09880b080eb16746f48a6900ea379207fc59d193e288403a8c9a81630d2c0c9407586f242f4a2c8549094d011681a8d8080232d4c0e380a3038e011403a8435125a08ac1d48c9100a23444058841d02823efc37386f902e2134c0b785950022400c07f860126f210f42f585370bca0b7497540758b16030c6fb4045808a2d4a006c41b001901160e380a3008a40d46484045838e028c10f821b046636946638ebb008a083c03a83ab00a2523408f82271a8a10747df91b30022136a113c227198d08ce0058cc50bf6002c1138cc48437071c051821f043608ac118c3bf017508ae64889f71a21086e663821b044f10b490186c6843f028c10f8227001633140948eb0844f36947598cc71d76494c89e421f814637cc09483a70ed232ba10dccc713ee35120e3c1c7180d081e27784e30729071e5a981f1040e071c11389f9093e3242103c1f11bf200941208dec838f301c5a981c70752081c6ed41c7838e089c08d8ff70db61d6c10d822b0266087a115d2cd1989087e7fb86db0eb61b7c7af907f0789086e9668cae838f07c40248227246a1b7c7af9005025e00940e38e7104363a520e3c063043e018c73b8ebb183a071c759847928464a9c5524227801637e210fc22d0eae3cd210dd07f246d081e09991a483e30ea491b4179a7f60cfc0bc808d116d05e619f93fb120505a619d866f1ff1044634a801a81f710b455440d9806617440be40af804a37fa04bc3ab074e2f5a039c28f21d10196039835e803702a400d8dd480bb01e406c405b8332060a00dc0ad00b6011c03c80a900ba02ac0328dcd015e018c04b80ab00ba02a4056805b00ca37646e680af28b60ef47418063008e04ec1f6903903f605e41bb9099091e13548d385ff275a037400d80e101d64af40598f3302d102be0128b67074e0f143b190270eb21c9c3ad87030de6011c6cb813b07da40e492584e71a4a12740fe8d8b083e051481f93c30b1602bc088409786f23ddc1ba80fa80cb02ac056805b015201740f881f900ca025c2ce8e5e8403011c03c8135016a42d49eb84ad0aa9025e1d383c50eb6400c60e8dc680b7017405480ad012e37341d3805b28b6510471d820116ca0f143b19027040e348c81f81231b8d081e1de8063151201e421383a1084e01e40219151232611e41f383ef23964a9a100c0970152510471d805d04023732088c11102460b32101c03b22c1016e0fc8e391ca6038c02d841f0546349a04bc0a908da01740548dcd012e32840a486c716c9025ea1984c71615016e72291d5194901661da841b183a01643b68533001901660a4841b183a04c43b687771e7e1c9c006902722ba016404b84650a6a05c402d927106224192100cb65074e32841e287591e7e474431a93bb1a4507e60128dca83e302a46e64113883603ca054c0a92882044c6fb41e38786018c2778f7106ee0e54191938683b73a0c55141138b4a044a0ecc0251bd9071e6a285a31ced068e1dd93b4822702a4a208dee8153044c0d180a9038b00947024113815a011c08981a327ba02a20e0c3ed02f106ae98f91ff0305044e1bc8f77096a044a0d1c5a5015106862738bf483132b6c98e4187a8b2129a0c2c0251811036609a910701b102a60548e1083033e4c9d280e081e704cc83b8300815302a407941798ba6060c25e9047008e01e409d81fb222a06120b4c6bf11a23dc2079c59f1c1d02a605680f30151044e05580fb888a0de477740f380ca02aa054c05d01e6132427380a901f63b040808ddf06563b4207dc93707aa4be41fb874d0ea6198a054c9370afa0f545c98343075a0fdc2738485173e106c05440f380ba2d5c6bd84c51bf902a64db885f071d017602e8dd0814f408c9e0405d9c1a16ac02e40959eee4cbc50f848f2171017602e8e1e81130de427783bb12a2263202ec0ab01c637cc70680ad00ba01961de837900c60dcc2768445008e3bba02ec0251c01008e3388f8109a20d7a00fc009003e448c011800b0012007c05481a10b2e068c5b4841b28523cec722402380460024891801e80470024054801f011219dc00586950226130402e89bb004608446ef806504a24ba4497897d030e35ea032c695148626642f792df0cda25f431e82d71311008e054801f0012130400586950226017404486772192029c29f802300ca011ca4684510305019626089bb0d2a3e7c9b4897d03122fda011c695004501768ca85651bbe017433b89bb138203cc350864f04a226fc6d8892f25be061c4be405d8426002c775805d1899007e005869500ca007a02ec00b0422377c02e8db480cb00240328047291a028c08f80a9012a163c6ef8ba302d2337204ac00b174e33840b48dde80cb002c34a80651f5202a400480fb012a002c6268ddf28b60cb40bc855b207105e60058ac71bbe199c0bc8db5040e52d4255894a82f3133c35c91e281f703ec2c780a91c1d03ee0058065015200246268eeb083605e40058eeb0c961a5409788b5007a008c6da40658012) (ReplayFast.packedGroup 6 0x194c5df837914a2139424e83d500960d720c6cb0100eb03cc03a41139bce2e042ce80f316f90356106859d02262ed203acaff0b3a2bf2029c00b16c10036052945b13ea00345058277139a27bc4e8400da25200342c88b14801b16445da8e351e7e2ed40a4800d0ad64a8a022c01100a60114051801100a6011403a945b01a905760cb83768297012c7c98405006617441f4817d04e2222206ac00701a904ae14a80f506ee13ec24a84a880270b44322801281ab018c741807b086a012c0a5813d17c203541bc8365143e3a246f384f3289210040c68fcf02ba46640f7825100660d64064812b043a13240f6412b85e204ac19a866e84a311148d6418d9bce287c031807b1ee208a41278249294e3e0c17882b704e20ae48d680330192063206ac14b01aa09441d492371825094603d843517c20ef474183a928fe09341ea841924010936121947f055e49120f4d47f0dfe4e6206ac43517c204f402583bd00c601ec2b380d500663e4c1bb81e901660a3c0cbc4fb092a065a0f4c3bd00f6159c7b892770aee065e2e5911e82ef012c0fd83e90809052e02585670296047c08a8365135104568fc80b500c6041c02583bd09ae0ddc0fd83e9080a0a440a985dd0229052e2b38063020e052c0bb8379143e3a2427991ad1fc613241f480d728ca4d2c20282850492065a0bbc177049a508c3228aa482ef018c08383a9016a0f143ad86db208609ac03181070ace0ef41d483c50eb61b6c82180b51d0605dc0f48197209608a41248c13099e062a0f4c10709ae0ddc05a8285050209c40f4840522ee1734217923d04a109ae2b383bd07520f143ad900300c63a0c03d825f182605b41ea83f107d210ec897860682db012c817849302da4bbc06f425f850a0a0c88e414b80c6041c0258e8323f203541bc8a1f1d1213cc8d6849703f6060413883f12096052a06ac435090a012c1de806309ae0ddc0fd818101aa040443f425189ae0ddc1e283f50eb61d6436d872720864c9c62d4045a8b601d405280450b16097c64e862f04a209ac1dc8a29041e133c877827701ae49bc0d8426ba1de0f5497b8c9884a3288464e912904ee09ac1284277842601e41dc824328fe0fc41f4912f236e157a135c3a9078a1d743b186d1204e040499e806f18e20774635425f941604d405a90b51bce0f5409892f719e20ee4216873084a316446774045a8b601d4052858b008a44a422290351b0501160f88047291a084c2b380450367133c87780d724de06cc26b91e528d24cb2022c5910089092e1f49182846f0ee4a3f41f18b22389a03ac1f1075e01d20f8c075014607c46044089804a344a03ac58b075207c40128237070602249898fb30eba1b4403a8cd1168e320203ad313004a0ea454d8151141601d211bc237014a13040238213291a1aec0c14237804a334c61f8e8b007248fc6d541518b2230f2044c0250b223b6a03ac5911a9d014e0088075046e092c02980a31829015608f812523f22fb2029c151006e48d409786dd0dbe168436890050b3a09445738ae502024104830900d011205bc153805500a60c1c7b5425182a20de474483f5246a167436f90050dba1d443688037025e16843718101208240340448fed082a05bc153830707be1cd2044c20d011105461de8e8300f6516c0a8825f04a238b40518c6118ba0404121824d17da1074092947f07aa10ec7f687710dae1d440378511082d097e741825104be028c630810125821d7436889f317fe099610891e484bf028c632425181463cec632415186c2024401b9235025e1b6436e86df0db61b8c79e86d10ea240143ad928d04a204048309041201a0f147f6816f00aa014c18382a7070e0f5c45a86a504be144420a860b07f21d9437b872921ba054212fcae715ca09f2128d2350dbe401436e87510da204bc01b850106f23a241fa810120c24104806841502de01540298307054e3cec30286a715da09f2126c157284646847b8424b846e087a120c3d5047b012c817835909820e0a11bc01100ea08b411b823d0f863dc4051813f04560904125859d086a2fa47cc91c08497055c2ce8c5884830e9c05183c50eb6400c60e8c04847b01d411e8240848f04040b7810b8df61bf437986d123ee042a120c0a3030908f61158074846f002c0518c13045708b491a86df200a1b743688037025e08aa119c6dd0dbe1b44802822b8202418496b816e844f15b4a548f85030501d603a8010843f00947034187a7663f5a079c18707760de41b780f2830f0efc1bc898d09de0dbc20083fb28b215ec390868703de424429540f386f242f40c340b1841a03ca03ac0750149022607983871fad01d6a2d8075011227bc0128125083a011c05881c719ee28c41b2821319ea32e408091e5191a27cc0ee86cf0da61b5c8018703200a3fb421e900d07aa0bbc179945f0305071e0058c9c811301d44fb8c9f004a324ca2d808901ff167464d4075808e516c03a80ff02f6071c6b88213011e4b3474581010eba00e43688d0d043701bc87784cf21c1071e0128079086a002c5248d510776510c9668e8b23621d6c01c8d6b2006342c1738643097a0bb4850417b98ea002c63940ff804a03fc058805102f6282c770417b8016379c55f8131216a0f541f883e9236a154476b40ff81fe05ec02892d914163c640c9c3b9017505ee0bd80891d16)) (q (ReplayFast.packedGroup 6 0x35e6fc8c0701ae0ea401b8fd703fa1df42619255006e0f147eb875b03fa1df436d856503d6410c889811f024204b48e48d2c81d30ef4031807b0b7e0fec9cd8e8881af035c60340df82363f5a06bc3a9000e0f143ad86db0d22410a046c1450246091a039c029180e286464840298006029401480af00e61adc273821f004a00dc1d4818680e702bc03980251882448c0a84073804a30fc0038c4080b74be41fb91bc80530294001945b00b600a4803808d01ae01cc2dc805280e7037c1e2875b0db6410c08f83bd00c6012c1f6903903f601cc1bb8f691ee101ce02583ed03f6451c039837681bf0ea49e840d7a8b6304c2dc808d00a503261f583e5243616bc25c90f680a73a0c1de806300f6012c1f69039099612e42d780b70066014c0b6408da00e3a0c1de807b0842447c04680c91c5a03561d493491a6a4692046c3bd00f6108488f8e83011a032690d947e818b10841fd846b0b5e199c229408d98ca164462f402980b63a0c1de806300f6516c2a39007018200a4064804d0ba60fb481c80c5097a3dc4823911f0a8a1734046941306ee135c0398032818b174c74183bd00c601ec1f69039097a3da48238377223e03142a284890b9a0232064c029000e36147fb86db0eb64b042ce8f1480533a0c1de807b019200a409f824b07da26c42f6811f01970bec821402981920ef403d8421223e3a0c0318f71044a08a412782490aee05341bb829b07f6174c1de807b0842447c741934907da09c44d8808d278a15b431f84810052188c0338dea81930ef403d8421223e151c9ba9038816710842358453234e40e2039d03900e602ca062c04d0ba63a0c1de806300f63e4c9eb9047223e15142e6856d0c7e101414280f50c52032c7b840c1800e3052046c9b10ada114a02dc08d00b6025470e40a78b22360204ac5911c31023e2c88f06811b001c70e405b9e76386a022c04f2471009e67b859119e5006e675859119cd006622c87ad0362411a001c003169e000c0fc80190006372200cc003008a02b406a8019034a1f0c00583bd00c63a0ca2d824b003a006c380860906ee12349229099234e002c03d8dc702fa0864080931f017e3754329889e803703543e1945b1d0602b400c81a504960074005809506d2006c23b809d0729006e00c840101aa1f0ca2d8e83015a0694125801d00164c0403d84351ee2006c169919f0916119c234851d2396150446c82750be2469c35f8f331b8e08640808dd50ca6225444682df112500764d890a107e2029c922401b8032100406a8e8328b63dc48cf80ad034a018c98082d3045e1f0c1de807b001610d46e38219263e089c00d81af06760afc34086bc8037011c06b80c50306124c0194019886a121405680d50f86002c1de806300f6516c047805b1d121c041bb801b1ee2011c21a8dc71f9e04c4013801d018202340648163062e1dcc07581af0032041a064c64901d203bc85781ac818326e418b8238803b007406280c1019206aa013cfcf008e1e4c10c80330bd24c7c0628317044e06ba00dc00b0af2006c34a8957004d016e047804700c63a0c03d8f930066016c23980f50a3a058c20285430a820a3c07583e9091a05f40cd80de80b701ec03180471f2600cc1de8e831ee24dfc11787931b8e3e0c02d919f066e03b400e8181035e041e06f856d2951007600e81a90569016e142814b04e2016c202900900821704a25408f877a018c7418155020e080414f8047026a023c0aa807b02ee07ec0c0828501ea0fc413c92f480b7011c7c9840500660f2402d41158bee40ba06ac0d506f2287c031807b1e7602b40238ffd01b74cbc8d68033018e511a06ac195015a03541de8e8300f610d4a2d824b28fe09346e386ff07aa0e7420c813108763d7c3af812b227a04540fa848b078a0ea42ae8e6d0d6a036a095c3bd00f63a0c125808d03d1045689e88fb03ea0f1445f83a90a1a39b206ac0d50329009e00d86950676009a06ac435022a02b4a2d8047077a018c741807b00eb04ac06a8075238a447c14781330b9650f2095c3bd00c601ec7b8812b02c60a3c0ae81339f26101401983e921de1e4a08ac113015901d68e283bd00c63a0c03d82350506072403a4113826a045206ac04b0a7e14f42bb924506ee43bc7c991dd006501d61bb8f930bcd01160558003808a000c00640118b420162006c02516a9000e0228011001a028c00880450266035400687c30016159ca2d800300ea06342ce8b2f083a044a0c6c7c3086a50341258063045a3cd409f800b1d062cc45de818d0df605c42d38325178a3ce450084f709ea150c8119199248a187481789b1234e07420c6c6db0de64e5c919400381aa0034116800b0ace516c9af8af30226018c79a813f00162edc59890172466000c94786f523110356006945b00c608b479a81570f86002c2b38075086a0634465841b01aa2eda0c6cb5f022702c40894075801601d2099c011008a04cc006416b800e2bfa099cb6102663cec5fd4133800e2d7a029cf3b077a018c741826504bd0036a2d800d00a62d8409980f308bd01761dd8047026a42d4399808f07e20e742168249253615fc27a805c8267002c58b843502d6002c6f38131077642d439983d5083213e2029d45b001a014c089818d02662d7c106859d010a1b6c3ad819701e64b3458a41978266083404286df1ebe) (ReplayFast.packedGroup 6 0x2c5c598867f176d014e9258249027628a40518b091b2e40e41f6813b282e0eec00583ab259a1d6c3ac87630f2e1c9c81387a10b0215fc33a84f509aa17fc06e80f9163e05049e1826102dd0116019945b0006006c5ac8463007b4fc45af40338036000ca2d8b59008a01741168f71007a01342e98e8300c601ec1dd83ed2072034425e904708fe472c1ff83cf049600ca01ed45b15e608b47b8807b01e6002c0298bbd169200f41f680271662048404086db0eb64b042d38bb7178a28ec1a285410165014ea2d822d1ee204fc079859d207212740138d8100a62cbc92f820b070e0e241c581210db21b7c2a98f3d200a04340b882dd16f901765ac8af3161203cc00583ab004e117c3498b3080a74df46c04045a8b6006c0018b5905320114013805d011a2d7c2dc805316322c145898165160d02361f683b916be029403d8e8328fd01761f689c915fe2bc42dc807b077a51fc02940458532401c2ce8bbf000e2c52014caf102d62c02013c1370311006e00180290036009c0ec945b0a1e02ba013c01b001600a4001945b014601140138cc51d520eac02e8eb5027628a46d184e10cf1009e0018029003601140518df1011a04ec51480270b3a330a013c1cb004d0236014945b0006006c0228df100bb002c024c4ef077601e409d924b04a609247f784af072a0e742a184b1229e4944a5886ab01c90116a2d8045011e002c6f380f301460eec2b3805d02765024514808d1916342c0248dbc811b00e405d817b19e2107c04640bb80720eac05d81dd017e4b1205dcd6d0202048c032408f801602ec6dc8a29023e028c67483ab00ba023c6b240bb801603cc78380a319d201441d58f570d9a3cfc8d9805d1ac90116a2d80a3008a02ec079813b145216746c040bb81e6028c81a80fe808b017402240a785ce0076125801c808b325c90b8d16803700a405180290006006c02280af014e0094023813b291a3812053c025014e162c66a40a7804a162c745803909ce36b200dc0290006006c022408f820201960a09165236501166f8813b1452072c648802787563a2c96680390eb25184680401ba8b6011400d8065008e04ec803948d004d0196023813b200e365ca468de7282e07c46b88f190093048c8d8401b8092006c023806515ba3c34a46811f236209dc78240658092011c032820f145206cc047406580ca029c01c8101203a385a032c0bb007204041d590d9244a019205dcdb914ba09da032c3ab21b2050468b4049a252386a022c049008a04ec514858b193e014474592d9007236fa022c32706f23ff42c5804480930ee4a0483b90176162c67592171acd011667590351b7500a602280251bda02940248029045a002c03280030052012405280451be2516c06b809f01960e14744800b01be08b47b880f5080a0f2406889f881bf00dc7eb83a70b3a3aba065c22d01be0e9c06540df9a7e0484030409f845a027c0f140d7805201240528045045a3dc40ab83c300c6081c03081210b3a3502065c1c30789011601480a5045a0124005800328b6035c02280658d22018601b80de808b08b4022806101de02ba030c025006e041c0308387074e35340908247208604fc36e8f350da24c32030c025006e0f143ad8fd70db6082c821812116e9011601b804502ae10b479a8021009e045c830811f23090116022838900f6009408382e700c2019408f8121147e012c84283ed2072451408d838280cb04fc0654061884201ec17383c3004a002c79a8ff500420054030835b14d64ecc1ac835f1fee0e0c94990910dc20e541e98fe508d20192083c025006e2dec06fc2332085011601b80df02ae011479a40df81be01ec1738025006e1674083813f0196047c0908d4f147e012c1f69039228a046e05b9090820f10841e1802500163fd41ad818681bf00945bd91a481af00a402480a5045a002c7b8813f01ae1a4406540d7805202941168f7100060124083811b01ae03bc1d38387027e00dc06f8d1881af03bc3e1859d01ad046e2ce87c31c31041e2ce822d1ee2055c09f87c301ae0e1c01b8d1b01bf048412340d793b2346a05fc141279501260018029180e012406b8185045a516c05f80df1ee23a0c03183c300f6012c1f6903901de041c0058c5b01de2fac20f813f17fa00e4470824681bf516c05f822d01bd041e2e984bd08fe3e4c07a8033806606a40b180eb1111037e3e18f710b3a037a077c3ed084e04dc8a940df827e316408092c10ec6409c0b7811f228e02d415640bf845a3dc409f8e830f86002c0ab81a5017e317c005824b003a23845fe81dd0d8102fe03d81a5045a3dc474187c300c628ec2a08a6b0842002c81c824b003a13548d380b30be211641a28701092602fc2ce8c2518c60404326889e81af009461d87c300163154039c59d18a501266068049004a2f44745803903410126a2d8c0d01e6002c024807317b604a462d40738b3a2f640948c588093002c210804900e628340808bdb07560fb481c824b09423f9c86c86eb007240145fe816f0b4e428408f8c670cba1162039c59d00932f6450483ab259a3a2c3ac80391e7e36048d985d3049615445f440298006516c0148073180e37c406b81d91bf200940ed8385143e3a2406f80ed070a12441d480371fae01243be40ed877a01ec21083a10a7a15dc7b8819d0189037e1d4803701bd))) (q (q (ReplayFast.packedGroup 6 0x15640628e8906ee1464279860304ea4662008d313178500060068b59007e01cc00d800d00060044051802f16a2002c58483ab026200040a48b5a805f000c006801b00e600fc0519243027e48645844011807e006c006800301460224046802f17862e044f489e71772004458c402f8682162c017408d800601cc01f842d248646440ac82d1248604d405a8043069a1c548a24001878a1d6c3b190030e7a409c0b780f909fe0f542728353162e0004049408980e600fc061801a807f00345ac800d0006022457b803f0f52273a044c00d15e642cc001402f805e2c5a039c00d16b2003458f800d003601cc05189ef161101de58f8af316c24cac5ad40738006003400d8073008b002c022407380e62d841d483c50eb61b6c93c8af2805f162c0178bb680e718b45bc8123165501760938b1e80a7503c5794045a0c62bca00dcb4f001b0034001944100360034055401b801a0174001834d003600246ec401b808a0034005805d0036014c001945b03f2018601d8e8300aa413487b405d801a02ac02980450f220034012945b00ba2a3c02a405d80a601143c8945b1d06015609d878d2495014e0068dcf001a000c6e3803b009f04c44e74045801a02b200dc3a9074e39a2006c01b0146006c00680030076516c022800b009e00940298781078a1d6c36d873d06a60f540c29279217604b42a78d2e80a7013c00583bd00ba014c02a807300c2002c1e2875b0db649e485d812d029d01ce2ca80730eb64b042c88f1680e71b6c93c812d1bd50156741834d0012002c02a8489078a1d6c36d88f925660e74824910a80a7002c02983a900c30e9c711405d809e0d340048c170016506c01d8665078a1d6c3b1873d204e0d4c1aa83d5093a43dca16914f023e1d5c30d405587520e9c78d40538cca0f14a4b8fd8809f013c029800b2692009470383a90112111c1e24053804a002c0278c4113fe01ec1e084210742067437285951885013e1a68e830066014c9048e8301d2002c03d83c108420e8429e8243033a460c84185d703fa455c08f8fd9075237a47ec83a925661b7c802804f1c61014e0058e8300f60f0421083a10a7a090c0ce86e52306175c8ab811f180a30541d483c50ec6409c60b804f865a4032022c003008a0094029804f1dae015461f40538006003400d804500a6304c7108055a5821d6c36d869124f1014e0878053013e0232029c007021e3052022c003008a013c0e2404580a6006c022800d00c20354001800d00360154a2d868526923a0c1e0805d1ae23c7485d81210dba4504368850d2081015602a8e2c80c3304c029c01b000e000c087945b008a1a1474183c100a6305402ec22d0e3e4e041c08f7108ba0244001834d02020e14744846b08ee226448e896313560b1481981b9036a19ea029c007021e015460a4045804a000c0228e05009f00940878c08808b003400d8003269201146f388e11826013c716822d00c1013e4a392c2808b08741a6810f000e305402a8e65067e0d341c2859d2992255200dc00d014a5204022804f014a0034001834d28b6006c1078c992982034c0128c930092014c64f404f801a0294a40804500060034052801b03fa083ca2d805300f2327c2b4853105ce009402784210f62072c240815f09624eb4325866b01ce324c2ce879900923602029c58b1939013e1df83b919a90116555800280370294925800d801a028c00d8053038e014c022801b0006013c001803b139e16740988cb4809f009464983bb09de42a484e8073266a013c0a3401b808a000c029801b193d014e00185c9008b000c5558c96801b00340018045281e08ac005939c808b000c006945b008a002c01d805300ba01dc046934718b502362ce8c1080ef06141e1806309de0ddc1fa807380764e8a02ec025045a002c01d834d1406315461d8c5100c63dc499c859d093a30b462981eb09de078c0e68fef0a520e540aa85430c420b3a029c025045a002c029805d187e3dc409f81570c650176029805d004a01cc2ce8c3c80e7014c02e822d1ee2055c01d89cf0b3a3e6202ec055004a00ec1814055878608b403182071ee1014e01283c3045a002c62a8c3b00c63dc41038072808b000c0298003001a002c01d8c0d00aa0114001803b203216745ec4055801600ec022802518120efc01d84ef0b921c1c1ee8101070e23a43b3854d07ea07dc85b4053981a025c9834045a0322f6a006c045001a000c02980550076429c91940559c36387404a83a900aa0ea41e2875b0db649e408f84c3042249548ca905d17c1015601d8fd9078a1d6c3ae86db0e7a1b4493c8355025a3f4c6cc4053808a000c01d8c0d0036014c01d8055139d014ea0d927a808b503c0228003007651c43924045a81e000c606801b87524c1a006c003001a043c01d800718ae006c1c3941b00aa47aa00dc10f260e315a006c003021e51c401d858b0e49000e0068dc9001a014c02e8003003607e4022945b1d060f0ca0b81c0808b002c9e3400380ba014c0068003004a01140468e83200e01b403b408d8a8e401c0ca400380ba00340018e63011a164472f408d804a391c894858b1cc1017600680ac80a7003405540459c9e162c7268a6500d9006e0018dcf001b003400d8b528067243c1c280ed1d11003600d800d0036000ca2d803316b2011407980a30016505c6cb80531bce) (ReplayFast.packedGroup 6 0x4c40bd402d890a04ac0528133024e0ec40808a3301aa05ec09881b3027e04d401680eb10fd041e01a810902f2041c0808113014e0ec465b8a33021a036c0bd8131244a06ca089c101006a044c08681930de2036a089c1012362407408f8131007228a46ba40859f4a0212079d45b01e503a601a80a8807b050401e402d826a02d408b802d25e900d601a879a815704048184035873200d2038c12d02f500d61db80330156040401a80250426492c10b807114ee28cc07440718202044c03880d2806b00cc08080ab076e516c0128125006a28cc26790ef042606ac10b83e90302478a01ac025015602440179229006904961db8033020200940558213036a28cc10b80e48157064401280330156049453b81bf028d02ae0c88033015629dc05f40ab806604040c880250156083c92581130076080c9d08133027e050492180d281570144055805d02ce044a0dfd249015506460128033076e06fc080817b032204c451981b323620e320c8c091028e02ac0c88034837f009401983b7020205ec0df8131146606cc8d8813f0382096c514813501c9070632981310072417c3679003054251cc22041bf836a083c925802e836b02ac01741b3a2ca3f9a001c8f50006226a026c8a521b5008e0268022803f117400f41b18b8616ec2e085bd285506ae26583f1205d021e106808683530cac0ff8244815702ac0124071807601c2055c1cb076e06a201ec14901a900d601e803480e305049d0403da49202aa01ac0ab290201c401a8587007901c60d58385067e492c09d825302f6072c05d80710b0e4ef20d5c3b71b2e06a6030803301ca040401c814121b1068601c901c83371784082416782ce4cd2000c0010e1d065e000847c8063000401840f7800203da0cac00111b906360009368831300048284187800227720c2c0011df506060008a4082fb0004561417b8002377a0bcc001189905de0008c4a82db0004627416b80022b3a0b4c001158d059600085b282c7000477b415f80022e920aec0011d8d05660008e1082a30004778414f80023bf20a6c0011cb1052e0008c44828f0004774413980023b9a09bc0011dd904ce0008ee482570004623412980023bd2093c001174104960008e9e82370004746411380023a6a086c0011de504260008ba6820f000477540ff80023bfa07ac0011ca903be0008d5881db000453a40e9800234ea072c0011a29037e0008d5a81b700046ae40d78002341206ac0011aad034e0008d54819f000459440cb80023522064c0011a4d031e0008ef8818b00046e640c3800237f205fc0011bdd02f60008e0c8177000470740b380023852057c001192902a60008e12814f000476440a580023b0a04fc0011725025e0008ec4812b000461c409380023b02047c0011c8902360008ab281130004765407780022e7a03ac00113bd01ce0008db280db00046c64061800235ea02ec0011b61014e0008bf6809f000452d40498002312201ec00119b900d60008cde806700045ab402f8002382a012c00118150076327816880230f0c0ab83f308f5003603c80a68007012c06783588003000400185a5004a0034702800d005e0042006c01d001a2d7a00ec049001a0074005912900650076006801c8067000400185990b562efa00ec00116a50036019804f0002000c01e800d1d0600d4029805d034a007202ec04f001a014c22280012506000a029c00100060034027804900a6018c39c93dc80a74a0c023806300f608ec1bc80db143d013e0068035009e01240298e8300d9014e00080030476002c894804700c60ef4741807b022601d2027c00d00c60ef4741807b006a090c0248047009e43bc89e80c703e5013e024800d22520ef4741807b006a0004001804f0b32002c2d685ab1e423c2406486e4809f00340248001000600d489492b9086a0ef4741807b020201bc367824d20060e7420c91df157100360008df70002000c005800c809300047ff8002801b16646fc4001801a0002022c3bf239900fe7e281a3070900f611d80a8801b08ec0069440806700f4000400d801600345b0802f8b320002006c02f001a0046012800b1c0d003601f800d005e00442d6800b1c6200cc03d83bd006a3a0c02a83a108461e4400685ab005e002c03090f7074e16fc78a4011802200bc05e4033806600fe006803d847602aa019c00b005e3874017803b260e0e9c019804f1bc500ce005803b001a3ffc98089cf0262049469b402f8b32003200dc1bf0fe1004603f8fff00190006000802f0036004409c81d2805f00940068b55001a000400893b100a50046000801b001a000ca2d8011005e00cc5a8802516aa002c01e8b310b3a0124597403d814605840058123161205041a6813b2496012451481fd02f22d7a019c02f28b6000c006801b000200445a88b1f014600945aa812308420efc0af807905ce0efc210800b069a04ec699924b0f6212c40248253145212048c193ad067e0e148e585ef00e204245e0402f801a006c0008011008604eca46803c805301e42108055074100460068053003600340018045001a000c03b80250002006c0068003069a516c0088b771702001c0178de680230094000801b001a000ca2d8b5501220d34017802900ba49e436d875b021e0042017c0631d060f04210807b00660e84074853d033a460c84185af0c36)) (q (ReplayFast.packedGroup 6 0x1c44038800306160c144bf4071833e2592037c09f07861e2427786210a5241e4362405d813e00ec018822d095e08eca2d817f00220f0c073800b0ace121434a840900ba14043c481eb02863de461186831e4e037c14e86210d8a3e0433889290bb209cc037819512cd01be0dc81e10e121c2c388871b000609bc185896c80bb027c0bd822d095e159ca2d80dd07063b644b1891d1346182c02e83351e66095420785f50c5217c40d6405d837200cc11d93ef1316260c18282a704ba0b6c16b86ef11de25d407e80cd113100ae0b2879f0f4e1c447cd800304f600aa01fc1390126012201ac025006e020c36e86d10202410401a81dd00b900ee01f8027017e00ec02fc17b013e4c7409f805f014601aa02fc033020204b4074403b813e032ca2d817b007a027c01f8033020208ec0678027017e00ec008804f2316025409693bb01d1014e04f809100bd00fe013809f0146004401980bf007601c4095803f2316025201fc09f0022028c11d945b045a12bc1e180e7017e01c4019810101de002c0bb803b0ace1a540318f71007e04fc1fa876707c203440298f5b0e821d1480287530dae05cc20a806f054e07740ca40ef813e00cc095803b07aa438c3b383f7277e0252038c0bf0066040498e813f00e203a67d1816e81cf027c142829102a61fc205cc09f02a602e206fc09f20961fc206ec09f051e1e7406e93ea8197027c04683af0f0605a203cc08d075e05a202fc079013d0086098820d047e1434a1f4015820200ca008c09f085a055c07480e700420054031805f023a00bc116801120023eec2e680cb0706037c078831f01dd03c61ca851506bd032e04f80e901ce017c031842d005e00447dd801506b2027c074802f01ce028c0058021284a047c01980bf02f603c40bb80cb029503c608787a507ba051a077c09f02ae10b491d40e9a692027a073c09f03ca08b401840df813e018c1be402d826200b2049c12f012503762a084fc8037006c14d40db81b62654158889681b70aa415588a681b33e0408a867081ab17bc33440cf818a011e051809e8033002c018813b001600c4023809f263e033c0c183590972132c260855b0706018c1338018819f002c1f68030819704c481640c1a6f21dbc99e40678c1a183c17f806702d501162758044816b07d40cb8886811b3a0c046407b80f61e3a01ec3bd007902be0968131029502ae1de821100f6090c83490828007000c1114031800600c2053c6810221029607880d92001027e00180ae8133036c1d780ca81270bec91a4091800e029a042c003001600c203ec1d7035101360ac820d004900c6057802f805e00c4051804c80f306141d7815c80d703040bb404d80620134054800702b10136035807900fa04bc3d58037246a1b743688e7d0236023436f8f5f28b601ec0d5823d07aa0fa4026843b225e48b4027406b804a00cc03580b51d060ef4a2d812f020248d436f87ab200a05bc09f861b1ee208a40c580bf016a06ac25c801327e501e60bc83af012901ae012812f00d601e403ec109075e027a03cc037246a1b7436f87ab0da23d7c73e80cb023609049bc406b806604f4072817b006e04bc20e923501561b6445a8f3d05e60b74852813f0c363dc446382291f05013e08683af014900c601780c502f64f9c027806b0262038c05f803100ef16340ac403182120614102803122bd01ae0bb858d02f1013e0628079015a00cc080817b22be1bf436890730df6400c05f804f227a085410d404f835604c405d84c1205e01bc1f481d700d6013c897807680f305ec019915f205242a203bc4c1205e4d3c4ea4075825a4f5200ec14d02f60cac0a3801d029d01ce0bd866f06763fe4032c64d0ca604da02cc5c12805014603e84270741000e00180e8807b109c03e83a1033a153a001c00b000500e61a38776806300c437d4035825e0212001c00304761e6a018d0030ca618ec451402d86564dea001c0c501d2000c016945b053200c403c85690a620efc21082e70276492c3d88a2903fa092424084af09624eb4325866b01ce1e640304031805a00cc10180bc805b000c14c8d33027628a405f81cb02f604ec021807901220fb481c942102c200f40fd802d01f203ac9778f830926066c15b8031024622c445782d7115900c606a80cf0342035a016c17b01ba4b7c04c802d02460404067402d910a220420588828007000c0178a770065000e00180c4804715b4011400f92be09544cb40038006051c001839902ee057c0808051006a061437880df02f604c48b3823102a10036288897880070e6408380bf0066003401683990202000c049814b076208c4018806501a5000e080800d005a003c1c1829900f20b9c997817b046200c47c086530005003e1cc8025247e05ec0e08060801b00b4a2d839901e600cc02c8139029605f4028800d02f608c402e818901a600e410481dd09463d5c0a092c51e8a1b3c1c3800f13f501660128113020201440bd823100b20504a1885a280b30604077800d01ae128c7ab82a10d9d00b61cc802d00e6045c03b818700ea05240bd8131183a01643b7917e822f01448d8930f023e1ba436881170272052c5148f5700b9045e08991b080e704ac0998127020201cc37880d480e705ec0e0852500e500b61cc80f3005a045c03b91d3013d045e8d8930f0dd21d2c97c80930227) (q (ReplayFast.packedGroup 6 0x1504022402180a2012c9228527265e03c42148069222a00ec010806c803b017400e401f800a01d401e8031006e00641b0921d096e05ec01183e90656014c03184850afa007c4cb899300ca0fdc0a8405380ea06c4028945b01da175a012c05300cd0016039802500ea0d842738061249607f409d807507da43148429039093a012c019805706c2075c4a686cf0e06001413480e1016e01dc05480ed006e0134136407780ea006403b4075806602fc020800b00ea3d3c36a86cd0e2e1d1c0bd807d015215bc84f4075817e01040308085017e01048c7803c80e701fc01e4071840a04c4329915f11461bea037c08d013d000e00180b480db4bc4052406b8006029a031c0030221017e001903680474bc4011401d8006007202ec00300e50166001819680a7000c3654051834a027a027c7c3013d013697885ec80934bc42f0404784ce027a020c09f0006038a01fd2f1239500f600180ac8077026c04f40378786027a01ac003029900be0018dce805b4bc41d0402b800603d2013c00301910086117809e803f000c19d401b8006086200bc00301890056001808e8027000c0fa4011800601b2007c3bd013d0036031809e800f0404003805b1d9e3b6c0168e7a800f3c04789802d1bc5000e04f92f1000e002c006802b078200c4a2d80030be608dc11e40038006039405f800f013e001c005800d005600c403d945b015201841d7819d0186460c055400f800e002c0078031001a01fc001817f02f651140c68c890dbe40147da8033020205d4059400d8006039400880bc800f003404f8159001e01fc00380a8801b0034061809f00660404007822d006e005409080810dbe40147b8813f02dd003604f945b02b2003c001803306c2043c05f80130302003447b941f01a60d6c06b40138066003c01b8012802b000c072401382424632008c00f024200cc01b841f207e0514085400f808e0092006c09f0132000e0238025001a05ec0018033006e003c00580bf025a020436f9005002204fc087917f029d004604f817b001e04b4019803701021b74368822d261a3cd2007c09f008e516c0158031001e006c01e8012801f003c09f8033006e05ec096815b22fd003e04f931d005d0036013809f001a002c017400d813e011c0bd800d000600cc0ac8007001e04dc06380ff02da02c4010822d08360224a178128801f000c006804702b219bc007859b0091003e0bd80330006011c1968065015e00dc10680870dc21b7c396900500ea05c4164813f01f6121c007400d813e005c006801b000600cc0088489009e011c00f8015253e01aa00dc09f000600d407f4013813e000c00d80fe801b027c03183bd002e00340098e8906ee0de428a80bf063a017a009c09f00223e4c1de800d007e08a4009803b013a109c87f811c8027109c8718013017100fe04f8011077a005c015945b01ce438c2a7800c8077000c008848908b5005e04f8003045a005c03184ef1ee2068c7b28394802f00348c9809f007608b4001800d084e004401f8017014600cc9ec84891486013201dc09f045a0f0c001800d084e004401f80170b02150c00585ef0cd5005e3478017007500fe04f8051007e00441e1800d0006010422d8a250502004c8c94051813e0044051800300660136712816d253e022201fc09f00220f0c006803f00a2150c8639193001901060018488807f000c24481ce80774d8c04f400d8022027c006802e805701e404f400d813e011c0068003090e516c1e1800b045a12bc073818f00560e54278803f25aa00ea01fc09f0006516c825829b06264d9c08c403b80060a04159866f02f6004c01d402b813e08b4257800b0006513c347839b00560acc0bd8255007701340de4035875e0222015c09f0c7e516c1e1908d0d1213c406f401b800e053a00ac0030112007c029400d813e000c24385010476516c01885670786002c11684af01ce006c88b800d002a49cc4478897112200ac454400d813e0f0c06a8637001900ae18282ef0d4a00aa00dc09f28b600c411684af0786039c0058003090e140401a801b053a041406d4035839e290c02c92630c6e101407586690bf2227200dc09f006208b400585670006121c019823b026e38940a78165083604043cf87110036065432883df08721ddc3719235014605b200dc23b114e26544b38fe1060a42ac4954003813e08eca2d8695002200ec01884850ace0f0c005822d095e039c023800300ba006c28080351ef2308c34181ef01be096414e862100de1b142048f810ce224a42ec8195132a259c18281b90442059201ac09f02f608b40058567006608ec0db81e725de13c410e804d072a0964445895b0376040c07b895c8037027c01d8031045a0174001817b0022011ca2d84af0786039c0058485006600fc7f08f7f04a6095c0208283006a006a020c0e701be0bf416180411f02022c338403f807600c40018047001605ec10e809f045a12bc00583c328b600cc12c8333066a1fc401ac13f007e013401a405d813e0f0c3c44003813e05ec008803b008e516c018822d095e0f0c073800b090a00cc02e80631ee21c7c0aa813f20963de476c93ef04b201bc01f80030bea18740d7867128f200362a185808007027c1168259053a05fc2b3803304761b14361867d1f0241e43388931135e1764139836912520754006826f0e32) (ReplayFast.packedGroup 4 0x80c3001e001405f8041000e516c001803c800f001405f80850081000e001800100de00a402a8009005a02cc82490f6800b000c02790070061000e01e8003000a010405f83ed2256492c81c813b00860004037800b012e003c0268631000e3602005c0050006010405f924b2072028401980070016077c03083ed2256365c81c924b0276010c000806f0ba60cf425e81a7033205ec024904706564eb47998f871f11002e1f6912b207204ec021800100de0054008800f0ba612f4a04804d03f64532003c17f0006001400d924a800b002c06780a90b2602ea001c085008202fc021817b0006011c019800100de00c4003818311b20f541f4803f0832003400980050ca604c401c843e801b000403783e9006200fc20c83d5001a05ec01780350ca604c421f81010ee21d4420983f50c1249148838051004e03040154007802e12740bd8033000e004e0a3826302c5001e0198071000b167c09c40038002025c00a859f02b9000600b8005006201d401e804b00020d84019838306b20fa41ea908f0032001400184bd00a6040402d80070b3e0542001c17b065600041b0803300b2004c1c1891300be04040014001803e001403a803d006200641b0817b00360cac000931f023e516c00e806300d6014406c80250042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31120 : (runProg 6 (evenMask 217) (s31120,get4 s31120 0) p31120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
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
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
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
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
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
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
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
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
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
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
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
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h44 h48 h56 h68 h72 h74 h80 h85 h94 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31120 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4276 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1107,Z6078,Z1107,Z1107⟩,⟨Z2214,Z6958,Z2214,Z2214⟩,⟨(R u121 Z2982 121),(R (R Z7600 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4928,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1379 91),(R (R Z6441 u21 21) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2464,Z7086,Z2464,Z2464⟩,⟨Z3245,(R (R Z7709 u94 94) u104 104),Z3245,Z3245⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z5180,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1526,(R Z6729 u68 68),Z1526,Z1526⟩,⟨Z2647,Z7310,Z2647,Z2647⟩,⟨Z3475,Z7833,Z3475,Z3475⟩⟩,⟨⟨Z887,Z5661,Z887,Z887⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z6837 u68 68) u94 94),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R Z2856 u120 120),(R (R Z7497 u21 21) u85 85),(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4424,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1170 u21 21),(R (R Z6120 u21 21) u85 85),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z2304 101),(R Z6982 u94 94),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3096,(R (R Z7624 u21 21) u85 85),Z3096,Z3096⟩⟩,⟨⟨Z352,(R Z5029 u48 48),Z352,Z352⟩,⟨(R u27 Z1396 27),(R Z6500 u94 94),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2553,Z7108,Z2553,Z2553⟩,⟨(R u56 Z3275 56),(R Z7746 u104 104),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨(R u16 Z673 16),(R Z5377 u36 36),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1597 91),(R Z6767 u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2688,(R (R Z7331 u21 21) u85 85),Z2688,Z2688⟩,⟨Z3572,Z7851,Z3572,Z3572⟩⟩,⟨⟨Z924,(R (R Z5754 u36 36) u48 48),Z924,Z924⟩,⟨(R (R u101 Z1904 101) u102 102),(R (R Z6858 u68 68) u104 104),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u56 Z2873 56),Z7526,(R u56 Z2873 56),(R u56 Z2873 56)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4536,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u56 Z1216 56),(R Z6264 u104 104),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R (R Z2355 u38 38) u48 48),Z7007,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨(R u121 Z3143 121),Z7649,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u74 Z488 74),Z5082,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1428 91),Z6600,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2579,Z7132,Z2579,Z2579⟩,⟨(R Z3314 u120 120),(R Z7770 u104 104),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u16 Z726 16),Z5443,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6798 u68 68) u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2738 101),Z7358,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3637⟩,⟨⟨(R u91 Z971 91),(R Z5852 u48 48),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1999 101),(R Z6880 u68 68),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2933 121),Z7561,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4656 u48 48),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6384,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2403 u48 48),Z7032,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3195,Z7675,Z3195,Z3195⟩⟩,⟨⟨(R u74 Z510 74),Z5139,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1506,Z6680,Z1506,Z1506⟩,⟨Z2597,(R Z7150 u104 104),Z2597,Z2597⟩,⟨Z3378,Z7794,Z3378,Z3378⟩⟩,⟨⟨(R Z772 u80 80),(R Z5493 u48 48),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1765,(R (R (R Z6816 u21 21) u68 68) u85 85),Z1765,Z1765⟩,⟨(R (R Z2803 u102 102) u120 120),Z7383,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3694⟩,⟨⟨Z1011,(R Z6006 u68 68),Z1011,Z1011⟩,⟨(R u44 Z2131 44),(R Z6921 u94 94),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u57 Z2950 57),(R (R (R Z7582 u21 21) u85 85) u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4312,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1113,Z6088,Z1113,Z1113⟩,⟨(R Z2221 u108 108),(R (R Z6962 u21 21) u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7604 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4945 u48 48),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u91 Z1383 91),Z6456,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z7091,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3252,(R Z7727 u94 94),Z3252,Z3252⟩⟩,⟨⟨Z621,(R Z5317 u36 36),Z621,Z621⟩,⟨(R u27 Z1560 27),(R (R (R Z6735 u21 21) u68 68) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u56 Z2654 56),Z7315,(R u56 Z2654 56),(R u56 Z2654 56)⟩,⟨Z3508,Z7838,Z3508,Z3508⟩⟩,⟨⟨Z901,(R Z5692 u48 48),Z901,Z901⟩,⟨(R u37 Z1880 37),(R Z6843 u68 68),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2861 56),Z7502,(R u56 Z2861 56),(R u56 Z2861 56)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4464,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1182,Z6150,Z1182,Z1182⟩,⟨(R u101 Z2313 101),(R Z6990 u94 94),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3102 u108 108),(R (R Z7628 u21 21) u85 85),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),(R Z5040 u48 48),(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u27 Z1400 27),Z6546,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2560,Z7113,Z2560,Z2560⟩,⟨Z3291,Z7756,Z3291,Z3291⟩⟩,⟨⟨Z680,(R Z5390 u48 48),Z680,Z680⟩,⟨(R u16 Z1618 16),(R (R Z6771 u68 68) u104 104),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R Z2695 u120 120),Z7340,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3579⟩,⟨⟨Z929,(R (R Z5772 u36 36) u48 48),Z929,Z929⟩,⟨(R u37 Z1961 37),(R (R Z6862 u68 68) u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2877 56),Z7534,(R u56 Z2877 56),(R u56 Z2877 56)⟩,Z3835⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4556 u36 36),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u72 Z1230 72),Z6284,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2362,(R Z7012 u104 104),Z2362,Z2362⟩,⟨Z3155,Z7655,Z3155,Z3155⟩⟩,⟨⟨(R u74 Z495 74),Z5091,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1447,(R Z6625 u104 104),Z1447,Z1447⟩,⟨Z2583,Z7136,Z2583,Z2583⟩,⟨Z3322,(R Z7774 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u16 Z733 16),(R Z5454 u36 36),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6803 u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u56 Z2754 56),(R Z7362 u104 104),(R u56 Z2754 56),(R u56 Z2754 56)⟩,Z3644⟩,⟨⟨(R u91 Z980 91),(R Z5956 u68 68),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2093 121),Z6885,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2938 121),(R (R Z7568 u21 21) u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3880⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4672 u48 48),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1307,(R (R (R Z6408 u21 21) u85 85) u94 94),Z1307,Z1307⟩,⟨Z2414,Z7036,Z2414,Z2414⟩,⟨Z3205,Z7680,Z3205,Z3205⟩⟩,⟨⟨(R u91 Z544 91),Z5145,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1510,Z6696,Z1510,Z1510⟩,⟨Z2616,Z7160,Z2616,Z2616⟩,⟨Z3385,(R Z7805 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u16 Z780 16),(R Z5571 u48 48),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1799,(R (R Z6821 u68 68) u104 104),Z1799,Z1799⟩,⟨(R u56 Z2808 56),Z7387,(R u56 Z2808 56),(R u56 Z2808 56)⟩,Z3727⟩,⟨⟨Z1026,(R Z6023 u68 68),Z1026,Z1026⟩,⟨(R u74 Z2152 74),Z6928,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z2954 57),(R (R (R Z7586 u21 21) u85 85) u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4328,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1134,Z6096,Z1134,Z1134⟩,⟨(R u44 Z2239 44),(R (R Z6967 u21 21) u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7609 u21 21) u85 85) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z300,(R Z4984 u48 48),Z300,Z300⟩,⟨(R u91 Z1388 91),(R Z6464 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 Z2519 121),(R (R Z7097 u21 21) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3262,Z7736,Z3262,Z3262⟩⟩,⟨⟨Z644,(R Z5353 u36 36),Z644,Z644⟩,⟨(R u27 Z1571 27),(R Z6742 u68 68),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u56 Z2665 56),(R (R Z7322 u21 21) u85 85),(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3536,Z7842,Z3536,Z3536⟩⟩,⟨⟨Z908,(R Z5718 u48 48),Z908,Z908⟩,⟨(R u101 Z1894 101),(R Z6847 u68 68),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2865 56),Z7507,(R u56 Z2865 56),(R u56 Z2865 56)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4504,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1194,Z6164,Z1194,Z1194⟩,⟨(R u101 Z2322 101),Z6997,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3110 57),(R (R Z7632 u21 21) u85 85),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z429 u10 10),Z5062,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u27 Z1404 27),(R Z6570 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2567,(R Z7119 u94 94),Z2567,Z2567⟩,⟨Z3297,Z7760,Z3297,Z3297⟩⟩,⟨⟨(R u16 Z687 16),Z5403,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1628,(R Z6776 u68 68),Z1628,Z1628⟩,⟨Z2700,(R Z7347 u94 94),Z2700,Z2700⟩,Z3614⟩,⟨⟨Z933,(R Z5780 u36 36),Z933,Z933⟩,⟨(R u37 Z1971 37),(R Z6872 u68 68),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2881 56),(R Z7540 u104 104),(R u56 Z2881 56),(R u56 Z2881 56)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4570 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1238,(R Z6358 u94 94),Z1238,Z1238⟩,⟨Z2374,Z7022,Z2374,Z2374⟩,⟨Z3175,Z7659,Z3175,Z3175⟩⟩,⟨⟨(R u74 Z499 74),Z5115,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R (R Z1495 u85 85) u94 94),Z6654,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2587,Z7141,Z2587,Z2587⟩,⟨Z3353,Z7784,Z3353,Z3353⟩⟩,⟨⟨Z750,(R Z5465 u36 36),Z750,Z750⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R (R Z6807 u21 21) u68 68) u85 85) u94 94),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u56 Z2768 56),Z7367,(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3661⟩,⟨⟨Z992,(R Z5968 u68 68),Z992,Z992⟩,⟨(R u121 Z2109 121),Z6892,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2942 121),(R (R Z7573 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4700,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u74 Z1347 74),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2420,Z7064,Z2420,Z2420⟩,⟨(R Z3209 u94 94),(R Z7688 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u91 Z554 91),(R Z5151 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1514,(R Z6713 u68 68),Z1514,Z1514⟩,⟨Z2627,Z7164,Z2627,Z2627⟩,⟨Z3441,(R Z7809 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u48 48),(R Z5601 u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48)⟩,⟨Z1813,(R Z6826 u68 68),Z1813,Z1813⟩,⟨(R u56 Z2815 56),Z7395,(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3745⟩,⟨⟨(R Z1036 u68 68),Z6040,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u74 Z2163 74),Z6947,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2974 121),(R (R Z7591 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4368,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1143 u85 85) u94 94),Z6106,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2276,Z6972,Z2276,Z2276⟩,⟨Z3074,(R (R Z7619 u21 21) u85 85),Z3074,Z3074⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z5014 u36 36) u48 48),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u91 Z1392 91),Z6488,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 Z2532 121),(R (R Z7102 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u56 Z3266 56),Z7740,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z668,(R Z5373 u36 36),Z668,Z668⟩,⟨(R u91 Z1586 91),(R Z6746 u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2681,(R (R Z7327 u21 21) u85 85),Z2681,Z2681⟩,⟨Z3563,Z7846,Z3563,Z3563⟩⟩,⟨⟨Z916,(R Z5737 u48 48),Z916,Z916⟩,⟨(R u101 Z1898 101),(R Z6852 u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2869 56),(R Z7516 u94 94),(R u56 Z2869 56),(R u56 Z2869 56)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4520,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1198 u85 85),(R Z6250 u94 94),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2350 u38 38) u48 48),(R Z7001 u104 104),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨(R u121 Z3136 121),(R Z7644 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u65 Z443 65),Z5070,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1424 91),Z6582,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2573,(R Z7126 u94 94),Z2573,Z2573⟩,⟨Z3306,Z7765,Z3306,Z3306⟩⟩,⟨⟨Z706,Z5432,Z706,Z706⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z6794 u68 68),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2722 u21 21),Z7353,(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3620⟩,⟨⟨(R u27 Z941 27),(R Z5820 u48 48),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1995 101),(R Z6876 u68 68),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2929 57),Z7554,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4584 u36 36),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1249 u120 120),(R Z6370 u104 104),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2380 u102 102),Z7027,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3181,(R Z7664 u104 104),Z3181,Z3181⟩⟩,⟨⟨(R u74 Z506 74),Z5127,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1502,Z6664,Z1502,Z1502⟩,⟨Z2591,(R Z7146 u104 104),Z2591,Z2591⟩,⟨Z3372,Z7789,Z3372,Z3372⟩⟩,⟨⟨Z766,(R Z5474 u48 48),Z766,Z766⟩,⟨(R Z1760 u102 102),(R (R (R Z6812 u21 21) u68 68) u85 85),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2788,(R Z7373 u104 104),Z2788,Z2788⟩,Z3689⟩,⟨⟨Z1002,(R Z5990 u68 68),Z1002,Z1002⟩,⟨(R u44 Z2119 44),Z6897,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2946,(R (R Z7577 u21 21) u85 85),Z2946,Z2946⟩,Z4080⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4728,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1355 u94 94),(R (R Z6428 u21 21) u85 85),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2429,(R (R Z7082 u21 21) u85 85),Z2429,Z2429⟩,⟨Z3233,(R Z7699 u94 94),Z3233,Z3233⟩⟩,⟨⟨Z565,(R Z5165 u48 48),Z565,Z565⟩,⟨Z1518,(R (R Z6723 u68 68) u104 104),Z1518,Z1518⟩,⟨Z2641,Z7171,Z2641,Z2641⟩,⟨Z3469,(R Z7814 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z866 65),(R Z5635 u48 48),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1847,(R (R Z6833 u68 68) u94 94),Z1847,Z1847⟩,⟨Z2850,(R (R Z7492 u21 21) u85 85),Z2850,Z2850⟩,Z3750⟩,⟨⟨(R Z1040 u68 68),(R (R Z6052 u21 21) u85 85),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z2196,Z6953,Z2196,Z2196⟩,⟨(R u121 Z2978 121),(R (R Z7595 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4292,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1109,Z6080,Z1109,Z1109⟩,⟨(R Z2217 u108 108),(R (R Z6959 u21 21) u85 85),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2998,(R (R Z7601 u21 21) u85 85),Z2998,Z2998⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4929,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1380 91),(R (R Z6442 u21 21) u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7087 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3246,(R Z7718 u94 94),Z3246,Z3246⟩⟩,⟨⟨(R u44 Z585 44),Z5216,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u27 Z1554 27),(R Z6730 u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u56 Z2648 56),Z7311,(R u56 Z2648 56),(R u56 Z2648 56)⟩,⟨Z3489,Z7834,Z3489,Z3489⟩⟩,⟨⟨Z894,(R (R Z5665 u36 36) u48 48),Z894,Z894⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z6839 u68 68),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨(R Z2857 u120 120),(R (R Z7498 u21 21) u85 85),(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4428,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1173,Z6130,Z1173,Z1173⟩,⟨(R u101 Z2307 101),(R Z6986 u94 94),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3099 u108 108),(R (R Z7625 u21 21) u85 85),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u72 Z382 72),Z5034,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u27 Z1397 27),Z6536,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2554,Z7109,Z2554,Z2554⟩,⟨Z3277,(R Z7747 u104 104),Z3277,Z3277⟩⟩,⟨⟨(R u16 Z674 16),(R Z5379 u36 36),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1598 91),(R (R Z6768 u68 68) u94 94),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2689,Z7333,Z2689,Z2689⟩,⟨Z3574,Z7852,Z3574,Z3574⟩⟩,⟨⟨Z925,(R (R Z5761 u36 36) u48 48),Z925,Z925⟩,⟨Z1958,(R (R Z6859 u68 68) u104 104),Z1958,Z1958⟩,⟨(R u56 Z2874 56),Z7528,(R u56 Z2874 56),(R u56 Z2874 56)⟩,Z3829⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4544,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u56 Z1219 56),Z6270,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2356,Z7008,Z2356,Z2356⟩,⟨(R u121 Z3144 121),Z7650,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u74 Z489 74),Z5085,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1429 91),(R Z6608 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2580,Z7133,Z2580,Z2580⟩,⟨(R Z3315 u120 120),(R Z7771 u104 104),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u16 Z727 16),(R Z5444 u36 36),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6800 u68 68),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2740 101),Z7359,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3639⟩,⟨⟨(R u91 Z973 91),Z5854,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z2000 101),(R Z6881 u68 68),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2934 121),Z7564,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4664 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6402 u21 21) u85 85),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2404 u48 48),Z7033,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3196,Z7676,Z3196,Z3196⟩⟩,⟨⟨(R u74 Z511 74),Z5140,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1507,Z6692,Z1507,Z1507⟩,⟨Z2600,(R Z7151 u104 104),Z2600,Z2600⟩,⟨Z3380,Z7795,Z3380,Z3380⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5544 u36 36) u48 48),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1786 u36 36),(R (R (R Z6817 u21 21) u68 68) u85 85),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2804 u102 102),Z7384,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3696⟩,⟨⟨Z1016,(R Z6008 u68 68),Z1016,Z1016⟩,⟨Z2134,Z6923,Z2134,Z2134⟩,⟨(R u57 Z2951 57),(R (R (R Z7583 u21 21) u85 85) u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4316,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1114,Z6090,Z1114,Z1114⟩,⟨(R u44 Z2226 44),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7606 u21 21) u85 85) u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4959 u48 48),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u91 Z1384 91),Z6457,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z7092,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3258,(R Z7730 u94 94),Z3258,Z3258⟩⟩,⟨⟨Z640,Z5341,Z640,Z640⟩,⟨(R u27 Z1564 27),(R Z6736 u68 68),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u56 Z2658 56),Z7317,(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3509,Z7839,Z3509,Z3509⟩⟩,⟨⟨Z904,(R (R Z5710 u36 36) u48 48),Z904,Z904⟩,⟨(R u37 Z1881 37),(R Z6844 u68 68),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u56 Z2862 56),Z7503,(R u56 Z2862 56),(R u56 Z2862 56)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4468,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1183,Z6159,Z1183,Z1183⟩,⟨(R u101 Z2316 101),(R Z6993 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3103 u108 108),(R (R Z7629 u21 21) u85 85),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),Z5054,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104)⟩,⟨(R u27 Z1401 27),Z6550,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2562,Z7114,Z2562,Z2562⟩,⟨Z3293,Z7757,Z3293,Z3293⟩⟩,⟨⟨Z681,(R Z5400 u48 48),Z681,Z681⟩,⟨(R u16 Z1620 16),(R Z6773 u68 68),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2696 u120 120),Z7341,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3596⟩,⟨⟨Z930,(R (R Z5773 u36 36) u48 48),Z930,Z930⟩,⟨(R u37 Z1962 37),(R Z6869 u68 68),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 Z2878 56),Z7536,(R u56 Z2878 56),(R u56 Z2878 56)⟩,Z3837⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4560 u36 36),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1232,(R (R Z6350 u21 21) u85 85),Z1232,Z1232⟩,⟨Z2367,(R Z7013 u104 104),Z2367,Z2367⟩,⟨Z3158,Z7656,Z3158,Z3158⟩⟩,⟨⟨(R u74 Z496 74),(R Z5095 u48 48),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1457,(R Z6626 u104 104),Z1457,Z1457⟩,⟨Z2584,(R Z7137 u104 104),Z2584,Z2584⟩,⟨Z3339,(R Z7775 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z739,(R Z5457 u48 48),Z739,Z739⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6804 u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 Z2755 56),Z7364,(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3645⟩,⟨⟨(R u91 Z982 91),(R Z5958 u68 68),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2096 121),(R (R Z6888 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2939 121),(R (R Z7569 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4684,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1329,(R (R Z6410 u21 21) u85 85),Z1329,Z1329⟩,⟨Z2415,Z7054,Z2415,Z2415⟩,⟨(R Z3206 u94 94),Z7682,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u91 Z546 91),Z5146,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1511,Z6700,Z1511,Z1511⟩,⟨Z2621,Z7161,Z2621,Z2621⟩,⟨Z3386,(R Z7806 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u16 Z783 16),Z5587,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1801,(R Z6823 u68 68),Z1801,Z1801⟩,⟨(R u56 Z2810 56),Z7389,(R u56 Z2810 56),(R u56 Z2810 56)⟩,Z3729⟩,⟨⟨Z1028,(R Z6028 u68 68),Z1028,Z1028⟩,⟨Z2160,Z6929,Z2160,Z2160⟩,⟨(R u57 Z2955 57),(R (R (R Z7587 u21 21) u85 85) u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4332 u36 36),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1137,Z6098,Z1137,Z1137⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R Z6968 u21 21) u85 85),(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7610 u21 21) u85 85) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z322 u8 8),Z4989,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1389 91),Z6477,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2523 121),(R (R Z7098 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3263,Z7737,Z3263,Z3263⟩⟩,⟨⟨Z647,(R Z5363 u36 36),Z647,Z647⟩,⟨(R u91 Z1580 91),(R Z6743 u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2675,(R (R Z7323 u21 21) u85 85),Z2675,Z2675⟩,⟨Z3539,Z7843,Z3539,Z3539⟩⟩,⟨⟨Z909,(R Z5725 u48 48),Z909,Z909⟩,⟨(R u101 Z1895 101),(R (R Z6848 u68 68) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2866 56),Z7509,(R u56 Z2866 56),(R u56 Z2866 56)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4508,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1195 u85 85),Z6238,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2325,Z6998,Z2325,Z2325⟩,⟨(R u57 Z3112 57),(R Z7633 u94 94),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5064,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1421 91),(R Z6572 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2568,(R Z7122 u94 94),Z2568,Z2568⟩,⟨Z3300,Z7761,Z3300,Z3300⟩⟩,⟨⟨Z691,Z5405,Z691,Z691⟩,⟨Z1641,(R Z6777 u68 68),Z1641,Z1641⟩,⟨(R u37 Z2703 37),(R Z7349 u94 94),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3615⟩,⟨⟨Z934,(R Z5789 u48 48),Z934,Z934⟩,⟨(R u37 Z1972 37),(R Z6873 u68 68),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2884 56),(R Z7541 u104 104),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4572 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u72 Z1239 72),Z6362,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R Z2376 u102 102),Z7023,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3178,(R Z7661 u104 104),Z3178,Z3178⟩⟩,⟨⟨(R u74 Z500 74),Z5116,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R Z1496 u94 94),Z6658,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2588,Z7142,Z2588,Z2588⟩,⟨Z3355,Z7786,Z3355,Z3355⟩⟩,⟨⟨Z761,(R (R Z5466 u36 36) u48 48),Z761,Z761⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z6808 u21 21) u68 68) u85 85),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2778 u38 38),Z7369,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3663⟩,⟨⟨Z995,(R Z5976 u68 68),Z995,Z995⟩,⟨Z2112,(R Z6893 u104 104),Z2112,Z2112⟩,⟨(R u121 Z2943 121),(R (R Z7574 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3886⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4704,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1348,(R (R (R Z6419 u21 21) u85 85) u104 104),Z1348,Z1348⟩,⟨Z2421,Z7065,Z2421,Z2421⟩,⟨(R Z3210 u94 94),(R Z7691 u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u91 Z555 91),(R Z5154 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1515,(R (R (R Z6718 u21 21) u68 68) u85 85),Z1515,Z1515⟩,⟨Z2630,Z7167,Z2630,Z2630⟩,⟨Z3443,(R Z7810 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),Z5606,(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨Z1814,(R Z6827 u68 68),Z1814,Z1814⟩,⟨Z2819,(R (R Z7489 u21 21) u85 85),Z2819,Z2819⟩,Z3746⟩,⟨⟨Z1037,Z6046,Z1037,Z1037⟩,⟨(R Z2164 u108 108),Z6949,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2975 121),(R (R Z7592 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4380,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1145 u85 85) u94 94),Z6113,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u37 Z2278 37),Z6978,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3089,(R (R Z7620 u21 21) u85 85),Z3089,Z3089⟩⟩,⟨⟨(R u72 Z332 72),(R Z5019 u36 36),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1393 91),(R Z6494 u94 94),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2537,(R (R Z7103 u21 21) u85 85),Z2537,Z2537⟩,⟨(R u56 Z3269 56),(R Z7742 u104 104),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z669,(R Z5374 u36 36),Z669,Z669⟩,⟨(R u91 Z1590 91),(R Z6747 u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2682,(R (R Z7328 u21 21) u85 85),Z2682,Z2682⟩,⟨Z3564,Z7848,Z3564,Z3564⟩⟩,⟨⟨Z918,Z5750,Z918,Z918⟩,⟨(R u101 Z1899 101),(R Z6853 u68 68),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2870 56),Z7522,(R u56 Z2870 56),(R u56 Z2870 56)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4524,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1201,Z6254,Z1201,Z1201⟩,⟨(R (R Z2351 u38 38) u48 48),Z7003,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨(R u121 Z3137 121),Z7646,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u65 Z447 65),Z5077,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1425 91),Z6584,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2574,Z7128,Z2574,Z2574⟩,⟨Z3309,Z7766,Z3309,Z3309⟩⟩,⟨⟨(R u74 Z715 74),(R Z5433 u36 36),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z6795 u68 68) u94 94),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u101 Z2729 101),(R Z7354 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3632⟩,⟨⟨(R u27 Z945 27),(R Z5842 u48 48),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1996 101),(R Z6877 u68 68),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2930 121),Z7555,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4588 u36 36),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6372 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2381 u102 102),Z7028,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3186,(R Z7665 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u74 Z507 74),(R Z5131 u48 48),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1503,Z6666,Z1503,Z1503⟩,⟨Z2592,(R Z7147 u104 104),Z2592,Z2592⟩,⟨Z3373,Z7791,Z3373,Z3373⟩⟩,⟨⟨Z768,(R Z5489 u48 48),Z768,Z768⟩,⟨(R Z1761 u102 102),(R (R (R Z6813 u21 21) u68 68) u85 85),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2797,(R Z7374 u104 104),Z2797,Z2797⟩,Z3690⟩,⟨⟨Z1003,(R Z5994 u68 68),Z1003,Z1003⟩,⟨Z2122,Z6898,Z2122,Z2122⟩,⟨(R u57 Z2947 57),(R (R (R Z7578 u21 21) u85 85) u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4904,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1364 27),(R (R Z6433 u21 21) u85 85),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2430,Z7083,Z2430,Z2430⟩,⟨Z3236,(R Z7701 u94 94),Z3236,Z3236⟩⟩,⟨⟨(R u16 Z570 16),(R Z5172 u48 48),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1519,(R Z6725 u68 68),Z1519,Z1519⟩,⟨Z2642,(R (R Z7307 u21 21) u85 85),Z2642,Z2642⟩,⟨Z3470,(R Z7815 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z872 65),(R Z5636 u48 48),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z6834 u68 68) u94 94),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2853 u120 120),(R (R (R Z7493 u21 21) u85 85) u104 104),(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3752⟩,⟨⟨(R Z1041 u68 68),Z6062,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z2207,Z6955,Z2207,Z2207⟩,⟨(R u121 Z2979 121),(R (R Z7596 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4304,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1110,Z6082,Z1110,Z1110⟩,⟨(R Z2219 u108 108),(R (R (R Z6960 u21 21) u85 85) u94 94),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7602 u21 21) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4934,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1381 91),(R (R Z6443 u21 21) u85 85),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z7089,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨Z3247,(R Z7719 u94 94),Z3247,Z3247⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R Z5297 u48 48),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u27 Z1558 27),(R Z6732 u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2651,(R Z7312 u104 104),Z2651,Z2651⟩,⟨Z3491,Z7835,Z3491,Z3491⟩⟩,⟨⟨Z896,(R Z5667 u36 36),Z896,Z896⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R Z6840 u68 68) u104 104),(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨Z2858,(R (R Z7499 u21 21) u85 85),Z2858,Z2858⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4432 u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1180,Z6146,Z1180,Z1180⟩,⟨(R u101 Z2310 101),(R Z6988 u94 94),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3100,(R (R Z7626 u21 21) u85 85),Z3100,Z3100⟩⟩,⟨⟨(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),(R Z5036 u48 48),(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104)⟩,⟨(R u27 Z1398 27),(R Z6538 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2557,(R Z7110 u104 104),Z2557,Z2557⟩,⟨(R u56 Z3279 56),Z7754,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨(R u16 Z675 16),(R Z5380 u36 36),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1606,(R Z6769 u68 68),Z1606,Z1606⟩,⟨Z2693,Z7334,Z2693,Z2693⟩,Z3575⟩,⟨⟨Z926,(R (R Z5769 u36 36) u48 48),Z926,Z926⟩,⟨(R u37 Z1959 37),(R (R Z6860 u68 68) u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2875 56),Z7529,(R u56 Z2875 56),(R u56 Z2875 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4548,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1222 u8 8),Z6272,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2358,(R Z7010 u104 104),Z2358,Z2358⟩,⟨(R u121 Z3149 121),(R Z7652 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u74 Z491 74),Z5089,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1430 91),(R Z6616 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2581,Z7134,Z2581,Z2581⟩,⟨(R Z3316 u120 120),(R Z7772 u104 104),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u16 Z728 16),(R Z5447 u48 48),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6801 u68 68),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2748 u85 85),Z7360,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3641⟩,⟨⟨(R u91 Z977 91),Z5872,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R Z6882 u68 68),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,⟨(R u121 Z2935 121),Z7566,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4668 u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6404 u21 21) u85 85),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2406 u48 48),Z7034,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3198,Z7677,Z3198,Z3198⟩⟩,⟨⟨(R u27 Z518 27),(R Z5141 u48 48),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1508,Z6693,Z1508,Z1508⟩,⟨Z2606,Z7158,Z2606,Z2606⟩,⟨Z3382,(R Z7803 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z774 u80 80),(R Z5566 u48 48),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1787 u36 36),(R Z6819 u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7385,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3724⟩,⟨⟨Z1019,(R Z6010 u68 68),Z1019,Z1019⟩,⟨Z2148,(R Z6924 u104 104),Z2148,Z2148⟩,⟨(R u57 Z2952 57),(R (R (R Z7584 u21 21) u85 85) u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4320,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1115,Z6092,Z1115,Z1115⟩,⟨(R u44 Z2227 44),(R (R Z6965 u21 21) u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7607 u21 21) u85 85) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u72 Z287 72),Z4964,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1385 91),Z6459,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u57 Z2490 57),Z7093,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3259,(R Z7733 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z642,(R Z5342 u36 36),Z642,Z642⟩,⟨(R u27 Z1565 27),(R Z6738 u68 68),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u56 Z2660 56),Z7318,(R u56 Z2660 56),(R u56 Z2660 56)⟩,⟨Z3510,Z7840,Z3510,Z3510⟩⟩,⟨⟨Z905,(R Z5711 u36 36),Z905,Z905⟩,⟨(R u37 Z1885 37),(R Z6845 u68 68),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2863 56),(R Z7504 u104 104),(R u56 Z2863 56),(R u56 Z2863 56)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4472,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1184,Z6160,Z1184,Z1184⟩,⟨(R u101 Z2317 101),Z6995,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3105,(R (R Z7630 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),Z5060,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104)⟩,⟨(R u27 Z1402 27),Z6556,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2563,Z7116,Z2563,Z2563⟩,⟨Z3294,Z7758,Z3294,Z3294⟩⟩,⟨⟨(R u16 Z685 16),(R Z5401 u48 48),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u16 Z1622 16),(R Z6774 u68 68),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R Z2698 u120 120),(R Z7343 u94 94),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3603⟩,⟨⟨Z931,(R Z5774 u36 36),Z931,Z931⟩,⟨(R u37 Z1969 37),(R Z6870 u68 68),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2879 56),Z7537,(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4564 u36 36) u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u72 Z1233 72),(R (R Z6352 u21 21) u85 85),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2368,(R Z7014 u104 104),Z2368,Z2368⟩,⟨Z3173,Z7657,Z3173,Z3173⟩⟩,⟨⟨(R u74 Z497 74),Z5100,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1469 u21 21),(R Z6627 u104 104),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2585,Z7139,Z2585,Z2585⟩,⟨Z3351,Z7782,Z3351,Z3351⟩⟩,⟨⟨Z742,Z5462,Z742,Z742⟩,⟨Z1712,(R Z6805 u68 68),Z1712,Z1712⟩,⟨(R u56 Z2764 56),Z7365,(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3647⟩,⟨⟨Z985,(R Z5960 u68 68),Z985,Z985⟩,⟨(R u121 Z2102 121),(R Z6890 u94 94),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2940 121),(R (R (R Z7570 u21 21) u85 85) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4688,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1330 u10 10),(R (R Z6414 u21 21) u85 85),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2417,(R Z7057 u94 94),Z2417,Z2417⟩,⟨(R Z3207 u94 94),Z7683,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u91 Z548 91),(R Z5148 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1512,Z6701,Z1512,Z1512⟩,⟨Z2623,Z7162,Z2623,Z2623⟩,⟨Z3390,(R Z7807 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z5591 u48 48),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1811,(R Z6824 u68 68),Z1811,Z1811⟩,⟨(R u56 Z2811 56),Z7392,(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3742⟩,⟨⟨Z1030,Z6030,Z1030,Z1030⟩,⟨(R u74 Z2161 74),Z6930,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2956 57),(R (R Z7588 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4150 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4360,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1140,Z6100,Z1140,Z1140⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R Z6969 u21 21) u85 85),(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,⟨Z3052,(R (R (R Z7611 u21 21) u85 85) u104 104),Z3052,Z3052⟩⟩,⟨⟨(R Z323 u8 8),Z5000,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1390 91),Z6479,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2525 121),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3264,Z7738,Z3264,Z3264⟩⟩,⟨⟨Z665,(R Z5366 u48 48),Z665,Z665⟩,⟨(R u91 Z1584 91),(R Z6744 u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2676,(R (R (R Z7324 u21 21) u85 85) u104 104),Z2676,Z2676⟩,⟨Z3540,Z7844,Z3540,Z3540⟩⟩,⟨⟨Z913,(R Z5735 u48 48),Z913,Z913⟩,⟨(R u101 Z1896 101),(R Z6850 u68 68),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2867 56),Z7510,(R u56 Z2867 56),(R u56 Z2867 56)⟩,Z3810⟩⟩,⟨⟨⟨Z35,Z4512,Z35,Z35⟩,⟨(R Z1196 u85 85),Z6240,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2329,Z6999,Z2329,Z2329⟩,⟨(R u57 Z3118 57),(R Z7640 u94 94),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5066 u48 48),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1422 91),Z6578,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2570,(R Z7124 u94 94),Z2570,Z2570⟩,⟨Z3302,Z7763,Z3302,Z3302⟩⟩,⟨⟨(R u74 Z702 74),Z5409,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1650,(R Z6778 u68 68),Z1650,Z1650⟩,⟨(R u37 Z2708 37),(R Z7350 u94 94),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3616⟩,⟨⟨Z935,(R Z5799 u48 48),Z935,Z935⟩,⟨(R u37 Z1973 37),(R Z6874 u68 68),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2885 56),(R Z7544 u104 104),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4578 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u72 Z1241 72),Z6366,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z2377 u102 102),Z7024,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3179,(R Z7662 u104 104),Z3179,Z3179⟩⟩,⟨⟨(R u74 Z501 74),(R Z5120 u48 48),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1498 u85 85) u94 94),Z6660,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2589,Z7143,Z2589,Z2589⟩,⟨Z3357,Z7787,Z3357,Z3357⟩⟩,⟨⟨Z764,(R Z5467 u36 36),Z764,Z764⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z6809 u21 21) u68 68) u85 85),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2784,(R Z7371 u104 104),Z2784,Z2784⟩,Z3666⟩,⟨⟨Z999,(R (R (R Z5978 u21 21) u68 68) u85 85),Z999,Z999⟩,⟨Z2117,Z6895,Z2117,Z2117⟩,⟨(R u121 Z2944 121),(R (R Z7575 u21 21) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4052⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4708,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u74 Z1349 74),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2424,Z7066,Z2424,Z2424⟩,⟨Z3211,(R Z7694 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u91 Z557 91),(R Z5155 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1516,(R Z6719 u68 68),Z1516,Z1516⟩,⟨Z2632,Z7168,Z2632,Z2632⟩,⟨Z3446,(R Z7811 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R Z5610 u36 36) u48 48),(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R u16 (R Z803 u8 8) 16) u48 48)⟩,⟨Z1815,(R (R Z6829 u68 68) u94 94),Z1815,Z1815⟩,⟨Z2824,(R (R (R Z7490 u21 21) u85 85) u94 94),Z2824,Z2824⟩,Z3747⟩,⟨⟨(R Z1038 u68 68),Z6048,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z2170,Z6950,Z2170,Z2170⟩,⟨(R u121 Z2976 121),(R (R Z7593 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4384 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1146 u85 85) u94 94),Z6115,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u37 Z2285 37),Z6979,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3091,(R (R Z7621 u21 21) u85 85),Z3091,Z3091⟩⟩,⟨⟨(R u72 Z334 72),(R Z5022 u48 48),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1394,(R Z6497 u94 94),Z1394,Z1394⟩,⟨Z2541,(R (R Z7104 u21 21) u85 85),Z2541,Z2541⟩,⟨Z3271,(R Z7743 u104 104),Z3271,Z3271⟩⟩,⟨⟨Z670,(R (R Z5375 u36 36) u48 48),Z670,Z670⟩,⟨(R u91 Z1591 91),(R Z6765 u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2683,(R (R Z7329 u21 21) u85 85),Z2683,Z2683⟩,⟨Z3568,Z7849,Z3568,Z3568⟩⟩,⟨⟨Z920,Z5751,Z920,Z920⟩,⟨(R u101 Z1901 101),(R Z6855 u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2871 56),(R Z7523 u104 104),(R u56 Z2871 56),(R u56 Z2871 56)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4528 u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u56 Z1210 56),Z6258,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R Z2353 u38 38) u48 48),Z7005,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨(R u121 Z3138 121),Z7647,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z5078 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1426 91),Z6588,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2577,(R Z7129 u104 104),Z2577,Z2577⟩,⟨(R Z3311 u120 120),Z7767,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R Z5436 u48 48),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R Z1657 u80 80),(R Z6796 u68 68),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u101 Z2732 101),Z7356,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3633⟩,⟨⟨(R u27 Z954 27),(R Z5850 u48 48),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1997 101),(R Z6878 u68 68),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2931 121),Z7558,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4616,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6380,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2382,Z7029,Z2382,Z2382⟩,⟨Z3187,Z7673,Z3187,Z3187⟩⟩,⟨⟨(R u74 Z508 74),Z5136,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1504,Z6668,Z1504,Z1504⟩,⟨Z2593,(R Z7148 u104 104),Z2593,Z2593⟩,⟨Z3375,Z7792,Z3375,Z3375⟩⟩,⟨⟨Z770,(R Z5491 u48 48),Z770,Z770⟩,⟨Z1762,(R (R (R Z6814 u21 21) u68 68) u85 85),Z1762,Z1762⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7375 u104 104),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3691⟩,⟨⟨Z1005,(R (R Z5997 u68 68) u104 104),Z1005,Z1005⟩,⟨(R u44 Z2128 44),Z6899,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2948 57),(R (R (R Z7579 u21 21) u85 85) u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4124⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4911 u36 36),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1377 27),(R (R Z6435 u21 21) u85 85),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2432,(R Z7084 u94 94),Z2432,Z2432⟩,⟨Z3239,(R Z7702 u94 94),Z3239,Z3239⟩⟩,⟨⟨(R u44 Z574 44),(R Z5175 u48 48),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1520,(R Z6727 u68 68),Z1520,Z1520⟩,⟨Z2644,Z7308,Z2644,Z2644⟩,⟨Z3471,(R Z7816 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R Z878 u85 85),(R Z5637 u48 48),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R Z6835 u68 68) u94 94),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R Z2854 u120 120),(R (R Z7495 u21 21) u85 85),(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3753⟩,⟨⟨Z1095,Z6066,Z1095,Z1095⟩,⟨Z2209,Z6956,Z2209,Z2209⟩,⟨(R u121 Z2980 121),(R (R (R Z7597 u21 21) u85 85) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4260⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4308,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1112,Z6086,Z1112,Z1112⟩,⟨(R Z2220 u108 108),(R (R Z6961 u21 21) u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7603 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4942 u36 36),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z1382 91),Z6454,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7090,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3251,(R Z7724 u94 94),Z3251,Z3251⟩⟩,⟨⟨Z618,Z5316,Z618,Z618⟩,⟨(R u27 Z1559 27),(R Z6734 u68 68),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u56 Z2652 56),Z7314,(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3495,Z7837,Z3495,Z3495⟩⟩,⟨⟨Z898,(R Z5691 u48 48),Z898,Z898⟩,⟨(R u37 Z1879 37),(R Z6842 u68 68),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2860 56),(R (R Z7500 u21 21) u85 85),(R u56 Z2860 56),(R u56 Z2860 56)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4460,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1181,Z6148,Z1181,Z1181⟩,⟨(R u101 Z2311 101),(R Z6989 u94 94),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3101 u108 108),(R (R Z7627 u21 21) u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u104 104),(R Z5039 u48 48),(R (R u72 (R Z402 u68 68) 72) u104 104),(R (R u72 (R Z402 u68 68) 72) u104 104)⟩,⟨(R u27 Z1399 27),(R Z6540 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2558,Z7112,Z2558,Z2558⟩,⟨(R u56 Z3282 56),Z7755,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z679,(R Z5383 u48 48),Z679,Z679⟩,⟨(R u16 Z1609 16),(R Z6770 u68 68),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R Z2694 u120 120),(R Z7335 u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3577⟩,⟨⟨Z927,(R (R Z5771 u36 36) u48 48),Z927,Z927⟩,⟨(R u37 Z1960 37),(R (R Z6861 u68 68) u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2876 56),Z7533,(R u56 Z2876 56),(R u56 Z2876 56)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4552,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1228,Z6282,Z1228,Z1228⟩,⟨Z2361,(R Z7011 u104 104),Z2361,Z2361⟩,⟨(R u121 Z3150 121),Z7654,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u74 Z492 74),Z5090,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1446,(R Z6624 u104 104),Z1446,Z1446⟩,⟨Z2582,Z7135,Z2582,Z2582⟩,⟨Z3319,(R Z7773 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u16 Z729 16),Z5452,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6802 u68 68),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2753,Z7361,Z2753,Z2753⟩,Z3642⟩,⟨⟨(R u91 Z979 91),(R Z5954 u68 68),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u57 Z2067 57),(R Z6883 u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2936 121),(R (R (R Z7567 u21 21) u85 85) u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4669 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z6406 u21 21) u85 85) u94 94),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2409,Z7035,Z2409,Z2409⟩,⟨Z3201,Z7678,Z3201,Z3201⟩⟩,⟨⟨(R u91 Z541 91),Z5142,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1509,Z6695,Z1509,Z1509⟩,⟨Z2613,Z7159,Z2613,Z2613⟩,⟨Z3384,(R Z7804 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R Z775 u80 80),(R Z5569 u48 48),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1788 u36 36),(R Z6820 u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2806,Z7386,Z2806,Z2806⟩,Z3726⟩,⟨⟨Z1022,(R Z6021 u68 68),Z1022,Z1022⟩,⟨(R u74 Z2150 74),Z6926,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2953 57),(R (R (R Z7585 u21 21) u85 85) u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4324,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1133,Z6094,Z1133,Z1133⟩,⟨(R u44 Z2233 44),(R (R Z6966 u21 21) u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7608 u21 21) u85 85) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4972 u48 48),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u91 Z1387 91),Z6460,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 Z2516 121),Z7094,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3260,Z7735,Z3260,Z3260⟩⟩,⟨⟨Z643,Z5352,Z643,Z643⟩,⟨(R u27 Z1566 27),(R (R Z6740 u68 68) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2662,(R (R (R Z7321 u21 21) u85 85) u94 94),Z2662,Z2662⟩,⟨Z3512,Z7841,Z3512,Z3512⟩⟩,⟨⟨Z906,(R Z5714 u36 36),Z906,Z906⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6846 u68 68),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u56 Z2864 56),Z7506,(R u56 Z2864 56),(R u56 Z2864 56)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4476 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1193,Z6162,Z1193,Z1193⟩,⟨(R u101 Z2320 101),Z6996,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3106 57),(R (R Z7631 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z406,Z5061,Z406,Z406⟩,⟨(R u27 Z1403 27),Z6564,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2564,(R Z7118 u94 94),Z2564,Z2564⟩,⟨Z3296,Z7759,Z3296,Z3296⟩⟩,⟨⟨(R u16 Z686 16),(R Z5402 u48 48),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u16 Z1626 16),(R Z6775 u68 68),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2699 u120 120),(R Z7344 u94 94),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3613⟩,⟨⟨Z932,(R Z5776 u36 36),Z932,Z932⟩,⟨(R u37 Z1970 37),(R Z6871 u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2880 56),Z7538,(R u56 Z2880 56),(R u56 Z2880 56)⟩,Z3858⟩⟩,⟨⟨⟨Z88,(R Z4568 u36 36),Z88,Z88⟩,⟨(R u72 Z1235 72),Z6356,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2371,(R Z7015 u104 104),Z2371,Z2371⟩,⟨Z3174,Z7658,Z3174,Z3174⟩⟩,⟨⟨(R u74 Z498 74),(R Z5108 u48 48),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z6628 u104 104),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2586,Z7140,Z2586,Z2586⟩,⟨Z3352,Z7783,Z3352,Z3352⟩⟩,⟨⟨Z744,(R Z5464 u36 36),Z744,Z744⟩,⟨Z1732,(R (R (R Z6806 u21 21) u68 68) u85 85),Z1732,Z1732⟩,⟨(R u56 Z2766 56),Z7366,(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z3651⟩,⟨⟨Z989,(R Z5966 u68 68),Z989,Z989⟩,⟨(R u121 Z2106 121),Z6891,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2941 121),(R (R Z7572 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4692,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1331 u10 10),(R (R (R Z6417 u21 21) u85 85) u104 104),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2418,(R Z7060 u104 104),Z2418,Z2418⟩,⟨(R Z3208 u94 94),Z7685,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z5150 u36 36) u48 48),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1513,Z6712,Z1513,Z1513⟩,⟨Z2626,Z7163,Z2626,Z2626⟩,⟨Z3403,(R Z7808 u104 104),Z3403,Z3403⟩⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u48 48),Z5596,(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,⟨Z1812,(R Z6825 u68 68),Z1812,Z1812⟩,⟨(R u56 Z2813 56),Z7393,(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3743⟩,⟨⟨Z1033,Z6038,Z1033,Z1033⟩,⟨(R u74 Z2162 74),(R (R Z6946 u21 21) u85 85),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2973 121),(R (R (R Z7589 u21 21) u85 85) u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R Z4152 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4364,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1142 u85 85) u94 94),Z6105,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R Z6970 u21 21) u85 85),(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,⟨(R u44 Z3069 44),(R (R Z7618 u21 21) u85 85),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z324 u8 8),(R Z5005 u48 48),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1391 91),Z6480,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2529 121),(R (R Z7101 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3265,Z7739,Z3265,Z3265⟩⟩,⟨⟨Z666,Z5371,Z666,Z666⟩,⟨(R u91 Z1585 91),(R Z6745 u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2677,(R (R Z7326 u21 21) u85 85),Z2677,Z2677⟩,⟨Z3550,Z7845,Z3550,Z3550⟩⟩,⟨⟨Z914,(R Z5736 u48 48),Z914,Z914⟩,⟨(R u101 Z1897 101),(R Z6851 u68 68),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u56 Z2868 56),(R Z7512 u94 94),(R u56 Z2868 56),(R u56 Z2868 56)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4516 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1197 u85 85),(R (R Z6242 u21 21) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2348,Z7000,Z2348,Z2348⟩,⟨(R u121 Z3132 121),Z7643,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5067,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1423 91),Z6580,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2571,(R Z7125 u94 94),Z2571,Z2571⟩,⟨Z3303,Z7764,Z3303,Z3303⟩⟩,⟨⟨(R u74 Z704 74),Z5431,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R (R Z6793 u21 21) u68 68) u85 85),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u37 Z2714 37),(R Z7351 u94 94),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3619⟩,⟨⟨Z936,(R Z5817 u48 48),Z936,Z936⟩,⟨(R u37 Z1974 37),(R Z6875 u68 68),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2916 57),Z7552,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4580 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u72 Z1244 72),Z6368,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R Z2379 u102 102),Z7025,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3180,(R Z7663 u104 104),Z3180,Z3180⟩⟩,⟨⟨(R u74 Z504 74),Z5125,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1501,Z6662,Z1501,Z1501⟩,⟨Z2590,Z7144,Z2590,Z2590⟩,⟨Z3359,Z7788,Z3359,Z3359⟩⟩,⟨⟨Z765,(R Z5470 u36 36),Z765,Z765⟩,⟨Z1752,(R (R (R (R Z6810 u21 21) u68 68) u85 85) u104 104),Z1752,Z1752⟩,⟨Z2786,(R Z7372 u104 104),Z2786,Z2786⟩,Z3670⟩,⟨⟨Z1001,(R Z5984 u68 68),Z1001,Z1001⟩,⟨(R u44 Z2118 44),Z6896,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2945 121),(R (R Z7576 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4064⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4724,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u74 Z1353 74),(R (R Z6426 u21 21) u85 85),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2427,Z7067,Z2427,Z2427⟩,⟨Z3219,(R Z7695 u94 94),Z3219,Z3219⟩⟩,⟨⟨(R u91 Z558 91),(R Z5158 u48 48),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1517,(R (R Z6720 u68 68) u94 94),Z1517,Z1517⟩,⟨Z2639,Z7170,Z2639,Z2639⟩,⟨Z3467,(R Z7812 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u65 Z859 65),(R Z5612 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1817,(R (R Z6830 u68 68) u94 94),Z1817,Z1817⟩,⟨Z2845,(R (R Z7491 u21 21) u85 85),Z2845,Z2845⟩,Z3749⟩,⟨⟨(R Z1039 u68 68),(R (R Z6050 u21 21) u85 85),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u44 Z2175 44),(R Z6951 u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2977 121),(R (R Z7594 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4396 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1148,(R (R Z6118 u21 21) u85 85),Z1148,Z1148⟩,⟨(R u37 Z2291 37),Z6980,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3093,(R (R Z7623 u21 21) u85 85),Z3093,Z3093⟩⟩,⟨⟨(R u72 Z335 72),Z5027,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u27 Z1395 27),(R Z6499 u94 94),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2547,(R (R Z7105 u21 21) u85 85),Z2547,Z2547⟩,⟨(R u56 Z3273 56),(R Z7745 u104 104),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z671,(R Z5376 u36 36),Z671,Z671⟩,⟨(R u91 Z1592 91),(R (R (R Z6766 u21 21) u68 68) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2687,(R (R Z7330 u21 21) u85 85),Z2687,Z2687⟩,⟨Z3570,Z7850,Z3570,Z3570⟩⟩,⟨⟨Z922,Z5752,Z922,Z922⟩,⟨(R u101 Z1902 101),(R (R Z6857 u68 68) u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2872 56),Z7525,(R u56 Z2872 56),(R u56 Z2872 56)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4532,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u56 Z1214 56),Z6260,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2354 u38 38),Z7006,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3142 121),Z7648,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u74 Z486 74),(R Z5081 u48 48),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1427 91),Z6592,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2578,Z7131,Z2578,Z2578⟩,⟨(R Z3312 u120 120),Z7768,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z724,Z5441,Z724,Z724⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z6797 u68 68),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u101 Z2734 101),Z7357,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3635⟩,⟨⟨(R u91 Z967 91),(R Z5851 u48 48),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1998 101),(R Z6879 u68 68),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2932 121),Z7559,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4621 u48 48),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6382,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2395,Z7031,Z2395,Z2395⟩,⟨Z3192,Z7674,Z3192,Z3192⟩⟩,⟨⟨(R u74 Z509 74),(R Z5138 u36 36),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1505,Z6670,Z1505,Z1505⟩,⟨Z2594,(R Z7149 u104 104),Z2594,Z2594⟩,⟨Z3376,Z7793,Z3376,Z3376⟩⟩,⟨⟨(R Z771 u80 80),(R Z5492 u48 48),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1763 u102 102),(R (R (R Z6815 u21 21) u68 68) u85 85),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z7376 u104 104),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3692⟩,⟨⟨Z1008,(R (R Z5999 u68 68) u104 104),Z1008,Z1008⟩,⟨(R u44 Z2129 44),(R (R Z6919 u21 21) u85 85),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u57 Z2949 57),(R (R (R (R Z7580 u21 21) u85 85) u94 94) u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4128⟩⟩,⟨⟨⟨Z247,(R Z4914 u48 48),Z247,Z247⟩,⟨(R u91 Z1378 91),(R (R Z6438 u21 21) u85 85),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2434,Z7085,Z2434,Z2434⟩,⟨Z3240,(R Z7703 u94 94),Z3240,Z3240⟩⟩,⟨⟨(R u16 Z582 16),(R Z5177 u48 48),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1524,(R Z6728 u68 68),Z1524,Z1524⟩,⟨Z2646,(R Z7309 u94 94),Z2646,Z2646⟩,⟨Z3472,(R Z7817 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z883,(R Z5656 u48 48),Z883,Z883⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z6836 u68 68) u94 94),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R Z2855 u120 120),(R (R Z7496 u21 21) u85 85),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3754⟩,⟨⟨Z1106,Z6068,Z1106,Z1106⟩,⟨Z2211,Z6957,Z2211,Z2211⟩,⟨(R u121 Z2981 121),(R (R Z7599 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4272⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31120 ok31120)
