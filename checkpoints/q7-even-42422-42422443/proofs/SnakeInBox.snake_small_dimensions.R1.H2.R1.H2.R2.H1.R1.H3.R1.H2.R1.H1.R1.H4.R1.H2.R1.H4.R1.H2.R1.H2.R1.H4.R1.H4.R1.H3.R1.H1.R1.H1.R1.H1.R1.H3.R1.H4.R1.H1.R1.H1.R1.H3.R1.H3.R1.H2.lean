import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s41875 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260685) (lf 1153051255569743952) (lf 57349)) (node (lf 1062952877965025420) (lf 1035944475614822484) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695939) (lf 131955624050772) (lf 1695939) (lf 1695939)) (node (lf 8255283307) (lf 8781343810401557757964) (lf 8255283307) (lf 8255283307))) (node (node (lf 11611119757) (lf 3342663) (lf 11611119757) (lf 11611119757)) (node (lf 1564823) (lf 7896071238244798824472) (lf 1564823) (lf 1564823)) (node (lf 103367511432038389123694614) (lf 693631311851765772) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507192107241) (lf 108861986488346) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101165338640520) (lf 3219847) (lf 101165338640520) (lf 101165338640520)) (node (lf 95509714830349899919622172) (lf 1026930676673052700) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9298167940976811278492) (lf 891816088298897468) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 113643749955258445950943288) (lf 108864805060676) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15235080355) (lf 878300894926897196) (lf 15235080355) (lf 15235080355)) (node (lf 141300197695665) (lf 7084360466799689891884) (lf 141300197695665) (lf 141300197695665)) (node (lf 9003074085041039229124) (lf 8707556831907562078216) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 115457138711704186634616894) (lf 8560172059089269456956) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1597575) (lf 3408169) (lf 1597575) (lf 1597575)) (node (lf 35737416605737) (lf 139653010710654) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376005711) (lf 1026943874570682452) (lf 6376005711) (lf 6376005711)) (node (lf 68726792478765) (lf 792710505600253964) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1237139) (lf 3490139) (lf 1237139) (lf 1237139)) (node (lf 8120639513) (lf 1035951069798907928) (lf 8120639513) (lf 8120639513)) (node (lf 189124053745688) (lf 1044912087350706188) (lf 189124053745688) (lf 189124053745688)) (node (lf 811091) (lf 8560136011600552755226) (lf 811091) (lf 811091))) (node (node (lf 1286173) (lf 878296495538143256) (lf 1286173) (lf 1286173)) (node (lf 139101174472877) (lf 1008900885134540830) (lf 139101174472877) (lf 139101174472877)) (node (lf 123710025097375) (lf 135802974240838) (lf 123710025097375) (lf 123710025097375)) (node (lf 16980599019) (lf 14898937936) (lf 16980599019) (lf 16980599019))) (node (node (lf 1384489) (lf 878307492130979886) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 1008922876306948140) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 8707655911099364409352) (lf 131407277777095) (lf 131407277777095)) (node (lf 2105473) (lf 8191246189211708604484) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1543577607) (lf 3391797) (lf 1543577607) (lf 1543577607)) (node (lf 132504104607917) (lf 7084252369413516525592) (lf 132504104607917) (lf 132504104607917)) (node (lf 2752593) (lf 139654084690046) (lf 2752593) (lf 2752593)) (node (lf 139104127590605) (lf 8781532961585907662860) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14295441541) (lf 3539301) (lf 14295441541) (lf 14295441541)) (node (lf 8254873627) (lf 6641602571436743295004) (lf 8254873627) (lf 8254873627)) (node (lf 14832853147) (lf 12013928496) (lf 14832853147) (lf 14832853147)) (node (lf 9224480056518695862450) (lf 999883785980477466) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121508719730843) (lf 954870333855924252) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523358271) (lf 1008900885805629480) (lf 8523358271) (lf 8523358271)) (node (lf 140752589668572) (lf 130853897093200) (lf 140752589668572) (lf 140752589668572)) (node (lf 68726792364093) (lf 140753058660456) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 828759099802173576) (lf 1135014320561684532) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12027664488512300269574) (lf 9297996781644673400884) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621361843598311524) (lf 8117459179931387346952) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 141304358904033) (lf 8707863109667572662340) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1188972292462395396) (lf 3375425) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1387172460663054386) (lf 6862963498122637312024) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 121510330785989) (lf 9127780360) (lf 121510330785989) (lf 121510330785989)) (node (lf 140203907735787) (lf 8560280119092047478796) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268893319) (lf 3342703) (lf 10268893319) (lf 10268893319)) (node (lf 33539064504349) (lf 9297969746852769595420) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890978005) (lf 16577708126) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980549845) (lf 11811815472) (lf 16980549845) (lf 16980549845))) (node (node (lf 14966579355) (lf 1144021518340046878) (lf 14966579355) (lf 14966579355)) (node (lf 17114325151) (lf 7896161319033439420456) (lf 17114325151) (lf 17114325151)) (node (lf 59930162520133) (lf 7305541231908302716936) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304224522429) (lf 8707755012281399296048) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 4094009357) (lf 131954280783936) (lf 4094009357) (lf 4094009357)) (node (lf 110514207752328) (lf 131954818678848) (lf 110514207752328) (lf 110514207752328)) (node (lf 136904835899593) (lf 8707908112678497615880) (lf 136904835899593) (lf 136904835899593)) (node (lf 9482770506746634698944) (lf 8707908146763358076998) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 155655) (lf 3195163) (lf 8781713149551467921500) (lf 155655)) (node (lf 7449485359) (lf 123159665205334) (lf 7449485359) (lf 7449485359)) (node (lf 1925315) (lf 136354475868280) (lf 1925315) (lf 1925315)) (node (lf 909419) (lf 107761535320076) (lf 909419) (lf 909419))) (node (node (lf 1433735) (lf 3260747) (lf 1433735) (lf 1433735)) (node (lf 2023575) (lf 123158725328920) (lf 2023575) (lf 2023575)) (node (lf 1108007568553951430) (lf 12013633548) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 132507192074417) (lf 127553684439066) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 50031738724379) (lf 3441021) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557187741) (lf 1008923974744850460) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825364451415) (lf 1112497972765573188) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445854497302812360888) (lf 127556503011396) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6912548903) (lf 954870334929666092) (lf 6912548903) (lf 6912548903)) (node (lf 1153027620231151792) (lf 1008908582655574060) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1099008066820260036) (lf 107761266884616) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 141304358985919) (lf 8117459208518689669180) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 873787397950718084) (lf 3195179) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1369129474381430824) (lf 1135032463510175844) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 7449862223) (lf 1135039061720793172) (lf 7449862223) (lf 7449862223)) (node (lf 1639378441399517228) (lf 8781442889593360089100) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 14161207443) (lf 3277149) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 1144037460855996440) (lf 16711622837) (lf 16711622837)) (node (lf 6241869907) (lf 1153019920293822476) (lf 6241869907) (lf 6241869907)) (node (lf 2007267) (lf 882790194729222170) (lf 2007267) (lf 2007267))) (node (node (lf 33537051025421) (lf 123155503407128) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100905971869) (lf 1080980469405351966) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202699612319) (lf 1062958375723958342) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114816731) (lf 17180917840) (lf 17114816731) (lf 17114816731))) (node (node (lf 31339370061833) (lf 1035935128356700206) (lf 31339370061833) (lf 31339370061833)) (node (lf 1459221259480481796) (lf 1026943871886327852) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131407143526567) (lf 8117414143935113560072) (lf 131407143526567) (lf 131407143526567)) (node (lf 70926889590849) (lf 9445624786226239815748) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 4765048839) (lf 4765048839)) (node (lf 16174686377) (lf 1080949682676662296) (lf 16174686377) (lf 16174686377)) (node (lf 14698586323) (lf 1080990369707769956) (lf 14698586323) (lf 14698586323)) (node (lf 8855504637150434525356) (lf 8191246158425383026700) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 810733705035399300) (lf 3457383) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 855787295844221082) (lf 7822194192156302082076) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14698569883) (lf 13153894451) (lf 14698569883) (lf 14698569883)) (node (lf 8121131061) (lf 1153006175592775706) (lf 8121131061) (lf 8121131061))) (node (node (lf 121508719730829) (lf 131954482839580) (lf 121508719730829) (lf 121508719730829)) (node (lf 4228243487) (lf 7084387486198430908456) (lf 4228243487) (lf 4228243487)) (node (lf 7181475939) (lf 140754065293392) (lf 7181475939) (lf 7181475939)) (node (lf 114852565098911132447113276) (lf 7231970450385677025328) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3959808045) (lf 1026927929907249210) (lf 3959808045) (lf 3959808045)) (node (lf 127007083520135) (lf 131956429193268) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835916005) (lf 990866690986868744) (lf 136904835916005) (lf 136904835916005)) (node (lf 141304224751841) (lf 990900775847329862) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 110511187370119) (lf 3547567) (lf 110511187370119) (lf 110511187370119)) (node (lf 1098981675520925874) (lf 1008900884731887640) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14832804037) (lf 882803942382665736) (lf 14832804037) (lf 14832804037)) (node (lf 140203907735759) (lf 8560289126291302236172) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671546503) (lf 3424627) (lf 10671546503) (lf 10671546503)) (node (lf 68723570860061) (lf 1008908581581832220) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766813) (lf 16577790056) (lf 139103053766813) (lf 139103053766813)) (node (lf 16443416757) (lf 129754184122416) (lf 16443416757) (lf 16443416757))) (node (node (lf 2080612377) (lf 878307491728326696) (lf 2080612377) (lf 2080612377)) (node (lf 70922862567473) (lf 1080981569588084776) (lf 70922862567473) (lf 70922862567473)) (node (lf 107598678076773038304280644) (lf 8559919828922833928200) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 139104127525053) (lf 1044931877553176624) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 59927477755949) (lf 1144021520621748288) (lf 59927477755949) (lf 59927477755949)) (node (lf 127556839309448) (lf 1008923977160769600) (lf 127556839309448) (lf 127556839309448)) (node (lf 136905372803241) (lf 9445795890026731372552) (lf 136905372803241) (lf 136905372803241)) (node (lf 3318163) (lf 999920069864292432) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3490079) (lf 9445804950002544263272) (lf 548883)) (node (lf 16040468655) (lf 1135024766928781398) (lf 16040468655) (lf 16040468655)) (node (lf 15906480325) (lf 131956697792612) (lf 15906480325) (lf 15906480325)) (node (lf 15906726115) (lf 122055186694156) (lf 15906726115) (lf 15906726115))) (node (node (lf 1695919) (lf 3211601) (lf 1695919) (lf 1695919)) (node (lf 3825639465) (lf 1080980469002698776) (lf 3825639465) (lf 3825639465)) (node (lf 9076798001593970114710) (lf 891811141905858572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419347121) (lf 7231916395095520575514) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10404369013426366930962) (lf 3383707) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139100906021045) (lf 1117015863360159772) (lf 139100906021045) (lf 139100906021045)) (node (lf 12913288357382577569822) (lf 999906881429028932) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 2056315) (lf 13288210502) (lf 2056315) (lf 2056315))) (node (node (lf 11342766215) (lf 1026927928967725100) (lf 11342766215) (lf 11342766215)) (node (lf 565315) (lf 1008911881190506540) (lf 565315) (lf 565315)) (node (lf 61029942616135) (lf 122054918258696) (lf 61029942616135) (lf 61029942616135)) (node (lf 140204578824415) (lf 8781541995173441486908) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 4630618117) (lf 4630618117)) (node (lf 106114751783081) (lf 1135033563021803622) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040845519) (lf 1080990368768245846) (lf 16040845519) (lf 16040845519)) (node (lf 132507057873069) (lf 8560136003903971360780) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14295441555) (lf 3211615) (lf 14295441555) (lf 14295441555)) (node (lf 12416524441) (lf 1008893188418813980) (lf 12416524441) (lf 12416524441)) (node (lf 8255168603) (lf 891811142845382682) (lf 8255168603) (lf 8255168603)) (node (lf 2023651) (lf 9445615755937240875034) (lf 2023651) (lf 2023651))) (node (node (lf 6241361933) (lf 131954482806808) (lf 6241361933) (lf 6241361933)) (node (lf 9298023808194401697948) (lf 1117015863494377502) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8265145767599913156766) (lf 135804450734160) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9372081034554964132026) (lf 130856648556636) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10920940896786848227366) (lf 1144021519413788718) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 125908377215173) (lf 1135030262943416364) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076843046387410583718) (lf 7305793433487435923464) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 1729453183732744256) (lf 1071964470836330564) (lf 1729453183732744256) (lf 1729453183732744256)))) (node (node (node (lf 13355786375) (lf 3522871) (lf 13355786375) (lf 13355786375)) (node (lf 483379) (lf 1080950782188306456) (lf 483379) (lf 483379)) (node (lf 8043744303020015894674) (lf 1135043461646352504) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1957999) (lf 9445624755439914237964) (lf 1957999) (lf 1957999))) (node (node (lf 954862087519223940) (lf 3195245) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1126003273486450842) (lf 9150359765465805717532) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 51133398294557) (lf 16577511494) (lf 51133398294557) (lf 51133398294557)) (node (lf 7852564565) (lf 8781641055673546145818) (lf 7852564565) (lf 7852564565))) (node (node (lf 4228112411) (lf 878296495940796446) (lf 4228112411) (lf 4228112411)) (node (lf 12953575599) (lf 1080969474959999016) (lf 12953575599) (lf 12953575599)) (node (lf 15772459235) (lf 1112516666208354398) (lf 15772459235) (lf 15772459235)) (node (lf 139105067180253) (lf 7305793455477668479024) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1342130966160048162) (lf 1135014320964337722) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 8486430125394151096454) (lf 1080969476167958586) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404873) (lf 1152996279988125704) (lf 132506789404873) (lf 132506789404873)) (node (lf 141304224555201) (lf 1071965570347958342) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 110512261243017) (lf 3260741) (lf 110512261243017) (lf 110512261243017)) (node (lf 1564857) (lf 7822203197156533583896) (lf 1564857) (lf 1564857)) (node (lf 1761367) (lf 135798813491208) (lf 1761367) (lf 1761367)) (node (lf 140203773485231) (lf 8707908114877520871436) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1253401) (lf 3252619) (lf 1253401) (lf 1253401)) (node (lf 35738221912093) (lf 7896071240443822080028) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709890863261) (lf 15973376110) (lf 123709890863261) (lf 123709890863261)) (node (lf 974951) (lf 108864268189756) (lf 974951) (lf 974951))) (node (node (lf 1297071879068287000) (lf 123158389915688) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 8657575985) (lf 1080989266169593896) (lf 8657575985) (lf 8657575985)) (node (lf 13134604257418583777348) (lf 84671522357256) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 9445872513899808129212) (lf 8707854091473201627184) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 130304812916909) (lf 15034024131) (lf 130304812916909) (lf 130304812916909)) (node (lf 745539) (lf 1117015865776078912) (lf 745539) (lf 745539)) (node (lf 9150666052579048063144) (lf 6936669403027247153164) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3211529) (lf 1153042459476590672) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3277089) (lf 1335429) (lf 1335429)) (node (lf 1450033) (lf 16107962435) (lf 1450033) (lf 1450033)) (node (lf 15906480269) (lf 136355549610104) (lf 15906480269) (lf 15906480269)) (node (lf 1126030764565946594) (lf 140746884644876) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1450121) (lf 3342673) (lf 1450121) (lf 1450121)) (node (lf 4362543129) (lf 1080981568514342936) (lf 4362543129) (lf 4362543129)) (node (lf 8120868889) (lf 1112510063635562508) (lf 8120868889) (lf 8120868889)) (node (lf 1153054011731837104) (lf 8707655920994969059354) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 981871590655615122) (lf 3211649) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115557138605) (lf 1117024659453181980) (lf 106115557138605) (lf 106115557138605)) (node (lf 123710025195679) (lf 1071964475467087940) (lf 123710025195679) (lf 123710025195679)) (node (lf 8523833451) (lf 129755660517446) (lf 8523833451) (lf 8523833451))) (node (node (lf 11745419399) (lf 1116999921515298860) (lf 11745419399) (lf 11745419399)) (node (lf 1614019) (lf 9371810775139363586092) (lf 1614019) (lf 1614019)) (node (lf 108203214755541699262988326) (lf 140746616209416) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 9445881521099734106302) (lf 8781641074365243818044) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1155205) (lf 3244337) (lf 1155205) (lf 1155205)) (node (lf 132504104607919) (lf 139654084452478) (lf 132504104607919) (lf 132504104607919)) (node (lf 22549241934) (lf 1135032465456332900) (lf 22549241934) (lf 22549241934)) (node (lf 139104396091621) (lf 8117450174931155845132) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10537345157) (lf 3514795) (lf 10537345157) (lf 10537345157)) (node (lf 4228358203) (lf 900812294920142876) (lf 4228358203) (lf 4228358203)) (node (lf 104576584825608357357961242) (lf 135800021450778) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056371) (lf 8560181047596826542106) (lf 2056371) (lf 2056371))) (node (node (lf 12684861595) (lf 878294296783290396) (lf 12684861595) (lf 12684861595)) (node (lf 1564735) (lf 1144046257351671838) (lf 1564735) (lf 1564735)) (node (lf 9371950412022486253726) (lf 129749620490291) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889492573) (lf 130856782774366) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 128104447402121) (lf 123158390014004) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670172895966150788) (lf 1026930677881012270) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755045) (lf 8707745983091911983112) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304359002305) (lf 8707854102468317904964) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13355901063) (lf 3178813) (lf 13355901063) (lf 13355901063)) (node (lf 1466531) (lf 7895963151853741735960) (lf 1466531) (lf 1466531)) (node (lf 51132995625029) (lf 1112466082901360648) (lf 51132995625029) (lf 51132995625029)) (node (lf 13503516619794991923246) (lf 1062926485121794060) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5838675991) (lf 3342701) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026797) (lf 1008901984511967260) (lf 35738222026797) (lf 35738222026797)) (node (lf 1567303803656110108) (lf 2023504) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 16712114405) (lf 8781713113267584204826) (lf 16712114405) (lf 16712114405))) (node (node (lf 52228882915351) (lf 109964250300446) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325087) (lf 1035937876733116456) (lf 12819325087) (lf 12819325087)) (node (lf 15772442787) (lf 5682227753418909384712) (lf 15772442787) (lf 15772442787)) (node (lf 141304224719069) (lf 8707746005082144538672) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1417261) (lf 963877535526600768) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 1135030263882940474) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608430249) (lf 9445723832432693313544) (lf 128108608430249) (lf 128108608430249)) (node (lf 141303419248833) (lf 8781641079862801956934) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 147337511018500) (lf 3211591) (lf 147337511018500) (lf 147337511018500)) (node (lf 1564851) (lf 1008905282778464280) (lf 1564851) (lf 1564851)) (node (lf 6376054807) (lf 1112518859460280328) (lf 6376054807) (lf 6376054807)) (node (lf 8855513644349823500462) (lf 9445804899425009385484) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 204809) (lf 3449251) (lf 204809) (lf 204809)) (node (lf 68723570810925) (lf 9150449837458353291292) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053717661) (lf 1112497971423395888) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023655) (lf 127555966140476) (lf 2023655) (lf 2023655))) (node (node (lf 158333969596440) (lf 1116999921246863400) (lf 158333969596440) (lf 158333969596440)) (node (lf 141300197744817) (lf 7084333445201925619756) (lf 141300197744817) (lf 141300197744817)) (node (lf 134706081112293) (lf 7305604282303086018568) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023824991) (lf 8781650074967428808752) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 129754989985965) (lf 136352865214584) (lf 129754989985965) (lf 129754989985965)) (node (lf 1695949) (lf 1117024661869101120) (lf 1695949) (lf 1695949)) (node (lf 9150666052578913616040) (lf 8117261023746805940236) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3326217) (lf 1153043558988234832) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3293453) (lf 1153052355081388112) (lf 155653)) (node (lf 1433647) (lf 131955624009812) (lf 1433647) (lf 1433647)) (node (lf 1794255) (lf 123159665246294) (lf 1794255) (lf 1794255)) (node (lf 893035) (lf 9445426597056309575692) (lf 893035) (lf 893035))) (node (node (lf 13758734477) (lf 3162443) (lf 13758734477) (lf 13758734477)) (node (lf 2023615) (lf 1008911879848329240) (lf 2023615) (lf 2023615)) (node (lf 122609976631495) (lf 806229005090111500) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303419363565) (lf 10335420442) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1269787) (lf 3375485) (lf 1269787) (lf 1269787)) (node (lf 95509714830349899516968988) (lf 131954818383900) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9298154428528259072156) (lf 990895284127760444) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141303956283625) (lf 13153992772) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 124256760676515) (lf 878304193461829676) (lf 124256760676515) (lf 124256760676515)) (node (lf 869299194305118384) (lf 1008905284120641580) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1099008067021611234) (lf 8781343808202534502408) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 115457101795695841518534718) (lf 8707746011679214305340) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335443) (lf 3457321) (lf 1335443) (lf 1335443)) (node (lf 11215908654132681343016) (lf 1035953271707844708) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 7449747535) (lf 1117015867118256212) (lf 7449747535) (lf 7449747535)) (node (lf 68726792429613) (lf 8117360102938608271372) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1269907) (lf 3178845) (lf 1269907) (lf 1269907)) (node (lf 12953526453) (lf 131956428963864) (lf 12953526453) (lf 12953526453)) (node (lf 189124053729304) (lf 1112516660705427468) (lf 189124053729304) (lf 189124053729304)) (node (lf 111830139851395718072385586) (lf 8707709964190497603610) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1946378253) (lf 878300893584719896) (lf 1946378253) (lf 1946378253)) (node (lf 139101174472861) (lf 7896071241543333707806) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202833862815) (lf 999907980940656710) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980599003) (lf 15570108496) (lf 16980599003) (lf 16980599003))) (node (node (lf 26940786663433) (lf 109964250431534) (lf 26940786663433) (lf 26940786663433)) (node (lf 55531042021381) (lf 9150539918246993887276) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407277777063) (lf 8781442887394336833544) (lf 131407277777063) (lf 131407277777063)) (node (lf 70927023841401) (lf 8560181070686570725444) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 2617319431) (lf 3424565) (lf 2617319431) (lf 2617319431)) (node (lf 16174686381) (lf 900805697581842456) (lf 16174686381) (lf 16174686381)) (node (lf 5839167571) (lf 1135043460572610680) (lf 5839167571) (lf 5839167571)) (node (lf 139104127590573) (lf 9445615748240659480588) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295670937) (lf 3359079) (lf 14295670937) (lf 14295670937)) (node (lf 94905178124558541550665754) (lf 6862963500321660567580) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070931) (lf 16577331248) (lf 14967070931) (lf 14967070931)) (node (lf 8389599349) (lf 1044919782925271066) (lf 8389599349) (lf 8389599349))) (node (node (lf 12684861581) (lf 963877533110681628) (lf 12684861581) (lf 12684861581)) (node (lf 4228341807) (lf 1080958479843557416) (lf 4228341807) (lf 4228341807)) (node (lf 17181712606) (lf 130849870561360) (lf 17181712606) (lf 17181712606)) (node (lf 114852675792889672658419804) (lf 130857722298476) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1044936280432255142) (lf 878307492936286266) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 12027736546106338197510) (lf 1008911881727377460) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621353597059760168) (lf 8191246156226359771144) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 141304358904001) (lf 8781650085962545086532) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1188972293469052934) (lf 3408193) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 12685090997) (lf 7084324427007554584600) (lf 12685090997) (lf 12685090997)) (node (lf 14832804051) (lf 16577003528) (lf 14832804051) (lf 14832804051)) (node (lf 132507192090799) (lf 8707854071681992327180) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14429659287) (lf 3482023) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860085) (lf 7084387479601361141788) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890977949) (lf 15570108467) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980549813) (lf 120958090969136) (lf 16980549813) (lf 16980549813))) (node (node (lf 14966579351) (lf 878296496611885096) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 1008922876038512680) (lf 1581121) (lf 1581121)) (node (lf 64328745951333) (lf 630578719991365640) (lf 64328745951333) (lf 64328745951333)) (node (lf 139104664527069) (lf 8781541988576371720240) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7315365933) (lf 131954483134528) (lf 7315365933) (lf 7315365933)) (node (lf 1044945627757707400) (lf 7896161332227578953792) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835899561) (lf 8781695088973470040072) (lf 136904835899561) (lf 136904835899561)) (node (lf 9482770504547611443392) (lf 8781713137456840015942) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 286727) (lf 3277083) (lf 8707908159957497610334) (lf 286727)) (node (lf 11142328850567662002214) (lf 1035945575126450262) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1925339) (lf 138553499123836) (lf 1925339) (lf 1925339)) (node (lf 876643) (lf 108861046964236) (lf 876643) (lf 876643))) (node (node (lf 1695879) (lf 3293515) (lf 1695879) (lf 1695879)) (node (lf 9076653869361316282518) (lf 131954818351128) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1108007568553951382) (lf 9396215820) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303419363505) (lf 129752707727386) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10404224882845128286226) (lf 3473789) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 139101174472891) (lf 1026943870812586012) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825364418591) (lf 107764152664132) (lf 69825364418591) (lf 69825364418591)) (node (lf 1153058410315284664) (lf 129755526299716) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6912598055) (lf 963877534184423468) (lf 6912598055) (lf 6912598055)) (node (lf 1153027620231119024) (lf 1080966176693501996) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1099008067021611204) (lf 108860778528776) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 141304358887647) (lf 8191246184813662093372) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1089541) (lf 3260715) (lf 1089541) (lf 1089541)) (node (lf 1369129474381414440) (lf 1144039662764933220) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14966972615) (lf 1144046260975550548) (lf 14966972615) (lf 14966972615)) (node (lf 13429788191944845590572) (lf 7231970430594467725324) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14161240211) (lf 3293533) (lf 14161240211) (lf 14161240211)) (node (lf 12953526441) (lf 1117024659184746520) (lf 12953526441) (lf 12953526441)) (node (lf 8255152219) (lf 12013748250) (lf 8255152219) (lf 8255152219)) (node (lf 2007251) (lf 8117450182627737239578) (lf 2007251) (lf 2007251))) (node (node (lf 51129237069837) (lf 123158389784600) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100905906333) (lf 9150539910550412492830) (lf 139100905906333) (lf 139100905906333)) (node (lf 140202699579551) (lf 1153030368271532102) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114816699) (lf 122060555403356) (lf 17114816699) (lf 17114816699))) (node (node (lf 57728186064937) (lf 131954482987054) (lf 57728186064937) (lf 57728186064937)) (node (lf 11953940565910645915652) (lf 1035951071141085228) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143297191) (lf 8191201120230085984264) (lf 131407143297191) (lf 131407143297191)) (node (lf 1729453183866994808) (lf 999906875724660804) (lf 1729453183866994808) (lf 1729453183866994808)))) (node (node (node (lf 1122439) (lf 3408183) (lf 1122439) (lf 1122439)) (node (lf 16174817457) (lf 7822131139562495524888) (lf 16174817457) (lf 16174817457)) (node (lf 14698602707) (lf 1117024664285020260) (lf 14698602707) (lf 14698602707)) (node (lf 9298240007368015970476) (lf 8560181039900245147660) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954848893111255172) (lf 3539303) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1126004373065261234) (lf 7895981168451274506268) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16846119067) (lf 13154803780) (lf 16846119067) (lf 16846119067)) (node (lf 8389566565) (lf 8191345245313766752282) (lf 8389566565) (lf 8389566565))) (node (node (lf 990895282651873420) (lf 1116999920441557020) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341871) (lf 1080966176425066536) (lf 8523341871) (lf 8523341871)) (node (lf 6778806307) (lf 999920075568562268) (lf 6778806307) (lf 6778806307)) (node (lf 141304224768237) (lf 8117414165925346115632) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 7181033517) (lf 1035935129162006586) (lf 7181033517) (lf 7181033517)) (node (lf 127008023044231) (lf 1135030263480287284) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108608659657) (lf 999873890375827464) (lf 128108608659657) (lf 128108608659657)) (node (lf 141304224751809) (lf 999907975236288582) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 11342651529) (lf 3178821) (lf 11342651529) (lf 11342651529)) (node (lf 516153) (lf 1080958478769815576) (lf 516153) (lf 516153)) (node (lf 16443482325) (lf 1112496869227397128) (lf 16443482325) (lf 16443482325)) (node (lf 140203907735727) (lf 8707863078881247084556) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429708439) (lf 3473779) (lf 14429708439) (lf 14429708439)) (node (lf 35738221977645) (lf 1080966175619760156) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709890928845) (lf 15838576691) (lf 123709890928845) (lf 123709890928845)) (node (lf 9298276040562678857908) (lf 130853695766576) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 4362330141) (lf 109964250382376) (lf 4362330141) (lf 4362330141)) (node (lf 8657575997) (lf 9150548923247225389096) (lf 8657575997) (lf 8657575997)) (node (lf 13134604257418583777378) (lf 8707493781512778776584) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 9445872513900345131228) (lf 1062946276331094064) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 59926672416781) (lf 116561655914580) (lf 59926672416781) (lf 59926672416781)) (node (lf 647235) (lf 1080981571198697536) (lf 647235) (lf 647235)) (node (lf 132506789159081) (lf 9445804897225986129928) (lf 132506789159081) (lf 132506789159081)) (node (lf 3547567) (lf 1044956066809086032) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3178785) (lf 548899) (lf 548899)) (node (lf 16040452263) (lf 1144031966183538774) (lf 16040452263) (lf 16040452263)) (node (lf 13758931085) (lf 1117018065336205412) (lf 13758931085) (lf 13758931085)) (node (lf 16846266603) (lf 127552744914956) (lf 16846266603) (lf 16846266603))) (node (node (lf 113261375897734) (lf 3244369) (lf 113261375897734) (lf 113261375897734)) (node (lf 3825639449) (lf 9298113859841822457880) (lf 3825639449) (lf 3825639449)) (node (lf 8120885333) (lf 1112497969007476748) (lf 8120885333) (lf 8120885333)) (node (lf 141303419314353) (lf 7305703371390492999706) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 102815008792731) (lf 3408255) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399599773) (lf 1135030261869674524) (lf 103916399599773) (lf 103916399599773)) (node (lf 12913288357382309134366) (lf 1044942877702815812) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 8523849851) (lf 120959567364166) (lf 8523849851) (lf 8523849851))) (node (node (lf 15503532199) (lf 1035935128222482476) (lf 15503532199) (lf 15503532199)) (node (lf 581699) (lf 8486367059599694495788) (lf 581699) (lf 581699)) (node (lf 61029808365639) (lf 127552476479496) (lf 61029808365639) (lf 61029808365639)) (node (lf 140204578824383) (lf 9445624781828193304636) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9463472261) (lf 3440943) (lf 9463472261) (lf 9463472261)) (node (lf 11879702697) (lf 1144040762276560998) (lf 11879702697) (lf 11879702697)) (node (lf 1827023) (lf 9150621006130030886998) (lf 1827023) (lf 1827023)) (node (lf 139104127639781) (lf 8781496932788888633356) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 12147990675) (lf 3244383) (lf 12147990675) (lf 12147990675)) (node (lf 16711622825) (lf 1080950782456741916) (lf 16711622825) (lf 16711622825)) (node (lf 6376087579) (lf 1112497969947000858) (lf 6376087579) (lf 6376087579)) (node (lf 2023603) (lf 891797393983979546) (lf 2023603) (lf 2023603))) (node (node (lf 6241624093) (lf 1116999920173121560) (lf 6241624093) (lf 6241624093)) (node (lf 9298023808194401632412) (lf 1135030262003892254) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9371954918371161194654) (lf 122057803939920) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2072701) (lf 140752253354076) (lf 2072701) (lf 2072701))) (node (node (lf 10920940896786378440712) (lf 878304193998700596) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7822338331541218279556) (lf 1144037462198173740) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266164902) (lf 8117450172732132589576) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304359002361) (lf 1153029265336959044) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1237127) (lf 3359035) (lf 1237127) (lf 1237127)) (node (lf 417827) (lf 9150296712871999160344) (lf 417827) (lf 417827)) (node (lf 1744981) (lf 1144050660901109880) (lf 1744981) (lf 1744981)) (node (lf 69826438324271) (lf 990868890010124300) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 954862087519273092) (lf 3244397) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1126004372998078618) (lf 9297933718055750565916) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725718605853) (lf 655411) (lf 68725718605853) (lf 68725718605853)) (node (lf 7852564533) (lf 8707863086577828479002) (lf 7852564533) (lf 7852564533))) (node (node (lf 6375596059) (lf 878297595452440606) (lf 6375596059) (lf 6375596059)) (node (lf 12953575583) (lf 9298023796645367906344) (lf 12953575583) (lf 12953575583)) (node (lf 15369789603) (lf 1112519964743286878) (lf 15369789603) (lf 15369789603)) (node (lf 139105067180221) (lf 882802289357127728) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1342130966965370924) (lf 1144021520219095098) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 8486466154191170060422) (lf 9298023806540972556346) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404841) (lf 8191345235418162102280) (lf 132506789404841) (lf 132506789404841)) (node (lf 141303956250849) (lf 1153030364848586822) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 7379454317793297612932) (lf 3293509) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1515687) (lf 7895990173451506008088) (lf 1515687) (lf 1515687)) (node (lf 6376054867) (lf 990890333439754248) (lf 6376054867) (lf 6376054867)) (node (lf 140203773452463) (lf 8781695091172493295628) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1677910025) (lf 3375481) (lf 1677910025) (lf 1677910025)) (node (lf 68723839311917) (lf 1008911880116764700) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218653) (lf 17181335680) (lf 139103322218653) (lf 139103322218653)) (node (lf 974935) (lf 12617121852) (lf 974935) (lf 974935))) (node (node (lf 158331687895064) (lf 1026927928699289640) (lf 158331687895064) (lf 158331687895064)) (node (lf 96718788228421268288241712) (lf 1080990365681238056) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 130307766132963) (lf 6493947543058389352456) (lf 130307766132963) (lf 130307766132963)) (node (lf 9335178535360133824700) (lf 8781641067768174051376) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 130304007577741) (lf 125357748936804) (lf 130304007577741) (lf 130304007577741)) (node (lf 876611) (lf 1135030264285593664) (lf 876611) (lf 876611)) (node (lf 8855486620552901755048) (lf 7231817308207136849932) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3227913) (lf 1044957166320730192) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597573) (lf 3293473) (lf 1597573) (lf 1597573)) (node (lf 26941189365801) (lf 16107962563) (lf 26941189365801) (lf 26941189365801)) (node (lf 1062970472097415308) (lf 138554572865660) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1941613) (lf 6936768482219049484300) (lf 1941613) (lf 1941613))) (node (node (lf 11879424137) (lf 3359063) (lf 11879424137) (lf 11879424137)) (node (lf 8120705081) (lf 9298122867041077215256) (lf 8120705081) (lf 8120705081)) (node (lf 189124053745748) (lf 999897532962947084) (lf 189124053745748) (lf 189124053745748)) (node (lf 1153054011731804336) (lf 7231970438291049119770) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 981886983952629915) (lf 3309953) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115557138589) (lf 1135039057962696732) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202833862871) (lf 1112519962998456388) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523833435) (lf 130855172161606) (lf 8523833435) (lf 8523833435))) (node (node (lf 15503581351) (lf 1135014320024813612) (lf 15503581351) (lf 15503581351)) (node (lf 1630403) (lf 123158725492780) (lf 1630403) (lf 1630403)) (node (lf 108203214782563847118569510) (lf 7231916385199915925512) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 9445881521099733975230) (lf 8707863105269526151228) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221601413) (lf 3309873) (lf 13221601413) (lf 13221601413)) (node (lf 16174686383) (lf 1135043458626453624) (lf 16174686383) (lf 16174686383)) (node (lf 22549241934) (lf 131956832206950) (lf 22549241934) (lf 22549241934)) (node (lf 132507057823917) (lf 8191237151226128269324) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12147990681) (lf 3375461) (lf 12147990681) (lf 12147990681)) (node (lf 4094124059) (lf 1008898685977034780) (lf 4094124059) (lf 4094124059)) (node (lf 14967087323) (lf 990890334647713818) (lf 14967087323) (lf 14967087323)) (node (lf 1859795) (lf 8707755000186771390490) (lf 1859795) (lf 1859795))) (node (node (lf 14832345243) (lf 878297595318222876) (lf 14832345243) (lf 14832345243)) (node (lf 4362592315) (lf 6862963506918730334248) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490653) (lf 129754385449040) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889492541) (lf 140752387571806) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 101716705222793) (lf 1035935128759353396) (lf 101716705222793) (lf 101716705222793)) (node (lf 1630279) (lf 131956429144110) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 8781532959386884407304) (lf 57731273498665) (lf 57731273498665)) (node (lf 141304358969585) (lf 8781641078763290329156) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 13356032135) (lf 3277117) (lf 13356032135) (lf 13356032135)) (node (lf 1466515) (lf 1008898685708599320) (lf 1466515) (lf 1466515)) (node (lf 6241820741) (lf 806229004821676040) (lf 6241820741) (lf 6241820741)) (node (lf 13503584176538449985582) (lf 1071933684510752780) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 5838725143) (lf 3211631) (lf 5838725143) (lf 5838725143)) (node (lf 35738222026781) (lf 1080959578549895196) (lf 35738222026781) (lf 35738222026781)) (node (lf 1567320846287716380) (lf 14765416540) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16712114389) (lf 103365904662576) (lf 16712114389) (lf 16712114389))) (node (node (lf 10551960982613777399830) (lf 1035935127282958366) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325179) (lf 131954818482216) (lf 17114325179) (lf 17114325179)) (node (lf 8634112179769926238370) (lf 76974940848136) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224719037) (lf 8781532981377116962864) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 4094042157) (lf 123158390112320) (lf 4094042157) (lf 4094042157)) (node (lf 128106595147913) (lf 1144037463137697850) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803301) (lf 8560289124092278980616) (lf 136905372803301) (lf 136905372803301)) (node (lf 9482770506747171700960) (lf 9445723866517553774662) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 147337511141389) (lf 3227975) (lf 147337511141389) (lf 147337511141389)) (node (lf 1466535) (lf 9150395792063801491480) (lf 1466535) (lf 1466535)) (node (lf 5839052823) (lf 1071955126732570632) (lf 5839052823) (lf 5839052823)) (node (lf 9372026984762365821102) (lf 96767358402586) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 466969) (lf 3473785) (lf 466969) (lf 466969)) (node (lf 68723570810909) (lf 9298023790048298139676) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976811344076) (lf 135801497845808) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2023639) (lf 129754989428796) (lf 2023639) (lf 2023639))) (node (node (lf 1335331) (lf 1135014319756378152) (lf 1335331) (lf 1335331)) (node (lf 106115557171377) (lf 900815594528817196) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307766132933) (lf 693629114774667272) (lf 130307766132933) (lf 130307766132933)) (node (lf 70927023726687) (lf 8781713125362212110384) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 129754184654988) (lf 138551888470140) (lf 129754184654988) (lf 129754184654988)) (node (lf 1679555) (lf 1135039060378615872) (lf 1679555) (lf 1679555)) (node (lf 1925227) (lf 8191048000041778364428) (lf 1925227) (lf 1925227)) (node (lf 3178765) (lf 1062977062656868432) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 286725) (lf 3326221) (lf 8707863122861712195676) (lf 286725)) (node (lf 3288719399) (lf 1117009268907638868) (lf 3288719399) (lf 3288719399)) (node (lf 1925327) (lf 131955758268502) (lf 1925327) (lf 1925327)) (node (lf 7449960547) (lf 96766418878476) (lf 7449960547) (lf 7449960547))) (node (node (lf 918828892453707908) (lf 3195211) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1368215) (lf 1080969473886257176) (lf 1368215) (lf 1368215)) (node (lf 122609976631447) (lf 1112473779751305228) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507192107185) (lf 120956614574106) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 32437673631771) (lf 3391869) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115557187765) (lf 1117002669220626460) (lf 106115557187765) (lf 106115557187765)) (node (lf 9298167940976408625308) (lf 1112510066856788028) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141303956185273) (lf 120959433146436) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1368103) (lf 878307491996762156) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545776) (lf 9297969755648862617644) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1062977070778040516) (lf 96766150443016) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 141304358985967) (lf 8781532987974186729532) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1597587) (lf 3522857) (lf 1597587) (lf 1597587)) (node (lf 1369121227842879528) (lf 131956697751652) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6375989319) (lf 1080990368634028116) (lf 6375989319) (lf 6375989319)) (node (lf 1639378441399517284) (lf 8191147079233580695564) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1728659) (lf 3195229) (lf 1728659) (lf 1728659)) (node (lf 12416622761) (lf 1117015863091724312) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 1062947927746248716) (lf 1794139) (lf 1794139)) (node (lf 2023669) (lf 8781496940485470027802) (lf 2023669) (lf 2023669))) (node (node (lf 4093878299) (lf 878307490654584856) (lf 4093878299) (lf 4093878299)) (node (lf 103915996946589) (lf 1008911880250982430) (lf 103915996946589) (lf 103915996946589)) (node (lf 140202699612375) (lf 1112511167039520838) (lf 140202699612375) (lf 140202699612375)) (node (lf 16980598971) (lf 15838576720) (lf 16980598971) (lf 16980598971))) (node (node (lf 57727649128487) (lf 123156979802158) (lf 57727649128487) (lf 57727649128487)) (node (lf 1459221260487139394) (lf 1008923975818592300) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 128108608413863) (lf 7231970428395444469768) (lf 128108608413863) (lf 128108608413863)) (node (lf 70927023841345) (lf 8707755023276515573828) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4764803079) (lf 3473717) (lf 4764803079) (lf 4764803079)) (node (lf 12953460905) (lf 7822122132363240767512) (lf 12953460905) (lf 12953460905)) (node (lf 6107603027) (lf 1144050659827368056) (lf 6107603027) (lf 6107603027)) (node (lf 9298240007368016167116) (lf 891789697402585100) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12147990661) (lf 3408231) (lf 12147990661) (lf 12147990661)) (node (lf 105016045559963) (lf 7084324429206577840156) (lf 105016045559963) (lf 105016045559963)) (node (lf 16846151899) (lf 12617932860) (lf 16846151899) (lf 16846151899)) (node (lf 8121131109) (lf 1062934181703188506) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832345229) (lf 123155771842588) (lf 14832345229) (lf 14832345229)) (node (lf 4228341791) (lf 7084360464600666636328) (lf 4228341791) (lf 4228341791)) (node (lf 17181712604) (lf 135805658841168) (lf 17181712604) (lf 17181712604)) (node (lf 114852675792889672658419772) (lf 140753327095916) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1044931881915957384) (lf 109964250529850) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12027736550504384708614) (lf 1080969475765305396) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621361843598311464) (lf 8707754990291166740488) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 141304358772929) (lf 8781713136357328388164) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1188972293469052932) (lf 3440961) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 16443187381) (lf 7822194189957278826520) (lf 16443187381) (lf 16443187381)) (node (lf 14295916741) (lf 1112485874110955528) (lf 14295916741) (lf 14295916741)) (node (lf 140203907735783) (lf 8781641047976964751372) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671546515) (lf 3359091) (lf 10671546515) (lf 10671546515)) (node (lf 33539064438813) (lf 900822190524940316) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053766869) (lf 15570722920) (lf 139103053766869) (lf 139103053766869)) (node (lf 16443547861) (lf 122057602613296) (lf 16443547861) (lf 16443547861))) (node (node (lf 14966841503) (lf 878300894658461736) (lf 14966841503) (lf 14966841503)) (node (lf 4362592305) (lf 1080980470076440616) (lf 4362592305) (lf 4362592305)) (node (lf 59930430971973) (lf 8117197971152999383048) (lf 59930430971973) (lf 59930430971973)) (node (lf 139104664527037) (lf 990888681219424304) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7315234829) (lf 1116999922857476160) (lf 7315234829) (lf 7315234829)) (node (lf 1044945627757707400) (lf 1008922877649125440) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108474212521) (lf 9445777875628221857800) (lf 128108474212521) (lf 128108474212521)) (node (lf 9482761497348356702400) (lf 9445795924111591833670) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 548871) (lf 3293467) (lf 8781713150650979549278) (lf 548871)) (node (lf 11879702695) (lf 131955758227542) (lf 11879702695) (lf 11879702695)) (node (lf 1053962173398220994) (lf 139653010751614) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1007723) (lf 9395896332) (lf 1007723) (lf 1007723))) (node (node (lf 1433759) (lf 3342667) (lf 1433759) (lf 1433759)) (node (lf 1515577) (lf 7896161310237346398232) (lf 1515577) (lf 1515577)) (node (lf 1108003719927611542) (lf 16577036300) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303419347177) (lf 130852219371546) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10404368998033204142098) (lf 3539325) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916399665325) (lf 1035951070067343388) (lf 103916399665325) (lf 103916399665325)) (node (lf 12913288357382577635406) (lf 135802840023108) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 1121531563521933496) (lf 130855037943876) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11342766243) (lf 123156845584428) (lf 11342766243) (lf 11342766243)) (node (lf 1153027620096901296) (lf 9297996777246626889772) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1892455) (lf 9127460872) (lf 1892455) (lf 1892455)) (node (lf 141304358887615) (lf 8560181066288524214332) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 872488965) (lf 3309867) (lf 872488965) (lf 872488965)) (node (lf 11879702701) (lf 131956831969382) (lf 11879702701) (lf 11879702701)) (node (lf 16040714439) (lf 131956429471830) (lf 16040714439) (lf 16040714439)) (node (lf 1639378441399468076) (lf 7305757406889440149516) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 10537345171) (lf 3342685) (lf 10537345171) (lf 10537345171)) (node (lf 12953526425) (lf 9298275989428408090648) (lf 12953526425) (lf 12953526425)) (node (lf 6241869851) (lf 16577151002) (lf 6241869851) (lf 6241869851)) (node (lf 2007219) (lf 8560172040397571784730) (lf 2007219) (lf 2007219))) (node (node (lf 51131384569883) (lf 1035935126880305176) (lf 51131384569883) (lf 51131384569883)) (node (lf 7084401006900703232156) (lf 9150548917749667250206) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140202699514015) (lf 1153057307581481030) (lf 140202699514015) (lf 140202699514015)) (node (lf 16846250171) (lf 127558113624156) (lf 16846250171) (lf 16846250171))) (node (node (lf 57727649128457) (lf 1116999921649516590) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111747322053) (lf 131956429127724) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266394310) (lf 8707709954294892953608) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 1729453183866994752) (lf 1044942872669454404) (lf 1729453183866994752) (lf 1729453183866994752)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 10134560903) (lf 10134560903)) (node (lf 8855301943827497320616) (lf 7895918115857467949080) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430134419) (lf 1117024664419237990) (lf 14430134419) (lf 14430134419)) (node (lf 9298226494919463764140) (lf 8707754992490189996044) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087519273106) (lf 3309929) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 9224227824150620029082) (lf 1008900885000323100) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 16577495108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389566549) (lf 8560280126788628873242) (lf 8389566549) (lf 8389566549))) (node (node (lf 1302559) (lf 1135014318951071772) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 900825489865179176) (lf 8523341855) (lf 8523341855)) (node (lf 7181492323) (lf 1112516666074136668) (lf 7181492323) (lf 7181492323)) (node (lf 141304224768221) (lf 8191201142220318539824) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 7181131821) (lf 131954483085370) (lf 7181131821) (lf 7181131821)) (node (lf 8486466157489772093634) (lf 1144037462735044660) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108608659625) (lf 1062924286098538504) (lf 128108608659625) (lf 128108608659625)) (node (lf 141304224686305) (lf 1044943972181082182) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 13490135177) (lf 3195205) (lf 13490135177) (lf 13490135177)) (node (lf 93696104730989123072213014) (lf 9150359763266782461976) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16443416773) (lf 891811141637423112) (lf 16443416773) (lf 16443416773)) (node (lf 132507191861423) (lf 8781650055176219508748) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14429642887) (lf 3506547) (lf 14429642887) (lf 14429642887)) (node (lf 35738221977629) (lf 9297996768450533867548) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103322218709) (lf 15839158380) (lf 139103322218709) (lf 139103322218709)) (node (lf 991351) (lf 140749300564016) (lf 991351) (lf 991351))) (node (node (lf 4362330137) (lf 954870334661230632) (lf 4362330137) (lf 4362330137)) (node (lf 4362543153) (lf 131956429094952) (lf 4362543153) (lf 4362543153)) (node (lf 13134568226422340206660) (lf 8781280757807751200776) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 9445872513900345131196) (lf 1071953475720052784) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 59927477723149) (lf 117661167542358) (lf 59927477723149) (lf 59927477723149)) (node (lf 745551) (lf 9150548936441364922432) (lf 745551) (lf 745551)) (node (lf 136904835670185) (lf 84671790792716) (lf 136904835670185) (lf 136904835670185)) (node (lf 3383707) (lf 1062970465587003472) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 3211553) (lf 1106053) (lf 1106053)) (node (lf 16040583343) (lf 125359359549540) (lf 16040583343) (lf 16040583343)) (node (lf 15906611405) (lf 131956832010342) (lf 15906611405) (lf 15906611405)) (node (lf 16040943843) (lf 129751768203276) (lf 16040943843) (lf 16040943843))) (node (node (lf 1155209) (lf 3260753) (lf 1155209) (lf 1155209)) (node (lf 8120639541) (lf 9371900836136794882072) (lf 8120639541) (lf 8120639541)) (node (lf 5839167513) (lf 135799081926668) (lf 5839167513) (lf 5839167513)) (node (lf 1153054011731837160) (lf 792718202181648410) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 102815008776339) (lf 3441023) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100906021037) (lf 1144037461124431900) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025195735) (lf 1112516664463523908) (lf 123710025195735) (lf 123710025195735)) (node (lf 8389615707) (lf 122059079008326) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745419427) (lf 131952938606636) (lf 11745419427) (lf 11745419427)) (node (lf 680003) (lf 1080969475228434476) (lf 680003) (lf 680003)) (node (lf 61029808136231) (lf 129751499767816) (lf 61029808136231) (lf 61029808136231)) (node (lf 140203773386943) (lf 8191345264005464424508) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1122437) (lf 3178801) (lf 1122437) (lf 1122437)) (node (lf 132503030849705) (lf 136355549569144) (lf 132503030849705) (lf 132503030849705)) (node (lf 1958095) (lf 1117024663345496150) (lf 1958095) (lf 1958095)) (node (lf 130307900350637) (lf 7305793435686459179020) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 14295474323) (lf 3277151) (lf 14295474323) (lf 14295474323)) (node (lf 16711622809) (lf 6346436651858344083484) (lf 16711622809) (lf 16711622809)) (node (lf 6107586587) (lf 98416626106394) (lf 6107586587) (lf 6107586587)) (node (lf 2056419) (lf 8117459189826991996954) (lf 2056419) (lf 2056419))) (node (node (lf 51131384569869) (lf 1135014318682636312) (lf 51131384569869) (lf 51131384569869)) (node (lf 9298010295745849426076) (lf 1144037461258649630) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9371954918371161129118) (lf 135804584968272) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889607277) (lf 127558247841886) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 97318121824393) (lf 878307492533633076) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412634141899923931268) (lf 1117024660526923820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 8191237149027105013768) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304359002353) (lf 8191345268403510935620) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1368199) (lf 3391803) (lf 1368199) (lf 1368199)) (node (lf 1482931) (lf 900812294651707416) (lf 1482931) (lf 1482931)) (node (lf 6241820755) (lf 1144052859924365436) (lf 6241820755) (lf 6241820755)) (node (lf 69826438291503) (lf 999876089399083020) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1237015) (lf 3260781) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 9371720694350722990108) (lf 1548349) (lf 1548349)) (node (lf 68725718556701) (lf 1466448) (lf 68725718556701) (lf 68725718556701)) (node (lf 7852433461) (lf 8781650062872800903194) (lf 7852433461) (lf 7852433461))) (node (node (lf 6375596055) (lf 878304192522305566) (lf 6375596055) (lf 6375596055)) (node (lf 17114341567) (lf 123158725460008) (lf 17114341567) (lf 17114341567)) (node (lf 15772475619) (lf 1153049059969204328) (lf 15772475619) (lf 15772475619)) (node (lf 139105067049149) (lf 8117450194722365145136) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1342130966965354530) (lf 109964250579008) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 8486466157489704943750) (lf 1080980471284400186) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915977) (lf 8707854069482969071624) (lf 136904835915977) (lf 136904835915977)) (node (lf 141303956250817) (lf 8191345269503022563398) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1155085) (lf 3342661) (lf 1155085) (lf 1155085)) (node (lf 1515671) (lf 1008901984243531800) (lf 1515671) (lf 1515671)) (node (lf 5839151175) (lf 999897532694511624) (lf 5839151175) (lf 5839151175)) (node (lf 9372026984762366017742) (lf 9445777877827245113356) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 204823) (lf 3408249) (lf 204823) (lf 204823)) (node (lf 68723839311901) (lf 8486367050803601473564) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053717709) (lf 882803945067020336) (lf 139103053717709) (lf 139103053717709)) (node (lf 2040055) (lf 120958896275516) (lf 2040055) (lf 2040055))) (node (node (lf 158333969612828) (lf 1035935127954047016) (lf 158333969612828) (lf 158333969612828)) (node (lf 106115691421873) (lf 1117024660258488360) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108474425541) (lf 6936669400828223897608) (lf 128108474425541) (lf 128108474425541)) (node (lf 9445872510601273245884) (lf 8560289146082511536176) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 130304812884109) (lf 126457260564582) (lf 130304812884109) (lf 130304812884109)) (node (lf 876635) (lf 1144037463540351040) (lf 876635) (lf 876635)) (node (lf 9150634525732254580904) (lf 7305604284502109274124) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3260681) (lf 1062971565098647632) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204359) (lf 3326241) (lf 1204359) (lf 1204359)) (node (lf 35737416622125) (lf 136354475827320) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695823) (lf 1008923978502946900) (lf 1695823) (lf 1695823)) (node (lf 68726792478821) (lf 7231916387398939181068) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 11812307080) (lf 3211609) (lf 11812307080) (lf 11812307080)) (node (lf 3825541145) (lf 9371909843336049639448) (lf 3825541145) (lf 3825541145)) (node (lf 189121772027928) (lf 1112511163147206668) (lf 189121772027928) (lf 189121772027928)) (node (lf 1153054011597586608) (lf 7305757414586021543962) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 981886983818403986) (lf 878287699444989976) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139101174472885) (lf 1144046257217454108) (lf 139101174472885) (lf 139101174472885)) (node (lf 123710025162911) (lf 1153029268759904324) (lf 123710025162911) (lf 123710025162911)) (node (lf 8523833403) (lf 140750776959046) (lf 8523833403) (lf 8523833403))) (node (node (lf 15503515783) (lf 1144021519279570988) (lf 15503515783) (lf 15503515783)) (node (lf 1728707) (lf 131954818514988) (lf 1728707) (lf 1728707)) (node (lf 131407277777123) (lf 792708306576998408) (lf 131407277777123) (lf 131407277777123)) (node (lf 9445881518900173848766) (lf 891820483728162884) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1613957) (lf 3326257) (lf 1613957) (lf 1613957)) (node (lf 11879686313) (lf 1144050657881211000) (lf 11879686313) (lf 11879686313)) (node (lf 22549241934) (lf 136355549806712) (lf 22549241934) (lf 22549241934)) (node (lf 139104396091565) (lf 8560172032700990390284) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14295474329) (lf 3391845) (lf 14295474329) (lf 14295474329)) (node (lf 4228341787) (lf 1080956280014962716) (lf 4228341787) (lf 4228341787)) (node (lf 14832853203) (lf 1112510064575086618) (lf 14832853203) (lf 14832853203)) (node (lf 1859763) (lf 9445624763136495632410) (lf 1859763) (lf 1859763))) (node (node (lf 103914386186381) (lf 878307490923020316) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362592303) (lf 7084324435803647606824) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668572) (lf 129750358917200) (lf 140752589668572) (lf 140752589668572)) (node (lf 70926889361469) (lf 129757942218856) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 128105521225897) (lf 131954483036212) (lf 128105521225897) (lf 128105521225897)) (node (lf 56630687948871) (lf 7084387492795500675124) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500754985) (lf 9445615746041636225032) (lf 66527500754985) (lf 66527500754985)) (node (lf 141304358969569) (lf 9445723865418042146884) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1122313) (lf 3309885) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 1080956279746527256) (lf 1482805) (lf 1482805)) (node (lf 7852499029) (lf 9127223304) (lf 7852499029) (lf 7852499029)) (node (lf 13503584176538181550126) (lf 1152998479011381260) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10268893331) (lf 3285391) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311931) (lf 6862999529118679597084) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492372788973043740) (lf 14764925020) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16712114357) (lf 107763951239216) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671579287) (lf 1116999920575774750) (lf 10671579287) (lf 10671579287)) (node (lf 12819226783) (lf 1117002670025932840) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 6936606350433440595976) (lf 1876069) (lf 1876069)) (node (lf 141304224653533) (lf 891809488611885104) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3288702989) (lf 1026927930309902400) (lf 3288702989) (lf 3288702989)) (node (lf 128106595131529) (lf 1135039059975962682) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388489) (lf 8707863076682223829000) (lf 132506789388489) (lf 132506789388489)) (node (lf 9482770506747171700928) (lf 8707863110767084290118) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1206988891270258692) (lf 3260743) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1466519) (lf 1008908581313396760) (lf 1466519) (lf 1466519)) (node (lf 52232641470535) (lf 1153019920025387016) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372026984762097385646) (lf 103364428267546) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10268893321) (lf 3539321) (lf 10268893321) (lf 10268893321)) (node (lf 68723570745373) (lf 954873082634993692) (lf 68723570745373) (lf 68723570745373)) (node (lf 8265136760400524181660) (lf 1112519961656279088) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2039929) (lf 130854501072956) (lf 2039929) (lf 2039929))) (node (node (lf 319523) (lf 1144021519011135528) (lf 319523) (lf 319523)) (node (lf 141300197728441) (lf 1080959579623637036) (lf 141300197728441) (lf 141300197728441)) (node (lf 134705812644037) (lf 8117261021547782684680) (lf 134705812644037) (lf 134705812644037)) (node (lf 115457138711704186634747998) (lf 7305793462074738245692) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1062952877965025420) (lf 139651400097918) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1794253) (lf 1144046259633373248) (lf 1794253) (lf 1794253)) (node (lf 7449976939) (lf 8559982881516640485388) (lf 7449976939) (lf 7449976939)) (node (lf 3195149) (lf 1071984262045827152) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 548869) (lf 3162395) (lf 8781650099156684619868) (lf 548869)) (node (lf 4228259887) (lf 1135023667417153620) (lf 4228259887) (lf 4228259887)) (node (lf 1794243) (lf 16107962568) (lf 1794243) (lf 1794243)) (node (lf 8255299691) (lf 103363488743436) (lf 8255299691) (lf 8255299691))) (node (node (lf 1302663) (lf 3244363) (lf 1302663) (lf 1302663)) (node (lf 2023591) (lf 9371810764144247308312) (lf 2023591) (lf 2023591)) (node (lf 122609976533143) (lf 9395658764) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419363561) (lf 122056126218266) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 50029859676187) (lf 3416479) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115557187757) (lf 9298113862040845713436) (lf 106115557187757) (lf 106115557187757)) (node (lf 1826911) (lf 891820490371940420) (lf 1826911) (lf 1826911)) (node (lf 1153058410315284712) (lf 122058944790596) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3154452519) (lf 109964250415148) (lf 3154452519) (lf 3154452519)) (node (lf 1153027620231151800) (lf 7084387488397454164012) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1099005867797004484) (lf 103363220307976) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 141304358985951) (lf 891816085681651772) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1597603) (lf 3162411) (lf 1597603) (lf 1597603)) (node (lf 1369129474381430828) (lf 1117018065000661092) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7449731143) (lf 1117024663211278420) (lf 7449731143) (lf 7449731143)) (node (lf 1639370194860933164) (lf 8707655913298387664908) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10403111059) (lf 3244381) (lf 10403111059) (lf 10403111059)) (node (lf 12416622745) (lf 1135030261601239064) (lf 12416622745) (lf 12416622745)) (node (lf 6376104027) (lf 1071955127001006092) (lf 6376104027) (lf 6376104027)) (node (lf 2056437) (lf 7305793443383040573466) (lf 2056437) (lf 2056437))) (node (node (lf 6241361947) (lf 109964250251288) (lf 6241361947) (lf 6241361947)) (node (lf 139100905971885) (lf 7896161313535881281566) (lf 139100905971885) (lf 139100905971885)) (node (lf 122610245099679) (lf 1112516664597741638) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114816747) (lf 15972810832) (lf 17114816747) (lf 17114816747))) (node (node (lf 57727112241161) (lf 123158389964846) (lf 57727112241161) (lf 57727112241161)) (node (lf 1459212463387459588) (lf 9150548925446248644652) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 131407143526599) (lf 7305757404690416893960) (lf 131407143526599) (lf 131407143526599)) (node (lf 70927023808577) (lf 8781541999571487998020) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4764917767) (lf 3522869) (lf 4764917767) (lf 4764917767)) (node (lf 132504104607913) (lf 1008892088638734360) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430150867) (lf 1144052858850623612) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368016167084) (lf 8117459182130410602508) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14295670941) (lf 3424615) (lf 14295670941) (lf 14295670941)) (node (lf 138001394393243) (lf 900814493943431196) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967070875) (lf 16577429564) (lf 14967070875) (lf 14967070875)) (node (lf 8121131093) (lf 1071941381092147226) (lf 8121131093) (lf 8121131093))) (node (node (lf 14832607389) (lf 123158389817372) (lf 14832607389) (lf 14832607389)) (node (lf 8523341883) (lf 1080962877890134056) (lf 8523341883) (lf 8523341883)) (node (lf 6913040483) (lf 140749501890640) (lf 6913040483) (lf 6913040483)) (node (lf 114852675792889672658288700) (lf 140753461313646) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1044936280432255112) (lf 123158390063162) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 127008023060679) (lf 9298023803242437673012) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404901) (lf 8781541966586139164680) (lf 132506789404901) (lf 132506789404901)) (node (lf 141304224751857) (lf 9445804930211334963268) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 10268778631) (lf 3522881) (lf 10268778631) (lf 10268778631)) (node (lf 16443220149) (lf 7895981166252251250712) (lf 16443220149) (lf 16443220149)) (node (lf 134705007206597) (lf 846775145363636232) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192058031) (lf 9445723834631716569100) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429642899) (lf 3391859) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860077) (lf 7822257242551085383708) (lf 68723570860077) (lf 68723570860077)) (node (lf 121510733455517) (lf 15570231400) (lf 121510733455517) (lf 121510733455517)) (node (lf 16443547829) (lf 127555160834096) (lf 16443547829) (lf 16443547829))) (node (node (lf 999903581552459926) (lf 878304193193394216) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575921) (lf 9150539916047970631720) (lf 4362575921) (lf 4362575921)) (node (lf 64328745918533) (lf 8190984947447971807240) (lf 64328745918533) (lf 64328745918533)) (node (lf 139104664395965) (lf 999895880608383024) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 33538393350157) (lf 1135014321366990912) (lf 33538393350157) (lf 33538393350157)) (node (lf 127556839325832) (lf 1080980471687053376) (lf 127556839325832) (lf 127556839325832)) (node (lf 136905372803273) (lf 8781713103371979554824) (lf 136905372803273) (lf 136905372803273)) (node (lf 3252619) (lf 9445804931310846591046) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 3326235) (lf 9445795942803289505896) (lf 286739)) (node (lf 12819243183) (lf 1117010368419266646) (lf 12819243183) (lf 12819243183)) (node (lf 14832738501) (lf 1035953272043389028) (lf 14832738501) (lf 14832738501)) (node (lf 16040960235) (lf 120955675049996) (lf 16040960235) (lf 16040960235))) (node (node (lf 1695903) (lf 3178833) (lf 1695903) (lf 1695903)) (node (lf 4362543157) (lf 1008922874964770840) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553853078) (lf 882803942651101196) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 132507057856689) (lf 140747824168986) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10404369013426501156891) (lf 3359103) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 103916399665309) (lf 131956428996636) (lf 103916399665309) (lf 103916399665309)) (node (lf 12913148743045081579550) (lf 990899682174271556) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 1153058410315186360) (lf 140750642741316) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11745435815) (lf 123158389948460) (lf 11745435815) (lf 11745435815)) (node (lf 1597507) (lf 900825490133614636) (lf 1597507) (lf 1597507)) (node (lf 57731273482311) (lf 120955406614536) (lf 57731273482311) (lf 57731273482311)) (node (lf 141304358756543) (lf 8707755018878469062716) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 4630585349) (lf 3326251) (lf 4630585349) (lf 4630585349)) (node (lf 132503030849709) (lf 1117019164512288870) (lf 132503030849709) (lf 132503030849709)) (node (lf 1695943) (lf 1117015867252473942) (lf 1695943) (lf 1695943)) (node (lf 139104396091627) (lf 8117414146134136815628) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12147957907) (lf 3162463) (lf 12147957907) (lf 12147957907)) (node (lf 16711688377) (lf 9372062965723380514840) (lf 16711688377) (lf 16711688377)) (node (lf 6376087635) (lf 882803943590625306) (lf 6376087635) (lf 6376087635)) (node (lf 2056439) (lf 8781532969282489057306) (lf 2056439) (lf 2056439))) (node (node (lf 4093878285) (lf 131951596429336) (lf 4093878285) (lf 4093878285)) (node (lf 9298023808194401697964) (lf 131956429013022) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9371954918371161194702) (lf 120958292295760) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16846119099) (lf 129757136912476) (lf 16846119099) (lf 16846119099))) (node (node (lf 57728185999369) (lf 1135014320159031342) (lf 57728185999369) (lf 57728185999369)) (node (lf 125907840344261) (lf 1117015864433901612) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394278) (lf 8781496930589865377800) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 1729453183866961984) (lf 1062957271447371844) (lf 1729453183866961984) (lf 1729453183866961984)))) (node (node (node (lf 11208302727) (lf 3473719) (lf 11208302727) (lf 11208302727)) (node (lf 434227) (lf 1008893188150378520) (lf 434227) (lf 434227)) (node (lf 14698569875) (lf 1135039062928752742) (lf 14698569875) (lf 14698569875)) (node (lf 9298240007367613317292) (lf 8781541968785162420236) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087250788484) (lf 3178861) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1126004373065261210) (lf 1080958479038251036) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1810525) (lf 13289021510) (lf 1810525) (lf 1810525)) (node (lf 8389566517) (lf 8707854079378573721626) (lf 8389566517) (lf 8389566517))) (node (node (lf 2080595991) (lf 1144021518205829148) (lf 2080595991) (lf 2080595991)) (node (lf 12953575611) (lf 1008911880922071080) (lf 12953575611) (lf 12953575611)) (node (lf 15504023779) (lf 1112518865097424988) (lf 15504023779) (lf 15504023779)) (node (lf 141304224768189) (lf 8707709976285125509168) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1342104577880981538) (lf 1116999922454822970) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 7896134315035445444742) (lf 1008911882130030650) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803303) (lf 1071931485487497224) (lf 136905372803303) (lf 136905372803303)) (node (lf 141304224686273) (lf 1062958370958999622) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 13490266249) (lf 3227973) (lf 13490266249) (lf 13490266249)) (node (lf 1515699) (lf 9297933715856727310360) (lf 1515699) (lf 1515699)) (node (lf 1098999269653364932) (lf 98415418146824) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 131407411994799) (lf 9445732841830971326476) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7895918115861830975622) (lf 3539315) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723839311925) (lf 900825489059872796) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890928797) (lf 16577822828) (lf 123709890928797) (lf 123709890928797)) (node (lf 1040503) (lf 107764756545596) (lf 1040503) (lf 1040503))) (node (node (lf 4362313753) (lf 963877533915988008) (lf 4362313753) (lf 4362313753)) (node (lf 8657575993) (lf 1135030262674980904) (lf 8657575993) (lf 8657575993)) (node (lf 13134604255219359170628) (lf 9445363544462503018504) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 9445872513900345000124) (lf 8191345257408394657840) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103915728511117) (lf 15034024003) (lf 103915728511117) (lf 103915728511117)) (node (lf 876623) (lf 131956429291584) (lf 876623) (lf 876623)) (node (lf 9150666052579048063176) (lf 6493947545257412608012) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178761) (lf 1071977664975962192) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3244321) (lf 1204357) (lf 1204357)) (node (lf 1071961176731410598) (lf 126458871177318) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14832738445) (lf 1117019164847833190) (lf 14832738445) (lf 14832738445)) (node (lf 16846282987) (lf 130851279847436) (lf 16846282987) (lf 16846282987))) (node (node (lf 1450125) (lf 3293521) (lf 1450125) (lf 1450125)) (node (lf 4362543145) (lf 1008923974476415000) (lf 4362543145) (lf 4362543145)) (node (lf 8120885273) (lf 990890333708189708) (lf 8120885273) (lf 8120885273)) (node (lf 1085498367919587504) (lf 8117360110635189665818) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 837756402579759250) (lf 3506559) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 139100906021021) (lf 1080990364875931676) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202833862875) (lf 1062957276212330564) (lf 140202833862875) (lf 140202833862875)) (node (lf 8389615675) (lf 127556637229126) (lf 8389615675) (lf 8389615675))) (node (node (lf 15503515811) (lf 131954482970668) (lf 15503515811) (lf 15503515811)) (node (lf 811075) (lf 9298023798844391161900) (lf 811075) (lf 811075)) (node (lf 108203214782563847118798886) (lf 130851011411976) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 9445881521099734106334) (lf 8560280145480326545468) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13221568645) (lf 3211569) (lf 13221568645) (lf 13221568645)) (node (lf 12953460911) (lf 138554572824700) (lf 12953460911) (lf 12953460911)) (node (lf 22549241934) (lf 131956697989220) (lf 22549241934) (lf 22549241934)) (node (lf 139104127639725) (lf 882782498147827724) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14295670931) (lf 3318163) (lf 14295670931) (lf 14295670931)) (node (lf 1531963) (lf 6862945485923151052828) (lf 1531963) (lf 1531963)) (node (lf 8255135771) (lf 84670381948954) (lf 8255135771) (lf 8255135771)) (node (lf 2056403) (lf 8191246166121964421146) (lf 2056403) (lf 2056403))) (node (node (lf 10537361549) (lf 1144021517937393688) (lf 10537361549) (lf 10537361549)) (node (lf 9298023808193998979228) (lf 1135039058096914462) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9371954918370892693662) (lf 135805256138832) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 68727732019293) (lf 129757271130206) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 128104984289447) (lf 109964250480692) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670170696942895236) (lf 9150422825756193669166) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 8560172030501967134728) (lf 1908841) (lf 1908841)) (node (lf 141304359002337) (lf 8560280149878373056580) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1630343) (lf 3440955) (lf 1630343) (lf 1630343)) (node (lf 1532083) (lf 7822176175558769311768) (lf 1532083) (lf 1532083)) (node (lf 5704933445) (lf 806221308240166920) (lf 5704933445) (lf 5704933445)) (node (lf 13503584176538450182222) (lf 1044912086343876620) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 2080579607) (lf 3309933) (lf 2080579607) (lf 2080579607)) (node (lf 35738222026805) (lf 7084333436405832597532) (lf 35738222026805) (lf 35738222026805)) (node (lf 1567320846287716436) (lf 974928) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16980582645) (lf 8707908122574102265882) (lf 16980582645) (lf 16980582645))) (node (node (lf 6375858207) (lf 878307491057238046) (lf 6375858207) (lf 6375858207)) (node (lf 12819325103) (lf 1026930677478359080) (lf 12819325103) (lf 12819325103)) (node (lf 15504007331) (lf 1153057309863182440) (lf 15504007331) (lf 15504007331)) (node (lf 141304224719085) (lf 8191237171017337569328) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1342130966965370914) (lf 954870336271843392) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 128106595147973) (lf 131956429242426) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915945) (lf 8781641045777941495816) (lf 136904835915945) (lf 136904835915945)) (node (lf 141303956119745) (lf 8707854103567829532742) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 147336437276676) (lf 3162439) (lf 147336437276676) (lf 147336437276676)) (node (lf 2023609) (lf 9150368770466037219352) (lf 2023609) (lf 2023609)) (node (lf 6376054855) (lf 1062947927477813256) (lf 6376054855) (lf 6376054855)) (node (lf 9372026984762366017710) (lf 8781713105571002810380) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3825410057) (lf 3424633) (lf 3825410057) (lf 3825410057)) (node (lf 33538661785629) (lf 1080969474154692636) (lf 33538661785629) (lf 33538661785629)) (node (lf 121510330736797) (lf 1112496871911751728) (lf 121510330736797) (lf 121510330736797)) (node (lf 2089207) (lf 122058407919676) (lf 2089207) (lf 2089207))) (node (node (lf 158333969612824) (lf 131954482937896) (lf 158333969612824) (lf 158333969612824)) (node (lf 141300197744829) (lf 1135039058768003112) (lf 141300197744829) (lf 141300197744829)) (node (lf 130307497681093) (lf 7231817306008113594376) (lf 130307497681093) (lf 130307497681093)) (node (lf 2089087) (lf 8707863098672456384560) (lf 2089087) (lf 2089087))) (node (node (lf 103365905588364) (lf 16107765955) (lf 103365905588364) (lf 103365905588364)) (node (lf 1486246157188972610) (lf 1080990367291850816) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 9150666052579047833768) (lf 693631313797922828) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3293449) (lf 1071978764487606352) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335431) (lf 3375401) (lf 1335431) (lf 1335431)) (node (lf 35737416622121) (lf 138553499082876) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436465223) (lf 1080981572540874836) (lf 5436465223) (lf 5436465223)) (node (lf 59930565189677) (lf 7305703363693911605260) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1204243) (lf 3227993) (lf 1204243) (lf 1204243)) (node (lf 8120639529) (lf 1026943870544150552) (lf 8120639529) (lf 8120639529)) (node (lf 1549304248285167640) (lf 1044912086343639052) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 958563) (lf 8117414153830718210074) (lf 958563) (lf 958563))) (node (node (lf 981886983952621714) (lf 878294296514854936) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115557073053) (lf 7084324430306089467934) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202833862863) (lf 1153057307447263300) (lf 140202833862863) (lf 140202833862863)) (node (lf 17114833147) (lf 14764703824) (lf 17114833147) (lf 17114833147))) (node (node (lf 8486285992611741450374) (lf 878304193596047406) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1859779) (lf 7896161321232462676012) (lf 1859779) (lf 1859779)) (node (lf 128108608643271) (lf 8191147077034557440008) (lf 128108608643271) (lf 128108608643271)) (node (lf 9408965512754617893054) (lf 8117459212916736180292) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1105927) (lf 3375413) (lf 1105927) (lf 1105927)) (node (lf 12953460909) (lf 1144052856904466556) (lf 12953460909) (lf 12953460909)) (node (lf 22549241934) (lf 138554573062268) (lf 22549241934) (lf 22549241934)) (node (lf 132507057627309) (lf 8707745985290935238668) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12147957893) (lf 3457381) (lf 12147957893) (lf 12147957893)) (node (lf 8254906427) (lf 6420241642551826022428) (lf 8254906427) (lf 8254906427)) (node (lf 16846135515) (lf 1062947928685772826) (lf 16846135515) (lf 16846135515)) (node (lf 1728691) (lf 990876586591518746) (lf 1728691) (lf 1728691))) (node (node (lf 121506572230797) (lf 109964250284060) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592287) (lf 900814494748737576) (lf 4362592287) (lf 4362592287)) (node (lf 15101313244) (lf 135805524607056) (lf 15101313244) (lf 15101313244)) (node (lf 68727329366109) (lf 130857453863016) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 128105521160329) (lf 1116999922052169780) (lf 128105521160329) (lf 128105521160329)) (node (lf 12027736550504854511682) (lf 1008908583192444980) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66527500738601) (lf 891787498379329544) (lf 66527500738601) (lf 66527500738601)) (node (lf 141304358969537) (lf 8560289157077627813956) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1188963496369373188) (lf 3350935) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11363716799950966136882) (lf 9150341748868272947224) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7852433477) (lf 12013600776) (lf 7852433477) (lf 7852433477)) (node (lf 132507192090855) (lf 8191345237617185357836) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10671562903) (lf 3309935) (lf 10671562903) (lf 10671562903)) (node (lf 33539064504365) (lf 7084360458003596869660) (lf 33539064504365) (lf 33539064504365)) (node (lf 1567320846287667228) (lf 16577691740) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 16980549861) (lf 108863462883376) (lf 16980549861) (lf 16980549861))) (node (node (lf 12819095707) (lf 1135014319085289502) (lf 12819095707) (lf 12819095707)) (node (lf 17114325167) (lf 1135017068535447592) (lf 17114325167) (lf 17114325167)) (node (lf 59930430972003) (lf 7231754255613330292744) (lf 59930430972003) (lf 59930430972003)) (node (lf 141304224653501) (lf 8191246178216592326704) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 7315267629) (lf 1035935129564659776) (lf 7315267629) (lf 7315267629)) (node (lf 127556839325892) (lf 123158725656640) (lf 127556839325892) (lf 127556839325892)) (node (lf 132506789388457) (lf 8781650052977196253192) (lf 132506789388457) (lf 132506789388457)) (node (lf 9482770506747171569856) (lf 8781650087062056714310) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 11610988677) (lf 3293511) (lf 11610988677) (lf 11610988677)) (node (lf 1564839) (lf 1080966175351324696) (lf 1564839) (lf 1564839)) (node (lf 52232641372183) (lf 1153057303420731400) (lf 52232641372183) (lf 52232641372183)) (node (lf 9372022478413690945710) (lf 107762474844186) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12416393353) (lf 3187075) (lf 12416393353) (lf 12416393353)) (node (lf 95507501207548606221221916) (lf 123158725361692) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9298167940976811344028) (lf 882808893070671932) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658034793) (lf 140750105870396) (lf 8658034793) (lf 8658034793))) (node (node (lf 811043) (lf 878297596391964716) (lf 811043) (lf 811043)) (node (lf 141300197728433) (lf 6862999537914772619308) (lf 141300197728433) (lf 141300197728433)) (node (lf 134706081079493) (lf 8191047997842755108872) (lf 134706081079493) (lf 134706081079493)) (node (lf 115457138711704186634747966) (lf 8117450201319434911804) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 129754989961356) (lf 123159530987604) (lf 129754989961356) (lf 129754989961356)) (node (lf 1925325) (lf 123159531028564) (lf 1925325) (lf 1925325)) (node (lf 7315742819) (lf 8707556834106585333772) (lf 7315742819) (lf 7315742819)) (node (lf 3244301) (lf 1071986461069115472) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p41875 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x235c88d88b71bea200c03d514da29a3c428c2c1251d65460e759914f1f91460622984dca2ff02546df5169a2fe05848b4517f8242451c8b4517d91ba216a8bdc1e903ce39328bcc2bb060145de42f8804a2eb00bc1d35173829a05d2869c3ed0246434a8b8c37102e945be3c584bb082e051429d84fd22cf459c297516d91ba20628b5c837044d4576101915d044e209e41388ff106945a609781251be9459603d91650ff9446e1f6911b119d3f8648088a4859f3aec113822b040606b47f086870cf6185c1678b8b85762bac0408b8aa2cf118c2465165920220540ba5163825a136a463c8c711f224528b0c6fb0919457e82484daa29b454c8a6515d87de080c8adc2bb03a545660499157809602728aac4bb0f1614ec29a515383b6077c7c751518266136a8a7c0a30ee945361f78f190c5223448a5c90122554526097807aa28f028c8a2c4c70231450e45488dd112a11028a0c07b227f201489ec85f1132110289dc081172d44e620e80951b8a03e42208897113222dc42f883b103a089c0bc8203024a024c75d801d0ee944de29a8bef226b43fc34c5133805a01e2898c441225f08ac896d109112d44ae4488440a2531bec37b85388d7b09ec35e85aea24f0ffc1fc85a1224b1a2433c512380ee1fec3fe88ff1202201c3f8810d00120182890c02d00c1422e84580ca90172374405511f9c6a3e940f6911d80f61fec88dc8ff100e446615d810ea22f1e2c29a475b806e01ca3a7c74f0eb61b0288ac05107b20f42869c8cf11ae23fc45b88071006434a3dbc74103da04d431487b700f5444e31488aba20222aa888c25b04b200a2887c7b70c5144362d083d707a1442e3998628a21322dc41d5107837e03fc0395105807a103c23483b2a207062453d5101916e235a29bc41301090ac615881008a6714dc2018532a1ff19a4330840ca1fb039c24550918dee0d6c848479b8dee1e6a87dc3150e4a1db2134c257061a09a2164c257059143e636d80d0911b22341fb50f7a1a2224287ac03121e701e4878c43921df201442f8898a1db0aa406442c986b20b22875c35507091c2e37a870a8bdb1bd42f650e980c2439e47887f28e1f1bd415785e70e1d42be37a870e921f42bc48750e59202234281cc6f52071438e15a9038a1b317a486c50e186aa1f0c1c550df82623a5a161c251020a0b0a86ec2510585436e488890ea1b31bd41598708a1af0a041c550d5a18a01e2869c07700060432868c90110d9433e83583a8a19b40a43fd50c78722418601890c700ed17b62f69060a197111c24650c9872201e4863c3a7218b201442f8874a18722bc47f888e908723e442148539222214a860c5d3217942fe2a38568a17b064c2d850bb8ae61b0285cc6f50bc61c22846c6f5211942de1a9838aa16b1adc3b7502d86be19e2423c1b104da40b440f47eb8fd6211a12fc24f04bd42ce37b871f0f2d42c612181faa15f2444479482391c6208a856c2570e560b4a855c63d0ee123de47c88f6a1533b9c77c81e71c25429e36f876ea14b1c7c3b650a3a12623d2850c2430d39427e0b9909d8ffa426e480881490cf1fac43350999d9a048c73048c991c6232284bc6f50db24254139870891cb1bd436e82a90e111fb63f688e50d4542562a785b0a127241c42050918e561e6a847c291049e069c817826090931fb4424826c91872444461508d8dae1c22845c31b019d408e12b9022a113095c37b872b0d81421e12a8268a0471cac81150859dd2079470250839186244440f508183ca180c314489b9222226a83fc71f0f311dd626081188ee31dd43538770a0fb095c39282d0a0f71bec07184470915417637a86d920b941e636f877320ef1ad42c1507584ae0b22839c6f520e52a7637087728b171bd454e45858df2065c2ab85ae871b1614354858a87130e341388388a0e70acc36d870c98a72fe462887a518a541c60518118a0df1b942c048cd8f8a0d543cd437987020de414547e98fd22332836d04d209e41ae469906991e221ba833c27f07094196157870ea03f21b4480889c909b00ec80f4833841609b441988f910990f461cd83d0a0c71bd4830c2b30e1d2a1e19e834b150d417e37d8661081a112c292872909160a043cd41c781c604020e2c1c504e6071a82ec2b30e192a3e5478aa4955f0ad43874a9d856a1c32547ca9709262a3a54acaaf153a124c54a505b8336153c2d750598db21c1a82bc0eb0a560d8424586b70f3541563fe8901106d414e47f8826a0a30e443fd886b074e114c03e81210a05413e1c88565005e0ea23f3c0790ffe1f9c43783a8a09b1594313504b9002412646e88a8a08f183c0c18197032a19e2416c7e910594116307840ca087130c3605041920220a281fc4c7081940f60228060a077182410481d0a0731b5c3855037855a0e2a81ac90711cd21de47f8876a06724043f850318c06189a817c26d107e40b64888848a057209c47f87fa81730d8438f80b8a05323fc40347b791ae22dc40140b98dee148c3db879a815b02b405c8028a04f10c433e50258df2064c145502386b60b4a166c35b0e560b32810c4350125407e20983b4a03b0ab4080501b8dee19cc80cc19b0b69313662685bb16e9405e0c985ae84030204100501581c6122a809c1bd036e0a2a619c6f10de630ca5dbc33b067a2eda53dc5470b2d0a66147829914f5) (q (ReplayFast.packedGroup 6 0x116c8d5c441234713648a6cfe11121452e8a5839907de0fb446888a50c4e13642ae84530771450609081271d3a3e4e0b091469f1b234448088909a031f843ed82af0706059410a8535081619ea5c7c2cf1f0e166c8a98b8e9727080c1134b8f9c5a3e24436c1312281166e1678f8708423e2c2118f9122a63e3c8a68733043210741f784bb0b36105c5c9853b1f260e241b88d0110da0e6401d90ff012a369c22080f91122224c44c890111e2217c468889f103a189c0bb855d029a0ee429c845308e21272436c4171f0e10847c584bb07d63df42208891120221b404a8da707c200bc5c783a70102114c2814d01882e2e5404a80810a062f8423483e09727105c25d82190a02231c7c9838906e202045c848c7a2aa058c8d5459b859e3e1c2108f8b0976108c7c891531a023e3c8a68219083a38b47c6853b1f260e2439a837123461a742db91c11efa0e64207840d21fe198c32f81fd16f22e4c5cc8205040e166c4638782a38300c48e24f8d859e3e1c71684211f16108c7c891531f1e453439982191f1a47028e3c02d238b44fc03c51c3881e45fa8e0cf9304320e241b881fd17213e3620e83ef0f1645540a6816502c2058c74e91ab21a6103c7be904d1f1a1a1c8bd47f3835a01961b380f9045620e447887f300c701940008062a37f116c26c51bd826a46ee22d90c6a373407415691b785020e0a8dac7f311e220e2867d04d0aca433a8bfc39922fe13ea8d9c46708c246728c1c39923054616400916d02f1460e01e83b8a2ff119c23091aca2f71f843ed82af0705459e0c782169fcf434440a4c9384ae0b2a167d14d0e66324c1678fcf22ce07a43a0873b1fa645ec8d483ef06ce460c0a68fe702ba04fc04a917f01f205dc40a881b1032240445b88dd105220ec3fa822b035a3f34343918505d20754002800b00bd4616524901d15ed3f9e0a683ed230a3f9c75951b1900e23fc4095183a362040c09f9182a3633f2c1f691851d66054c7f3517b9fa614ec75ec4170976466a167d14d08423af41678fd50e823f72167d14d1d7a45ec2119153192610748d8814d02ca05848d98fd71fc63f941b381330f16459404a881b1b8a22dc41d82cea3671d048da8eb4a363453475e8c93012a46c47eb8dc506ce04cc8d751b18e8237041b391b11d6a131c8d7812120e13af664984211d7a0d9c8d9814d227a05dc07c80951b8546d60929165227b44f440e51b3884246cc75b813f229d46ce21080951b8646c61b38125235f03e42208179113244e642f881c9d7b108c649914d0e660fb489c814d02c2058c75e873b1d7604947f3d165102a240440491189d7b12ec20b8219083a3f9c8d583891a5634b475e8367024a0514281893d08d6118c8d6d19d081946ae25d853b0f1613ec29790cb8df6432a8d0d0750e61467630b86150d8144e66499153229a1ccc8ce873b06d2468409f9138a34345343998c930846454c8ce873b1fc634a410c87a107120da425d8417083a3aec8ae80930042103430b82d122720aec8cfc081170d467625d8219083a46748aa838906ce467c090812520e23af28cfc417083a467c09f8119127a2bdc00e840d0cc6024a8cfcd2b083a3af48ae80930042103430b82d105762e1c0408ae2a33b108c7f3c4bb082e3f9c29d919b828a14028bdc73b0e7a3f5a8b3cfcf0e823f22649d14d1926459c8bd8219083a0d9c8cbc12f2292200c3fe88b7120220ec40a8227040645648b4c14d22c9459e72687411c8d45961b381749d73080c0e94c93a2f6324c8ce917b1d71447e15183829d7310848b28e4899273ae48bd914d0e66086425d8c931f9e391439d9149025e0d9c7e98803100a1fec29d88b710be23fc27d883b10ea201c113820308a610741f683eb013a012c049814d02c23acc086846900060e9c7ce4c938432324c04e836722f639348a48803116e20ec11382030ffa240440a9169083a012c8cb4c93a29a1cec2118eb922f61ccc10c841d013a012c88f84bb19263944727853b22aa1e2c27d816322cd447e1b39169083a466a75cd17b0432027475c911f233b39148b2c12f2339447e8bd84211c9204bc8d54eb9881e0ffc8bd914d083a0fbc8b48eb91f9e39147ce873b2342467c03d8fd310061e2c8aa88b7011a235c33d904d0d0e3f3275cc21922d20274025917b083a3ae48b2511b840605340494eb9884645a488f840f22f6453439d919f235a0534046816122360d9c1ff917b083a0fbc75c51ada2d245ec10c841d22aa0d9c1c481fd1589447e8bd8121223e467610c809d009610748d5919d1c8946ae025841d0842467472451a9a34e3f442148fcaa34f108c2108fdea23f048410c809d009645ec20e911f22cb4674726511f8242086404e917b2342467c8a6873b09e20484025840f07fe45ec20e83ef234e0534046816122360d9c75cd1650f16447c33d8ea70d0e413475c5165a2ca394288fc3ef07fe10741f6878b223e19ec8268687223a392a8d3c3fd22f6086420e91550a6a024c1b38389234b19ac8d1c1fd172946862118e4500f60d9c40188b710760824113519f84320274025841d1c9e46761b3919ba292200c3fe88b7120220ec40a9199844e080c8cbd173012546560ef8628a06740cc4685193804a10328c8c78b0cf5463e39282caa31b0e7c360518b81f205e28c4c2ad0705461e82988cea237) (ReplayFast.packedGroup 6 0xd0c0c3824f01e609844208907109609b415d8cb6900b0d9c1f687411d7e1df4246c10f100e23fc40981748597107c1658121024a04cc8a38ebe85970d9c0f48427083e0fbc24684c7100a0b2c31488d111aa240446e883710b60c0415b811f003a2e4c81042cb883e109c20e8095091a131c402836703d20fbc1f5873b0e820b2c7f88dc90f16011429c80f900ca11c40bc81a1035a205440e8feb1202217c34388d111022e2c31383c50fae15742c685f0900b0d9c0f4841d07de3fbc3a0862911a2235448088dd106e216c113830104060adc04987f3803a047a165c095083e1d046e4873b1fe21ccc165448d86ce07a420f83ef07da123431488d511ba216c454830109b61df615d8ebe891b107c3a08f1e859707a420f8219083a340434387f31fd5056e1de82cf084a107c1f7815b1fd239543db8ff482b70b3c20f8367043210748ae82cf083e0ef4437836707de0fb40f4815b029a05840a582cb0e8218a446788d111aa235c47f890111ba22dc403881510b622a440191811d790b2e72991191d7d056e167841f084e0ef440281e910de0d9c2128219083a456410a81fd118e056c1c48771172e1cec3a08ff082b71e843c5815b158a1f64567415b8296040c26380a3225214e408f825705961adc388848d01aa09d41c18b1f17320d34377877d02b6245c45c8810918f086420f8427100a10740fe81e910de2b340a584c7222e4472437c12f0266394a402c3ef1fde1edc72d43bd900a21bc2a182cf077a107c79244f1892e2bc21dec2cf100a13c41de8121082e086401c81f901090ef6167880509e221bc10c838906ce12ec20b8427083e107446391350a3a051449e8af715e210341de865f15e944d61b384bb04320e2420b9129028a24f457b840d226a198c30b85390126014c24686ab088e1db428150d3801e0752437c2cf10de2012836c00503a921be29d8425083e3c82278c41f043210741b384f11cb2079c8cb44f1883e109c437853b06ce12ec10c841d07de07a4278814d02c2452c39d862911a2235c48088b7102a200c8a4916511a704946fb44f1871245642788121025e04948a78df689e3231c0fe8b95130a2b1433184f10819231e80186990e762bdc2798bfa90df109420f8219083a39547fa81eb025e0d9c869906c900b0b3c4028425083e3c848b78219071221bc1b381db083e109c7ff84bb082e10741f688d3029a05847628125118e1ccc15d8301021e40a442c48d38a6a44dc335867113c61032437c4bb22de105c10c8389083e10741f783eb03d20d9c8b9862911a2234c48088f1106e21bc8bf81612336048409284fd08a611a404a8ea922ea35ea8cdc367082e086420e8b8b0d32051457d893d09fa103437086170ed945fe10c8b93226f024c010913697172e2c5ca5173882e1ccc8cd516fa2de109420f83ef1caa3fe47fa81eb0e76443c836516f883e086420e84bb06ce44748aece5903ce452440188b71076089c1019159029a058488c8ec4a23b0d9c20f83ef03d244740a6816122961cec31488d511ae237445b885b100645246fb9153824a45e28a5ce5d22323b2288ec1e906ce0864213841f083a0fbc8ac85350406447439d862911a224048b5511d871246948014d3f87320f748824805859e109c212841f083a201469f8ff51ffe45540a6816102c63b1488c916f1cb1446609283ed03ce4472402c2cf100a109420f8f21084e107c20e84bb1e4e1e2c8aa852f02c61bec8b74b8b81022bda402c3ef03d2201431488d7116e200c1678b8b20db109420f91491ca92e2e16781e907de201431488d7116e200c5c588cf11fe201c20f841d07da45540a68161229237dc09291189d7b0fb48a48df7024a04341818171013e097407880cc9717109c20f91491cb520164028733059e3af420f8425082e452c1b38d351a66109c7fb81e9083a02546e5906d1f5645fc20584c11d8245745c586870fe63fca8a0c55d0c4d2e2e7608d33171541b6212841f012a372c20b914b084e3fdc0f483ef228241b43438ff2a2970484092850109823b028a0c425083e10741b38d33084e3fdc463840b09823b048ae8b8b8cf60b345c54f8f81022baa463c417233520161678f8f0e6607a42138425083e3c8420e84bb0a0213ec4638e5b08a6048410c841d07da0fac1b39149100620143fd88b710be23fc41d8875100e089c1019159029a0584763810d08d2000c1d38fb09f1f103c39981e9084a107c10c841d1f1e39547d5803106ce04bc03c90d390061ff445b890110762054113820322e645627c7c40f03d2109c20f8219083a0fbc1f683eb1f1e396c71b91551a0205340b086871bee395c0928565209a233c46988ff11e2201c437810d00060ea27c7c40f07fa109c20f8219083a3e3c3c591551a0214bc0a681610d0e11c40f4841f07de0fb41f591411d523eb41b3812f2292434c40188050ff6189c45b885f11fe20ec4408807045604342dd8009078945060f483ef07da00c403c88030ff622dc47f88d7100e4134761812f223134063c58d009f1f07a410c841d07da0d9c097914910061fec45b88ff1076201c113820322b205340b091191d8d1fd646e87f49f1700c42b287e69f1306b47c3c0f900c52e3e0a9859b81f205ca167c2cf1f1e3e1c21091531f16166c7c48b8f2282472c7be84130076452a8e5c3ed2393))) (q (ReplayFast.packedGroup 6 0xee290bc6e10edd4856208868f0af61922909c64d09f20ee2908c03901a1483e3c5852e81d303940748028a41b1ccc315520b8b420f3281fc431207d48261d992078dca160a902c4530771480e0288028a403032c37391ff854e421a8fec7ef10ee0f028fdc1d1105e22328fcc15b118947de1078c92a3eb10bc02b8203012547ce01891f188b60e9a8f7c4ad021d47b623286c0a3d718a48f4c3f509b5479e36c85c90a9e160a8f2c3dd076d478e46f8658a3b740a425691db021947863749086a3bf114c26c51dda05212b408891db8022213a8ecc591078521fe32c88df10fd475e15b81d4a3ab00b403b51d3881e00f423483b8a34f00c41d3518f8c06213a8b9c3d7226945562d08678a21b07ac8995107885a0f3a881c20916f943f621780570125417e05180caa08f0a2c7c5c5a3033d38be395835b192529ee2d083d08377015c44541b5836a06ec145491b805a45ca488c403208d241e334905e907b1abc41e4905883e44da480c41f087523fe1c88f8a8f1b10d43c6483b826620ea47cc035220d23c6378910291df1bc453d45998de216622cbc6f10b2d0e9e1c883a687570e441d543a587220e921d4c3910751120637984808e031bb438047818dde1e023c1c6ef0f051dfe377877e877f0e4c1df43c587260f121e1c393078523b62dc8c1884c3093c13043c187260f02475c257231d238e71788b9883e469a445c42d221921a62189154904b21a4412485f91f2222a417c85f105d203e42f880e910b240444244b9917212e245fc8e3117d056e483815a91d3241c48248bd920e22f242ac90710a920c64888830916f22dc48d485d916e217244fc8f1113d21ee478887a909f23fc42748af91fe22ba351c8ef0d45228647686a2911723a4351488991d61a8a25cc8a109710fde44483f6910f221c1fb4885910a0fda441c88b07ed213e44183f684db213c136484b909609b2871c0370769430637a90e28e1f1f5438750bd8df242f285cc6f92181425e22690fca0ff1bdc83f5095856642e2832c5c9212d417637c9094919b1bdc46650578dee415a557c6f5155d416637a9058a0b71bd483250198df2416a1eac39b07a90f361cd83cc8f2f1bdc3cb429985360a62169c25705a50b4612b82d08f3f1bdc3cf47998dee1e62228c39d08a11c3637a870c8e131bd438447078dea1c1a1d9c39907651e7637b879c8b631be42d850178df240622dac6f90b6916b637c85aca02b1be480b45af8df216ba2d9c6f90b650f4e1cd83d2879f0e6c1e7455b873e156a1dcc39907710ede1cc83b6876b0e641da418384b2060a35ec6fb2029122637d848889231bec248448b8df6122a247c6fb091d1ace35986bc9867178c82e48dd8dda30ca426c399109922d646e88b4a3a310b42064ebd897e3af28e7c3f9080613f246fc8b711bd47362ba857d0d8146a61cc83e7076946963bd865aa20b0e64882519b886a465e10886788ffb24043fe917e809f0134027517f83ca01e2882c3e7220945e62c685f2809f013c14551758bfa196a8b9d12100be0a74423516f9122457648087fd2297079403d5149a10606c28a3d06b0c4d44ee018911ca26f00b488e5135873244123fcc85f0ff1448e37f8c08a23b43c403b51198dbe1db288bc74109b5434e0229120a1370114440503584da1a8c81a884aa0ab05741454ebd897a1b0274fc00f02211f9e01887e69c5f46a421284271fed37c6455862a9a0306fc14548d3825e234a65bc82d10192146136886910a1202648088089033018c3fac7f51031229684d88a497332e4c6f881271c5d2e4e09181311d3d2e2e0d68062963f1fc457dc9010ff92bd61ce840c94ff00b416548c7808a231a468c8d100ed0b3612b82cc915322a446e887092ff25fc72f812d1bf525fe09481351d95245e394879a91cf00b489148d7a0aa089a3c6c78d042a19ea468c7fd12021fc444048c7805a220607c805e90b704bc09281331bf121664b18985043e25fa41ec6b50c2e16c433f483b87da1cf426d482b8d8246741cf840c905300140e8481d84e6085a403c367044d123642f883c877b111c360430381f205da167c00500bd0b2e0d6903c80cb0b3c20f80651de5056e47386a280cb0b3c212841f07de0fb41de815b00ca3fa47fa8741026607a41b3862911aa237442d88a906060c0426e825d08a60aec3be8ec080cb0b3c20f82cb077a056c03281611d8a05341b38fed02660aec1f6848c80cb107c0ed83671fda04cc10c80951b9a201c263806507121dc4800873d102344ec57d4065808a0d9c20f84271ffe10741f5878b0a7211c407c817900ca206c40e81ad116e217c7fd883b11021a1c11383c5040616348134807883e3b1415d836702660fbc1f688110602216c42c88dd11fe20ac403886e9023107c76282bb06ce04cc39e9001083e109c7ff878b1d8a107404a8dcd1a7620440498053105206b47fd86870cf62e2c30b901d05a203e453f482987de0fb4115883712022024414886fa1a60442408c3ef0406089c41b904103a50b2e0ad83bd05960b3a3bec039026e028c06842cb8596107c0b0877d100b04940998ebe8efb0b2c0b0814d06ce07a420f83ef07da201431488d111aa240446e8815106e216c45483010efa204426e4841857635ea408c36706061b54180841f044e08ac0b88095102245e46bd48118522) (q (ReplayFast.packedGroup 6 0xa2a390c7210e4610329d4c2b502014e9e1a5877ea74b16e447753a38412074a53dc3db00a229ea83fc399081e1032839cc3320e60eda3f3c3910fcd305e38e90dc98271b3426a8746981f1c4c3bf4b5d85de097a3dac7b506be19ac83f4b598cca1e725abcc0f16ba2d642dc8b56981f304c2df85bd181d304e60b85bb18254e86307864aa73f1c7c3cd539d894e136a952c7ff15f641a495283a8a73712ec218840ca7331a1421a8678a72f108c21d50278f16409a9cac045272747649c8d34d12014e3e098911ca71b0d843cf538b8bf61ccc325538988a249ba9c3c17d03160742952c0450fe221e402f806107860a74952538590462112977d2ef20e14df60d8937d0ad54e0e25d8530a703102c324537f898213f29bec8bd10414dee20584fc9a07340c6c353798a76475a9bbc039028a02129b9c46d23d9340e9b98d02a6eb12b49825373812e3b6a9b8c4c726df04dc838536da6c22202681cd0307c14dae87893689a073bcc1f38d031de14da60169367826201da681c41f1a06381a9b2c41f26c7426c9b0d3530871483e260811ca3af10c4907506da0822bec30181e5110a01e4252800523ae04727cdc4ad09b13d368208afb0c060794442807b00f204248364f4b87ee412426b4d03807a00b402290f100ee01e409081d903ca340c0958439111e224c43b90e707820f0c869805f08ee16340d080f11cfa028c065927901920ec423282551f363d2c3478f931e993d2e9368d058dea17c2681c03d1df615ec8e983b91e963414681846d08ca1a3c936c64f0c921c84936535f8af6489a973d223094e4b9a9aec89108714d6e309861108ce11843605359a202189a9abc84f111d4d564478436a6a71fe444c503da07a0f0a7cdcea31f263e6a9a8c75d09f54d3e475811ea69b21ec449534ba1de01da9a4d14d09bd14c62198530a68f180c9a2c62726873e344805341a486467299fd101112e10ea99ec02d267724048778078a67312b4442503d8b7640f299bc39b0aa6153c01483d307a210ac84b53358a76140297ec39b25f94cce2d2828aa66310ac1e850cf8722433a997c02f23e14cb6307867aa657140c3908618a653100c0479070a40300ec90053278dce421a8f1d1e311054c9600488809d733ae404953238c3607e2990c3e710994c7e07880cea63b11dc287504d83be413298dc02f2633116c454d1bf11520e9a98bc42724bd4c562a786c0a627087c0e85311898a130c97452ff8c06077c97f530f832a060a986c4ad237d4c2e43d8886a55f1fb49575309a37e228c453902920d2043400183a6a60f3f848df5201814648043be53058c062212981c54f032e060a93ec3dd24f94c063c58674a5ff213c4678626a5fb10b48d652fb8c06077c0e852f98c060742948c11d2522046297bc2950e014bd61428216a5e7140427e86e10e421b02978c72b06b61e62977c35902394bb647487448feb1fd40b952eb899613249745033a066189a974c5770afe1b02973d04907ed4b960cb855703054b8e1ec9134a5c300d423491d30196034437380ff210d4b7e23b8ba4a5bb03ac247501f874e407c24e4d018372340296dc6df0b054136301904ca5b3057424552d789664b56214884ea5a7048c25981530a1e22c4459880910f6043400483c0a5a349c403e52cf86ae324a966c13120c14b2e109821505154b26231926ea58f058c0b2828aa58b11348b052c38276028c08e52c1a502075295fd2b9213547f684d8045084a11dc8fe52bd81a2057494452bb881a04743968c92a5731fc457d91d4a56f032c94480d0a56b07948bb8078890b121422852b3814a120c22852b183ca189a957c9030e894ab60a984b302194aae02980550515476621391d8a0ab057c82a52a981464a4c83852a7a4de1032952c189229223c2951ce2f0a7141861c99060a54319ec2e3867ea057180c0f281d5205601ea94fc5390a624a763c58544963f2c7c84d527f873649fa82fc13b20bd4a6e02d828aa53317f43135297882a1d8c2358502a52b183c81f52938a060474948c35911d54a3e92186c0a51b0f6401e84692517032c06880df25130a9c080528783ca23fa942c55d241929ee2168a7aa50700e40425281857a0b0481a527f8c1e474292cc6dd24b149f6208857b21c549ee23b9274a0c3116c830527981921ba406552778b1a170a93ac4270b220efa939c07924e343141d4526f8c2649b630886c0a3c303248f080caa4d71ccc26b526988ee0f02933cebd0d82184c20652658af6474a931c885116149861cc84110819497e3048884a49f493c53f525d8d76122a92dc1a100c14556307842d0d02455292cc2a90e15490e052845081a7490c86940cd81a6005c066525795f649560ee8078a4a710442bb857f07623af428186330819494626486c0a49f1fc457d9244a49b231445e856aa49710543228af58ec61d4475e8af50d8149261ab88eaa40b00f49025247a48629fa922c1dd2265490e58f9132a483105491fc75d0c8948f63998644a4771fec03e43c5892a0f1291cc58d078548de3f287e30e3e1e7a91ac35b0e561e7a85dc579217548ce2a785aea46315ac917c8bf111148b6223848aa457183c3428648a453202c1fb52278c1e1a043245225895a0442911c4a709b148868bb8076a43f1fec03b521d8a1e486e45a887ca43310442bf864d0dc2) (ReplayFast.packedGroup 6 0x54462238488aa1f129c96a550d8aba474a33ec315249119de33e84050ced428ea7e90a325ed542e20c8084aa13028c08b5269884a49a2a83c5870822160aa82c79d21220d541994b9990b62e62a81c6c50b7e540614f87009e9f16dc34e4e1b9c3607947a754ff8d9e097a831c5e920c553f6364825ea9f70a8ca7cc6e3210d53de3e582af207153d62798544a9e71b5c38354f19086097aa77c71721b953b61af879ca9d71e943898780a9d30cc4a73c35705a5539636c858a9d3f414c81481d3039e0fd474f54e38a0653862ae84530755537e38e8780a9b31b74a6c54dd86a60e1aa6dc78b0fb95366154870ca9af0aa436e9086a9ab0c9c28154d38d221d7c32554d1a1b6207aa67c7690c9553368348886a85b0e6c1ce942ca9971ecc81c50eb855e1efc8755497895a0aeca4b8cb72745532618f8388a88f511c03d54c791222402a62c4a72639530e098807aa983089414b8226a97f04fc04254bd9202495e92b8890a97700b403c94b995f652de4489396a96b1d9c36054b380ae00a2a58c4090cfd52be0af80a3257552b61b3813323154e8e30493a2901b01144068900a9572bec404807700064ab2a54c1830051523e02b8897291e237c1fa8656a3bb0aec30491dca94f453426d54a58bba0e32a51c12100f552862048028a93f13b40684f839c7e07847c1549d803e16141e8487f884e21fca35549b80a20f429a9c54f0b5920369a9806087e70cf441943f187e200441f9949705762034a4cc82d03a9525e15d812d022152560999164a92704e47c95491814203f406754438c12510aa47c42f112e223c46f88af0a2214340a6847101260f54101858d0cb9523621184211f854e061fe9380a91700dc1db54898e8217f48875487831216662a38598a90b0c843b85125886a08448925483886a015c2d383d0a07b00bc448888f1126434443b90e7207a0ea28c9c4cb058e464aa40c5fd0c0e48c2a3fc60f082a4e6c48b840ca8134fe4a0448838c06078c15d83f71106202c4168111001e4f0aa3ec367045548760228477243a0f02a3dc4ad024e0432a3cc133094e445aa3bc12f00f951d60ef8603087a51ce7c68626a8e300bc1d3546f87ba438aa36d38711dd18be20a840b0c5e140aa35c045078551a63998624a8cf07ac03c546586e205e2a31c5770afe3af427d546182624c6aa2fc0eb09155176098945b89b6488691088aca8b302ac22854578256472aa14c0f9285151568668076a8a7080c0eb545186f60932a27c75f0c8d4d4625d853b26a15136098904ba09601eaa25c51d15114a6e02c929aa893104c1d95447a1de24029bfc13f26fd51160b0811ea8871dec32b4ae985762ba2a20c1dd238150fe01d83b8a87b011402f543b804600640675439975e12645d053d7a2da4f5aa1bd13f277550d61a9816704ea0e1a8e8c39b23a150ce2a39034a863048c9dd542f80ae10bc1e7520b885a482aa16c0e322c150ae1408271020150a603190e7112611028c9d19302394d869b0805ea84f4bdc8518260a84b103c1dc542387864d3421d5421829a4082a0fc23f07115076207941b806e0ee2a0cc7690ece1602a0bc1470199505627686e10ed54cc62918b9786c21e72562c41702920212060d1612662122a058c0c1016200a2178c2f105ee0b945de42ed85da2e0456082d715892e0617682db05c22e025c6c5a100ae2dfe24583d485db2b0c5bf82ed170d2e16a0a8b97170a0b5c5c65415a82a2e1c1718b80a82b0b741778b7e81c3101c06ec0e101ba00a2a09c02f00bd50460188078a423095412d9210a81f00bc665540d8ec213faa05c80b112950262b283a8a80f1a0c9d054058ae63af2a01c0e70051500620584030d0e167433c53ff8b4e0f529fec40b08061be437b867ea7f71c4c607874711d2244a21fc421087d4fe687b843aa7ef43dc1d253f5835a36529f9c1eb03d2381a9f8c40b07fa1a0c32252f78d924bda9f7c5bd162d4fb64298902a19300c48644c2f8816100c611c6f90dee19d260ec05907a12a3e5478c1d185e12546114c1d8932125c60e53eb8b9641729f4c04f00e54f8e1d98588a7b72d6c60885bf18314726791912b23923c249ed93e2a7cf17f4211884ea2bf1d0403d915f10014f6e8e48f09081e4f6c79653e588823c8a9f1c4111e7a104c8ae8e12a7c305342388512a6af4d5c21e53d7912a10f28e4d1c91e454f4e0f58628a79f04ac256810ca097412c26c51c9a79e3cb49e983ed27b647229e9d3d71e6a4f4c090843911222bec7f093bb1c26106420b8143026e3cf47968ef91d124f7e3a093dd895a136a9ebd3d7279e3cb29ebc3910872224457d93cb27ae384a9edc1210262049c7098e890832104c79e8f091e460e443018f931e6a4d76210935d27b3129c2108884a7af129c20c93d5a60a3cf29e9d3cf1e5a10e44488fe11f263a249e8c4ad024e46fa9e7cf23082a3cf42078f09082e384c282c1e5238113fe27f83fd0a094f3609181eb00f54f2e0189366a793412426f510fa21e01f29e3c42508ee4b4a9e2c0ff04c603229e1c60303a94f0602283c0a77f116c9dec43921ee0e9a9ddc03100ed4ee64118888a76f453421e53b5831216ec0d9464f8f3a1e5c13886a70e15191e32383ff0c9d4ece33393b1833616ba9d7c5e303854eb6263811aa757146c46686b70d791c8e0149111032a)))) (q (q (ReplayFast.packedGroup 6 0x10ec44888992272224c44f888f10ee410487288970b6e012c02e83910c06077ca36960503f6221431482050412081c2b385610e2a385c810814d2c4e12d4b1681b91f1512d601a814d0096262c25a81611c0e58346f644b5806a321c645804b051a03fc131898b02c237b425684b51c1e056ca0b884b08a603d423d849c931709c413a8e11091e059c23b80a3131600a2b16cc8920aa37b4ade92c71c21589e39984a503be008c0bd93c3056e589c703961d1bda12b40848e0f02ea051c1b18332ac3b04e408e5603840651b646f91092082439430192fb28da221400596032c3a196aa36c60303be581497d82252982002c0be81b30786207c461946cac571574b02562988ee57b2b13c2e922c94cfe8c38e0a900f07a440344afa212108c2579602822b38148c38e13267e382a077c0fd014203ba072c0e502294cfe20f933f209958960a9960cac47051c27e561d8a120f028c3c0952c39451e2b2860303be461c0029146ac3b587470a5621912e237caf1561fa0aa453ab0ece05085e012cb0e8a7b07b60f442c68441112e237c70b84232bc5587670985652c37110444890e52c094c2622d84ad024e4c22b0cc4ad025a220a8c3d04d230e4beab0bc0eb02cd4cce1ed88f926660f42b0ac357042d579e0ed95e6ac2714fc60355e38c12578ab08c22723eb05348fa560f80da2a62b06c12522c9582e0b29609842a43f2ae8c42f2ba1581e84b8028ac0b077c81856038bfa237c884910103be082494c86290cb619641128227298253aca6893b4abfb12b4afe560182f2229426f55ff8412196aa6ac77d026e105c260937729aa4a4aaf5d5eb0c5957f609384d8a97f105ca5f55fb842a059481055f9914651e2aa4c4ad2a9157de9f3888eabeb10e48edd1db111d420e053811e895f077c10484af28ea0894a60948721064ed2af9c13f2be3130428155efab76223a65bc1db024a0aec9d18cb72b6957b60a984b30a1d57aeaf4822aa22751e43a09112abd3439441b55e786ce049415d82271d3e20d242ac85510954ee60518137019523862639512895f08240ef85fd072210a48f18659095e12c446d88e121ca410424686272076530411285670ac205f49dc81b2abcb4bcc20655e384121962af0c14109fd04561ac811502cd577e09b9508abbb0dc41155473a8e610faab7c4172add576e0978174a733183c9cc54af898252ba961c4c125852e4e1b5817490b701d442d8b92abb3544c0a555d7895a04ac26d47f38fe64082aeac1e11b5d574e1fe840b0c95574637c86fb00ae0f52317c4150c8e18bc3264f95824204bc5c98f931f29431603e90c5074d526601881290576526403e55cf83c23bf2ae6c4ad094e35faae5c4230842401a6e3c423083e371aae4c41f0842370aae3c1f12b8b1da432355c383e2533a933c41524cd570620a8645081613eaabac3f92ae956fe20f903d808a40f2adec4212b7712cc42752d5894e182496a55b9808a4762adbc4ad094e3b02adac4b302a6043aa96d52d09b556ce12a8257066956c612d8257023956be0ec95ad88b64322ad5c05d013956a62198161045a024aad3c4cb24a15696938954aab4705848a755a1874e43de87b8440ab3f10849df559d87fa566e205864ca3974f2c0988afb1122472c21c5599912210faacbc42121e152be8a7813b295d565637f84a2ab270fa41e855918866024a202c3f9080a1932ac7c6a70d6a161aac6c5430a01562e3bd8c40ab131bec075828a9a0b1be46825587854653729ccc5a12731469621491a4ab0b1b7c2c35583825e44eaab6c0312ada2402ac0c3a921ee10faabfc4232a0b43c49e551dd825a4772a44c1ed29114cde3589336a5a71094969528da51a44d2a4bd0b32a09510e0ed9496a43b109490e4b818852510a178c2f117014806900943eaafb00bc44050a3852a428a1f8c01307e151de0169476a78b00d49e2539984224e62abdc5592ac1524601a9490a9fb0a54a7e54eb868253aaa6fc34729bd521e2dd9486a7ff10b49ff4c17868e305a478c5bb11e1451e8a383a8aaf310cc0b2835f01254dde20b9376a9f70c74a7d55778f924302a24c03b289150fe209943ea12f1bec84b50958db24252abac4050c9555ce12882530c120752ab8d56d0875533e20a94ceaadf13048e8556da1ee0ea2a4cc8030c125262ab5c371044d55a60ee90c8aacf1da4aa95565875243dc9cb5563894e143aab0c72d0c31430e861851085ff079c17f555f8dce1602816d02d0ce955762a785cd202914de01d8536a29f04ec8a7555b87b2438a17fc251049e04bc17f5559897e4ba217fc36705fd555e0229412aaab107ca35555389820504281555188ee1094287554f856a1c2aaa6c43921de530aaa5c03124a955269f39354aa8f10e4aa2d3051121550e22d9222aa8302bc014553f8dfa54f623884a0aa7700fc440553980162202a9bc131237554d625795338fda240c3a3553183d623fa8c6c39d23194a4e20b814501461304949936eaa5f00bc9df552d87da10e2a95c1371f2554a62ae9474a35b1b6c38344e18732118427091acaa4f108ca92c43b0ffb1ff444855238726129c212884eaa4319e433b83610c2e547e291879aa35300f48d4551d8822460aa8dc04524d1546643b9268aa2f136421093b6aa2b00dc1ec83b2a6ff105c9bf55138146047a8d3c453234d) (q (ReplayFast.packedGroup 6 0x63c0e144af86a20e1208ac351042d012608a84af228e0124770501fa9e2215a435c3a920d618aa024c0491b1a00bc1d083911e4a3c8407c91fd1e22015c21791b11e3e4cbc22d886b203e11c4b3692d51e4d46c6217805707363c8401c83a1072246c41ea83cf2cda16341f48f270b3e16942fe84290306082401491e3014658462598e82a36300e4238968090e705348a74767888e1af4064448d824a591c8d8962480930124a958e828093363479280492d0e3c7a024c433005e01244398875220220b43fc909b11023c44005841709760e6c20685fb26ee076466c8cd520763c9c88584630ecd01269bb81d9028a12ec20b80f919ae334c219802f209e0e9c1d484530ac2590427e87330a763ca41b8848d1e22426c3f887f70fde439445b88770c521ec41f786010bfa124c024448d882e4ddc0ec839b081a17ec88588d511b245b4246961102ed5a2e2e583d4ad1317f4213884ead0f049c256931aad0b1f641c45683a2124e1ab38c47713d958be23b848913d957be00593c291430d543ce44af822a451c257962f1142108c77548a1895e59c4b178d8511420e4421d8891111e43447728eeb2bde59f496a8ee2acfb51c422994d491430e444508eeb1dc65524b3cd52b1cf5228621c84bb1b0a224487290d128e23bac2299678897312e445056798bfa442ab3bc02f281158be25796712cee59e4b178057005e10d41d0967d084259b423880f9203e114c22d80392cf63dbab3ec3a12cda11c4772843f1122223c86888af28e257b42298e7b29aa59f2b40d01f08a659ee0a281c6ac5f58bc3288439005e5024b3d8edeacff129c982567b805e224486883a91126439c4478877008a51acaab8061229323c40c480f7229159e6b3b84af2cf2015c21a83a12cda120cb3d90f72cfb51c422d8ee2acf757446608766acf358f476f4767882e12ec3b3846b25f959de2578d84a7934f2443856758e5a0b42b39c15309661442b38c4af1dd11d9e20b84bb25fa59049bb876703f159b61e783d50b420fa2b33c5ab07a959960929647857656d2a10c0a302cd47e6220889121a24cba826c14509f912be25791f92c8e110444890d1265e00bc44890d107521584a3886d11126439c44b88df221250848268f30ac8f110444890d1265e3cba8fcc441095e47e4b2380572cc9071e84b80d101960a9c0e3510ba6ee59040ec910aaccb224c873802f11224344a388453113244e482090e5232a599c399966d112243948ca87330c064344a388453111e105c1c896650292140c25293e7110a59be2108f38ac8f12bc8fc889121a251c422990e507224654399963d2c8e59b625d9640ac8f591c78a51f9a3f212bab21c1f926ed47e6220802f0722224444b889321a2442446f90e728e20ea422986d12c86108c10495e30c12196c442871b094a1114b3683bb23f2597411251f98a8e1bc4a438ceb23f159b6b3680f126ee0514b2081f9064e0332b36d5571e31590e7a1802f112243441d4855d2cda4ddc0ec889321ce3e1c02b84351126227c44b9109034206b479e85a107aa03e423884a10dfa17c43438f4506e2590ab36d63d1e3159a60f4947ca09b108c82641b982b606e2b32c02f1122226489c889321ce4104b3480f91102018c00592fb0406087cb3290fcacd32244868947108a60e44b3454219126439c448904101f22204031800b25f6080c10f9420acd71a1c2a256478842591ab33c0f91102018c0059666acd30194b23d0e50c06465444287332c8d46563019194accf4bec101821f204259960a68176acc7076c81d56618412579ab2fc16f157959760ec9376ac6703e4b1941cb839608a2b2dc2bb024a2b8ab2cc471203d595e0928178ac87089c1019421913244e444990e701f222040bb93d1807e5082257cc63095d4cd625d9334895f365422088911fc243942578d8f23d6361c7f083910286180c9ec8d911f2631769e88d70895f317463096431b2e082425756438882223c44890d1208243949bb81d9082e317c1c886030c521cccb2b845308d6118c1d3919d000a4f0c15b92c31ae256f46c884bb2736590c8c65657a9aa59046b884bb2b7a3642b2ac2b70601594e10f8176aca316841ea564f864e0342b26c1e90e82592e2fe8628ac930e6c21794aeac8f1294b2056458a7613ea8f5c1e90e8204cc8f556438f221cc2b20c417028a140aa09c367270f08240ed8226a49b19cc1ea45978a8e49342cb5147822a0272826c5fd21a251c482090e50722077c104957325f6074caf188850c525304113938700161c5c19d86f1088a504c0ad80f3109512be9cb888f10ee225c4488423228e4134257563f82b62314478563d805e4d9298fc09f263d045604a8114a8db1dcc3ee4115991a0452826d0e507220824826946c822b025408a8e0cac7741249865639895a4f9ab1bc497141958d623780cea5eb0a0497a563388b6407ab18c2ef214557be7728eeb1cf610fc2fe95eeac5f107c2108f5eac5b096c12a80ceac4f000ca3d4115812a0452b01c43b225a089208ac1151c294cfe01a80fd0142032a8c3d55108ee12c40244f8b81fe098ca0b498b80020f0225ac5912bc501261df83c1000201241d483a711de1b4422b91f8840b076ca3e41b9840a081c42541159c0a4cfc20f81150b6e01741c8843b1122225c44788772c064cfc08a9187083e) (ReplayFast.packedGroup 6 0xe9c090862eae4b048c0988ebe8a0b0f541cd85050b5d239e47389009f2b04c47ca57238aba55c2b90c76927a55c7e28e848aa96b1d54a5a56d18dea1be435286b12da15c760f28f18ae230794b88571b8c6613eab8cc463014a032ab8bc1311b1d30660988cda982b306460a85bd16b5043e085810f001e0fd40ea4ea3824604bc7515715864a033ab89c01d01915c460f08efaae1f0c2408f570d87520e9c317c55d08a618bab85c00924d15c26391819905155c1e0f08d86ae0b0784779570385765bf2b80c1f122415bfea6b80cea51f105494b85030ea24a3ab7ec3ed07de21bab7dc1f10c8e1d9493656f98e7a4e72b7bc4152586453c1ac96b9ab8e324c47586130c8945e60f8944e9b5b102c28143158aba45e20e7c12f024636b46c092c30c0e0adc18a830b2d72073ab7ac73d09bd5bce0ec921f0ed2570c2bc95b32ba6140c2318c6324dd5bc609188d0addf048c76756ed8aba5602b75c68f03b2487c3b484152b8615cc2bc95b32ba655d4204850308c6336493356e986220342b73d0d32d3304c479755efa1ee0ea2ae2c74b0d8154fe8698efaaa734484a40c4532b414b063b484150c994a968dd8f2ea50f363c0958d708033008c00c80caa43f1a3cae251218ed218ba25cc475097143be34994891fe13e2e0a38f8aa1a7026402f491b827241c247fc6f90dea17da473d0ef27951f9e09781311b5114162aa840c88b340e438586db0a050afe0908f9281e70954b4c405fa50e03cc02f8f2281e7017c07981e511fe364a15ec7412a5903ce02f81e501e505c6a9c81d081e700c403c8afb11220864b4d88ff29021f9c2b085671e7e339c6718f17087e3cd4301821121fa05340b080f31d1103de35a82d280bf017c2828d8c80bf00c40f280790ffe439c28285b700be03dc0d081b7037a434c47390fd1e2103de2db850503ca017c01880790ffe439c07b90fd21363c4207bc50503ca03dc79081710062079403c87ff113e1f9c2ae85050b6e08641d08651086a1a2415e8f1100ae1684b3685f101f254fa15ec031254905c6301803100f21ffc8738803105a1fec1c88f27243e543c78f92c32afa0adcaf740f78c06053466b8cd30fce15842b381611d0603ce091803100f220048b687ff21ce200c41690c901f255f47c3845702e2002c0208043052e4b0202fccd719a600c403c87ff21ce200c41687e70ac2159c86482190406180c0e992f9056e002c0be912100be03dc07981b11236207c15e82bf0fda3a0c22c92c31e3d239e66c8cd5029a41549638e831e42048c25988e6adcb21dc3fd56918d265b6290fce832d22048c90f56e3824605ccb70d09d00ed5b7e1bf9258adbb1c1496356c9a0525b2404956db8f924962b6cc37f049951b635286af0dee51b2b6bc4cd081948ee96a81352475220e2598129110556feadf8900adab1cecb2556d3ad1a237c44b9396ada316242fa56cf8d6e1daab66c6f70ced5b2e25384d6ad93053408555f7abee4e5ab63c02300320342b62d14f1d8d5b0e22d8d8ead83129c6d556bf91224394b2552738aba49cab5ec6f50dee1f8ab5dc1e522655ae6101824cad6f569c08f5489826a5222b57c5f90bee153c2c4548180625202952c42525495ab615d81291d3e48eab55c057079d5a86091815322e157c639c84daa9a31bbc3788656a7a713040a08500a30f04ec26092a88c0f04ecaf840498092181c774515ba1de4752024c04903ca5ab48ad5165824639ea8adcee10c0f012430380750139181eb5780490c0e5adc7925047828e4cfa303d6af0c0e3c927c5c3f9080610cc8e796ab0a05181e02480312d5e519c400916d0ffe41a43fd88af10ee200c4168cd719b2334c66a85612d4215940f5804b00ea07ec30186071e4e29ec78891f321923c7c229915b1de6051c99f8f8b25964084823814d29a2461c0b28f20a08f3c9c53d8f1123e63c7c0a38cd719a6012c8109047029a2b1c8c381231e4205847415047828e4cfc7938a7b1e2200d466b8cd919a633540259021029a01b48c3941701963c84131802302ca411a8adc12f22ca0534810914f0406456c74146078c0600d40189467100620b4884910119ae334c0f5805d041240ec9d193d3100e181c113822502f60adc3998ef31e220d8c0d0839b07b60cbcaa08072ad6f07ac3f35187884a461ab5ac2bb1d3d4fd69fa8f3cad6710840ee90f4ad6304ec27f56af80920774b56d1c100915aae3b08542a81b051ca0656a9883e43d2b53c823036150860509420aa6b0d3c18588ea8c0f07ac01894671006440494c85610ace17f49e983910ff65a2438a91092ad6181c403950f2a695a9621295baad47415487e56919e4e5a44741545582465154b4f56a18aca3c8aa68ccd519b23402303c03128ce200c46f9109220207ac2fe84270cb64f4ca6082270cb20894a75859529a206ca258c6070962213ab4fc12325595a7636f8588ad1b108cb46569b884643d2a40c41f254918163029480a4af495c9cb569985460a2ab4bc5d30d2d5a567a68890a01b10848064c2f985e44a2b49c26301995a462fe92d6ad1f0aec9d1568d8bfa1962455c8ab0c595a06238814d2ac5591e8b08538a6ab58e42119354a4bf497c4485545895a108c9abc60926ad53c6aa2843ea3c710fc9a69268a3630e44aa348db910a236a8b1c74122c5451e449843ea0d7))) (q (ReplayFast.packedGroup 6 0x1272718c53f0bfa38c47798139128a3ae2718c02d00ae10bc2fe81ed1c62443ab79d6dd007a015c217839b07ae5aac1e890970b4a167ca5452b5ade64ad446c56f3a3a61574958c5fd25615586217839b098e0584470956108195b768698f02adab1d84779478f8fca1f84382878f05155a9e9199019005209fca1090fcaa7b07b4b6a550f801a4f62a25c0072c7149d602b842f20be05cc8ec814d21fa08cc11d8a5c95172a2c93a92bd847643f293ac42f28965aaa8ecc58d0b7a54f41ea4a51a1fa08ec11b8a5102d62a1282fd397112e226489c88df02e647d4b464f8ba45a140a2aac5550b5d3d2e37386c0911305ccab188af102512deb6e87e2820f041c25b817711120a5cb534823909e534425888891192208c2cc81b10cae0a7c28484a0908f05e40b98297067e211a75ccf1f2a1e3c82718c59b2316053416e8eb898d7028c8a7813b257a417a26fc55d1c61017e04b805e839f02646c7405f98d6017c04c8f8b039e137cbbe8d93272e22444478afb10ee4764000971700ed36de2fe913508d2474c207855d253218940f687332a72340a26fc0991ad21644bb492751ac9073e01e84270132073c6db96bf1b2a10442bd868f077210e4229889115f63f847a581d90c8e1cccb8b84df1b1d5afe9cb889115f607947a5d4c31b1d36de21381cf007a0e4c04c8c5918ae35946db8d6b082215ec347977b07723574229846508da1824099926f0c8a1cccba78f4b1ace55b6252843324c136de04c8427039e359421b88911b6e5afc6ae4db7813236da0e7c099226a11a48e9840f0bba15742bd85e51ab610e44488afb21ca41040e781e51b29073e03c807b253200140e75539828e140a98bc73d06d61eb2635c05f0132362402f8c6b2eee0264bc188e71b1d36de3048393262e4f642568d67292635626d2d1bd1de531ae02f80991f1631ac6c484271ab63694869803103b23654ab6913b0aba048409795391b0d369621390f52e8236da635c09900be5e0463595b92e0e105434781472de531ae04c805f1f165e0421397832f1643d46358c692ec63692bc5c4272f1304bcbc3d0f100f55e0e04c805f1ab550162bc9404af034cacbb8c0991b294cae04c932aab7302646ad532b9ab6434c6c44f8baeee017e04b805e9c6317f49a2405f884e4cac9b197812656026402f8e31272a384a718c411007a0eec10c857b0d1e474c1dc83b508a611942368e311a06323464496fa9c63109c7078c8d191210e4099926f112219147f0976e80bf5e04995805f07263e2cbb493971122223c7f090e510ee5554adc86f10b2639c464f8e612c7237f4bb88e3102723e4c96a8e68aee317f4099874109b6189426f84a909561b44bb84f8ba6563e2cbc19397111e21dc022839324d238547078e112c725e16a498decaf07109c70a8e0f2d7e381a7c5d781265644d48e9840f0aba5e0c3288c8d19123e2abc1c09904320eec3048d031c2a078c9a2578180be4cac21393631c115dfe0918eaaaefb0eec88257698776026488256e5807a051c89a846923a6103c2ee85750afa179475e824d0a060c74a5a80a501a14cae02f932b1e063834bb481f12efa3364bbf8f232dca3c7abbfc1470ed256ccbae577daed2336466a977aaed300b477997052ed15dee208803d0af61a3c1dc84652df55d762088399028e1da489a846923a6494cb75c4030a054cae70693f91e493e2e0a3846923a6103c2ba857d1f163af4995907ea7f300b458f917e80bf025cb1e805e90f300bc0a3876927f25c3202fce0d00be54dc78f405faef63834017814700be07c43b4862f10f256e4b86887522ee01e4b758f2280bf0e8404c975d00be3c92baed75d1cb15afe0f196beaef7025cb1e977aa4530aec914577b808a3bcc706812f27765de63ff90e72af948a625992292b695afe3a096bf086d5dde04c8d8caeeb058404956e5ab725b949b44531898e0584298576b8d225daabb9c7690c5d5dc63f688bb0add5dbe39984dea6c700b49b1576d882a5c82a34c55d28d1556625e955890f721eca8d576b8eba191ab22c4bb2c8908ce1198092aed32c7ca3b5275a72e224444b888f11be21dc93a8471084e0e4c304931725aa195c25284ad1ace1ddc6ac843302c214e2bb3c6910a895d9615b811eaec71da40a381f1082a1a3c90f95c32ba655d42b985790812140c2319266aec3131c0b08118aebf0584470575d9e06434cbadc0971c195d66051961caeaf12b409395f0a6170e4c253930b2a355d5600781d6aea71d0426f57518aa21862ba7d2d511464e72ba6c12300f5215e42b90dcae97028c83657498ec2554aba3c399006e4442289c4270ef611dc2895745a3ba223aba1c80b112a4e5ab9fc1232b2e01da7c5c4691f1549762c2818324ba0f5293dc5510c321a9c2c1514790f649ea0e8c60910061fec41688772e7e074243dc87b228d5d0621190f300024e4ab9fc00b23b14d662ae9358ae7b0794704573b81c6123ab9cc54318815cde0f08eeeae6b3e3494c570b88ee054caf684b3024a22ce45888b3101221ecb85810cae67182496b4c85990a320c1455585873e0fec204864b2b0a1922b98c6b103055cbe1578a8eae5b108c2108e6cae57049471856ef82625bba85ac1231da12dfe35590b48d671afc3598b7eae5311dc1df5727824604c4742462f80622bec86880770752) (q (ReplayFast.packedGroup 6 0x37cc8278dfc8e0b10dc26880f70132208c4438a51272e22444478afb0e0a4a1c03b800718d658e46c74705807a015c1cd80990146524c0b088e100521f9c3824c6b813235c2528c88708464dac21d889115f6475409089e182463e4c74248878846474c2ae843b11224394958482380ae10bc30d865101324ad4411841b0ace0fa41e890d30b1a35dc32b8db29047108c04c95a321a610e46bb8891024645723c7c43b0246456a21bc4d101ee108c2fe8651013229447338823086e359c448888f1fc21e3c29f8d6528f235744438eb91ab1221e253803d00ae10bc1cd80990146221c09c802901e2161406583d508a62784911478f9ace194401e84691c6231ac6ae8d59024a1e3a411c65109a203dc5288e67007a1ff402b842f0736108c04c93971122225c4478fe111be22bc411853f23ee384493a845308ca0eb46fc83d50b1a1614b4680290406028487e816704fe16bc2aa86b52dad37e623889e12bda488c6fc5275807a38448fb9275272e225c46f8057085e0e6c328809907aa16342c2968d0052080c05090fd02ce09fc138942b0b5e1aa43868a8ea4eb47dc9cb88992272224c44f888f115e00f4211809908e227840e392d92bda02ec6fe80f924e91ff602b842f07361ff2995d1d900c54b668fb93971126227c873888f115e00f402b842f084611c484b89e12bda033c6fe80f100c6476482f51f78132208c328803d00ae10bc1cd80a3005216141ea89e123ee04e40e38b0f08ca4b6495e51f7a72e22447f08e111c1e51e47034823a72e224c873888f007a11a46358ded1c22108c2fe84b3104656ea733c0991ab6108c7334eb9824e1e3a733ce09005e50247094a5181324d6495a939711222bec528853f1cce4a1c8a54e678ca24e5c4488afb007a015c217839b014600a42c283d513c2452a6d5d6c11b512946328939711224394447803d0bfa11a48e98e3118d6157494c81ed1b5635d4091878e93c3048401e8099038e119483d848b01d64af45288169165d211e02b842f07360fa43fed6ab293a581a3f1c6bd07a915863fe843e89a3015c21780f7013215841eb913507a216343f188471d7213446b28d590caf049c21185fd13de552482f814d02da43f495e823713c1134602b842f07a21634b558471084617f49cb88971126226446f889f22725a3432b820321fa053428e84d113de03e42508177180e1e9c3498e6693df049cafa44d1a72e226489c8893113e223c6fc80f902e627bc24e84d127cd211e07b856100ae10bc1eb83d10b1a5aac89a803d272e225c46f968d040643f4075853f091611941db85c7180d1f8e1eb913501323ae4b5f842326d64e5c4488afb23aa048c742456181ee4d643f195b90846186c328856108364e5c447889321ce159c4238e391be612b4aa488239046001c4404847a72e2244868932f1c1d159ea49816111c2558487e86b523ed15862db8e09020f568c21185fd043200bc21d8891112e223c449889921a2237c873913928e20ea4a6885610ace03e4440845700c6010c0208823190e37b408388468fc74cac07b935900be1f8a411c00d27cd1f8e9cb8e091126227c873889711be2244868888f0b6e108c2fe8219005e51c41d485610ace0e447088c8701f255f422b80630086208a1bcc3790fc54d6695a80992a4e00c46c452b5805a549a906c55d241a13ea07bc05f01ee3c42847c80326b2474a07bc0f72eed3afe3fd93ca8feb1fd4031492988d2474c207814709764acc83f85030aa252d2443c39b014604e4014858507aa11c40e3845320f61274494889f110d38c601e8057085e0e6c23491d3028e071c1ea85852d4d1e3e81492d700224ab2163c0a3058e587225bc1332ea503de70685fd005a5b7401e92b51c6212dc3c7972500ee20048b68ebf1de6423c2a2837f291200b4b928077100245b402b839b01f205cc0a690fd041a083c11681e5221e1ccc5678a6b015a02ec0c180f7065d423e01692b52e4a01dc400916d211e522695e93df829a166a847cebf1de600b4b9280771002412478f93df1e520dfc5f78b0f005a01dc400904922da1ffc8738f231d06335caeb80f90e7e2a8c0b98f8701760cfc0a7908f17914f7eb9293de9d7f00b4b9280770ffe439ca448ebf1102002c15d902a8f1f015c1cd80a302c23e4c470802902421c1615b817b205512de01692b50736015c01e9111085e57442fe83d72d560f4424385a51d725c9403b8803220212dc2a2851d0a361a4c1bc90fd0466083c14587050bf251a43ee44b7805a3ae4b92807710024124401910100ae10bc1eb83d10b3e1694b558483090e0e6c01e9111096e1e3c34985c7076e114c9ef8ff11f363b223c7c02d2e4a01dc40090492ba21e3c79493df9d063c7c25695f0a1df08b487e44b78bfa3bcca9e90ef096d1e3e1bf874f0f1d12deb928ef303da12dc7f893df1d9112de02b842f07ae0f442d296ab090e0e6c88895d10c360de43c787330c5615741db83b5153a0ff43c384b70a693ae602b842f07ae0f442cf85a5073600f405194a89c6300b4b6e92b5007a015c217839b0ca25bcc718972500ee1fec8148eb907aa1614014809f1d064ab47904eb9915e17f42388e831d723c841f595ec9c6300b404c917f00ae10bc328839b014600a42c283d508e2200c3fd87ff100220b444f916d1c6204840e3845301f2) (ReplayFast.packedGroup 6 0x4e44aaa4d11869e1cc2687c8cf000a414c9e14d0795f645fc0038f4c99ff015c21783d099e71ab435f825504b611bc0684cf1a72e2244879904119db001481d4cdb88624642667c0310aba5692662c60f2735096612c825b073652ca655c60f082a4e6a60cc09900912386208857b07ae0ed2413d03b0412209c11246b3a2ae4082045c6b301163222359c6b3227e01ec0908123183223846554cbfa25a110265dc4110af61912658c45510bd1ace04586b3191132be1f688a88d6707743594ca9882a051c3b484bb0a05326e4de82d71399022e04a808a990b050c042408b8116020403f8a8b84de09f412a825b15152df612b825b022e56c404384072221022e3598c8504b2096c64d84190072542c654802900ae02240458c5f281e333c65786b3043209e4137880d035a33946588b7d0d1a0e2c679837116f132c61048cf10c1e1a0491386790b962e72654c6b3195232be0a181db198932a60a1821904f209bc1c18cc5194b0d9c4c24c9b8d660864642804919953216642803b18f6326c12a825b0286019c0644c9b990a00ec137827d04aa096c0a18a8a992f06b44064c91950605a45794c858d66086413c826f070633143598c7b03b6012c3598367007609bc13e825504b6317c08080f914c602040644c8388d236ca63dc3990076444263ac1e5238931ce0f28c6d805a43ca633c1ef26ed315e0a38c668f1f10e49a6951a8d67330412c825b0d66320c3c7839918ae015c62dc03d0051315e04c825718f631d462b8c6d2ebe107c62d8123007a09bc13e8101087258b4448845308d23f847cd8c7298f700f404c827b04f209bc13e825704aa096c63d841f18ee326cbaf8c85020258b4064845308d2048464b8439095a468a63dc399007a444401f82571922348c016975f2de232c263bc41f26c531a6323873309b5319e3b495b28f1f320c3598cc11996095c63492c301321e3c6338e3118ad319e04c90d318ee319cb1e8ca91961319e04c8c7b18da1a14307841f2b86560c6334c779a5258f463b478f84ae31a4961827904fa3224869878f042243f40b384bb19da323e20a927e8f1f33c4647842304ae4b0c652878f197d3296211969b03b221e40f08cc4991f026462f4c69813209ec13c826f04fa095c6348c971936315c647975f2d0e3212634cca50132095c65d8c691a22345c687975f02624da46578801095a45b482484db09b21ccc2298c6904de09f412b8255020203348c5814b06c607c41974cbb8132095c65d8c7518e65d7c09893cb18b658ec4004cbbaa6e095c6a5975f197632a60918ca7a27e4752652c0f7194a343c8698c96994b0264356826f04ae32946348d11191e34649b4975f026208443fd8801195e21dc82484ad2bae57c439987411a3a33fc345837f0f1619dc3ee858d0e1a55542d08d06994b026413d827904de09f412b8ca52ebe434c642968718ad32968698c9a9907025c6604b39883e240409391da8d67330466d8097190609e413e850702ce026412c825b19561acc62b8b3918f63e341cd8057005600a259cc1230966054c2108099042210d487e8c6d07262ce4652867b0eee14444588afb1012221403d81cd2b6932961c985fb0c1e5a9463b87fb22952ce6342843d2d2a31da359c4b302a6234464b86b3243a3242359c5070d7209e435f827d085e015c95e90fd042208b411b879f194e03dc6528b3919521d7424586b30c8e1f742f0942e96731dec59c48d1805a5154091800911a1320e2108099012e3ae46f98c830736096412d8057005200ac04c8f8d1bf210849b54f8dae7e315a75cc0970132317c1c983bb094e108421f936b1122223c44288770c063ae2641cc8326d6316a6f9c42118da4dac6484c7b813231ec02f8c6c99b7330404c8c5f198237cc66d843f111e21dc44884a708424dac6fc8f8d012e32441c993049f1b025c75ccc91194a017caaa8ca71d6b1634733c211086a183c34286789c6358f46484df98842096412d839b00ae00a4015803d00724efc6474df384ae4b0a6dbc25904b60e6c9014db3828a4842443c39b00a2221a6bbc04b2e8d31ae2db8696951704040644a5183ea542a470c4c12b61221e01a91108e0b032c15380d08caf078491d44d1882a49b43b18646886f015c217839b2d560f4484b85a52951041e2bc926681ef017c07b8107086e382c21185fd0132134495a86571b8204c43db84391b4e2244447949315f635e4a2580768caf108c04c8219097610ec7c68db68ac3048c75a44d181321344211936b21a63e7cad1878f1d4d10de08380f700be382c04c84371b1513468698db0886f108c9b5802d086e13442b08fd489a3108c2fe846923a6103c2ae843b11222bec87291d50c4a048c39986071d0110de869802d0ac23e82083c7052b721c1421b84d100ae10bc07b8107110e4e5c44990e7113e23847098e0f0cae03e499548e1807a37b49cb88912082015c1cd85fd01460584470802921fa0adc0bd9452910f03dc26884370e0a041c217861b0ca2208e8e984bb0acf49ec83f410780ae10bc30d86510132041c20d856707d24e5c1e8858d1122434441186571c72413c730410780ae10bc1cd84230c36194404c95a307d25aac1e8949d0b1a10ec448889721a2237cb46820321fa1474411810701f2417c6038a8b024a1a54058940d1c55041e82781069047))))) (q (q (q (ReplayFast.packedGroup 6 0x1304217840d0bf62244820800b10f2384c9478f090a6e025c0ec93131dcd4a3e6018d9308822244868967c90f300046018d930882226489c914f029a166c4488afb07d633a467280792d7604bc0ec8f3d1df25d7443c8f08980747246018f0920bf00dc051813b08d24b84602d05f2aa5300e0a88f3507d647241d0843d1122223c8a7904110ee4a3c78b83df25ba11dc9348c03180a00042a187cd2b42114c303528fa5860adc26080a3006a47241cd8051005205ec9478f3f01323b9c217840d0bf608240eb528fa39249fc60c478f9b26054479a83eb0f1e3c5a93ac4a72a2d49ae2ae943ea3ef50fc29b86430a05477ea1f864508a649aa662d5d30a0105461f581511dce025c04c8f231c26364c016936d02a23b9c6628f3d012e03dc79f82110132364c7098433007e01140498f1702c23a2409191d5213a47da0a8c219198a3cf40a88f2d00923c249f290a9912243947cfd50d2c090db6218867f0cf21e2c34e41519e463e7c709809507d610e444c91391f3e384c6c9928f0b363e7c70992751f3e384c662821900923c2401d928f1b260fac79e8439113244e444990e7112243947f091c919c6339c0a884ad029e136426d845308ba115439b80f923160ee4031836d0aba08840d188510c4e17fc3514f9f87d63c8c8788cc51e7a07ac9e694c31d12568c7964cc59e46331457d889123bd3d06aec93ac998b33147968f411f3e384c0168d93013220bc7734f9f9e8200ac8e48f9f010a33149a68f2c9f3f331479681d929864cac7094cc59e8233a467284bb215207649a88f09198a384c0168d9308d244d48e992e300da15dca518f9e998b4d44784839903b200ac00291c9252607cc6628ef91dce3cfc81d9053106a504a9a8c031005e384c98ac0951b2542a67a090a91e1200c49bb8e12a15312ec7a08ce919ca4ddc709802d1b2611a489a91d325c601b42bb8f9f0242051c03d809921513d0698a8f2d26a23d04709529383ea2b127a0cf231e8205249ac4f419e464a4c0a293630eba3d029b1d1c9266a3d069bb8ef91e820dac8e481f3283e24f4662869b15ed4a4e09093591df20494744929308a611a4ad08f08a6b312ec8e481f50ed214dc28194811e114d4698a8f2d097647246748ce500ee048409781231df23a2494b876912360b1cb90918d0c0e148423192a6a62b4c549b38e12a50707d49415315a62a4cae0fa81f31df24cac7735315a62a4d360a18ef92656025c773532ba5b23c8c1b380951b26462c1f593d6a5b304cc96c81f51df14c568e49282a5b347240909282a5634d6c83f524d84120774417837111ad48ee407888ca43b130c262840b08621e2c34194070c9219d43ab9314a36746cc6fc51df87d610e289ec89115f620ba41dc43911223f8487291ea87d720ec89e83eb1e7a3c8c2118f3f23be3cb491d8d93243a384c94780971dce012478480f90882224444988991fc243948739139249a018a947c12724eb54ac744524d87de0fb426c918b08a608848a0943ea477472460c8f09238a0f64a41521d9e46480e89f9368a3ef08448f4d3df21f9477e79184231e7e44f41f58f3d23be3b9c04c82111b26025c87e80f91c2605340b081e5005a3a2403c8123213d477e89e839b1e46108c79f91c9083a12ec9cd861507d63cf46748ce50432077c0248f09238a364c220889115f6439489991952c0a384c399855d287e470c23384e0a38b556c903951487d70fac89ed1e91e2d0fae1f5883ba3ee3cd21f5c39b239233a467283eb1c2620ec89e8f2d1e46108c79f860f24fe1a1481f84c5098602747448e3128ae3c2289ec39b239244f241dc39b239220ec796913d998a480a41dd20307d6384c1cd841d07da4724307927f207e477c74490fd04223b9c4178801209220ec3228733238920ee709813119d2339498891bf1e110fae7918057073610741f783ed07d647246748ce508463cfc307927f198a40fc26284c31e5a3a240938097012a3b9c6c9883b243a14549ff86c1227a3be40ed82bb06ce348c40a918aa27b07d43b293a0907747241cd84231e7e3314796860f207e3a240938057083a1a0c7a083711076199c049814d227a05d241dd1c90736108c79f8cc51e5a49fc26184c500ae10741f68ce919ca0f4422083e911224ba441d521d80ae477c87e8213243a1494926521d9b260e6c2998675078e169c0c180f915fe02b454451df811a14a433d483b9fc22bec8e4883b1c264f2c9b481311e12364c8ef941a907720ec901cf3f08463c8a41dd1e91e2e0e6c8e4883b0c1e1ccc8fb8f35207e3a2409384daa3ef108479151e9883e3c8a41dd1c90c1e49fc32693f103ea3d0441d8ef8a3b74c4493051c58256575c45691771a9601ec0168d9301320774773515d882a4d428adc04b2b21455e0cb85570b6144b68f4862aa0bf051c05196e925853e7e01a80cb267e4b149474f9b8faa176c3844f8d855e1b643eb870a9e9b1ea4b184eb984be4e140d9429385260982571c5cf0e0e42bc35482730b5d2b7e37885472c7d1ab676e81e71ddd0bc635f86ad08dd0bb617682f115c62b7416c8ade95c70bac16f8ae29c634ba4aad4df98732103c9cd451f8a3e145c2064df3882a1d74a034d4b825601da694c12903ce01f2437c6db0e1520be0ee94c2901f203c417886e9a47202482096fd1109342e0458d0a9a2f) (q (ReplayFast.packedGroup 6 0x57d63358216abe3185c20655c5826232baadcc739273956d625f84bd2b674ba48e955b1882e4d6cb8d943ea23312ec1cc8417028a474c23491f709fa590429d872122315696a10928ca09b11a482655a1a05a4e7a938c02f24e244caac8c70720b21b5c3225585a6d204c48c2556980264bea0c6c18d005155862a98028aaa31c9c3cb553d828e4482657c45b195e4efaa03c41509761d748ae850108a6501aa93c39125a915ce3468572a08b10d482255178a8a14c29a4d34908714dee1ff937aaa1b0abc22c54d18d924bdc976d2ed11e915ce2b9926f0eae15e432345738c92192c2bc85732b8952ce77192ef1b1d52a6212970a916712cc0a98425116658a2a51c39907c9523e77782bb1cfd5226236943ea0ef1a9c83b54818aa6060a5e5cbcb05ae2fca96ec51d25b951e635d86b5099944b67f090e52259515e301930b884a4c2a556c6a70d6a16222acc02703061aec35a85592dad2a6e35d86a908dd2a4e5568a9309262a6a624c0df16e7148c0b34b7198922dc42dc8b72989316fc2de8c488797425c01483cb01da123a941c1432505514e83a8c930146132c95d544b84fe09c40e0487f8c1221fa953c39926224a9aa07c80f115950269889380a80f048486353f38c1e10c493053f188a65dba9f6c127171d0036006936ca7cb1044a8a53d5807a4ba41da53b780625cfa914c60924514eb6253921b2bf14e462019252a6c700b48fe5361ae6a4e5a9acd35b287d3c5e0228f16a6a346746fc534d842a4082941c4192505437638b874527da4372671c5bf1e992f060c3821b03610a9615294f895db19cc80c4ae18b9648ca56ecadd05be0be417b8aec95bb2b8456e82fd17812b8617382e515c12ef617c82e717792c865d28b210a162eca629c2d905e60bac5e04c0399c6314c6018bfca6675c44703532b84e60a140804e1b9df64fcc70d450f806e143a718c4111c614c5601b83d900a201ca989cd8725df06b40044ce38eee338a43cc7a710f1417e207905ea58b0e64ac2521f83e2487a959c3932d49480609b92009f370abc7cd517981464bba149c6d50525364e26192b2985f1a448bc40ef886230ba026c04d01dd34ee0758d9281cf039c9624b8d811634ea275c42d1719138627584e0a503094494052538732494a979c429291d4b8620592f2a5b31c9c2065035a13a4eea2a6d09f23a9044625681270222043426c888509b6462c1a2871708ba153414b9034839b01dc03d84ad000622140e68110a45f0144999521b87265a228e4d3b709b1468e21e8453234547160ee90f2a0d706b4a1441078ae6041a79fc03b11c13cd604b80489e5b40ec002909a9e47222c00a88e09e2f107c9b04f098d76160a43fc591041221fa77cc675205a245a773c1d921913a2601e88e09c270dc477f40a7a0b246b48c1405980b2029c1e780eb0ee9307660e922c9b2714749164ce9a4b20322673c45b2ad13396335835f0f3108d611a916699c7314c6718c038f4e300a671c7a317f5300e3d48c5490f31e8c5f9478f84fa1afc245466f8cde384a38cc1eb1db919be2b28e148a9308d4835447388d253521f5c55d258100260048f2282a319bc0cd85548013152470988791e2e300c3c78f3d02a23cd40048f2d087e224487284731e12129c1f58ce319ce1c6429b81ef1dce4c14a3a9195072e0e54365856f0e6e48ba601c78f1e7a054479a80091e5a10fc4488fe108e63c242538ef90e82136c26b8121026a04b42298e1324023a223c7c1511e6a0024796843f113244e44488fe108e63c242a48e1310f23c5c38c853703ea07cc77c8ee70f1e11cc78480091e5a054479a91c92a2a114c099922290f3054479a843f111e21dca8d93148a930024796854902a23cd421f889115f64d9a2a4c1511e6a0024796843f111e21dc4488fe108e63c248e48ce919ca00049348f170a9221e4709802d1b26556ca8a857f0aee114c23286c1244604ac09a8e891df20b1e26582c690f3226489c84731e12002479687190a6e07d40f98ef91dce02543c7d4ad1b251c6644c913911223f842398f0900123cb40a88f352392048491184532a2a04dc6c98b8f1d11152600381511e6a002479684a711220fac9ea450faab60f640289337238911ce0048f2d02a23cd425383eb07224efc21c845b006222447098fe121a24f6491184d7074a4b6430e8f3c8013054479a83eb19c6339c43c8e890966002478483910872224444790d1110a21dc457878f24d23c5c60185110a1e1c642388473285e0fa460c861b0a9200c404a8e128a930e9c1d4845f0a9248c2601c15102a63cd23c7c1511e6a21e4744815319c6002478481511e6a0fac21c889121a200041d3845707520e4443c8e8909662214673845f0c0a3cfc21a8549007e223c45785110a1e1c6423884770fda3c5c45d966d0ad6186c60c40098f1e002400088791d12054479a8c0328aa384a601d135180602541f34c03828a300a3c7c1511e6a21e474484b302a6486c78b92e31b2623443c781451c25486e934921b2aa11e3e43c8e8902a23cd402e88d10f1e384c601c42f012e3b9c1cc83eb19d2339489a91d30aba494ca3a8f3c90f3300c6c9878f0882224c44c90e72272453c0a6859b024221e4abe8f09251f028c94648799806364c22088992272453c0a6859b024203e40bb889321ce018c8e4878f0736) (ReplayFast.packedGroup 6 0x3e5c84c87d906ee409403896a50be234140148557187140962fc90250bdd42662d99099036b0f2418e85b301860c6c28183fb25123a8c153922f0a7602fc05781b52252012c04983510e4548be1e4831d0b66030c18d804f25123a8c58385430f8a1f641bb87d71aa21be468280710bdd35461e48267015e02fc182831d054e09546d6922f2e765a32027c0af009d06d61a980990715013e15383c90b66030c0da86fb285a02fc6a894d925125074202804f27565cec2a180510fb20ddc01480f3032e512a9d5c53b0d3a0024a588b71078e0f7a027c2a707920c7418d85b3018606d437d942d017e3544a6c93ab25123a8c583840504aa0dfc1ba80f3009e23b4391867f0d2a512a0dad289036a026415385b30dea0a1c14186f915aa070ca25cb71001106d62d9944b06aa4a2415387c50716496412a81b500da5876125959ba7b60022a25c3c904ce512aa58c38b0d3a09fc0e193daa8970f2418e831b0b66030c9448ea3160e0c141538255187202fc6d6835306ee5a9c84cc4bb0a853b5e0ee90849b5b0e7c12a80f3009e06040144d51831a03cc1ba81c298733af4b4645b387920c6c18e80c309fd10161e48319063610140619120880b0f2418d8319251230e42d98404987300cca8545b387920c7418283192b3a5d62202cdad07920c7418c85b32d12426412a82a7080a567418d928929623b5c323824b00d6019c036937b06a25a1c079838b07a21bec35886f50d1a58b461c8d50956b077455a4dad84aa0a9c1e4831d06321014ace85b32d124a2484c94b10c8e512c6d68dfd00d601b45ab968726f552c61a995890a5e059aa25c4050c8e0a9c347868d07160d4c1a8937b80ce024a84cc3c9063a0c6432387d90a8937f684c937b026237f29bdc127213116ce2d983c906320c7412586468b670a9c1e4831d0632191c13f838b264616cc036868d0faa473c4768b5700114c8e941809c9d97397c0918ecaa39f0fec204864ca20710441dc4ed7880a5bccacd85348b670f2418e83190c8e09fc03585b295ab1f641c545b3848e0a9c1c5868d03890b0e1a282c287930f242d982a704fe0e0a49fc93f00512b4620094b095931f5492c4abf80d6040255acad315922b545618abf15a22ad436687a32c3a23cca804c4b8bc253620d9c29f030e06ca2d9c5b30176312c9444ecd8a7e2bfa625c0c329ae019cb74942d2c7130e62db85b116ad2c0626084fa87cb0f9458045b3acda0d4c62581212a12030c2d983c907121f440908c39160e1024153966d264e5ba41c487d70fb25a94033944b2e1530e615380c307925a24b7885b307121f643e88c390fae59b476693271efe3beca15967d00d617e49ed81251dad3dfe20c86449d9b0a9c06183c92d125bc42d983890fb21f4461c861b1d9a4ddc15380c32e2e3cd47bf4ecd87924c8a61cc12117322c1c751867b18724c9c9204ea387f25baa2d9c1212cda0d4cb7896890792312c06183892a1216cc5cc84ff26f6473c3ae87cf0cf630e60fe8c0b1872078c0928ea3220604bc6f74ea3825e380261ccedb03be440c75281231c65302e7518efa8b6716cc1cd928900a25ba25ffcbff09aa302a610cc2109aa30e22d9cc4b2cda0d4cb5f83c907125a242d982a702020a9c99381212a12030c27f806d00ce01ac76686872e213b36a6c8ecd16ae455c2d8839f03215c5e993943e8b670484b5f8c4b2cda0d4ca8483c907125a2415385b3264e5c5c09080c309fe0a9c84394d700da01ac35487db0b6a1a345ab8eccae2f0a9c99382a7210e535c35487db0b6a1a5c036806b0be916ce09080c32d7e312cb3683532a125a241e482a7024213fc1c49327287e3dfc024944b0b665c46a6b87da8b671f543468ecd07c616ca7bfcf7f026604947554f7f9efe049c74d45b38b662d5ab85d3db0bf23b32b83cd7d1aca04a46d44b6396c613545b756f387f20ff429a497f92fe3bdab36c2a72cda03cab78c3c9054e0d441c156e9854e421c0c886a903055ab60f096acadc70d4c0b3419986a2066407956dd87ae0022589cb1116261e8c58a566780b610b4b3343c9acfa0f22b6bc8ed2d1159b635290869d473a8cb3656c187320f82b5fc2a729f136b63ea88e48793092c1e44b0787fe36b2573cac915ce0b9c58356ab91a63bca1e4d1ff0dce1b741e482450bf20022b53c5390a853e5e38594f70fae13fa750cea12e5637f2750c123025e3a82766cecd1d42049c7cb4ecd8266049476653898c96574c9c456a580d20402b4dc3f908065a562818544ad1b114439886c0ad131bdc1aa80f2ad0f0d4437c819b01e559f6036901c989b313451a566d824a37faaa0c1e31c550f9655c85bf16090f2615390870d52535c99385b707ca0914aa085b10736092c9ed83c925ca0642b1dc1231cf90f9605f80bb054e4c9ca6b80af04aa312ca7d90870d4a0f940c688ed2a83092c5b849c981320402476c1972c750f9613f89c9048e40940da8399073616dc1f289f311da27d24e4c24b08120fec322823f010a28d462689c9132228a41739332989b16fc4bb4c4b854e0d3caa0908696e32dc46268c4aac7f13544ff563b833a0642b1cc9431282124c4a55631869e324ab16cab11612142c58a55418d4e324a0c8c0bf2a8106360c8818cac3b1c7486d8209274d4ebe9d883d485670acc9d7560787224c12afcc02d2dc5))) (q (ReplayFast.packedGroup 6 0x10848794199a68658120c8c219013903ce3c783d481af095c12d84a5095a511465a40bf81163352057c52b06c203ac3cd86b7092101a61a480d71091019e2bf92a6806700cc80e404f83be079470e4033879201a402786e706320c740388067006501c61cc839f0812161c2c4868d156500ce02782a7015e02fc0148553018600cc1e4806906fe01c45bd86e7157e01b461085b703221a34870868727c650341bb831906360c1418e83fd2eb206640798b0b1932353c65e81e502462b320ccc37f06320c6c18e8287032a17dc0cc922f16c506664e48ac70332388c0918e96833317e47328209033117e60cc8209216917de18c831b060a0c742fb8e631ee23b3c0918ab48bef0c6418d831d16c623342fc908504362b620c8c07116f60f2418e87db2dae17da019c04f0dce0f2418c831b0066021403383fb03222b521d5c03121aa0eaa034c2a700d2013c56d824b071609fca404adb854e0f24182804f015e01a405f831d01320e2c14190e10dce095403381b5294200a4202c731231901a61e4830506360a9c02780af04aa0c7418c86e716f601c403580c3017e026427f838b050609fc1a98351080a542458c85b315b601a4028905d182a37f45874adb84fe2b6a58cc27f163201a438e4b198bee153c58c858907660fe49bd4b19aaea4dea038c07100d64a2256dc283080a1c76a40802880e30a9c0388adb030a030c1e4831b063a1c7256dc0710186013c37383c906320c6c18e82a715b604040348b190a8a150c5838ea3097641fc2c4839f0323154c0c84b19aba65a5420a854495b70f2418c831d0636013c3738b7b01862b6c038854495b72c1c89a94cf2d5e0e322fcc5f9159f04c48124ab387320fec32585888e3b092c1c583530202019cb4d80928d8f2c1ca6745b38a6e4a0c1c6418f86a208dc1c5418586a208e41c5415984964382081c5230a8101c60ac8c4b0f8a1f643d080c316f60f24182831d05aa061403888f310a6436c08184d518aa2cdc5ee410398562f5438e8c1729be0b0c08185072dc62ca20c2cc5109aa309a038c15918961f641e480c3063a0a9c0c2818f09aa2d940388c00831f1f645bb8071183506161e4831d01861f640c2815918961f141bb87a1054e0404a8085bd031e135460085b31849063e3e287d907920ddc3d080c3063a313c61441858d8e1b0c61441598fb20f2418c831b060a2bac567815903922b6a0acc3c905aa0c6c3d0837f06ee1f64153831d060a0c645bd87c515d62c645678b1d16361c5c0ac88f30d865a1c0c28abd00e22c0a0c2d3ef2a0105661a386ed04a2214c86d81c9182e537c3bf8adb0206141c32896e3042e2acc0c2818f02b22af414f8848966f0f2418e82d50e3a0b0c60b94df0206141cb718b36989f0f2418e82a70d8e54042de8c1b189e04042d9c0690b6501c603881009897312c1e487c50fb20ddc061804f0dce0c6418d831d054e2c1c29d8101299e354435885831a7e16226a8c3c9063a0c6c7518b07015e02fc02786e7054e09546d68ebd1aa2160a625c3c9015e02fc3e287d906ee030c5bd804f0dce0a9c080806d00d6019c2d985f7182a35346d68c218b0e541c1d94405a85a10125bdcb7b0fae49625bdc3c9015e030c05f804f18961b9c7cd86f506320c6c18e82a709fe407492c837f06ee36b456a8b0b17fe2e720ccc98703322dea5ffce0f03ba3b8a56ad2830a6e16222b0c5611c8d23b6bbf8e388bf3308470745f386aa1e6a0ccc35103321c8a202c399073e0fec9c4858887cb0d543df838a809f030c027840507920c6418d831d054e0954b3e80bf076e23b41f28ad50be617e45b18f971e6a3b722fcc5f924a20e2a2f9cad507920c6418d80bf07ca02141fd967d076e101412296d10be52b561e4967d15aa0dfc12288e52c392b561e4831b11da59f418e8ad516172ffc57f4ad5854e040415383c9009e17e41c587d7080a2aecb3e806b2b3517e61bb854487cb23b4b3e83c9009e101418d831d054e095455f83e516161514585837f06ee1f5c79e8ad500110f9605f967d076e0f942fc8e08a4a31f5c56a522f86fe337a2fcc40507ca19bc1538abf2cfa101461c824b24a217e2812c1271bd923b61f2804f054e383c04a81008be759f41e48375048a092c07988ed0be5337e0ef908495771f6434e49c983be3b8a1f2c2a7157e0a9c4e4967d017e0edc1e480af07ca013c202831906360a9c563813119be0024b68826700ea0c6c1828255013a30e4bbf950915760d4c6d64cdf854e0f2418d8319080a59f491783e5017e0edc5638131015e013c2db93db19be099c03a830504aa027434e8c3906ee5dfc6d68aba9e7b16dc9ed87d9296130e660c809c87cb48bcb3e840507920a9c61c8f3d03ca0f9279ec075048a3b5a1f2c07506360f9476b825506ea092c8128f3c987304c461c4ad595aa4092917d22f20394946b6f83c8a45f1b74b3e83c9054e536438583770faa1efc03580670b6617ca84cc6f91a0a2dc46a64f978a6e3cd40ef8f0a9eb301247ac4c39809e1014610c1e51e5d2c2e6108b0a96c72b345d884d517412aeebac82c724a123365b18aba8b670f2413380af017e0c1418e82550df203cc0cb81b529421cc48c688ec836b101c014404f87920c6c182831d054e09542d980c3160e4a2402781b5080e12f425f84bb0d7a233405f80af04ce) (q (ReplayFast.packedGroup 6 0x3ef4758918d2dae11acaa94fe5873206cc721840907f61004090812323263ac27e3cf292e2e3bfc0ec812f1f8e3bb477f8367025e01ec400916d100644240108401044e080c8b480929f8f076403d87fb10ee10241cc8401073602641218fe51f5236f402f95551f8e16348cb4fe580f61ffc83480310752434c2ae807b15f62244400904908120fec1cd971b11ce54b491e8fe4ae37022cb8f963d18fe5c6ab8fc409073e10041cd8d2d1fca492c7ed571b88120e7c2008de924963762b8bc1b31e520e641cd8e431ca25c5c04c963d1add5c5e0d98eff00360094776838906ce275404e806d124a276c2a185452b46380c092893d09de275c067849924b227920d9c1b31e515c5604089c3127a5a9c17082a5136941f62038025127a0bec83e89e6ae275c4c4c282df13695c4e16c82d713010b9ea38898113820b9c4d95471a8e2260c17c89d0a8e30b7c171899a836706cc04b8eec83675bac10c804904324a0c77f838906ce06cca38893d02663ccaa38c21925060e2477f83672e2906ceb88841f2e2610ec44b91091122434410c928307123bfc0a2836713aa101c1fd839900360e6c042893d03b218f4a3e822713ce140cb5382fb08a638bc4da947124b20f7c4f489e50b6e06cab8ac08103b62612b89d71525065c4ab8ac21900925baab89c2191dfe0e241b389e2ae230e6c78e570b83ba5aa2a5ec02d29795be620483fb03e249aab78c47714195bae1cc8f0eadd30e6c1cc83deadbf27b4a168926adaf0e7c1cc839d1a3a347ca5a56d18dbe1602625c45b18955abe24a8932ad4f24f44e182e913cd57c621984c52be1019e2088066a1af09d486b56a58982323ab4dc1332df15a360179580a8bf517c82e86748f971f2c60a49059c8636f44828fa8ad0f3bfc0f38eecacdb0774938565fa51210441da5561873e5582b1cc0cf254e535a455d449109a114c2ae88ab09b958b6480843f1e29482e1eb920aac3b356c8698d94848f0aac12390e098271e8c3898c12863b0c743e782a3047212baaf2c7250ee5566e4d787a9135920a60f2882922fd564e2e59352a70b112423740df81be0d84291816721224b0c2a040e381c6037c29c423186a208c41c54bc18d9e097c9c28bc0aab31f5486c54df81d65c7a5aec28f16b9498e9318510a15713cc3e690aaa9bb13e454e52ab864e0a9287fc33d06e53e6e84a86469d731b647cd46698fb2507a31fc6db182914b695580928a2f40bca7f40838a2e2f7203fc7c30496537429681f506aa531c18f808300fe1a64334866b206e5c4c049452d86aa092c3e1838b04e6020c04e852d1142085c8ad452d8cd61aca041c52d06aa092c3e1838b04ea40dca6e831f298e18fc3cd85290106556487f46618da63ae231fc6690cc21e4431f81668a5b0d5412587c3206e537418f94c70f325564296463fa326020e041863f03f514b6393872904961f0c450852d29bd561e157886eaab3009400d80c8a9bf103431f8698a9bb1f0ca0f54c785460c641c254b18df2066c14554a58bba0f7aa2fc675033619ea9eac41127a9512e20883b29057455c2d8839f00511a7e30786810ce915c6231846b105515b62b6869f0ae151162b280089daf337c76b8e1495830b8c5605407a5224112363c7690d8d500e6a78b06a7df12fc39085028d8f533c6a786c6a7c718bca6353db8aba30ba9e4cc3d187e1ea45f74db7881e545423084672ab601441ec8037080612fc1e68db7266e1b029d5c6650fbd4e8e82c91ad284943c687894668757114c1d5538b9d7a57921e6c6fb0df20f329c4d5592b394dee0ec862e988f311462387a917e94d0e34293a0a63b3af4320c461233a41fa319c6330c821032985c7690d8d4a9eb8a80ca980b00f4207846918094a4625e8403020d4a2698893f2a4e70e64a5241098212213a935d1810c9549460179570a0fb4a4483e522f87c627da907c6e108dd46463a5875723191e3ea6b8e2f0f1e27928c0c7530eca4632312c3f50c4944860a49120a1ab00c43b494cf0c8a076493950158a4e517a2e9c5d3202942d60c5865511dd42160c3821f03613e5e16983309e7b3f84442938b09b538e60f9950a9c630fa4a414525889614942664dad8f7e1e626a8c141241d353e2059297259134ce29d940680b7016c2d583d099db1d04997845b2791331620f931c997b108ca974c9983e64dda270c46709c131560ee8ced24a93146256812b072610e44488afb1fc2221403d86212bad313e2088e3108ca5452625c031025612b44544c2b882200f48818d9300cd30a63a0945a984b0fa4a174c2188621a0c8c845c580c6125c2e24c1b849e0cfc8178b5c982b0abc3844c01855e1f5c4374bdd86aa245a08dc38729ba0d3c08d4bd5a6f602725bdd65f14b92d763678b5c96df1b6caa74b638636561a076c0ed28052d2622380c0968b5544859864a966f076c9d14b2988a649aa58ec1f502921da46624895912a10fa58dc5fd26152c66399945a875715741d54b0b89de11ba446c4ed08dd096e30484271119095e12b825b098e511256dc7332301035e06b84a71a652b569418ef2958f015c2179592957f10bc02b942f0ba20f5255ac5bb001123365a78b6f0f4a1ea4622478f8f4627a20d9c6c303661e8c41288fd2a0117e631e87a313cd17de2a388c5117a15ba1e4c25704aa2d141718b4886ef) (ReplayFast.packedGroup 6 0x109c111899f1276042441a4231855608c2679c40907f6100434086790b9a1912667c40907f6192c2ef91ce92df242c1558c6d1f7a0e1419187690732006c6678cf3230125b620483fb0bd2178c32449398802024a485cc6d0732242c49c80bf199a259e8c089669273242c636891f84ee09bc8c083889217493c63681b312f625dc340890b12f21e8c4be897106aa1e7428d896f21c20ab424b891e9217493c636897712f6152430d840907f6173c2ed82af12ea19344b985470d9615a445f890b1272259e7de838492730abc16a831f060e24e44b387170e921354437896caa5b124c4eb54a38f522872a1ec9330f522492953c66b0d3549ae2b488c10fd6097a927c5490011404624989d89f7b008420083511b7b0d4c049454998da0e7c1cd85b71f7a36f4808924f0c7a4a9c93585490b7e27d485e896aa54f0e7c1cc839b145e26642d690bd0cce25e44d6821b1db915266de924f1f7a16dc636839f073649ac2df8549254e4fe633285aca54f25d4568c06f0389152605f81b327f21e9c953943d12ea1524568869a8a930aac2a4543d873e0e6c37c85b12302419e1399066a7f30e7c1cd8a33217a25f2953c39f0736277c85e8968a4d718e405f81b3073e0e6c51186f90b5a16c4332918104e609fc51583850f4e2772927c39b0b6e0e7c7de8dbd2022493c93585ad0cca06cc1cc83df1f6549ae1cc839b145e16fc51194a513e9493e8088dbd1f7a16dc63681b3249e28bc68e8a3112ea1e8c15590e11465493e1cf839b0b5a0e7c1cd90bd0cca25e44bd87a312f940462db839f073640442d88273215d469e4bd87a512f940462db88e50dea36f405f8fbd073226ec8d3863d0dae46044c987cb2022277a8d3c5b71f7a06cc51891a714661e9482d89dea34f3ef42db839d0736285c55791ad125a280424a8a0b232f146c2444dbd8b6e3ef41cf839b145a16c41398dbd232d37a66f48a349f7b3ef42db840907f656448d3523d8b7625da8d3cfbd232f28d437f81b2a2d31bdc38f918ca12b27942dc89dc9f7b31b42db9095038a3ef48b4806f1c85464e2048401048e0aac0c2867ea2d3418c84acfbd0b6e0e641cd90950b760f7c4f950958b6e0e641cd83df12d540461758eee9f7b3ef42db8d55073e0e6400d80250736161c37386e520223f941f1906180da033a808c1b30dfe25e27f2c5bd13f13f6e0e489ce9f8f0e641cd806f07c51ab63568e089f7b16dc63681c5212a18e40d98fbd00de27e44fd87a9048e27527dec5b7038a01bc7d9c9f913f61e8c4fe4ee787320e6c68485911a35355eacd89a09a3f347c4bd4d55873e0e6436c858698db0e6c636839f1aae16b40048d5507320e6c1ef89f49aab355c6aa4e4393e616e44fc4e2b839226b26f5ca35145a37a62de89769b7b10241fd908d0e121b643224d5798da1a141cc839b07be27da6aac399073635542c88f009aab0e647864d1d9a3a28c2696c999132616f44b14d1f92d21ea44bc4d1d945e1ea44ef4d0393aa27e43d489fa98db0e643478c6d199e342cb7c4ccf8732333263fca39146a1e9c4f14c6d8d1e06cc636827705061bd437b8a39146a1e9c1c389e298db0e646368c7f03e6382263fc3991a161a3c20483fb073a192432590bb0e4a31fc4cb89cd05b20b7c4f194fb137931fe10c83fb07320e6c715809b18fd32961cc8eee98ff340c4fb4c6d87323c0c1cc839b1e02107c63f809918da362263fc3992e6d31f651b8a350f52278a58fca390f4e28d2482ca390f4a28da186c5e113ed06ce1cc81b3061a390c696839b163e3bfc0978904963f0e641868d2d03660e6c68e8905920a3eca186cd2d163e0c346f59710861b31f469681b3061a1a3c04e430d9a5a366468f803108120c341fd86490aba0ea443a87f921365c4263ecd2d036631f46b78e752e2256fc72e4c7d9b7a3bb463e8c7f194a1a7469680bf00625c441868ccf239e36648c08c971a9131fe05f8d2d1b7a3bb458f830d08120fec6f28d571dce403a63ecdbd163e0c3420483fb18fa35546ab900f24d6329263ecd2d1b7a3bb40189711061a10241fd8de90c92192c2ae83a910ea45dc3fc941105965a1c63f8c7d230137a66968dbd1dda2c7cb88924f1bd137ae800963d1bd136f66f58dbd13ed37ae6de8b1f2e2237ac807868500be40426f5c39b1a5a2c7cb88839f1f7a1a142d689f50b22400cadf8dea9f7b4004adf8de89b7b0e6c69694a2963f347cb888d2d07323ef49fc8dbc80f32c7c03c4fbd9a3e434c69681b301393b9e65291810c9a1574b364eb188e24a8a6a3c2bb021d3296b438eed061a329477f4d2d9a5a02647764d2dadd6347c186801b004a07744c390c900da114c49080cf093249644cc4ca58712329268fc1b31c310c360d98e191f8e347c6968453080e006c012975902720c340684d2d9dce5baa695c3fb073e0e74a5a95529a3f34ac68f81d92dd6504457d889112023b22695c1d92dd650443ff9069234e5bac01881d928221ffc8738d1f003600947e392a701e250f420383fb073e0e746958d2d18fe376463e8eb09a5b3f1c68f81d92dd6504457d8891080e0fec60c89011a92351c8c095391fe134aeb758d1f0246418268fc39b1a5a34ac0ec96eb1f8e101c1fd839f073a43242298d1f1fb63ac6a5a95389a3f56bcb754d1d873206cc7218d1f1a3a0fec09881231fca)))) (q (q (ReplayFast.packedGroup 6 0x2c7e06482ad21c125a629190908a930e7c1cd93f881371524a0f81090136092c34e409b8a9204244b483990736265c58f809b245d2c7e7c181e52a8125a61c485498212152418f832312d204243c7899f0d3a242a4cfc3991e1525a61cc824b0f1e24e6785890b932e28943118a368a930024084801b004a152412582450f1e230447290f9182923066268a248f1f0e641c645498a92002401084010f1e2304485838b031e36f2485c39f073609cc15585b11bd52306084869c8f1f2394157908d066a0d3c1c54549821208fc01283210632006c8508a37019206cc5579037146a0d543d18a38809f013c78543858732344c68a812302623ab47db82c71a5611ac8c641098a920424004434585460322084c93911820d14636801b004a04241a782618612258a084c2610d020d14636810906a220740c24109804a23041a2878f08120fec6368261017e1a041c28939036604244b4899f1216193418f801b00421004049835312c740dc064490b8812101c1ce80210802242c1c5827704e642ec10b89630e61267e340896706aa4384139821700fe269c10d898e92cf287451087a3143d24e6460878f017e0d1463683190546473c1c5890b8812101c1ce828306aa0d3c39890ba918331b41c483448f1f098434080bf12d2242c1cc8ccd1e063c348c08eef272e15b6b418896870b02fc1a28c6d0dea0abc4b38261068a3ae437a80bf18da10241fd801b004a19341c2918d0db61b74a6480d0870b09841a28eb908120fec3268c6d080e0e14183807f0e610e161578409080e43ac688838484c310241fd82610c8a0d144b48c6d073a15b448f878f118242ea3c7c78f0711247e1cc8d0a918310241cc840105060a1c6118d1b042e08244d5478f88120fec3258307080e1cc41aa838a8bc724c424c8a028adb10241fd864b068a31b400d8025055a0a8c2b4c389063e0322130c34518da098448f834512d204246368399132e086c4d58ccb199a46042574261868a53dc63683450642419c08481a10c86152430d839f08020e6c2f885690b6a4cb41a884af298e0a344de8a250da615b446087eb04c115a608481a10c8634141a2832118da10241fd839f0036100401283550e3e531c1c2826f055a2bd490b80ce868b242c4f1810912161e3c4f2829f0dda06cc58f85e3249e152430d863d0c761a044f389dd12761b0c4ab89db106a26c467294ed13be1cac28d81890a8e270c4ec856904a20d123c7d24f12161e3c2f389d48f1f1bd43c78399133e242c92781b308120fec49c8644963f1e3c4b4890b0212152463681b30732261410d89a113c602fc58f8d152302473c4f38d5513ca1e8c95389e8963f02fc1cc8ccd23020c348e7478f92d2242c1cc878f130a076c777478f98da1e3c0fb4345868a22fc06d826c93630e7c1cd8667202d1e3e48589e3121606cc31e83990f1e3bba4b7c1051d3525a61cc8c6d1db924e64ea89390bc231f2186c9390619242e1cc8c6d12163b7249cc5dd0bb6340a05dc01b0042177431d8073065e02ec199467d943e1e94510430d861a31f22fcd4a3143d08c600d8025019d08762498a08821317e408486d70dea10241fd839f0732006c1ce8401004a40e492c90c104de2bd4b1a4109821217e410e924f0a92186c20483fb073e0e641ce839b127208c43da901b06be19242f8939f0cfa4aac4b48a1b0a362834249888d140525a65138a2f139e26fc2a3828f05ae1b4c93542318366493c0848939046225a44bc85eb13f125a63d3897d0bd627f2118c40907f619241188a34927304242fc81b30c722c7c2fc924f07320e7437b871f1a1642ea084c109249e25a44f185eb13a92236370888c8bf3042492781b3127217e24b2ca3d0f4a28ea2fcc109249e06cc68f89770bce25aa10ec109249e06cc0108401043a25a42fc91a712ee25c43408963a662024a2fcc21d12ee06cc084821d12d217e437a8399017e18f48c0896329ae3bbc17589648bf325a401084011a3e25e43d3897112fa02e605c80928bc727944f485f913c508c63d487a7147e18f451c421d8212493c0d98231043a26844b785e31aad25be0d9896f13621bdc05f918092df1e9c4d585e9135908761188109249e31b40d98409073210044b78c9b043a1bd42f491810cf633d41048d18843b0e7c1cc839b043a278c4f480bf0d0242e48c089df0caa346a64dc3990dee267e6859180843b0e644cf87a7146a02fc31e9181043a26624cfc399147202fc31e9181133a087610e8cf692df042492781b30042100467985e3012624ec4b68a3b0f4e287c9988a3e92db06cca5187a90f4a4cc451e493b8366279c4f287a313d24cc44ed42318212493c0d982311273178c63e85eb1a05178e20483fb0bd2178c322478f93ce0204b53907d0f1e26d2118c021080208c447582a586b2024a118c2a5036631b4927810904620e6449c8eef2e260dac4e14939854a31b431e893919365c5249cc3991e92278c485c371036520d601089388463101c1cc802503ee1ab44b68ccf130a26643d3898f133a38bc05c8983023e523a111c36b06e23d22084d24f18da06cc204840707f60e7448582ab12de04241c2828304f20d541a78731217619142f585e91f650426927890b12de333c0ec836318da101c1cc838f004a0e6c18f8307023a3b747808e7f046233cc78682090c12) (q (ReplayFast.packedGroup 6 0x250e05c8121009e06cc192894313ca279c3d189e913b6305c81180b90242013c192894313ce06cc4f287a313d204241cc8f0b0e761ce44ed8c17020a33cc4ab41059386048420383fb0732041474d8eab0662140c0b480c31249250e0d9804f064a31f405c812107f6006c4a180850486257c1cc822292bf06cc1928965017204842fc8c1712860fec00d80852046013c63e824302121a644af87910a85257e05c8121009e0cc437b80bf04ce46324a1c0b9024206cc19285f912ca305c8118943064a02e4090804f0662257a4a1c0b9024206cc19285f912ca305c0278c7d021232944af83331a324cc44a188349a331a240fd495f817204840d983250bf2259460b804f18fa0e643d593310d12088a3d5c39912be1ea44e787ab12b9257e1cc89d10f56257a652c39f073a0b341339088982f101c012811d12d204624b2c9650f521e9c51f4325864a271e4e38a21821202e4090804f03660fec1cc801b182e1dc41938a21010a15a43d38984982f1b8c012812107f60e6400d8c1713b613b406591ff064e26140428568982f09543719169004a048400d87a7131e13b406582a7210e288612a86e322d20fec1cc801b064e02142b4899c938f02e4090804f0366006c01280d10dc225bc27689db131e1bdc38f80bf231925be05c89418242006c01280d112331b841cc839d08dd1eae16d896e864b02e4090801b004a2874192861f89da034405c8a1d09da0424090801b004a187c06543118dc61c94188876c8c3f0a9c3718121210e11661fd839900361162192c399073a483c0848771017204841fd839900360c9422cc327010a2502192c12100360094068430d873e0e64aaf413f8bb6160205cc0b908b20c3409f814729ad04fe186861f01721164027810903660e6400d83250f521e9c48c87ab147e266c2b48ac5027e38bca4789d0923306cc2798329138d0c96186861f0172116408481b3064a246427989c78dc642944c743258732052419289418ad2266248cc1b302120e647858a3b0e763bba186c0b908b204240d983991232271c785830d182e28ea186c919061a15744e38459017206cc30f85f909de1bac027839f073a1ea43d389c1147e42244e882d7194a250419749c79232116405c84f309f226e64ff8a1d0932124c495942d1411263e51087a71439246648c8459017213cc30f839919961b5c37a839f07320e74a5a918d0e4a26e477782d7138d246648c89fb199e28da48cc61f017211644c7810907323c2c186862308b2333c48c8986931f0e644de82ef131d0c3605c845902120c341cf839909e65a7450a430d8c3e06cc1868a290f5228945138d1193e6333e1cc839b0bce0f7a186c1b3073204241c6804f0619187e02784590172187c4f384f313b5305e39d898f828e3bba30fc10907323c2c0d9873b017211640a38ca48173116405c804f0c3e279c084877106561b4c4c240b98c3e02e248ec39d0736465a30fc1b302120e6448e40b988b2187c60b81090ee20cac0d9839900421004667856913321e9c4c7899d0172265a667c10902861dc211ac35f0cd608d260bc545143d2ce63738588928708bc68c49418366013c63e81091233020485847ab98fa0c941b8836b04863b6a30fc61f0f56246415a90af13f6179c51b491987320e7448c89238db611ba48cc01b004a58e23d5c61f13360424369c39912823c2a30fc45902120e643b886d70ed61c9419589190f56187c4c881430ad1187e194832b07320e6c36989b9130255dc78585690c3e248c09e8e7f1e023c14781816d16711b4e19582d507320a3c369899f1282260c782825f0c0620fc314885311aa305c82493dc92830e642b481df012e3b7248cc39f073216223d5c6d702121dac38f84590ee20cac4ce86fd03660e643d589191e163f84b9e813d1cfe4f74782491d9e161ce4782445988b215144a34459809e24f40d980210802253422c894b0f4e251c4a7894901731ed405c4459928e013c49e894d2aee24742768941080e0fec1ce839b08b209d48b08495128525360d9840707f6006c012894d0a061ea44a58b6f19d1321624a8a0c813728d451c87a3146d013e02781090136333c11f899707f60e6400d8c850ad1333e0278109199e265c1cc8f0b03c63bba667c23f0135258ea0a80d08ad35cf4785409b803600941c4809b29920c647de896281370e24027810907f6006c6428ed7132d013e04d81b307f6006c667804f04960e2416a8569010a2b14191831b1a2209cc138828d055634ac10b866b0a8a259a695c5450b6e269e4c78971134e26e45e08a1e9a23092c86b81b3080e0e74200839b21c20e2c4b383532c8e15022b4c24b21ae0e24667809b021206cc203839d08020e6ca64832100fe259c34c856907160d4cb2385428ad30c8403f840908020ab42b4867f0ba23eca2b4c08d0ad234443d1895f126a05a44a64d11929633d64ae8169126515a64a7893702d22582027c01b004a092c67a8185055a0a8c2b48cf5030a0a8c1568109199e092c1c481b3009e2664688899b0f46267468cc66b0d31344600d80251a2133d60848ccf04960e2400d8021080200940498353071640dc15181fb009e266467a899b1a230c8c0644cf583661e8c4c7899d19e7148c2a14ccf855e061401084010496326e6de838a98db09040fd404f8732013a626c6e101a1) (ReplayFast.packedGroup 6 0x1ddc04d8239053217ac7d94299836606c43bb8298847306c40d9877704720a66b748fb2847325ec0d88a3b13821b2414a80bb13ce06cc3bb809b07320e6c2db829914523ecc2e88a3107c2151c02e93b5103e208446188bd216a23c42b589af0ca2186c11c8698853306c40d98777013617747d9423584fe09cc125838a836304140d88a1b061a280c92c829913821b5482d8f8d0b6e08d44fd42998362286c1868a030d9a041482d8f8d0b6e27dc11ac5ed0baa06cc51b86ef0e2626f45128977145a093c1488547046a50b450684430fda20fc45d825f0e7615aa11ac453046106c6082870f13f608d468881050e1e06c4149c9f1061a27aa0d8c105055e1bbc1ce839b13e2416c2db85cf0bd227d44b5818924b226dc1278291036227b48b0942d25ba0354493895905260d3481741b1852206244f886cb0e26110c14c87eb104a097c0d882d504325a1214cc5470dde232c35190b5049e09444d189b7138a08e418284ae820b02ec4f18ccf13a902ee0d980bb0eee1e944b28905199e27ea05dc363036602ec51f829918fa28ec1878a29020a16dc2dc85491a39041605d8a3f03660a641b18a3b05360c3c5148d0318fa0e641cd81050cd60c946ab88cb104a0f7c2f590851a3d041605d8a3f03660a642fc836314760a6c1878a291a0624745088c7d07320e6c97889d1092e124c1f083df126a281c02e85d10bd6030c68e8d1f020a2702192cc7d0ca219ac3328d571a3a062c477430f83660d8c14c830f1a050c462e38548861f0a640d9836318fa0e641cd94a4853302ec14c89fb0bc25ba214cc0bb053228da186c01b004a2dbc437822f21d90a6605d82990bce27ea14cc0bb147e0a6451889fb0bda28a455a897a8533173c2a4428f8bce46b2082c5bb03120b5c33040bb83660c3405d8105051e19f450d8ce50d4e436414c428f820a0c3405d828f061e0c4466789b113fa247467286a70e221cacaa790d912d627ac4f9892713da27144fa829703121b3406c86f30886094419d943286230c3c0d9839f073624145018a25123a406c36689f7141a28b42f686f3088648f42a39259137a093c5ae883f108a1fb445f87350ad50c3e0d986d92a9e08d44828a03126224746424105861a02ec0d98835061e0a3c1888105120a333c4fe4105881210041cd891d12d24cc4082871106be0c9483282350cf10d7e20096e9199e1754a9043258ca227dc4b589eb13e627b44e286650d9a110c1288adf13e90c462f689fd020a1a9c86c89f6861f06cc33e8a1b20c60a661878299046a2852187ca1b0bce27c214cc9710a922ad450b428f87320e7436d822f129a11ba11ac5db1aa908be1cc839d09de248a06fc39f073627d485c896a817706cc3d48363129631f42fc896501be257418880bb139e1cac848835b19ca146c3cc8d57141e199406d8d1d031625943d48e2f061e26fc1478c1a8177037c0d983630f520b7414c943d03660e1415b836312ca31f41cf839b064a406c1af80bb133208bc02791670102012434d809d0c7601b42fa40bb836625941b18c7d009e10241fd81d9046a347c110823b00923b6c34d864d01764c8a192c36318fa1004192438592ca0d8c63e84010cd60c966ab832503922662192c24301022f52188c1b318fa0e7c1cd86f10de6347450786650b6a146c13f879c853306cc3d480df02da257206fc1b312ca17e41b18c7d06c225b42918b590cd634746ab818b06c2148c0d987a912d2273c16e825112da19ac5db839b015e2d6446e8a0f0532037c0d987a92d5e281214cc0bd018e24cc14c89bf01b2145a186c1b30f520c34188816f12650c4609081b3061a17e44b28c170f5204240b5895c861b048400d8025061a2dbc92c80d0861b048400d802519d104261b08c48820b0d84a8f40b9892a27b2027c105009e02e4090801b004a03445b780c8820b4964027c0b9009e04240d9839912860c4422c8105070a0c9463e8a3b1e1611f41868a270c4642844cc447d8bf2273c16d80250242101c08e839907360cc43d58f7d25ba148c50784771ded0e164e3810503661ea422c8943009e0e641cd8c7d0a9234741c285b9145252946814385820a02e418889d105b6250c0d9804f18fa187c1cc8e3d070a3e02082c459004a02e40908407062204744a1804f021206cc1cf8399073627944e186ed04a2250463e89e72d4e3c2c2a486c30e6a1ce468e89db020a255c49d8361015e148c328866b13b21e6c6ab86a7031616044ee90950a8e23bc7d18fbf118a11f40ad4941809e271c4f24459809e06cc22c89e513d21e8c4f3894112de013c22c894113ca06cc4f487a313ce263c05c812100360094a4f49418366013c22c89e513d21e8c51089e68c3f02e4090810907f6006c850808488b306cc05c831112860e644b284590f4e274c16d80bf0c3e250437f8f8092830e7c1cc839d296a506437c8d15145616e4519461f944225ba22cc1b312ca013c4c780b9024204244af861f08b2250230fc0b90242006c012861e92bf02e409081090036009430f8770862302e4090804f021206cc00d802512be263c4b1831112c9258e0d9804f12be263c05c81210212006c01289e513d21e8c4f383118e4a0c444b1498f931e276a4afc04f03660e7c1ce908912be31342fc89da989b02e40908109003600941888c4c92bf02e40908c172045))) (q (ReplayFast.packedGroup 6 0x1f04a8189d513fa23f4671834110ce26dc1b980c705ea24fa464c0b913f223164f5829389261264b6f40b9873a0e6c3e9829300d227ecabb9039124e09d48b080b88b0318e42ee85808bb30e7c1cd85d8917b095437186c0911b0bac4c148538bda246423e485185763a52422c39f073218e42c4421d8c3e27fca16821c8d8b1b142dc8700907f09dc1418382906b0e641ce888c90671b848b44825947219545164821ab9e385a40fc1e11db51fb651385bd14451fae1cc839b0ba20f7a3e5c39907361a341ef47ab92f216e44b946e987320e74374846e8f0710241fd8749a64e1912387c31f0e1d1cd601892d08e1f10241fd864b0f1d1bb651b89bd05de278a36ac99705f226f2367c39f07322ce2351c39f073a09547a5433b8676437233ec98505de2602332c6f50dee1f72084c1091419188e51a8a2d0b7228922ecc1930bb216c230fc9ff1256126450e447d941211f44ff45f98faa1f0c2fac5ed095f24ac2578a088bdb101c1ce8401073612242b5d16101d614d228bd471130112c636786c3137d12be24b8a1c88fb125449544599c8627d2221c655274d02ee05d806913cd00ce0348033147d1016433837287cb0cec16e837285330d5414c438583b65a3a1afc1f522410d260f894d284b70e4c12d43478dea42621a2c2f317790d0e2129628846b1f6411a432b80620ea2192c32b21550c6e01c93b8862310449af430d8dae1f2a041c7c501050b0e225901480b710b402d40698e6601a2150c41923bd09b6215892884c312f4ac6424f80624142123c3fd243909061ff92e08363107c89d4159881e47da08ec4152d71040e37a946c81ab10a425840af82662e4a04dc1e1293101a604d80691436092c06a809b036602bc0348a1b12ce091c87082a307120b54146827306aa57d40818665023a2872081c1b3015e01a44b38a1b01360d5487082732bea0e2416a82a3051a0354123839f07364bc42da8103023b25c44d385bd142d035604d81b3015e01a44b383551436006c01282412992531c58f406980d20354082c39b0732038e03683e080d300cc04d806901c624dc082824b029a013c0b4894f106a0d4408e804881c70084034814d0802026c082824b01c6024a081c9cf1c562662034c105013601a40d8824b182e0e2407194c9061205040818158836301a4019896102c2150a034c105015e026c0198069147a24dc4b083530496435c0b3851d092e284a08ec03301360e2c155897d04e609dc1c480af147a02fc06a8409080e0fec1ce839b29920c24398864d21764fac00485bd146501a6082809b023a092c1aa806921ae038ca648b7302b325444a981c912a9047604d810500360094125834521c1041606a839907360f84082893100da0352082c105006628e448e96368213125c4984105815e28d206cc1f5013903564fb80af013606cc06a82471f650356057809b01aa03644b5831113f227d414f8fe5049601fc870838901c6261c15182d513462f044db40e3a1c209cc1aa95f481b302bc7d981b281ab00cc4fe80d50036008404d8159055a01cc027807f013a473c79a40d58496026a057c09b00660abc0578ccf02b227f2057c09b055e00cc20489f72dd2175438586a714720d541f291251b59026e08280bb13b6150c05d89e513b6026c4da8295049e00cc4f4851b0a4627644ab80d513861c5c17180af092e249206ac0db0176279437681b318fa00cc4f4839f073a1cac84492f119ca19443328d571a3a0d240c5826d11924e9424989dd0dca275a057c0bb006627a44f289db0a36276429180af017a54b2057c0bb12ae279404d89b5052a1b3c06c893c813700cc05d89e924b227944ed809b127a02bc4ec80d50a46255c0b48925018654b206ac0bb073a0e7c01989e901c642244e1825124b2279436181b313b6026cb5386f704aa46343888c170dda31f4027811d12ae24ec1b081090ca219ac3328167124a355c68e80d505420d0c0c588510a8220cc48684cf04321d2430d8048823b02ec92c89db013624f420383fb02d2249406185030a8102be1ce8033017627a492c89db013624f41cd851b015e1af44ab81691249038e05d925913b6026c20383fb0dd25a5204dc0bb006627a406389d713ca2474808406986aa42b2019c0bb03661ddc0d889670136038c3d189e50066092c034834f00360094130838880d306cc3d189bf0e261bbc2038021080200944e7834704960e24186831f1296047403489790556061464d4069a1ae0b8c3678291063626b40c3806907160d4c4ae80d9a03e0b0a034c24f04e20ab449994ff107e01a406c884886370a44171824f06a226c40c28a2f055a062449994ff107e214c42482c301b303644ae8a0f0a3a059a186c1b30f46273c12590d7137e0b8c1a386cf049e1c4c377839d07360c6c4d68351136206145178273051a0aac156830d042e25e4499883f0ca2062486d87831092141c06c8491141d0c6e0d987a31fb62662186c28d04bd00ce0d880bb0366038c3d189e50eee026c019831b0473092c1c44033854606cc3d1894b04960e2c86b8353006633d2071c1b303621ddc4b380bb13ce28ec11c830d140e038c187c4991269038e20384010066038c2a1430d836202ec4f381b30eee026c1258777017e02ec4f382390dd20a64151838a853310242038283069e101211cc1b10366) (q (ReplayFast.packedGroup 6 0x2ea184c9f7004e0c2402742f993ee009c02782f906131f044f842f98a0e27dc013804f0f421b143e687d30fb202ee4fe89fb13f2275436180ba84f359c47d1426f904a26aa065c74d231901a63c3916104fa4632013c0cb07f6102403480270c8a13ca084c22d2c2900ce20f9422804f0e641cd802700660f7a05dc29b0e02243ca754033819600cc05d86930d1a0122034c74300d2177401340698e8601a413780cb006602ec01387e5146a041448e810880d31d0c0658033017609bc3ee403384f20be40348027006604142fc429188120e7c18c8ab284f3032c01980270612006c01282910f6a0fec20480cb06120c3c372864500660a4417c806904f21f6c1aa84530242431c1c3890b095e091411b96d91df638bc17344af895e050c70a44af8736462436e90cb095d0e1e11f831f04010c3e065830900660be403482790fb61bdc20383fb07320e741cd846f0a0202f405f918d0f0e1224257427985f201a401983090196102420383fb07320e7437a86db0f7e09e42378501028e04ec05f91a123190be60658033143d0a4620383fb018e140437440338612032c1ce839b1802009c08282f90dd20a4451d8935092e284448e84890a7600ca148c3091802009c065839907360f7c1f0805d00de0a4451a8309004e0e741cd82f90dd201a429d848901960e641ef83e100ba01bc148810502110be6065802707320e6c1ef83e100ba01bc14889bd01960c24600802707320e6c1ef83e100ba01bc148830f070e0be411f86d4870f28d403487a107320e6c1ef85b721450be606583091802009c1cc839b07be0f8402e806f05220c3c03487a1096216dc17d82f9070e0a54a134387819610241fd894b13321d14040864518710c3e1cc839b07be0f8402e806f146e0a462db824b0fb208d42e885dd21ae0e240348033146228a4b4482d512f6062414889c086130c242c080cb070e0c3c30f8068870f041401343098b02032c00d80250f7e01a42858237047e26bc4cd838724b2034418481c913a1142e3df82af06aa142a187c30f14750e1e1aa82af0f7e0e1a30fc7c50c3d1fb650f963f128d17d620483fb049608fc32545e38036009406785f5223d16062c080cb00661f5c01381050fb2178c51a430f861e281a2c0c027020a160430f46dd84ea46da2c0c0cb0036009406786f50812101c12a86dd231a1cc418285808beb006c012908a8b03006c01296fe85d70e7c1cc96d084df178401341b390b223144bb40cb8732006c012839b004e09bc06582eb0b0206cc4c78a1b0bce0a3c1f188e520c11606065826f004e211403684f30eba214a279c027183221121b9c4a7084253c21a3c7ed0b7e16ec51743298dbe1602192c21900910bae1758323017e0c941c4883f23220122192c39b004e0e6445e42eb804e006c01282eb020a0c9437a80c906e61d3492c43258196009c082826f0be90bae01383990736038c065826f10a5032e013801b004a041441a80cb064a218c194825501020d1c13b82ea868f218cb6d8329010213cc193814b064a1f3495586e304aa101c1cd932711820d1c8c895e52bb2058429f48cb9cb6017c7224347868e341469b8d2711ce328a192c863004e5b6c1948835020a09bc00d80250366032c192832118fd0ca60128329004e041400d8835019517ae2f58fc68b030e7c1cc8580865353d43e688630652009c1cc839b119630641f048cb84aa10241fd91910c92232613b9326918b088410d89a0911b0934924888c90c7218c2798027020a006c0128919019d230e1cc839b07be0f8403785f086430c84a0f48bd81320f82446d713138622344d94865873e0e64b4e4863804e20ce00d80250f6b0414064426f804e0e641cd87b5106609f413790cb020a532c17884ed095d21161cd96c08f6b009c1cc839b01c61bdc38f837304611d0eb7480268cc3101c20087870a5d0bae1cf839d23221d3c0ff425d85d6279c12e89b485d719844e082eb13351986179867c85332014779413d827a294213cc27905310a4614886608d8b101c20085ed0a5d142e1c580ba86e70e7c1ce88bc84bb097417c867c81731b0c14d92ed0e01009e4f889f7004e25ac06f850b13f202e43d087d90f9a1f044ea89fb13fa1c4c1b985df053f0a4c221829f134502e6013896b0a1627e405f81b300d227ec05c89d50f4e27f48b486e11189142e3e99062852701a43d086c3073e0e641ce891311d20a4c4f586e508de41bc267861b0e850a7e1ce839b053e53aa1b9c29b00d21e8437e839d073627cc72186c511e6230c86d90b529d6268c14fc507091202344f6850b12b102e63e6839f073642e412483890a8a464c3b48698804f02e44fc802704320a7c1b989fb0f9a06cc3da89d5071215143b480488f6b1e9c10f89fd0f6a268a1b9c0b913f227cc1ce839b00d21e843ec87c12a0627544fe88f3043e230c86d89a329d626c428389f5091259c4a43429f908a27ec03487d913aa087c11089a3130e26c431d89f50d9e16f47a689b6804f02e44fc829f004e006c0108025119221144fd80690fb21f044ea89fd06e624fc462874587320e743728b0a86e70d0438980690f421b0c1cf839905ea0dcc432886311ee23a43808c130e8a16dc4f5861b20dd211636f8844919302e44fc89f31192232c41a89fa91970a7c013801b0042009403487a10fb2) (ReplayFast.packedGroup 6 0x20d46858a0123221bec2498a0a804b02e4013804f07321be46859190803702e4013804f00361f443ae80df0df2009206fc027009e006c3dc80b90eba1f443e780df046e09bc178834b2321037e013804f003602e43af875d0fa220fc012c2f12321006e05c80bb004e013c20483fb0bea037c3e186450366080410e801b15a237aa00dc0df07f6102405c8027009e1f0c32281b304020d5437b85f5073e006c0108025073616b4415878504f64634237823108fd087606f83fb081202e4013804f0f8619140d9820106aa1f1437b85f5080e0e7c1cc839b1a2608742d68785231a11bc27d8fb70fda08c638791890bc5087605c8027009e037c3e181b306aa17d4038839f073a28c44dd821d05aa0b8c8c489cb211211bc2f1421d80e228bc013804f0f4202e406f87c3036626ec97b88f521260a5451886c304bd080605c861b00e202ec013804f0f420e7c1ce85b70af2172c8448a2f146226ec4e5871705c6534206fc0bb020a02e4013804f01be06cc346834083670a8c20483fb0c960c643c140df8172009c027840907f6006c012823106821a3432287db0e8a032205cc0bb01721fac0138399017201c41cd830f1326090c06f8f511ea6107c68b843b1b36223c43b83c30002025499d8e1c81bf01c405c8027009e037c3ec8a1681bf01c405c80bb0bd625d44ef821f135201c44ef80bb020a24b4046816d12b502e603880bb0172176451640b9840201c405d80df0172009c1cc8939004e0e6478580b904023414013804f073e0e740d982550dc61d3c8438a1b054e20d41878921131212644cc41b38172080468285f1036616dc013804f0f420e641cd89bd1e020be4665821d231a1c44392874d1e0a0c3c4cc899d13064bdc15c88f321b61e049d6877e843b02e417c82d50dc2097444680b9004e013c3e8830f043a266212ec329132d06ce013804f073e0e641cd87b9203606cc1268edc84030e1c3c788c1001102e605c8347013207ea06fc5cb145902e604a834680e30b9c06f8071017610241fd839f073202e412e864b0bba1b9c2c340b98526009c02780b90d1a002205cc29301be01c4013804f08120fec1cf839d0c8a1b9c14886a30e2208043c182a30fba422451b89e3139a0b7405c420180e20fec20480df0c8a0a44351871105260b5418c80b981be0804013804f0f4228d451b80b913c50a461fd84090c8a1b9c013804f04ee1994148878281bf01c412a8027009e0b9c3af919104ee53e2038c2e700e20c242c68027009e10241cc84010eba1d5c3af829f05e246448b48c231a365af406f826e85e30e6417843098176006c012883508b1037e11b883e80e311fc09080df004e013c1cc839b00e20204173829306121a347d68fa3288e38f2184c47f00e20b9c05d801b004a11641fd84090c8a1d140408027009e1f942fa831f03ed0b9e100830880e3080406f8027009e1e844cc898113361b2403882e725ee428c47d82d50cfa145c45f84af217e2642257c399155a58c2038c0bb004e013c20483fb0732006c012839b04ba192c2ee83e300da01c437280ce85cf0e642db838d05cd0a4e17380df0b1a02ec14985eb0c7634b2149c5b701760a4c6f4823d15a111fe41980ba88df10241fd86e10dca19121a0c39907360f7c05d420181760e641cd8341294a0d0430d80df004e013c3d08a35132e1b3c4de846f1bd221948518a37137a0b5437682fb047e08044a4446f81760e642f2838c88b304140674347908a02ea1a0c3410b1a0d1a1c3cfc70175032e013804f07320e7437080cb08dd0bc617889b88697009c20483990802308c68d4347918602ea1a0c2e7004e013c1a0869300110d0617380df004e013c1cc80091dba0d0434382091e190d063788027009e1e841cc839b00123c046648f031dba1a1c20f8f0d0876164c2ca8891112e223c872910911be21dc94c964b044e53048ba86cb0e260d042b788bb21b621243c0804708fe0f0206fc1d901be09741874329804e0e6476e81e91ddd0c3e01386d28613009c4cf42f9804e013c1cf8399073a332c7778ccd0e9d0b9e2c680bb0c460d1c2f587aa84bb009c027840907f60e6432686491a161a0c34691911dce345206fc1d90176009c027840907f6037c12e80df004e013c3a580bb065207641cc839d258a0bac66690ba84bb1f2c32540df83b20be406f839910ca2ab4367830905aa0974b1882e68613009c02787a1146a428c4de42f9a4e602ea175c027123d0a7e05d80270f96013a149c5b72589037e2db878e817727dc013804f05f227dc1cf839b052642e405d85b708b2037c31c82ea81bf0a4c4fb81a1017616dc1cf839b217211644fc830913fa037c013804f0f4227ec38989f10fb20a7c4ea4293861e02ec2db89f7004e013c3d0839b12d627e47f285bf13ea27cc4d8854926a6268c4fe86510d060d2c17589fb0e260a4c607430f93ee009c02782f98fa627c213cc12f03da01ea05dc2f9061e0e1c0138399073a0e6c24480bb04f20e741cd848913da27dc013804f07321a4c34388e30876223c25784771ea102ee4fb8027009e27c43e687d30f8202ea257c027073227dc027868d1e161e841c789f10f9a1f4c3e087d913f627e44fe89d50d8614241a0836727ce4fea1c3c2f9004e0e641ce839b1f5658bc7ce430f85f2133c29f89f081771f64013804f0f42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11be00d947e88b3006c888444380361c82206c01b2735102600d8722880f006c95d4405803640fa200c01b120d0fee00d840c815b006c0564029803600a21f2d0e5086a4c14b029195094a1574399942509c2470a1dec78b0a7d0e7e263970f22890e763b493e303b25aa21cdd397073322441c7cafb208231521c3c2032d590d5622d83a4869707dc324429f80361a0420a904525220a7a047c01b295e023c8a7434788ce15f4a1f43418412001497d433d88a649d2194c01b0826411414884bd097e4ba49904327965218b2190c72f05a10c7e1f89618863b1a3492042918036183c20c90450d0210d46558291252216747bf92412b421a7a12dc609095a0aec407825a861f1be4b6641ef83de2b12184c41720990bf6307868f086a399c611859d05210bee94e853885f30d543dc939e85e31e2ca2f42eba58e14b2173c02f00ba224444790d110ee0ea4aaa83e106290b960a684a526dd0a7620f9571277a2404adf8d17101a151c36888930312439c9be829d2aad0ae625d9378853f07dc9c0429b86d208aa0acd13508d205148e9939102b10a5e98284a921ca4c148ca960509561cfc56f4295803610449159343042210d4733904525121c8482e92e9050a09cc13f84c901750a4e09a91168523006c3078435082a501c925428f8d56133213dc44106d244ba137c01b0146316a135c6090412236c8d2425f864e53e20c9c1930b9a417212ed20921c509563089261153508ee648816d02d6291a11cc6e5077908c667f859f086d08be9ff8182843b10f410dd14d09ad08063d08542836713bc2768336833b03e440c918a830b006c09d84c1014645e420b9329257504fe20a9567230d04269a5844081c70aec743407f954601fc11d80e30d6e1abc35a86b90482291c25f81090e9a2a9c2808415082e06740c286b70d5e1ad435c824101c6042425f874d0a02105420b819d1c3604fa0cecaa50e9a2a9c36187a1097e133c38882d50e8e24240ce88430e621f7c18294fd14f104260718aa500fe12fc267871102120b543aa8aa70a021b0c20a86990d3a194433585b715521e8c3a393fb121209ac47b87008213038c552807f148e12fc0848aa70a02105420b86990cd62aa43d18eff030b0bf409fc1fd14d1042600d80e3154a01fc35b86af0d6a1ae4353871f0e4a1d445548a7d0d3204243368eff27161e9c27a8a83063a0332071c07f01c601fc523808d02d6293a071ca83055e1f540c2407f8d6e1abc35a86b90482291c25f84cf14ea2a8c0718201154e13fc28083f9082a103c20b813f153e1b2c10d807f0366086438886b50f421eec3ea868b0e8e2aa45438a83121a4fec433865521fe2a8414b85d314b5086e17d82f514f22b24541407f8d9629d4353807f14b655642f490d915061a5c3d087bb067a19449fd8aa880ff1b2c53a87110d4e01fc10d87a10f761f543a38a83150e243414b8404843729d434c869d0b9e19fc3958a7d039207ec534407f94ea087c10d8a8314d20abc3ea807f0e121a642e7867e8403038c551874d036608042f38a8884032394066413f8d6a1a9c09f41b3851e2a22071caa3154a038c38f87250eaa1d345548a7d02123bfc3d382391505038e5528aa314ea291c25f84cf154e13fc2808415081e105c10081b30f521e8c5418aa90e5629f453a807f01c5080655386a705aa0bec17a8a7915060a8c84341b38d861c4435a87471212240c47b90db03662aa49d384430ca22a842e98a5b2a02540c2db906f153d06ce3958a7d039229a40ce81b318da2a0a0d9c90d10ce242447b86c305360f9438082191e9d06763958a7d121a219c48488f70d861f0c3c28a8305360f94380821918d5042652382db05d20b945418aa714d21d34190410588c213f2071c1c914d1037e00d8197033a00a2065c01b122e4b643cd40bb82ce14b205cc12321bd01c69d587e480d35d04770404f87b250ba013d2ef1eea00960d68ee480432eac5d485bb1681006e00d80bb004e013c20483fb07320e741cd802500d21f4c1ef85e10c8a01c4283848900425bc47d2402180e2009c027801b00d21f4c20487bd080202ec1cc839b07be175433a838f004211dc7d38f9d14721424afb4071804e013c00d80690fa602ec3eb8105126201c411789e302de2522038c071004e013c00d80690fa602ec0828931092a280a038c027009e006c03487d308121ef420080bb07320e6c1ef85d50cea0fec01285e10c8a21140108fa51f823f147d784270a76025421c8fb91c7e2244447813115f621dc4c580768043009c027801b00d21f4c20487bd080202ec1cc839b07be175433a87030bc2009437a8407073a0084485807125ba458413e8285231a1cc4084809280e3006c0348027009e1f4c5064069803602ec013804f0682179c381806905d601c2034c01b0dea009c027839d0736122403485ec80e3006c37a8027009e0e641cd8703231a198478096f11e0d009601383991996006c05d8027009e1f243d985ed0dea0e641cd80cb01c611f200dc0bb08120fec1cc839b0172009400d80710c8a172c1ef4071803602e4013804f073e0e6c341868d0b59006e012801b017202ec013804f00e21f2c3f24071817202ec013804f0f9601c405d8105125a28bc00d8025004e013c3ee891d092e282a012c071004a285c0388025145e02e4013804f0732) (q (ReplayFast.packedGroup 6 0x434488491390cc20a5c7758ee52e6639ea14bc5950bca0a5c74745e586e21792330c76903ea4a4c0a4802b2e1917962f296252566182477e45e59d1a4e1c73e4595812a36422b6cf0d1e1e3c1c22086090ef6225c46f95ff1db90e1602f8f0c854341041c242979e8e598477f411180120a5c15081110132381414b80990ada0f7433e86610542044434c866d083e10f444783930bca107c41d85948d3302641ee86990cdb337c3364699883e0e4c70b95491bd91a4eb3f8e108bcb385c96a8e108adb0a8408882971832382214bc67d0cc20a84088856d052e38146ad82110d12107c1c989011122223c43b95552782163423891250cee17ec99c8ded27b238443c59516852f356c20f843d112219441c98d17190e0a5ca14456d8ada381420f883b087a381c4478877083e0e4c6ad8e172a3655242f2467d85420444707466d83f62e6cb358b9c8cc30a840888e148313180c0f181888c73026476e463398323c1a311c39326e9187e60c8e7e8ba7306478641a998323c2a088c095022106263a0803b082651241da84530aba37c425b4111835204442e981888bf3084418745f58e8245422e9c41f087a224420f83930c064f6499c85d28bdb54ac6b8418983523654088c111012e062223dc137014645e420341899202224c873818901f2018c480888f10ee546c448841f072611ec772952b26ea39ea23dc901111e21dcaaa9365000a107c44883932082077c14b860303ab09440ea447588a657f20c4c901111e21dc1c9935526ca546c0028901112241040c485e11dc90626b3c8901112241042f041119202223c43b95550de2224c873841f2782226489c889110123f841c98ceb26ca03e4a8d847b08ea000c0318f37031254ac0888e8a8bd747342f4d43f291247b20d4cd8f1e5e025c66e841f1dc62404448888f1a2e4394820887727824d94a8d847b08ea50a40028f2b0352068ca958e85139251d48ca93c30a8e1b2c94045e786ce595a2f0c20925f5174e6b88315aa563642030c045005e3c5caaa806122920ea2173d63d1b2d0a86150809905cd0c4e189824c85cf0a8404b82e71ad2240444788772aaa163402f8e671ce50b9e15082e7012e107c18a856d0c1e174c6af84110af60c4490281f10bce35722e9c901111e21dc75a95548adb017c70b431585421a3c04b841f074224041f08d5b1126439c022802f24b6224444790d110ee0ea418a83c285cf0a8404b8e0e85cb10c422185d885430b9c172856d054202742f08e088ba3129c23b850d077e1ddc2c6869e85430254004860f083e1a0421c88911fc2174401d857b062232ec150910303ea1ccc25284a708a64fcc9a481331ded174676e86810ba515b617282e71c1e0254045856d1f6e35340e294b307ce00ecb2f853f16a915b620c860f0d023c1465d857b06221ccca1f81d903ea363c7718ef501f20d9c2b68e85095e14fc795951108ee2fa48dc8a968adb04948a9817910ba206a172c2e70ada0b942e885e105ce15b41728e088ba315b4004808b0ba1179e21c88911fc204ccb7a93491ade1ccc3468cba8ba3356c6468e09008a24049b2857b23c6224401591031c223f84229846508da10ccafe926f24c2131c6f642e5812a002420f8439111e21dc4488fe105ca3b746c2803b0af6546c8818ee508a657f4b3c42e5883e10e444c913911223f842e8803b0af6440c22995fd0bce35c4172813d1b0d0b96afe8d710266525417284d88bcf107c21c88911fc257f4449889f21ce223c43b904101f24d94aaa951b00c6128c002858d03421bf42f8868d0bce4a0c2f4952b2cc63bda2f4ce7d1d1e04ccb7a45e79d1a54ac79c456d8ada383a2f0d27d001115b69418f311dc63bd422083a386ce15b2173c41f05ce183c2f089011122223c7f0887707464efc22d80012bfa00cc93480091bda1634708868108621a7c81687912ebe524c64943a3a506002420c8901111e21dc44890d11fc2183c20f8681277e116c00083a52bfa49a41d181331dee12bc73e45e19c1e58f404a8d8e85cf002420f82e70bc22404448888f1fc221dc94193bf08b60004afe92690bcb37b4a498e108bc34a0c7074581a67e0a2c07f969285cf0b9c2c080951202226489c888f10ee22447f0841f1c0a381c0999495277e116caa191bf029a0004afe8e11094a0f046f684331d625d7a2c0cee31202225c88485811e610b9e04e928305ce58f46c242e787420f842f0890111223f842f2868d05ce179c09996c32bfa2c0c09b8d7085cf224c87383a1008a00bc92d82e68bcf58f46c345e58a8a0e245ef85e386ce384a2f0d63d1b1d17662188c2320860fea2e9cd891202223c44c8877227255542c692831dde04cca4a814d25063bbc30784350cf219d4717820303b6577c73f948f1d3d174644b91091e1a173e94194131ddd0e8e2ae83a32ede3dfa2e6c133024e35d218dc31b2d7e1df22d6ce110b2b524c7034581a8263bd22bcc7690c89147e342851e8a934c1484084d32f0d147e0f887532741145e33d808d2de5006e00d871c8a17006caf84509803618ca27fc01b27dd13f600d938a81d3006c07444f380365c22076c01b01d9063600d818c81bb006c06e44ed803641121e5c01b079512c600d9452895f006c94a44ab8036147a254c01b1955041e00d810688ff006ca57447d8036499a058c01b0161) (ReplayFast.packedGroup 6 0x18d62f1808329664a0c7718cbf040a3bd21aac3551e0a020e31c83550bc6020c31a80950826107c1dd91a90aba1ae421c88911fc2439436281d90a6e050c76d80d581aa3ba2362c89121ca40c477446b992022244872960520d6365231ac0951dba0eec1f181c5071a36240d68d1716b62d542c6869d0fa62d5a041c6390bc60d5435c809501164a0c20c841f077646a421c88911012020c09081370c6a3b6c6618d851cf64e5477592892cca3b9231ac41f0872226489c889722122244404808b072618d40d69395192e000c1028efd198e39f494492ad1ded18d66c38c631ae2589499c8d910bf610cc8ed4083883e0eec21c888f10ee22444048419235215dc04592830072542c31a863b01063b6c09986c5272a55546618eeb0b1a10d4276867928be1ca4488808925d2113e22781b48d8b022c1dd86c51b464d4c2c88b168d8b319421a84ed2512517c3948d9f25d259942648d72810710641dd91a90072542c31d81d9083e10e444990e7112e44240e28083035a018c55e816f0455020e20c91a90072542c31d86352506361ca09813306ce365c5878af7086a13b4041945e8d870ec490046b9a50602541dd81c507c63b747778d8906ce06b45a68b5b2d0a2d52357c41300720ee42f484530c2a1364351c4a507f516ce0a185b28d334a248d44355812a0d52334c777262d0d5603a841f077601841aa86692cee363a334c35500ea0eec03086692b7e37521aac07507760184334841f08722244868835500ea0eec030841f087240f46ca43558aca0d52334c6690d310bc621882f08d3301d41dd869900c119a604b80750776018420f8439112240f42f183a107c619a409b8fe118b919a694180392a16361c6c2813306ce2bfc581866915dd1a66adf8d8e85cb10c428582e50ede16749804665895a458a320c4c507f518e603a86258776018212dc12d04b5178e03a83bb0b6e01822cac4332ee9164e34590268afb05a424e4579a9265d7c26381612545118610186b288bf03b402641c1a27252b206ac0d503532ca425b41118c124ce206ac7410c4a17d2030c009083e04440d480d50872223c457887700c2022c21a81c11c12103c6468e112a360d0c6ad8ded006e0f74a3784c1076615f432041c181163824207850b081e12ec64691b308be07046ad445f991a107c21c888f10ee4d949e0802b08e2509422bd24323990e16ada84ec868307ec5d6429f886a1054307868105fa13b4611834080c3194414f861b00c10a7e004963d011638546468d5b082a13b4a02829e80c3240444990e7111e21dc44890d1183201246ad821900c10a7e21a8c19013210543078681184619143b4829e86830a7ca02857881ab002406a81110352385c1c28e09081e186c07b83411ab651bc2ae8ed726c10d0607b8e05083e10e4448904106824d921c2c61b0bc6385a06ac1a901aa04420e0c03707ba0eca06ac41f0726022c70a80091c2e322c643805f1c0a0704708844108ee478c4478001008a21dc6ad83bf24fa164c7049571277a035422f84572461070670b8209086612ec20a83fb191a568c6f695e71c0e1da40a38d4f0a0506a608881c1070a06a400485951a7e107c21c888f10ee18e40458c6308c118e6045805d2a363384230c43508c1165620f8f070872223c43b951b0b2911861a3803b082e051423491d3038e13fc2ba91cd1d7a490a1c2c1a9070a11822e9c6391b110e1620b840d083e022c1c284390ae3224487285fb028a4ddc23491d3160e076494244e787ca22421c2c417081a185c2fd84310976107c6668385087111860d4808b08c1137e04a8db888c310c425480091e1633bc1a3935108c200ec25d814526ee4464052964f2c81043e4049041021d06a60d4861b1e690e1644890e50ae2442a173c60f247d06a6045800905220e840d4963d1b290a463078681052210d461141c18222070427382e7070a137c2ca4385870a137e9bb91d303b2137a1c2c901112241041c2936506823b72273c2e70c36107c7868439111e21dc27380951b2d139e02e951b1e7219f4219814509cd0b9e173861b0bc50b9e30d83a10ba60b9a0e0c1c1022119860048f0d24fa365a273c41723a644d423483e70aea139a2f1c05f009107060e084171e86017c0248f0b088202544478d9510ee546c79b867d086605148e984690aa2139e27f8618852f0a5c89a43a38bc63bb41b58eda852f49941f341c18012070414b937703e607d404a8d971b0e36141d18900852f1a343ae808b008a58f49bb81f303ea0a5c273857b287e32ec9ad883f0cc9139e8f18f06852f1d7420b808126690706004808b03820a5c27381f303ea0e24330867d0a8602546c48d991b0a36442bd943f06e211dca888be88cfb105c318c4bb0c61198631a80951b12318c9ac44e7811602543308d890a8615ec27346618976105c04a84331b12318c33083fa852f022c9bb81f303ea19f40c282968cfb4ddc336c1450976105c219809507f6318c2b6c63728050706004963d038249942b644e780764a4ca1f84170a6e52fc90984e72b62331c67094a9195915b620f83850ad9070602e841709764ddc0e0863188660fea0e0c1f503e6022c31886350cda50fc9ad8277050e0704682466d87123c3c1f0822317c119862bd93588bcb1cccaf94595812a362214bc3931202224444b888f1132))) (q (ReplayFast.packedGroup 6 0x386421f88992272223c45788972212129c14a860f0b6e107c1dd8099009610d470283710452080c810814d22e2144409387771bda19fc01a80a307bf037c415439d852a1a0c03085070c1e133c2db83bb086a14fc603847707be30b4930844b0911072e0e5822a852b00cc0308083083e385c2c89395272e356c44b88df0132578c70241cf88223f8499c95fd0bf6114c93093112835066604c8d6c806731dc01984e7033211d41ce84310972183c3428c230432073c030841f0872224486891f30ba602fc57d85b70776530c0ec829489cf073c030841f0a924e4a25cc033039e107c21c889115f618d4bb841cf806601840e78475073a12ec25c9771082a017c27681988973107c1c9890103ca180c448888f21e6221487290411a0e21dc00280012102189c9e183c307821c542b1855f04a21bc425c44758066018420f843f23c611dc8a38891111e00040cc8afb10ee45fc1df858d1cce5dc20ccc0991b2d00ce01984e703323614030841f0872224486891f31dba10447f08afb1986022c3128ee5271e530c00081e127263b6c7759493251239ec23a941a8c4b107c8f1854980024e3a273c0330106107c1c981991dd2240444890e51dae15220ccc033227a2402019c0610066066477184e71dca12a47759397272622440008afb00ee568c8b244e7882a01848a3843f1dd6223c27688af09820d0c73d41998116107c48081dd21e65aa4bc38891000a000409090412076478c0cc89e11e55066620a819909da12a425f84bd1e0e3384ad94199882a3c3479c846923a612ec21985090a0500ce041841f1dae43d40198d851dc63ba476e89011122341c034d05f1cf500ce0418ed7083e2404879889100022bec8f180330db63cba019c0831dae107c01990f500d2139c6ca4069883e01840418ed721e62404447887700020f0423891e30056224401981fb0b6e0e4c1dd806905721a745ce83df00da4e8c5358497176901a602584591e6e18cc67083e48067020c0fd8ed700c216dc34b803300d23baa019c0610b6e107c1dd890121e62e74448800500020f9c0379041207600cc5a18f430b760662273c4e71b110ed604c8dae853b1a0ca2741bd83ba3b720d8c361269901861dd8061037a06c410c90d3076a00c414e43b5801206c40de90d3013202fc6ca805f11ce365c17e8d8e837b31dc0d881bd083e10e44488afb076a002404c8d9500be49942bd84110cc2073c91381d929850ed60d88009037a107c21c889115f609e404586251b0e017c6cb8211076a318cb728c0503b25d346b84625883e10e44488afb07ba44d41dac635039d0e7604c8d90837b086463b85d2836f10cc0db81bd05d506c604186251c0a1bb431283b50062107c0d893bf1dc506c61ce8edb025e06c2312c6b90c491bb602483b48dd31ddc99646cfa77e39921a5c60f06951ae6b8583b58d720ed40418e04876b1ae41da8eeb0d721b3c37446d397fe43ca367c6d30d9e1ae420f839300123b8c93e8ee90bfa1edc76d8c51087239ec44881392e951b4e35c86d30dd331dc6c246d38da61b3e35c8edc8d931d2c3ee46b98c4a0ed435c839b1e191ae631283b50736002435c8f43297a198235cc41f03d61ae46cb83dd226a1746aa68f30876b18942e88edd1982020c0048cc30d923b8c36786e91b0a00dc1ee83b48dd3020c76b933c8d93107c21c889115f631dc6c2927d1dd218d60f294c28ba318942e88083083e002431a86c90d9e3c2c38c90f12f0e00048f18f072b46048c30f4635883e3c1489e8438876b103c21a83b3076a119c2ba931c8ba3020c00485d10d9e34fc27394bd1b29139e20f83930d7243c44808c5f18c600ac27345d18106107c2e8927d0872224457d86350002478c36d8f2f0dc73b5ca6146db83d609e49e694c31dea3cac36ad4931d0918d687893671e5d174621a841f0ba21b54307868108220c4465d81d90e664cf46c78d91095e10e431a8d708dab107ca5e8d8f1b2a07acaa645d1883e21ec8f18d8f0872000444790f110ee22bc2e88d948da734fc00446cf81160a7a364cd8919961ae414f8f0a8d8b00b48e246b9883e00b4878466d8c1e308231ad14d2bad178e2ae948a89bf198c1fd43558156047a11ec7950cf507be25394a7087d020e0418039047a178c0f78184847b020c9bb81d9028a00e403a83bb09be01741aa866d0bc607bc11e80610b6e345c30193450aba16ec8e986348bc7137c33683550bc6020c9bb81d91dba474c2ae934686ab025c1aa85e31dd119b603a83bb2b7e018226fc09509be178c33686b90106474c2ae937703b24d1a35cc0971b3519b61aa808326ee01d41dd83a10092090c03085b70aca0f8c1c68c108bc7020c9bb81d9028a01d42f18901112e224c88490e70776017410c80610b6e06b40e28063045605bc1f38ab88bc7137c04a83bb00ea01842db841f0876224487285e32c0a15749908d8889bf0eec2f18355010601d403084df226a02542db83bb07cd178e79a83558106051401c8e390116178c1aa8cc302b23b7231cc14500724a4c89a846923a6056403688c901990d5603a83bb00c241ac1aa463587c639fc77781251571178e03a83bb00c256fc1aac08300724a4c0c2808b26ee107c21d8891101202543368d711b0e59946c84083812e02541aa80830c6a3b8c2f18413077646a42ae81991e5d) (q (ReplayFast.packedGroup 6 0x2024b328ad48b2f034c04a8548878b100c5ee867a8757105432283ab09f5034e00080d3078a105427684c10c1e103479093c71d05089e866966481a71c540008d8d044e1c4420a80010c1e165c0698045001229fc20687ef2a323c82069c045082a0004307861b0ca216dc34090d51de6079c0694597844e1c441dd82970e05089e67380011b1a00b421a8001099e089c37486810c1e495440090491e06104465d918324c21ccc22984a509ad0f163888717000249f41e292cd1ea50f1638b927d0e1d034ea0880d324e243243fd87ff03461b4443b90e70b2e0f14aab471988864dca374c57b1e05176628585d88a2310d40a6808d0dd2144238bc2270e210bd60f094c2844f0bd405f84110776089c38b91a909cf1a1421a82110c1e308c2088e6725120f7c05dc4e720ba0a1413980ba8e2f026411346358822183c90c86490c9a1a0c31a4227844e1c5217ac61b05ea00049668f028e2b0004770471180023c7a380c37117dd089e11380088ddb2b6c32242278c360bd41138700889f1094b9442278776000430d82f5044e1c440ee8411086a01d410c860f089e192432281f70ebe1c5478f444f9aee012c01b841109da15dc3768911089d1c5602586db1e511c4630d82f50e1f00040ee8f1f2b5a1c0e0008f028e0300040ee92471b191bb6208860f086a13b46bb8c2328be1ca498892eb0999069610c8367034a525236dc1312986200c400910922da1afe1b89198844f0024341861b05ea000411381dd0d323c7c3418f29086a183c93084a50d0610442a280a70dfe2ebc31d941b0d73114ca2642278002089a34cc0750321089e03a82191e523c7c78193cb02620dc44018801221245b40ba814d0d66080c0ee82268cc3563c3304693899a15642274661a8f2133435585868c67029405184cc8c4751e41fd4613814600a20cec1ad02660d9c0ce428f88860a3c3b743dfa5d60fea17ac2f500023c9217ac6130c460bd21e4d3131db50bd62a49283083213b401c860f086a00041dd8095038a16f417a91a907921a0c611945f0f160f7c09b866087bf0eec21a860f28be106427687290aee00e426686bf014a24440da805520ba022433c43c99de6183c21a838907462cf431d864309ce2d4c1e4869285eb00042a480950b7a07149418ef3083213b401c860f086a0eec1f1863301022ae414c80a309960bd4341878d0962577c043808d07be19e217ac38905ea485c18d42f5969a2d7c17a8ab88d271064276860f086a308c320945f2512245a336c0f9150519a623b8be88cc32df49754641883250fc7bf86e10c6b110c3b74633838a2cfc2dec5bd1b191896257879b02be4d3400e81168c27184c311c0012eb5184e0008f25000215249418ef303b63b822e9d3091bfd16f69778ee08b1f076c7a9455fa5de38122a4c0011c19139e13f905d2059135621f8ddc839b202457d812b039912e66b8812b2e0d126e20a860f1be610d477c84ec88eb04c48b7446189e614b220fc1dd19e10f061e08efa87cb04c40978f988787079cbc443c183c25e1a1dfc82f1f750e9620a9566873b11ac96442e788d23af49a0907e8573359cb328d58853b01b45554295886212ec15c853b0ec21bec8e14253866a0cdc1a782d284530ffc30a93730765075630786830ce9073e3c8883c8357094c0ea41a5829a1184113415b882a1a0c173415788b64fda041c4bb256101863098640808f1824aff4033aa2230b2000c0830066011c6ad8061000224044478877083e4f0423895bf1c12345c2c693951c2e225c45b88911fc216dc1dd81571c22056c8828e0e82b710d470a815b0422164c70c97571bda131c0b094930a7219a4703415b9ab641ac7024157810600cc0ab8047852a020c01980011c2a24044488c8d1912107c1c98c1901323824702803702b600cc04180991c0a011c70880011c2a240444890e51fc2107c8f58e072f0a188c70a4047852a020c01980011c2a24044488c8d1912107c1c98c19013238247028037008e056e1f28e0e808f00cc04180011c2a240428380471121055e43d8d5a808f107c1c98692800300cc04182950002011c70840018066020c00084a91c1d011e14a80330106000470784150882223c45784ed09820d0c6f64001810600cc0308295008e3844000805d191a32242db83bb2b7e382420886988003018420f83bb0066020c6ad8439113244e444b910911220a540238e110862323464485b707260264702815702b638640008e090822073c2578dec80030dc4030841f0872226489c888f10ee225c45b889121a206942de85bb0f620ea41d284d50002519424a83c0834b107c21c888f10ee224486883c3000247c20adc0610066020c025841f077610e4447887711220a540238e110862183c6468c890b6e0e4c341878b0cea16348ab83c300024efc70481cf04de37b20abc0991c0a10c4307815706e20d9c70c8e070d0619b43c5820328be08940ec829c82af026470282290406456c0a68161204a05d2023c295010600cc030841f087e223c43b8475008e356ca3581ad0b1a399c702404788ea00cc041839d1c32018421f8893113e223c4578877094e321c645841f013238140d581a523c611dc37f8cc5008e0efc286849b02ae212c2c7877908ba11540ad44758066020c21f888f10ee11d4a8d8d5a88eb01840198083073a) (ReplayFast.packedGroup 6 0x105404580572ba213b425e832b0d0600643b491c703b218bc8954019895200b421684150116183c1a581d90936108421f9571277a224488e855d08a618bc0908af50b4e156c9ff86bd0031126e77281e71ded0d2e016913321e6200c21091091dca009c77b829b1e750cae25495d1085a105430790d506961574195887522ee50440ec864b0936169c57a4645834a15f6045844888df183c3408c23082a0fec237940502b514a633382c321f90d2e20a834a889310b4307868518465a9420a8e6704224e642be84ed0b4e43f499684bd08fa492c1b0857f02ce03ac61243eb834a0fac05d8d8b013a363c2948d890c8a11246c84645882215f2294cd5b00621bb46c743eb87d6383c01680bb1e2614a421086d30a0e00b4216860f0d0a084487e932d029a1ddc468843f0db63a1444884a521a2498478283a90c8a5d642ae8c2f212114a61f58e0f0a522ffc8e3452987d63cac05d8f131c1e14a410890fd02c21c0a38bc8910e1f2beca1843eb8176480c70581a50e1e129c1f5809c8e1f02ec9018e0b034a0274708857d082247e470446eda27e4d9a2bec685085a15f236dc421218610e2294c685085a183c10890fd265a0584294926111da329a2bec21109da43f4294932c8a2314ac1ea444f88e21432224c4a707d71084342821121fa144445a8894879b1cf40f74329a286135a15fccaf057e049c6fa41a5812a069422482cd09520f3419483eb1d061c3c7909431100245b4b50831186223ca2224c3cd065206941f58ce71e3d0fae0d280991dc10f360d28e0c86530ca40d284351e06221c2244329834a02ec78841a5812a02ec307844f06520f340d282cd095215f41f586db1d0d0fae0188421223a0f0c1f5963a8afb022c64784bd09520b34ae8804b086a37b47088421087e054c44786ed115e381caf68471285e4ffc23e846b04ce01b4a0b41a5865202ec22783cd034a15f48e587039d0a1b6e89f94308afb383c6f684ad0e0611020d2c099034a472c5ff91c0834b383c2208891112e223c44988991fc24424457889f227215f470894931c0e076c0d2457d8842129c025864108b646fc2be869388e208beb33822e8afb15f4ab143cd879a0b3464784a91b6e382473f8f070842048c36d843e879b022c21a83cd08923c121e6c693079a1c5689e84408db7447444880030d732024b4f43cd811638246f684112a2a0f34093845324ea3842349c4350c1e1a4c782913f105e3822194c0bb089e382c1948f0123963c4c25496b31e290ca6668808b086a183c93095b524fa077435c8e81086a183c93084a5006e012c789812b00f6200457d9049112258b419486db1e391ae621a860f24c2129401b841119a2022c16683df1e261ae4881444f81323b7c70287151cf61c5c76e844f09524edc772444f81323b740188e7b089e3b8a38bc08b086a112238ac099086a183c16686931dc6472c76e4449879a1122227c4ad02564c62224c60f24c236dc2278448879b00dc1e642bf857e32ba388ce570dfe3972387ce8302463832349c05108225d1c34992608e07224409393068ddb4f5cb06464d8cc21934221844a879b10b41ec83cd2cbd1a4eaad83d9079a4baa1f5c03121e655c40ec83ea8c8b1914448843f1e55191657d93bb025e3bd2320c0350c25147e01a92e50c25113e53d842d00a21044a8a955b07b215dc883805b079a111c11c851f089d112621680510c1e104401b95152ab60f649309107079a112497590970d7a122c0a5827523c1165e1b395da8a933b7c0ed8ef089d30e241d1808115e51336341860f23a210b433086450e96112e34984cd0896599a273c2c307a9113e83d83e3a62a070c13a848a865310c4208860f0d061e2ca2f86ed22050c460ad8df30aba076439a42fd91223f84b6542478c1e10c412383fa85cb1174658418d831a070a165c55d2ded034e3239381269d02ee05d809701a502ee2a480d30c1e1a1405d95c30e2e07c4188800105961ffc83480010e2247cc78142cb9e064f2c78f40bb8002383417287170176034c05f86850c1e0b2c208857b1976084421a8e6709da0c3c221859d09921b04370951c85970b940008ef3025e02ec0698e6701320bf42c6970505961fec43b8329089e46ec7d542fd8d0a08440b082fc8653034c0008fe91b92109402292391ccd0bf621884c7265a38bca8942e581760b3620a83288177000474180bb02960004779880501a61a141088435265a0b3415d8aea817712a405d42cba8223c0a05dc0011de6234c17e83bb01a602fc20a80010d0a183c10884351cce026427682e518464cb416682cb09d202ec32242fd81a602fc17e42e58d0a084421a932d082a13b430784e702b6191406584e506c2440c00a902085973bcc1f182bb15c90a660ed829a81a7000477082cb01a64a0c20c85970e221c5c000860f0e0610c420283fb094a0a641728d8d26363c0a172c43125061064340860f0af632eca44864105ca336c0448c7a8e070b2c06992830072106438b86810c1e1c0c09b8b7d086a13b461184cb099242ec7bf831b242e1b843c686c10962500404695de8e07034c00092831de63c84000848d1d05034e06985488dd3142c85d9226859710541658329898213b2165c0011dc2105406980010776183c2cb8549081a363466a8cd91e423a0c148832900123c0c01782cb0fe2)))) (q (q (ReplayFast.packedGroup 6 0x49fc0718e83025a3a0c779832103b60aec17040e38032106493f8027034a00ac2de81c500ae038c63d81bd0d0615141d18389169d038e01c8299026e2df2015c0970031009e00c808b004e0a440718019004e12a405d860f1e2a10840ad81f5158a0524960853700561574ab88f0082b702ec12380e38032009c254808b0832183c216927f097a038c340833d1846041c0ad40e380324a0c00c808b004e03cc307956f095206940718d911ae236142468d8681c7006420c927f0c1e009cab783212ba2015c0d2808b01e6071425e84bf095209ec97780e30396081401d92e9284a056c2a1846709ca46b41c48ebd1efe4ffc161840121fa23341018eff2bce3a3a102ceef291e2d2c0ed86830445072e21084a90c1e55bc04580f3083249fc13d84a5072200bc21d95711122225c2ae910902b622141028eff06e2072a071cef701c63a1c0ed828f967602040928ab684f73b6c7728e7b04bf10fca05966484470ba477f8223226103ce20c927f085a12a4307868503e64d0c6118df315ea169c77c402780324a0c00c81a50176009c6c5825f0d023c4c778808b083213b407984af07d63a04190812d05763e3a079c0971dbe106427684350d023c4c778860f1e2a03cc2468e8081e712947788cd10116132c26482db21763c040998f7f005e03cc454425f8176009c123c1a50032362c77884190c1e13b404b8edf038a1524977827b1e3a1a0c3c6825f03ab1cbc64940278116006409580190116009c1238419095e49fc0d2832103aa0e241478d991b1e361c6b88d850e7a0da415d81db17a62e1c31e8bd0851f022c01381d50032106493f84af0642574412384c30a1610b4147829b00764ba431a429b804e006404581d50c1e1064285927f095e091c0d28321051e0c6c16641d5aba2006420c927f0986142c216860f0d061e2c0ea867525d2169c2f4428f83b20a3c97783a322610a3e1c48edb1cf60e8c040965a804f0064045812b034a009c6c381a50116006404b8d851b1e3644631841924fe10fc4488fe1051e123409992231ae2114c975943e851f06940458019012e361420c927f053212346b840278032022c013812b883249fc02b812b0621009e00c828f053614dc090842d007618d420c927f0116069430780572ba2025c1ef81c506961ca4221853f079a0e2401383a3169d0a6e00c81a503b207cc14d8ef51dc652cc174c36722610a6e0d2801903e607140ec828f0a7e0a6c977913116da1a0c1d1429b8a7e00640f9808b1db63b9421f813309d222443418809037a599473d428f851e022c02b8019083249fc21681a50c1e00e414c864c851f015c00c81a50536106493f842d011600e414c84cd051e0c84040941f0a820e8c0e28b4f179e2bcc5f982e907910a6e20c927f03e648ac14d866087d71064307843107f6130c3408c230dd10cf6216860f0d02168477c42478832183c21883fb0a161a140f98c23048d0bf617e843e85b7022c20c83df05b50b8655b808116750b6e099833d287d075634181d484bf2d0c5a58081157a0b8416d82e9168e2d445bb82a304bd0f3630786830f1a45ea095c41924fe132426595d1085a183c8aa86810b4242ec10a93811efe1a7c64980810c4a106493f80810d06183c321875702550a6609b8298848f091c166434b885a112a18dcac70cce43f42938c24804f4bbca59802707920f347764311885a168434f83d50e521492166c649214e574a0eac019083249fc21681a50c1e1e2c0ea85a70bb21d5c7bf86d90fb61454612429b807204dca854299aba2015c21682990992132c2638633007249e40da92e50fc50a6671895a6837b10b43078c23083249fc01d83df22063dfc3708137025710b461184cb0ede569c3c685a70ab623ac33c8023011a045a079c4530635006600c8e0d034a02ec788812b082a336405f860f01e613b40de975d1e060fa4a178cff0a5243520dec019034a06f405d8f11025603cc2de8e0d1b1a3b84b528e83005a3bcc694812903ce200c16691091e060a6c18841bd803202ec788812b034a0a62095c1a5013a06f400c8f1f1c1a06946c6802d01763c442168cd9017e183c0f8834b1e061044915934307be1ccc741812b095a516a1c2c361273d0d2e00c8f1f2a6e38320dec0191c1a3c7c779813506960e1478180191c1a06946c6802d1dc201dc401910901763c447918ef303ce16f414d8f290d060714208842d19b202fc307878d03ee19241ef81bd1d050d2e00c8f1f06963bca1c2c0191e3e3694706434b8032383409a81a51b1a00b405d8f110657015c1089021029a01dc400916d0b350a7e3d0853c81e716842168057053e12a407942cd882a13b425e84bf2ba202fcad94299817e11220dec2bb03ee41d459d40af8e7a02bc1b5814d2eca0c0200cc0bb034a00646c583eb1c160b342548e8111a23c5200cc3eb01160a7c1f58019034a356c0de855f05323824646834a85333814307802f09523844210843b2ae2225c2ae910902b6386414c8e0725820764aee429982b60a6470c41bd834a15f41f5401987d6022c14f83eb034a183c00c86451b0a0cac0de8d8918c60d2e20a808b07090cae21084a91b2106f601890f52ae207640f3855d2582361a00cc3eb0c8a006420a808b2ba213b425f84bd238e07641958769271206f2195c08b2b661ab200cc3eb0c8a) (q (ReplayFast.packedGroup 6 0x2cd40898b6317b60b7c5e6412d8032121477984af00be0dacb55852903b215e47068031025a01f22bcc14d02a643bc7594529890a006477984af0ef60dac20a87a1040200645a28ef302aa2fd4a1a8b3502a607846fb44af86d6396c09793bb100245b4aed814d02a65b12242c7a1003212143bd8543095d13b6259815324c512be0f8855e890b07c425743078f42150c02387a104fa00647d8877b060e3bcc1b58484860f3434128427d8f42150418383b5012e13b402383071de60dac13e8e53025e02646e493bb100245b48c5427d84fa0e44099873d2e9d09f600c8fef1cb6129c099873d04f913b602383071de60dac3d08541003217647d84307a506011c3d085410af2006430783070ef612141b88f650a523882183c0191fde3db425392831cb604c427693cb0e6620048b696a122e25194763814d01e204e4051891b0476045c18395d28c1f1e847a98fb106e217663bd84848af31e842a08047003207c42af877b1fde3ec42bc92831cb515e6253877b006204c458780991b9e4da4a2d88010f4a45b409c817502a63b1a2afc7a1090a31041b190b329da4f247cd824c8a53549c75f44ed806251720aacb451765011e0aa804704321e8427685258a860b2e16583b489db0554023821909231e842a0928307690efe0c7835110390e66aa887970e520fea023c15508420efc1cc843f112e237c248877b008d12e620a803128224eec0ec81210c8e574ca714491887e224457d821906e21e8400c954b0a861e8424283b517de1ddc3b4976d05223804157815307160d4c597439982aa00640008f0d09220e6421f444f9a9e0fea1dfc1550f4200642a0843f097222443bd8afb077e552c70b43bf877e39020fac4eb088105563d0801902aa13b400c8eea8317150c165415582aa32640c5815503ea113c3d0801909db1dec2a184b98f4212e20fac01903161e842a181f4892310842928e34889f00640cc802f2d1a13b42ae8e3304be5bdc70042cb882a2c720aac18b0f4200642a081f505960ed40aa92831c510ed61c483a317dd0b2e3d08155059507d63d083b51c3a3d6c20c877b188212145a281f507450ed63d08155012e3902165c2cb084210e44488fe1012e3994b4d8e3285970b2c94181988597108401780970d9d062e21080190316113c01882cb09220424000843d025e22442758edb15f633e41da4491806233f421e911d112204bc57d8edb076b0dbca0842cb8062108400c8099076a017c9db8109087a124409784eb1b4e0b2c74e4525887a13ae21780570ef610842bc43b580621084248911d025e048c1da8ea505970b2cb46444f8316108400c844f1eb61dec000843d1ea2223c02b842f0abd113e21087a100320264292877b00be10f4448888f15f622bc27585b500ae10bc227852925e516d67be8db10afb04bc8ea44eb882a13aa2bcc88f0abf113c97988af0a53080c2c690fd27c20f52292cd1b1b7600b488e812f04a23e12278c47f1d4913b6b7695c6892307c4018843d223a224409090d1092113ae00c81f1168a5ce2248d5c729c24c2a1b7c1d906790ce62a1976c84a307c419e418b8f4200642a084eb02ab1dec62084850f3a48d43cb90b329da0a0413f833906c22f5c35b86b5187e2eec597825105ba43f424885b506de05540a98c2d187653bc379818b10a913ae210801909d600c4210911d02623cc2275cf5b1f76026409891371b7513a6a46841f1f8513362668dfa89cb108cac144cd895a132e1c89356851f42cc1388749051d09aeb08842904d5113e217805708521dec44b888f25e6237c457858d234a0f541fa844e897b00047a844b9890a31041b190b30c9e4f22257c0191a8a0cf2254c43d11222bec9bd9410893700647864485988222845f743bd8e7a0ef2237c0191e4d119e0188656889b07245eb444b8a7a038a0eac1d507f511263ce879704e21a9c384423d886a085411e4377805a0dda201d5d12d4510062018ef8878b102c1e243eb80ea12e20e7c431039d0f369778d9686770b7419d433d98ae0f3200bc01706790f7e219857884731bec11c40a9898602a21e6c1470d8d0db600c836c8793180c41440a9815212121dec13528b50d2e35486b50edd0d166048bdf0f4e3032147c369051d0cf622680ed09210c6e1a99158862350e453442ef966a2ccc3d18b30852330f41488c3e85c70d64b0442e1a9b21f7216dcc41187e1e945f742cd85da3bca14dc7e5077a1f7214cc70d0fb90a463d18c40851f2f445e282e317f5009e02d802684fb00c4a2d427b948213c457c424786c2032a111cbb117060b8c5c4420583ba3dba0e5c031218906f60af934c834b311c43c8c430f4a2fc20adc15b17962f620adc15b05de0b8c5e7415b977e0b745e1415994862c1424c8afc825b20048b695da81e72b745698ac11585038e6208c3d0f4e2fba05dc02b170a0d145e382df17a500ae1b18c531709009eac4929b220d006601380bb1e22006420c860f085a49fc01584a9097a03cc34085a10d3e40b4071846e81e7006494180f28257320c0ac40f3804e3bcc0d28019005603cc2de81c50c1e55bc20c927f06423b8474181db05760a3a079c0bf01e500ae00c9283003200ac20c927f0256015c188412b883249fc26384c90256038e13e84ea80570064941802700563b8478f8ef3034a16f40e280190832) (ReplayFast.packedGroup 6 0xdca378575086d098604e8f21006e09141ee8230848b00047ea8e49031707ac436410fa93a0f2a06cc0d9021e02bc00c87a104fa562c237410f8032043c089c77b051d043e23780d9815e036414f811281b300643d080d9216631043bd80af022615ec93e8733021e000404e8f3f287e114c16582fd1fb1044e10080190f420364859810f015e0a3c3bd8113076a00ec3b48a510646062a089c019051e1dec3d080d92166043c1da87a10ed21d9438380e306462c3c79881311c2d0366057811300321e8413e810f0a8615ec323927d0f420b6c06c838883e7000476f4113815e1e8400c81130a861e8461f828f05be1e8c18d8c3c82271e8400c853d0f4230fc14782df0f46416c61e410f815e1e8400c810f022615ec13e854318821dec0f9830b0c8d07ce932857b011610443d08b7f03e6038c122823f1a0a2eb493688210dc250fa0f9c7a116fe15ec93e808b08221bd436b94f7218249b40ec81f304d638cc6b6836b0cd9044e3d0801902261dec2a1828e8227043c3d0801904c242cc2a1811305ae30f437f800885af1d8c3d0870682271ccc04587a10226038c11f8bad29f62f2477e8f3105ee07ba089c34b16fe1ccc37a88e50dae423418686c117920ad45f7872515462f5c16b81131f31098600c80af0f42150c3d0828f05be1ddc14882af060e098218dc63f182a15fcae0429fa4ca0a7a147c7a118822284859828e85bf1e8416f430b847e0b6a183c7a1047e0b7e16d828f88924f2213ed551216632ea135d27d06ee365a087c7a1003207c4087877b0a86157a087c0af08221e8400c81f1168a09ac2a1810e84d7000405784110f4200640f88b450a82286413592150bf64d747ec83d7180d09ae0f88bad0f42062c1bd823717760984148830b0899098660a908d0afe191a0c5cc410f422fbc16d80e30f4a1d9438482b515463cc4089c16f03dd02be05787a1008e149402380af0921011e05780470032044c7fb8e551ece05561b8812d841207741c7916a822702bc3d081130a860ed2089c12d060e044a096c047015e00640aa818b1dee04b4220889722120814a098e24840b04bca1b418b8032011c057815502261da40c584411122225c57d90d1221212e47128c9d04120dbcab5418b808e02bc00c812c82ab00047e18f791cda3b547ef8031024650c488e880310021074884916d00ae077435f4113815e1e842a0804702260ed413084411122027457d813901464ca49e281551c4a1c041c5818f063505569e582052821044e0578019008e044c211812d02aa133472f412d9c7613a47ab41138f4215047e18f791cda401c38088e721ae3f7c21780572dc60efc04941098c6e492a057c0af193202bc02381091caa044c77b836b025a062c7d5412d808e042472a8fab02263bdc09793bb0ff640a4401882d006200647fb8ec1025a07260f08d46825b053402f812d1f95044e02381091a6a09440574109815e011c3d0801902120ce477b836b02260724135812f2dee157421192510132359a135c047015e04243d083391dee0dac2208899227221cc0ba41c99dee39b40c5c031025e12bc03b411386d638ec220889922720b7a084c0470032042477b836b0226062c0e4812f024a37ea0e4c4231dee0daca1b80991ace10e444c91392315062e7368ed5006250c400088011fbe45b4aed814d025b0e1c87e41139c7604bc08941098032011c05781f10212017c19e95d11a49043e0f887692ba610543d084fb0522561c16d410983e2354c19e40af812e1e842a08047025a04247d58fe91caa00c409893cb1006200442e916d03163bdc39e945b094a028c0f080ae82131e842a0804702123bdc1b58bef021e397c71d8133088222447f0845b2de9043e11f81e11759042600c80470f421504096810f03e2157c0848139161e397c3bb87a10a822eb450c84230882223c13582371776194c0e4884f17ae134c1858c3e8213011c3d08541025a0984018810902623caa135c7a117de0b6c071816f21822a8a130ce3b1f6a062e0988139161d04b63d08541008e04b44bf814b161d04b600c804703e23c840878423025a055472f8dfb024e12b404c8d67005e10e4ab888910aba3f846344155806204240988eca825b38ec7da81310227042401680991b69043e7e18e6d2396401a023c7a1008e09f4089812d02aa0e240c287a107463bcc20a801926ee07640c5877b08520a3c74a8851024a054cb39810f1161062e7b6848d1d8d05563d0818a825b04b4089827d082a011c3d0801902aa1dec13583071de60e241d183ab051e0984710428f8f422ff43ce92352aa20a3a130c1d90f420e8c1c484c10402006413043ab882a1e8400c8b4517f90c1e100976c84d7011c13e8113025a055430484290ef60e44276826b1d29055600c81551cb509865fa955121660eaa0aac0191eda055476383711a8a35043d0826103b25044400916d06720b7c779426186e21e841308ef30712079c5ca4261882a1da41d28141299e191c13086e524dd0556b50909d286104b6089804700321e842a1860e822709f464c804704fa0c1c2428ef306d6105400c812d022605540ec8031025e01f4257c80122da0b7e43995da822709f40238307025a00642428ef3095e10540898155ac92232a089c4150f4200643bd84851de60dac09788730a862d140aa8bf5162a))) (q (ReplayFast.packedGroup 6 0x3b8a193c0250066097420e8eed1dc2108419380bf00923d5402b842f012a366c07c8439111e2264457913909023a440a995ed2ce62e3c0bb84710eee04941b1942f07aa3b6c1f485d50ec21f72240c42f00ae105c67b84c107f6130420b803929aa4b0c309846308d64bf4abd4327864e01247a9441d84ba00cc01280491ea6108425380951b3610e4447918f001b001c0064327809212f2130d0e51fc21d04193826084bb00cc1e9841d013a000470f804904ba387220ec02507a600cc20e8480890b051cad24481887e224457d96bb1b09107601983d3083a09740f9441f82621084aa6911d03de18841e8441d80923b721e9c0331dc10eae37c83d281bf07942538340806700cc0248f0b00920eac0198025083e107406f84811e1e0b5421084cf090a10fc448888f21ca4104457860303be06aca3a91950d9639fcb3995bd0dde1c4c1cb83952a6512163b08001082e1304aa98d891e0210bc1fd85fb03be00047808421087a224c44f889711be114ca39855d2852068497780f909461bf42f8858d0b42578c78644818756590c20e430386ce201c10190fd029a0c0a237c43500ae168487e83d50cee0d84b0b444d825e3df2224ca192bed10deae88d08883f025420ec0df00920eac0198025083a10fc4488afb1c124f3473f441d883e1074210814103f6265421f88912e96382220fc421087a224457d8e0904f23bba20ec1eb1c110fe60008f1a8797000470543ab80660eac0248f0a875700cc0248f05004a129c06f8421087e0f2c448438f8a7e2db2118c42d2ca103c60008f0081bf00cc0248f028067037c118803300023c6206fc25d01be00ec1d580df071e08c40198b8d007610bc02b80f11bc2110444b87e9028a474c234855d038e4fd493b83d481e3015c21795d10076110444990e727ea018c078814523a611a4b8c80cd20ee071c37386c10a9e0f521c7c0df051e08c429f81c527ea2db216bc1c516d9037e16b80df006608c40128e1514f610fc448838f1e85037e06f82d78066009411884211c2a1b146ca4231846202540198025076a0b5a1f1d2ef28510b5e16b8231006600940008f13084254a4a1f84530a7e286461b82fd0c3a4d721e8c00726b90f368d1943e85af08c401d82d707570f5c4268575060d0b5e0ef83ab04620094019842105ae07e429b8bad09de54a4a1f42d7804a00cc11883ab084210f444b88df085e57441f1808b0826052416b8d9928ea1d842ae943f07a213841e68ab52bc50f4650c8501094a551a16bc025006608c41d58421087a225c88481c5044a080c1e890fd05ae29721f1c025006608c40e2842125de10f444b88932212439c03183d183be03c45a1822b01022dea1d5c2310066009414781c50a7e28645b68373296509ae50c8372846300cc012826b046210841d5843f112200042108e47094e0f2e982853f143108c604e83d9006e08c406f426b813a00cc012842103d60004135843f2a9a43c44488f1300062024b4f83bfa0be3a02135c09d077e103c135850e877f02741ec8cff004a00cc0f583bf00a2566457d807b0246147c74243bf8842129c21f90f11122001c98243b588420eaea9491d2870f4a3c8a7436fa85e5a0487e403380663c921a5d0970ece03421a0c13522bd037e1ec8051006e143c1fc83cf222a425c06f8341088e0c2ca4543418d7a0f8a122c477153230d424c8c1e80670dbc2348245287e0dbc0198341069600ec02b842f038a16f45b28145038e0f545b491e709262dd21b7c033068214fc0e285bd16d90d2e1f391352c250d0604a8245813a0914971824507b2584a186c7dd15da43f2122c24501390c2e3558f08848b383412280251e2211dc969905f1d050b3619682cc80670c341478032860f0f5c21b4261894e1d0426b4033861a09840128033060e3c4418584252a3621f445a84732bda3a0a183c0331e22515c78f40339ba231c46df8c6f00660d1c8e9846908e615d46bd8ebd29525b54b2040339b7e11dc29f8dc9094e0c1c2ae8033287d0c1e1838dbe8637129ca26430d813a098604a8260861711dc78843078726109497f42619a7e0916122853f068109160f58e0c804b009477240dba5ca0f2a012cf3704c2009412280db1e4201248358db4848b025412240db80923efa012cf21048a098401280da853f2134a248cff0a9e481a012c09500020a7c0e280250076110444b91092cd22db477b853f158a05240ec82250456080c5bd90fd05af50acad24025804a364214fd06b1b85036e1228f2104c202546ed800101f250a42208891112622648729041113e44e41d09605232a1574365943f08a6128c24e950311e623ec44d88bf0ade1a842a5848125f6036cb294245848a0b5c7908261048a402c14f906b1bb90a7e790824500023f7412ec3d9180e4b8c29f4245848a3c84130829f03d60974a988f0684bb47047df4245813a3c84130824504ba043e1ec8037009e10bc0878cfe84bb000472488b9083e3f7a122c245085a01441ec83d10b4e00dc12e840f2c250bde83d948a848b0914854844085bf11ac23184fc85af01247e042cb87ae16842168c1d24150a7e0248e3a84c301247838f2104c209f4147c42f07ae015c1e8859f007610da130cee51e6e3c841308049013a00047d08e3b14f613a2130cf2104c20274135827d80023c52135c40f07ba) (q (ReplayFast.packedGroup 6 0x1e7c5b880e3246e379206fc4e9099e35b41f28057014609bc0bd80df02c25d7c7c982b709ae40ac6f340df9b5e133c2d780de89d3015c137862101ee108c26785af1df613a46b545af80ae09bc051842f1d12161408b83d507e2135c0ae848b08ca183a26bc411085e574495e90fd041e08b40ac80d325d657621f8ce89085e015c30643eb899e35ac77d8d8107d618240f082bb07e248ea266c68b0535073644880070399037e6b68de701be377a258c0191b2d0de61a48c2f0afe49ba170c43d000e497a11bc43d11222bec6a58d7083af07c43af869105c20cda079d2d50026075a070c4232bee001c88e400d812e13b407084d7017e0034079421b8e5a1332006c0f709ae08dca4980bf085e5744211821b26d6108c6ff84391122182400693388437133c0f88c2b04aa114c25293112b3a1ccc10d9396846f03dc05f84d708461944267853f085e015c01e82ed06f208dc0a684b1285e0f541eb84390b0a22440148afb1012027c9b4947b1bfd12c6075909702ce122c014827f083908de267853f05da0de401e842f00ae574487e820d041e08dc11684b1285e0f541eb93b10872161435a889100520b4c57d8fe101420a2c131832d065e048439991d5273a39aa258d0fd041a133c176803d085e015c84b80290bea497413a8057007a425c01490fd041a10bc11992bd099e1ff42c2843911222bec2ac818329020eb435481c70e1a04845b891d51ce10de62178057027209bc1c0950906f24af487e8233246a0b1413a828525ca08dc987948119fe1aa41eb870d246e2dc4071900e85db00f4217805708223a243fe84b10b5e0aa6154816704fe1564014909705da0f522d7c42f00ae574495e90fd041a156401480a5212e5bec57083d4896307c4ae88139070241c495e92eb27010e0609c838081e703dc079438182ba0de621780571f2609bc30e942f07aa0f5c2c242ed8b5e1554a3c926083ab10bc02b86510a7e023456c82a902ce09fc1b08b150caa075458642a9850a03ac1ea81d58b5e1554311415999261cb40ea40f380ae5744267803d0962052c5cc85c507ae238467f942f1df6169476684870906056416482c30a3a14ac96392e500520aa405b81ff05da03cc1c0877085530ecc1db83ff0b92171c8e6873106f21dc20accefb19fe015c87e820f046e08b4a58907505da0a9c15492e5005202dc0ac45c58962171431a8efb08464dac21c97451bfd18d62678b99085e574421186259856095422984a5239109562088061185609549b945c5899e2e640a5803d085e015c21186510a7e17144a28029212e10e41ea889115f64754312808d28422b6413f83610b5e155458a947924c2194c9ae8e6a8c4b4af4587461d807a071c232848a896300f4328861d0242045c47081331df5045e7c980a300ae09bc01e842f0b0a52741ea81c7075a1194245828102ba12c408b461d80ae09bc2fa805704de1874310c16108f243f435a930e8c3b015c1378423014610e44488afb23aa19442178423087222447f080572ba2183470a84110c1e114c236846509b249bc351460f807a5474a4093272656033a306c27504e649722fac3d725ca33fa2e2c4cf0a7e00f421780570b0a0f540e3834b018603e4523459b88ca364a2bcc42b1855135e02f809709ae382a2afc0011d010386070855e8a23108430183d187a214422b7c121024e3e4c700455fa406025c70b447982c25d7ca4992cf21f906be22981a7807a5474a25857b07cd038627682110ade15e487e8097029a157c07081a70882226489c80f9204a05ca0d3c1611c21038610890fd029a015c04b81bb086a133c2838421094e14fc21c86db1122225c447889311321bbc3f488af21ce44e4ab1847107aa1634070859b01f24fb423c85c502ee32040d781a70be9166e6fe859a8beb0fcc4d293048af3157c2bc45d981f205cc086c815102e20248739325021915e604b83ca83df1ce40f7456f8032025c70a855f842200b49b481310a971ffc40090e722da03e444093d102e514a621095628a4b104c22194dd20f250fa1a0c1ed0681147e00c8e1489fb13f42fa42cb87ae21342ba94490826482c165850b047111ee263847a8a2310e49b6950f112113f615d940e89db025c276431f83c60c7a276c4ed1c1113be34485a10a2219da276cd8909ae3c340008f0104224da4400916d026247a2274c1e12a99138644c9139112220247f081272bfa51ec0b98453263d135e211936a899b1cbc1fd44bd87121dc4408408196f2020456b44b98f421a1c06844af83ce07a472c44a3898e3d020dcc60d03710f3625383cc892307943db83f50681123641690292df91206014841d8d76060a1e9c0011e250c9e34e80190d350c360f388d700f50c1e2b295ee84d709fc919425d881e4834a1241cb88b6072a068c03301a23ba2012c03301a2009404e8f6b00023d849718f58804b00cc0688f6b1c4e00942108f7104ba4dac6d0425d81a200cc7138f7102623dac0008f61004a10847ac804f08e2097474c95ed295622c212ec0011ec20f6467f805101c34b9413740d184ba0c9c01d80331dc207cc02b830700660974193826b1dda3b840f9842f00ae025401d814508d2474c0e383d523ce153c2c192db0dce590406696c701a250ac0709421203a0c32183c3d7109a4cdc183426b806600941e9853f04d6) (ReplayFast.packedGroup 6 0x50ba191ce0905db52e42b49132827b04f43f0429782a604942ec4269801a09a41e983cb052e0fe4000971d297509a600680bf04d20bb48b9832306ee0d2c1c0843911222bec8ea812104d710bc02b803d08d2474c0e3826b07aa406487e426b807a11a40e3928d04d60f521c0c42320190dde05f8e1506460d2eae8842f00ae00f423491d32eba15fc2bb847d014a00a41f8860e864745ccae8842f097641fc191842f10450ca60f0826d1df50c8e9ad8c2a860b12ec241851d08fa1d8c27d42f584da302a176c26905520bb407b81e506ee3ce2176c02d085e12ec83f85fb22fe079484742dba4f6474a164c4bb081e147427d92db23a509ae8e9826b28410aa607b8e1684d302fc1348e0f05523cbcae5843911222bec8ea82ed0b5e216a154ce0f085e3cbc20880611e6200b4211911d08f25c9a134c269052300b463a426981ee39920cdc89115f643948ea8121033508be01f936c8337103c23491d328d2140a0adc6fb075504f691a94970ebe0cca015c35702b10036006802b1b0903a61f780d4805700ac00681f281ab049c25681e309f9019e01c95df00ce184a063c03921fa577c1ab813c8057003476e800d013a104c06a80e90a16582c01d81bb003210bc02b95d1017e166ca95829f0056599c9ff83d50bd24dcc36091e725b61b9c0ad8163018e050c16983312cfa0332063c0191db6060c0fc80f90a6e02b4063415b80ae10bc1ea93ff2cce582c00c95d1099e02fc87e86670ce6060c29980290a8a02843ee828b203a0df476d80f9018f3ba43a08a92805703540dd80bf2ba2027420980e90a16166c0e28019053e54acb05803b085e015c24383c702b60b0ca6f852b23a24bf41698615291211b436c92db0dce023433b83270fbe59f4063943b0286067c015415b81d2121c06a95d1017e43f4965809d0826142c02b952b29ce084c2cd803b03760064217829f078e00ac0a18263010a0764063967d29d21ccc0ad943f0aba1b7c97e84a5088222447f090e509b618b416d415b8e66166c229846d25fa129419440c78192033401183b108da4dcc8ce855a805700642678edb03f204cc29b8525018e00ac8d740c78076031c059801b287d03a6267853f013a00ec20980d50376006421780572ba202fc10b822f2cce4ffc1ea819b21fa056c0a18559005203a4a1080e52dc650ac13483310e320332134c267016e160ca1f415b899e3b6c164803b082615640fc802901d214dc05996e30a4a056a0cdc4130032199c33980d10f42029c0cd422f842e00ec2098057212e00a411782c301d647440b3861504fe060a117c0570076425c0148413085e43f41098558842f015c137822f082600ec09b80850c3a071c1a5827501d611b413495de832b1b7c8c141179c5213ac71240d581aa0f5c67f85a50b3e50bc2178057017e3a2404e841300762134a2485c90b8e08e4221828f098a0fec972872d0e4e00a405a80b7010a07e41988117022a43f208bc0bf02ca562469d837d05223bb206ac2a90d2e027401d8413022e06542cd80d51db6050c04281d90882224487282f5042e0c1416d86030c52134c77580f9125e57da182c69701f2292210bc42f00ae4caca15821721fa1464a6f850485eb1a5c58782db1dd617f431484d308910b6e0938e9881ab11044488fe121ca0352154c09d032a10bcae884cf017e4a0c61582551db6114c252813323550656267842f0a7e027420981950d2e03443d083990336416ca7982da833703443d0853f08960a441c49485064614da0cac4cf022e027405f803b082610bc02b819b05ea04f4930827f032a51e49d7419b885e015c15490fc832b425c2ac8028822f045ca95809c822f10bc267809d0826045c34b80d10f420e6406887a10a821e8401d8413026e029c0428291290a112a08bc117013904f697a842f00ae574410b82730336065208bc03b027a04dc08b42f5807a18440a883d5212e08de9878028832b0f5484b84f280cf0654b0a400d801a019c06f41d59aba356418f8d6a81c347746bf40df8002362a033c09709da003403380df00ae0844810814d037603840ea821d88ea11020eac057042240840a680191b0244ac57d88092c4e4d9a070c03d0032133c6ac8d6b095a049c2208891113213847f0913929b25d5c26d81751ade1ccc1b184cc81bf015c108902102c205740a68019085e09bc06f80e102720736972861d07a9038626780e107ea36ac25387b71bb903860708341083e3bda070cddd1df6565c17a40df84de359c210843d111e22bc349852880cf13b400680df017e365c0ea842f2ba2133c211830500ce08cc94381cd095a03820e6c0f71b010386ae8842f0846019c0708d81046e073421e40678b36133c12a81f11856019c252959d08a61ccc10e430583aa133c1768233099e4a1cae680e11bba36040a9973f00065d0c9e7423381ee35aa0eac1d5099e2e6421795d1046635b46c18daf095a0d046f38c2b08a657548254233899e2e6421795d1084608cc07b8d81095a0faa119c423099e18920eac1d51b0636bc12f8dde83ab57342678b990296075407b84232b9a0faa0eac423099e1044744853f128a075421c92bd21fa22441168f3c81bf02fc276800d01be10bc02b84cf007a04e4163826f29264b9467f83d507ae187429f83810696071c14092bd0466542418294d90762))))) (q (q (q (ReplayFast.packedGroup 6 0x904a5a867b04860cda021c423087222443878e8a808302fc00680572ba210cc1d090d301ee385c10882c92bf643f4563866f071a05342d582eb051a003401783a910ea1fe4438916d074203e4abe83e900c605dc02180411772328464f83f2857f568c15f8efb181638540f0941110061fec41684e505c20476108811c85c340a476c96b523ea072215fd0d301ee385c1648063001109b600c8e1681ab180c06a4059812e003402c826d239600648698f2e84db003402c8019005e09b470782bf05c2567c73542e1805e0c1c1c883731cd10afe15f80010032392421084a7087e2244b038e4c857f10d402b85a107aa11c4017963284db0004108801904da0afc72690fd029a05842e942bf84da0afc00082e100c6392a170c26d057e084487e83a1158e006420d83e9285e147429391d105b3197c60342bf8592000401782be859310d4108805709de43f2136c001086a084400c802f1cc6391c02b90fd09de0c1c730426ba3f2003202cc059001a09b4135429785760784b7e4291a7b65602136c26d005e5712136cf2f1e620f4c13682910aba4e5c4488afb2822078477a8f2b185e07d47994291805e5592136c507084600bc88e8f9529265c9a135c00d005e383c65e826b005e15bc657426bae5a4efa134c05702c256a425190fd2492191a02cc00d21a600bc07b8e6500b209761f6972d0ade4c62031d0f7209d0166869952f1cc9003602c8edd00b20974031800d03e606ec00c829f2ba2015c21a80bf04d206d613581490076104c23491d308e6071c27f830b2cce4ffca5a948105ce59040da86e70142505ca15967d1f2d09ae00c964284d306ec00c95d1017e037e25d867d23661854a1f92db2c81018e12e8059001a000406f8f63000233e4031812b1ec1037e06f95d102563ba2133c1f501a1097602c809c845f13ac77240df80c63baa006c059001a3b8a02cc05901be36220a8cac707d20544a174171820e487a06fc05902e2037a0cdc05f1b1505c604b8059001a363c1178d5b0032365405f821121fa57440cd8d71024611044488afb04f201ec6c381d904da051c0b84233905a40a40e4422f817e01640068d8f045e066c119825d0696379c6c083811bba5cfc25982e084bb11a4215825d2ba230aa12ec19b1bce31e46c08423024609b41e0423388d231646b5842f18560d2a117c61b045a08bc8e9855d22e609ac09081e526c25e1c2108dde845f12ec215861b23a645cc2b3422d846635b20cdc13b070d027e259829680b3025c02c4063a3a64ddc2ae81d926c1016602c8063013e00642b491c6821719dc0ae848b20ae111cba4808e813f016410880630002006400680bf0216027c7eb811d025e048c77d8c051d750476016811c813f0844000809f033631cc21080e51fa9066e000802d03360fb42108eb7024617648ea814d0ffe4084873953a8337000421c889115f647540918e80813f00b404f8161098e408400e803f0232220409092b8813f027c1f78001045e103c285825d033604840918cb3007a44d423491d3251608b41f3419b829a066a12ec4bb081e142c21a800100324084894801d002a01548d9971d07660ee489983e727d617748e688030cee1144880851b04b908be000802d0ac204762a591d4813f00b404f8161045e408204fc11d1bf217ec25d809e845b02948e6411d8002158489b410b817e003402c80630422006487e814d021604741168421200a066c09781231df63014769422d8032084487e811d005a43cc21c81d911222bec8ea822d01ca3cba116c1212dde302c0b8d5d100ae00f42348485251a071c1718353014a4ffca5a8332823b0534ae8801902c204741f6817105ea066e07c854c82e300b4b7785d91d9d0476ae88019023a00b419490f2823b5bbc89b410b8522018a04fc19b0875018e00680591c12383c1e580bf013e0844072843500ae06ecae890fd0216018c22040e588d2103c260813b180a4aa2031c8992272224c44f90e7112e1fa48e9855d08d200f40a680f900c647640bb81731bda17041b18121024a1bfc94681c71c0e386407293ff05ce1d841338330821711a401e814d1cd203e421f8899227205cc090928d038e508405193ff05ce50ac75082670199027e28f821121fa0584ae881bb00ae37e430a85fb236612ec0a6840f003200f48e9826d0aba4b6c16485032cce0484a408029013e37b422088911132439440491390c4e042c0ba82d92665016600680bf04d23824782811d00b200047d38fa3272e224457d91d51126227c2118437045a3e9420a844d02e2048c07c87690d223a9c7d4860708a65652116c001256a3e9a02ccf0d085e000421b83e919fe50bc176841502a20eac3b4822d0982050402c8f8a845b108c21c889115f647540918e7e82a3105421784bb07f618440a890fd073a0c1208ece091e0a000421b811d1f4e108c07b8fa50d1e05c6000802d087243cc44881d915f60cf42da411d9c123c141918001086e05c47e2868f023a52341288376823b000421b81711f8a1a3c01684bb020e0ec490f90fd1f0a080c107822d2d5a047426883551d5d05c6016817107625234a924171805a43f4101860303ca45fc40187ff105a439c0b843b181f205340b095f91d5d0c8e7048f050646000421b868f04a20eae2118377805a5cdc8794107885e015c08384832d16) (q (ReplayFast.packedGroup 6 0x36bc0ab800f020e011a074c00d0082023c007804701d2041c116819921a6379a0ccc12f27762bec44880f709a9041e20a964881d3011cad1800e808f023c04b804681c3105c25d820507f5011e000808f008200341c88047003203a40708d791ac2370c6d395c911063712070c019013600641c880e11ab20ae46b38d6b0966202c301842107ed038610890fd029a006407040e98032000407480eb9ac2434c6e240e98422006487e82c9029a026c0708d591ad235ac15d86030aca078c8678d0f0c4d038612093bb21a6200c3fd82331b01026ea9f8d5c808f01040068047013635d46ae93b71ded026e04d8d6d1b06377c12080e08137108c21c889101362bec12093ba8137356412f8d66808f0004007808f008200341d080bf008e369c6d780f701363bea023c001001e023c020800d017e011c6e395831ac1011e1d0809b045a09049dd8afb1122434c023409b80ae574421984bb082a05441fd81070d1e18441ce8d9309a211f48778637060a50bc1ea85d50b4a1bac13292c6808f4e5c6f3400f8136023c020800d001e3594023801901d1011e6b28da909ca375a007c00f011e01040068047000208440758d5d1b4e4f2c02b95970b2a3bda075c211003200040758d6100ae1654085cd670842042a075c133042200649e5880115f64124448826b003200040b090fd057a3712023c08f008203ac0238daf02af03dc77d4047801a023c0208047045903ae020800d01d6357401887e7195d03ae007808f00820034075815703325cb46b384a70995055e8de800c81d704cc0008161237606646b08423257a09a421c855d02ad011e0188046801f003c04dc097011d003e020824f011e0034007809b1b5235f46b28dd301c3089c9dd409b849e026c00c824f01d5026e04d83911aea35fc6ac84671b05026e1c8809b1aba359c0cc972d2451026e9e587fb2052026c6d796651bbd026e21193b701c23bda007c08f008200340078019013607566b280e9a1a6375204dc00d0082023c0078019049e026c6ac90d31b01026e04d8d5d03aa03a46b5409b80624eec869938f10061fec77d882d20520a5a007c433049e00041688da91afa35946e08dd700624eec02b82bb01365ab43fd800f04065b22168c2d11ab255fc6c142d1857e35b46d7803127760aec0f0938f100612343fd42bf87225512075c26b1aca359cae6842101d509ae86993bb2b2e3772127c5cd1b5204946be4241825235c2085c4a701d746c46b5409f9ada00c46578dd6811f3614020c041001a012408580410032090402c80eb082a0004006802f011e3bb421d93bd24a2225c229855d116e0d7c76d824f1ebe3d8c3bd83a3013e1eb42f28e92849f010400c808f001a0e841208eed015e1a6c55f80eb021600bc02c93bd08a600e4b3d408f8216010400c824100b203ac20a800d074202fc01c9283011e3b6c127824984921a34423424f80023d7c12f8e92849300bcae882052e464902121c415098204ec2278606848303ac085867d0082000405f824119f20812120c0eb021619f405f95d1040b05142b693768217010404e40eb808209ac77140638f161a1c33a4059884610847bc4047826a32ba020c09700b2003401780bf0082006420a8063000203ac471810b0872224444b888f15f6434446f88b7115e0e9c1d484530aba011c9dd9431024204bcb8091871d39011e000801911c60e847248e4f1ca21dec02396730d1e37d472583a51c5a0dac3d785b91701042e00c88e300020e44348810b1c92393cb46843f0c12157444795bb2dee37d2075c063003210bc0758241040a59bc20a801921ea10e40ec88910c5e2bec3b493bb286204bc2784205848607d410284411dee22440f89772848700bca5b8afb21a24eec1d383a9024204bc229855d2e023bfa120c10b08460064b3740eb885e018c20a801907425cb412080eb073249442a183e919fe301c124824b15c62d5460483450b7e39d2075c06304821a4400c972d005e0e841f48cff285e10e444890d107521574bb5924121de1554075827f2dee059a120c0192e5a0e841c8868f008e09047378e7908725a34304888f0aba56ecb7b8e0284830064b96802f0eba10e4448889921a244e41d383a908a6157418e976b160e04849ef90ee82171d74254406380c6042c00c95a300023c6c211855f0e2e10e2085c3cb00c70e84ae88151020e1a3c90f80632ba2041c00c8415086612ec1fd861100c2568c1ce8d9309a21b040ec8637252e093c090902920a643d42118efd21ea108cb818e8c80c7574420a843309760fec03095a3073a0b448ae8d9309a2381c6f68e1905760dac11f8bd080830034020800100c609047ee8e4d08425c7487a4063817e003402c804100c6042c79b968d087e224c873889f00120e841f4942f01f23e1c23885bf0941042e70a8f37087e224457d93bb025e3bec090842121ea2344ae88043021604760fa8f428217076474584c1229e45e40ae90131e8a0234b4840638216010c03194452d19018e86980631cd1042e07b90d31c2d010e02b82110d1208c42d090fd224e042c23740418002016400695a3008209047268ebb0246010c08e8fe2848300048698e0a80830164ad18433001a0e8405f95d100ae0afc0a380411c2a010c7a18211059257ec87e8ac70b4e16ac175826306f6309428e852b0906) (ReplayFast.packedGroup 6 0x26c02b8107046211c4047800f00663c1422080f91122224c44c8fe1113e44e4a9584a11cfe1bf425681272eae462c26d8f0f06c61ccc34394da820f023c078c5b7008603ae0078f0c811f026c04595d100ae10ac007800d0066086430d803b08260b2c04740e9816e02d429b81f90662045487e94df180d010e007800d041200cc0ef8423000211049b096032da622440d1804321ca1b2c8ca409b8136037e2db800f001a000401984411122225c872904111be3c6c2119605232a1b2c2f095e302fa010a063c1df26c1026e04d80011c16003c0008f01018e00ec045800f001a00040198cd1088246cc448942521ca58aa063c09f0002042c78984130a16022c007800d000210c4019844111223f848728cd12a5658140318e80808717dc2cc40338002010c0198d8a80c7049c2ae86ae808700040198f190086018c007800d0066031c04f803b25264bbc00082190a920ba477840c780c600cc932809e80c7000401980191e36010c0198062813f003c07840638002018c789842300023c5430483d080c70004789842300024e5c44792832a563bc48ee8e80808700cc083800f001a00cc000839b1c1500ce02180331b29010e02380330032365c007800d0882225c88492832826361a019c0630086011c04f80570066222c21795d1001e00340458219053e06d404580de8067010c04f8063018e003c006821922e64bbc0e28697006608045b640c7808e027c33e8043013e018c8b982da813f003c00680570086031c031800f001a08640218047013e0a3c97781c50d2e0e3a04fc0470086018c02b800f001a027c063c88b07c5027e1f1803b0826015c21795d101160864047c3d7109a33fca1794490b3647342d292e50b8e1314221802907f602d405b872d0a6e07e4198811521fa14746034025804a1e8429e844b273e4f22031c043008e003c0068f3f07c5011e00781910019010e00780431e16003c00680191e1a108c21c88972212173a021c00f001a11044488afb248a3822020c43100c5003e023808f012e0004020808f0086003c0754041801e0c940204047864a003e000800f008e362a007c00f008e12c2007c09f250610bc063809f083211fc023800f041235c4af38d86818f011c6c7809f2506027c01c80e902a2011c10c8441112e44244488057085e10640458019022204f406381370c26028c0af840725ca139a0a8c09f250603a404f80472a5605446d48d7d08820a84448415181d2011c22088972212224404f952b022204f6a098d748223108c1c8811081d3027c941800e813f0064023809f1ada010c0ee8019008e027c8e08d6c813f011c6ad839b0085011e09e8151013e010402380e882a3027c085c09b0795011e0008219005e186c1c88423272e49449de8891112e1574229910911be0d7c02340e9813e01040749283000200bc00c81511fb2042c7c841518c364e5c44b88df22122244211802f277a494400082190722011e2a48046827b027c083c00100323c6a074c001013e026c7238019197a393a04fc09f250603a204fc0e9085e574404f8107008204f420a82190116006423f8145040a0e241fd83211dfa3d1c74683692cb504f6045810701d204f404f80192cde041c0748039011600641d08248827b5744102867c81d3026c136809f8082108c928855d020e00bc9de8453013e186c07481d92a7903a69cb889711be4424448802f08464ef409e9250813f010408380e92cba027a074c041013603a40ed8e06827b0e4402341078136006409e810723f20542083c13d250632f4020810704322ffa09ec13d020e010400c81db1df904f60208107197a076c77a4107813600640748107027a05469418e64827b041c074809b005e0064a97928304b9041e00c80e9020e3e6404d8e6500820e4407c813d07da0fbcae581512a563b420a8c1250bce0aec6918814827b03e41b382190116006421c88992272179c0bb8ed1029a54ac063410781d200bca978421020e3bdc085c133195d041e00c802f00820644a958caf0266049c75240e98082027e017861b0722108c9cb9251277a224444b910911be011e3688609008e11144424047a0820824ab995e3044a16ec023409b808207748e34047808e1814442865b0cb21c6c2a39230808f1bbc378865c8087003c0478041001a010c023961d0136359c00c8d6d18b207c40fa8d6f0d220cf204dc76903e200643178891087e4e5c6ef40478086003c0478041001a011c04d810b1ac9026e0068041011e003c021804703aa472c00640478a7e011c6b2845b1ace00646b681f103ea0bf493a8d6f0e6604841bf86910279011e01880190136374c6eb81f5008d026e018938f0262108c04f40479ba60a446ec4043801e023c020800d017e010cb0e83a12ba205c40a8404380820034047800f00860e8420d80470856023c00683a100ae084481082c907d22b1ca1785270906537c16c83fa808f0754a49822d00624a1c6574043a926010c9438d65024e3562021c019013e010ca1b8d648087108c15f95051ab1003e0078043030a011a021c001011e010400680e9003203ac0748019008e003c0478041001a026c00c8057042216540838d6b1ace180c0f180431ad21594a3940438422015c2ca8042820f0064097826a81d30004020800d01d2371c6b095831b4d03a6047804101d2))) (q (ReplayFast.packedGroup 6 0x1e075809f017207ac007800d0882224457d93cd28ce530c03d861f000e3c1409095a301463c1c210906c81d7306400640b980b202e206dcafd00da2912023c03b008d027e01d809e8173003c76e409f80b20124023c00f1c11004e241874f06fa1f7c3ee851d01e1003e0098059001e011c03a80190882224457d86e2808f003c023800d0032025470a4013808e003c00c800d00260004023809f001d011e00780b9001a011c028c42d222a00dc02883d901b6441a023c0eb043a003405c800f0032011c07581050882224457d8279279a1b5477a4105801a016405c800f0032011c77140f1a76643f2075c00d001e02e4216911500a20f64883803701b6003400780b914f60024006800f017210b488a858d012a0064045804701d2383c220889121ca3f848f588970fd201441ec9107090e056c02d95fb0516381ca4980ff1bda4c54afe81a108a6178c2e140e9801a025406fc0591c09031e17289148173037c074818b07a603a406f8001018e09f4210843f21e2224400186b90171031e06f80e903d60004006808b001e110444890e519a2031a074c05903e5037e01d83ca81bb10d40b082fb0a61031e207840d236617ec8a0941c81730efc006401394f6004c797409f80323c62047d3e929020372031c17b0c81011e53d8012801f011c1fc80010846003400780630116011c02c8639011e022c668975c811f3b7c70583c31de1018e01d8047001e3c648e9855d26c2079470540438086150a023c00d25c6003a009c40f0a1d003e00783d30002003404a800f001a004c04c8f630e2a393a01dc0950019004e000800f001a004c04c8423087a224457d882f1dbd004e007800d012a382a007c00d006e0f640098063008e0164009800f2012401401d8266808f004c00683d9006e018c02380590026003c1c0954d0076034408e81dd1eed011e009800d07b200dc0238063a4fa1ff2023c00f001a011c04a8e76808f004c02c800f001a025401d82671cd5004e02c800f001a004c03180472012398c1cd8f70808f003c02c8063008e023c38a8f7a811f0164006801300c6011c2118ed72a99011e0238063801a0f64028842b079e120c045815b00c5011e0068013085644542c68059001e39dc7138423008d018e208806127a9016604c800c801f003c30d800d013202540318059007610f40688117011e3de420f8f72811f003404c843d0c3608bc0684063801a026404a800f00c6108c7148f7303ca003404c809510da38a2031c00d013202540078063011e388c9cb889115f609e476d94931a0e3a5a047c5fd001a0f6467f858d0132025402893971122225c57d88df0cb2080c8ad8595029a023c05c914a811f27bc6f74063801a026404a800f1c523dcc0f2800d01320254aa68e2880871e84068403b801a0f6467f804f00a21a5cb4b85c705ee1d6a007c00d012a010c007972d0316572a007c00d07b20254021800f03d600341ec8043012a003c1cd800d012a00ea007ccff0b1a003c7328047ac424e5a007ccff0b1a10f444b88df2bc610f444788af11224104736860326ba003c1b7404383be010c211804710da3cc2023c043084600340098e168087180c0ef800d002610ac88a858d00a20f6421e94751122225c2ae8afb1fc2439482088df291618a4af1804321e2341c03d83c9000e080c442859509a63b42021c4531cca20ecafe8e332926380201dc5d11c2d004e1ec80510856445442694492aba1d6c98180b0801f080cab4400d801a003c0218d88801b003c0068699002500ce101830c8027004c00080431b15004e021803b00c6356c00980470881004e007800d0882224487280332c0a158c007800d21ca00cc8ca81df2082180c0d580431b1e364463082610e6e004a031c03b0086356cae880570066003c0068c7b013e018c8d9943f0aba586a031c09f088222448728fe100ae31ec209850b2ba210bc04780430066003c00696051b1e018c6b8409f8066027c33e85710881027e021809f1bae003c0068033272e225c46f889121ca108c0ef96050412578c2dd9602813f110444890e51fc200cc007800d2c0a1574a1f84532bfa010c2f6403badba00ea009c4a7208243942108033001e00340ef9605260a15740098397072a0f3497d93c310be049c10388568077010c019861b007606ec14f8d688077010c04f8d5b00760a3c3fe409f801e003410c809d0086003c0068033109a157404f80c71bc5027ea17805718f6213401d9337289208e4209842f098a0fec3968443090633fc019800f001a086430d85a50b8e4b9407494a08137103c24582c30209023ea958216808f22448728033001e3e7c0064043801e00341f1800f001a0644047809f001e003410c80330c36010c023808f0972015c118809b0a8611c4007844101f2223c44988af113e3c1c24e842108a657b49bf8e7e8137003c00682190066186c0478043008e1104449889f00ae08c425c8471001e00cc07c849d1e0e3c14787845303de048401c81c6811f011c0dd808f001e0034000804300660ed478a408f808600040198f150a223c4a023c0f100860a3c06f4043808e026c04781070b6e010c0758057046211c425d842b082e0fec019800f001a110407c8891112e224c44c90e52212227c89c9195093a042c399845302922c1a085c00f001a00cc1818eee820f) (q (ReplayFast.packedGroup 6 0x2e941803b02620774a618801209204446259543001500ce991800080570774a618801209204c41bb845308ca0c6c82595fd0216129406b84332926498417d926e8003041c019802b05ea000404a82f5005600cc000804905ea07e40888537026e018c06a830280c7018c40a94ad07960ae2031c1db026606a4150400182660ba417680012c9a17f446a911322fa412412e83010cca0adcbaf82d88067041c015803300c3025401d403381d600ac019800f05ea52b407c8815102e3f848738b8b00c2018c033835480c703e417a94ad102e439c5c5881520823f84031806786ee0d9c09980090af6547422984652c0202fc074873d24de0f3408240639e5a0902030c1111d120022019c2f500660b6c0318171084e076c22d839105ea04cc304806125ce0c52031c1db00ae00cc304820900c20e9c046806680c304cc0ea8329095a503c9864033a95a3f9c997402b85ea04bc01582f500661244147403383ba0bd403d88030ff62004880916d209252b4a4a814d00660f8c032806123d60c0a030c3e306ce593414f80610742456a030c8af052e0c34253952308ee0de2019c2b92c9a08ba015c2f5025e0f4c0158115009609e4019813d07264b3413e927d0332078412d807b03561fec0e892d504061654113403384d63304217953704fa10447448c4f00c2043a015c2f5025e072c0f3807500f6200c400882d22da0f94124804b0b2e05340318411006619040bd903b01ea10cc8ad802b094503d60be830703ce01ec400916d06ce05e407d80f51006217417f87fb04660c6ca91845508ba06e4186403384920bd409781e700f60f94400916d0b2e05341b383eb0066456a031c1e700ea08e41e7903b00c60ed21f5c07502960bd4097807b100245b40bc853f068a2bcca2686dd092a123c584424987ca0bd409781e700f6200c41687fb07a608bc0b88393079e2cdc96a81d5056e5d7c12443e585ea04bc1f1c1e700f620048b68597029a43f41d0c2030741072e17a81e7025e072a1e9c0752b550f46024811080170804a49810a800b06b40058005104d002e10481ad044a209c41c800b21d10f3e104944300065ab21e6c57b0d1a54749f88cba87975934af49412845707a4115409f851e0bd41b38267013e0a42180c3670e820c021e4c2f50ee20e241b488108757180c1d543c7a96a5782190d67506420fea1b4c73b0e82097a149c6ab2d9d07b63a081ed06d2443c40083f520920a4a1e1c4c107f50f0626083fb073a04fa0e0c1c111590efe098831283533f843a081a922590ed616c81b5259a085a0b7ca4f164a05bc55843b1818214e21d5c1e30e7621aa1cfca531496124c52640d581aa0812189d09f00f5046608c811f073e0c4a1d4c12304010e9e09b81852506106417a813315b214fc9b88521250611ea1d0c13106ce0c321cdc0f92b090e66960839d2a790e5e91092228227194408940138df2004a0dcc60b03710e5621a851683af0dfc0eb41c9884a5312094c12903910dbe557836e81b3141c06c438f881610021c6c427096906169418184870f1324a2c42eb88660baa1c0c4430ed50de6329850c86ef15fc236951c801b1dec006437388220de21b7c8e5235a03321b4c1ed00f90d7e5378a6305ba2982095c0e90255000600084ae859b000416643558002163a1a5c0010b790d1600095b6866f000438843298002210206bc00101ad0c9600096aa86470004b82431d8002234a183c0011a850c160008d3c860700047ff42fd80023ff217dc00119710bde0008d3085eb000477942ed8002396a174c0011cb10b960008d3885c7000466942e18002335a16dc0011ac50b660008df685a3000472e42cb80023522164c0011a890afe0008d34857b00047fd42b980023732150c0011e490a7e0008fce852f00047fa429180024002147c0011ed509f60008f5284f300047b6426d80023d92135c00119f509a60008e5284cf00047f64265800234ba130c0011fd5097e0008ff084bb000472a424f80023fe2124c0011b9509060008f9c847300047d8423380023fda117c0011b9d08b60009002844f00047b3421d80023b0a10bc0011d51081e0008ec4840b0004763420180023a0a0fac001196907ce0008ec083df000476441d5800235ea0dac0011d6506ae0008e94833300047b4419180023fca0c5c0011a6d05f60008fd082ef00047e54171800236fa0adc0011e21055e0008fcc82a30004722414980023f2209ec0011eb904760008d20822f00047e9411580023672088c0011e05042e0008f20820f0004770410580023ca2078c0011e3d03ae0008f2681d3000466c40df800238da05cc0011c41022e0008e56808f000464a403b80023832007c0011b1900361cc8c44800f10ac25d83fa8003000401d800f001a0264003801928823baa01dc001001a001c00c80951c2d003e0078001808e00040189257007500060068095000200ec023839108464e5c3048891112e22147079109095a129ca0985ad1bd900060068095000e105401d8001008e0e44211808b1c164e5cae8842f0c12224444b888522121294a0983fb1c0e0e743b48059828e2c1a023c047073600ee2118059017200ec0748031271e3b8a01dc0b900b2108c01d80df000e43d421c81d9112218bc3b4881e801f003c24d8006813f1cf425e4007801a3064003800f1e15) (ReplayFast.packedGroup 6 0x236445791770a264f340c881610439036e2ae801901b61bfc15e40db8dfe581446c9177279a301410e40c5881e545401b83b307ba1e849d18099064e309c04c87a1064e30f496e8c35092a0a72048c0990f420c9c19b810f187a2fe461392dd206e30d424a8aaa808f00dc207941d2a2a012c02384330976456c1fd85510122039c11b4091886612ec1fd93830a7214ec33880c50f31011e01b840f07660f74a8a848f008e024405cc06d151d0246a0693a2808f103ca8a848f081e545401b83b307ba02642a187612aa6025405c809100da1e846bb804701b6045400680d1086a1acc55d87d30cc609ec271907e822b04540a98175102622bc1a1815a822b0afcbae40db85f607cc0da84770132150c3d08d77028e5d7457887d901a1011e20780990a861d84aa987a1006e0ecc1ee941d1aee012c0908ea30126011c17d9253001a084c2c040478132150c3b081211d46103ca8a80370766554c04a80b901221e84a0e8d770246011c0a8825d24a611dc0a9858101a208d459140b9813202e40d581230229024601b840f076601b42a187610f420b541ee941d01225364a0b4091899e026404880db02da2cb424c8b2681b701bc036812715260e7c52c8a8d0d9a0cfc10f8a73029e583a048c06f00da049c267809902e205dc1cf8a5702d6087c06d8a711522138c048863b09be1a5a0bbc49702da2caa0b8c127092a124c549839f14be1b3419f821f14ee2aac0a7c63b0d2e19ac32893fb1529049e093814f092a124c52f822114d9053e0a78497174608845b3414f94ae08845324127824e053c24c8b6104422e7a0a7cb6b04422e9a093ca590442299a08ac0990356089c459813c821f02e41b882d0800703c41a28acf09b2228c456902922ee00ec9b3800304024ab408540fb81ee05f207ac0f7046503ce00e80150191031e2128477094e1fec40088af2a4641240e4850d0bfe180491195b909b60d340638c0e81af006400040d58d6e1314062856b0a5d0316262872707f502ce1978333018a02cc01440d3a5d21e2436440a783ca0a3a006c69701a100060788001012e0032031c30300be0a7a019c2a905d10036000800d01d603dc150400d801a02f40318131237600b49b487ff21ce426c120811d1002412405f809906ee069c2298465072e1364937956d00cd003621780330132035c17682db01f203cc29f825d01a6129c2148139058e182407a938d01aa104474481d705a20cdc053800c81ab035406f40f5a57a246c06c83fd08160d2416840f381320b6cae8842f017e131c12a80df07be116c017965881a70bd4099809905b603e4176842f00ae097425384292636037c744826f0b0a0f5423880d3029a2222069c05704de028c87792bd21fa083c106948101a5035e04c800f0066028cae8842f017e00b409880f926d2200c40091bb105a45b40b9814d21de4af487e8203041e03cc48d811f05ea034c15b80d7047218240f081d281e7129458c95d281af028c20883770aee0564b5b40d58722533499740bd85da017c0a84063813203d2019c0bf013200cc21980d505da011c16d82d9159e03e402f84ad02a24c6c06f84111d120954615859b01ae018c1b98337014e2c4405e8aa480c7104403182d881af02fcbb3851901e5035604c813101aa035c07ac19b045d035e01693690ffe20048dd90e72092426c0da8241035e57f206ac099001e57440988033086602fc06a81f101ae4da407c8801237645b410b817304aa053495e940881af07c401695d100ae04c421980bf095a4da407c839b28c2516c40187fb10020d8c399882d205245b482481732bfa053422992bd21fa30ac3238203041a08e430480d7056e5d5491240d786660cbc06280b300350356ae88131006610cc05f82f5029603542a2869101ae03e40f091bb0626085c0a6825501e743bca0440d785ea00b409884ad26d20e6c3fd945b20520bcc16e91ef029a43bc87e8ac3041e41d206ac2f5026203e40f08313159a053487740338a7e00cc01d406385ea052c1908ae880670264007806300ce4d8c01981b480cf08cc02f817680c704c40169367100245b49ef92bd21fa080c085802d26ce20048b68803105a1fec1a2861b072e0364a2d845d07364fb419d82050c1203ca019d369213a4fb2015c1e10075000600080f08023079ca3b400ba8aa004496b4001820e03ac0058033000200ac04a804b00c6524c320853f02f60a842fe81df00ce04c412e82090852129c0fd898d23f5019e09c81fb1599018e04a82d5159e018c0ef803b006a01ec40187fb1002440482492990aba080425695fd2436114c0ad83d9076d018e567830505ca0ba410381dd249a20bc256820910061fec400904b105a3a7c824845508ba40ec16095d702fe4aba019c00b000200ac04e8143006654ac29f800f00c603ac150810b1636056a031c03d00ae184c9728cff07ae1a5c97782d6806700cc0938200806714dc0ec80eb001e018c07c82a10bfa08040ad84ad006608241c98045084e1fc416791fa80c703e415082e305c20804256803304121fc440a8837113a53045c59465231605cc112800906ca053c0d183d710925124455942f11e6114c39f84712a02127a019cfe121ca57f4594929880570f44005c10700024a0c01d80330002002c075927d03ba00aca6193e51006237c004838d02b5)))) (q (q (ReplayFast.packedGroup 6 0x1ec37a870d05161b5c1a98359065d01ee000801901320f7404a81fb07b235dc025827704e201ac16982af016653cc36b87c7233a336a037c06f14ce2e9c24c8b9e80df01bc5328497174501be24a849314d901a600b801b001a000403483dd07b201ac291852b0f1602540008019013207ec76b8ba5174212542498a69155e2eba035c0010032194404c853f091e02540fd8ed700d6026417182e1020e03c40ad810b007604c4063882e80d70a7c96f829680d300340008019013202540fd8ed700d2003429f8b9a80d3005c01b800d00021bdc6bb808d07660ffc1fe8019013202540fd83b706c2006c02581610a561e443c590ad009e011c039903708ae016600c809900960db42a791570b061b9c05682cc808f0264680819306d9005e00680010036003401b80990096006421a9021012a07ec1098ed7002e0ee41db83fd07b2009494f853f175a19ac590810a804b039c2409160802f025404c801903f63b5c0259021042610d40068037290200a400b83dd07b201b41d780e720ee009419386630cd60fec31984050a66539c3e68abb01660bd4192814b15ce0d7c24a8aca804b006404c808f086a4a7c205945f05e212ac82c8310802f012c01b8029008e408404a934d086a006400d800d1aee0ecc03983fd00b206ec00b88ff25960ab415a80e7253e009200bc04b086a40849a680990d0e176c3358545206e14d400b8b2117662ebc5c887a7049d01661fe804b086a408400c830b00b2199c33583b10d7a042c29f8b2080b30ffc1fe804b204210d404a934d0032308c96582ad056a0094034929e804b02640124047809640841098435269a006400d800d1aee00dc04c806b00de0ecc1db83ff0566011c0df82ab0616016403d808f81a21e842a08bac80f700dc1d983fd009610d4810800d253e00dc1d983b700360034034c01906160ffc02580c10ce6153c1ca92db0536151202cc03707660ff40259021086a006c006866700b2030494f40598a7e0c42023c28b0386177c611401b8036058c1428037008e520422f4047801a000400d8095003202640b18ed7051209d46bb8281050a0bac1018435006e0ee41fe929f01da05ec01d804702424cfa023c07b100620b497c82a0803700340008069050a09d401b809900a214fc02c8a8f003630cc8f281c28037003429f80370002014402c8069151e011c1ee801a80d301b4035804680b30a14076841d0911011e1448285050209d46bb8037011e0eda00dd4d9292100360069047001a09d4a0e93272921003601b840f07660f74a8a941d1aee026402580470506006c247805900d21e84048800d0eba518a048c40f2a2a00dc1d983dd283a09fc82e82831aee012c21a8215036219fc205855109f61d641734069806e103c1d983dd27460164a8a804b283a011c00d848f017101660258037283a103ca8a8047003601642a1401b84fe10cc25d957902ca14e4073801a80b3103c0349515006e0ecc1ee941d008e09fc82e8d7701321e843b0853b01220d741b080bb001a10d402c867e81770a0cbae4091881e14ec03480470f420a0c01b83b307ba35dc04c804b269a5d740064069808e09c413f8037081e0ecc1ee9515283a02640258091018a14ec24780bb269a00342bf81c30e1a03541b180d30c7601b409380690279034e20782831aee50742bb857f1d7a09c401b83b307ba1c3492180d281ab00dc20783b307ba5074062853b0122026402580bb269a003413f875d2a2a417406a80db06a2025404981f72ae9036e29d816b02b5035620780c50a76545408a815a8177031429d809105ea103ca8a803707660f74a0e827f20ba09c41418d7701320d4c1ae836106b203543e680db001a10d404a867f0aa207f405d86e705cd036e3e69327021d0356068875d0afe0a62062c09105ea02641d1854302ca0312048c037081e0ecc1ee809901a9011e01b840f07660f7404c8047012203563d0838907460c9c9d18be717f201b424c8a848123024406a80db20be059a087c63b0fb202ea06dc037081e0ecc1ee941d086612ec29d915d20fe13ec2a887590b050356048840f2a2a507406d8433097621a429d915d01aa5d4483f40db81b6103ca8a815a81b7103ca8a848f0122011c06d806985ea02641b38227295201a206dc037081e0ecc1ee9515283a026406d810f0032564c08a816b23121f5c004814f18621644122823282d705ac23b8bea82d70644119859117ed045601b840f07661f643e9806d022a053e23b810a822b2fb4540849917c5043e1ee840f0132012c00680d1086a408404a8abb0fa6198c1e1907f00da0c94271827a81b7026406d91892e5e0e0a06dcbe517d2124c24a8bf129ca2a0a048c04705ea103ca8a809907120e8c08b8091018a123c2a18669049d031604c8eed22b6025410182d1025e0c32048c099006e103c1d983dd2a2a4e8c193804707460e245f38bf909262fac96e8bee808f00dc20783b307ba02640238091018a0c9c06d8161074a034206dc0470122103c062941d2a2a35dc0b3843309760fec2a880db25ba54e416592432969036e02381670976103cb1140c58ec2554cb2281668123103c04a803707660f74a8a80990f424e8c04880c501b61bfc0cc40db806e103c1d983dd283a1574a8a8d7701b61bfc17e818b02ae043cbae82bc821f05340f59299119e) (q (ReplayFast.packedGroup 6 0x26410c80b1041620c4430816d21fe2a8c1468100816302640c38b6d056205b4551407380e6007401880010d1614fc59740738132003c0188097029a00043458211003202c4b6c81a100e600ec0f280f92d321fd2058c099001e0764039c03b01f20efc078403181620394088803100e6029e17a914f029a029c04b8032814f026400780f9025e029a039c03101ca04440588c67015a00ca018c69100e609443488073017e105417a80310162026400780f9008e0394088802f003a019c8fe8151025e21cc053406381f6018a058c0e5012e00ec0888019015b434c15040a7a06a05ca050c0f5052d024613a828102ba14b2047c15d2105020682a852c80e7016c02f85f9059101c602d805f059101be099802d03d900a618b9248803b131c0b084330132568c038801d002a015c029811f0002084406e916121961adc01483e700de1a2403d835b00e501ee33d867707fe172c1dc4029ab4601c40298057098e000406e91610d761aac8658211012e006400e97610242015400a80290b62164c2a2870700f60b44891808a80f701ec08883b32a0e0eda014d5a300e2014c02b84c7000203748b086b70422432c00e80150d1200a41d983ff047a01ca014d5a300021a24038805300ae131c06e91610d6e0584108809700320074bb08121023e0264007811100e60b1417a807b05d200a4134407ba1a64a92039c161098e047c219912904ae06dc08c8c9280e31654108800080df026402b83e080db08ec0b7406986d64612030c3670aba57aa028c1ad171646d4115404f82423e4c567404b953a06543b94047808e025c083404780960804023821905aa013c05f883f0032011c0758cb7021610cc0708000809f011c15d836703b6013c8cf965a809f011c092836703b6012c00c82d520ea0d5c040820901d5013600c812b0001012e00c81850001011e94182f48083539c15282d2806f172c1c74029826633b2002c1df0009009eafe88a527d9008637a86f70206300c1654003800601840074003801e0264005803705ea000c0108469000200640ee80a6804300d4025800b022230640ec80e90032000420a846308d611649378399067a18c401085430fb215cc0d98587016e5582010c41508d611641cc8769028e5db428084bf1d7a558405b8252802716740204003801e002c2298003000211a486481108007003c0058453006e0bd400c8c19022211a4001949300260bdc17d84ad2899004e001800f0016006460c811108da1194234843500ea012c01a8459013200dc17a919d00424dcc262850b0f220eb4013827301fe014403990730052023433f81cf0cf6013c0098326805309d429c96470a6a2d240098544804f00d40258459004e084c04692cb0306117a013c00b00323064088804b006a11649b9850b075a1e442368465233a57ec21a80990d6619fc17580270b4642f40cb80b100e50086007800b00323064088846d009600d422c8465233a00dc17a8003292657ec234843500ea1ad40108029016e02d40508069009a4b1c96585a9222a156c023819e809b00dc17a800f009600d403a801900163064088846908da000ca4986b5004200a405b80b52bf602640fd82d3009901a604c915b29ce4b2c0fd804d865a0cd41be876a80431ad4007800b00323064088846d009600d422c8465233a000cafd8469086a01d404c803705ea008c2a98557030207ec88a806922b601b420480fd009a00841ee804128de151438596f319ca17ba010c00b08a6012c04c818d00e60eb41fd84a50a2a5134010826080db002c00c8c19022211a421a845304ea4f148658121253e129482580f080d30264005846d009600d422c8465233a4b1c028808d06d901461ee88f88007003c0058019183204442328469086a01d4025803508b2114c01b82f500a2122400181390146190416381bd278a01a4035905503024dca035c2872e6101a60258641014600d422c8093009a1184358930e80b307141a58a54808717740214037801e016401b405baba2047202cc0950132041c1b3800b00b211a40884059807602640838c19003204b4075403781e20264083800b08a6025401d882f100241240008019096e0a82003c4150096116421795d12936001c23e859f0ff900c621783c0803704bc0998268801700dc04c800b020d0036b56911b0251002e005806101d60554082400b801a006c000813f00c20004006801b22ba044407583a927761fec01886090402002c0854037801a006400dcc190221005e3c584b8801b01a400b800d006e000421a806b07660edc1ff801b011a4a8200dc03700d60ecc1ff8099001a000400c94491dae07ec1db843500d2005c6bb804b00da023400d867f0cf6014402794832c16016c193851d2b124b6c18882ad00e1006e01b8017001a0004035808d00960edc0368019061641dc04c944907660ffc76b81fb086a01a400d945f22c22e6c037853f02c22aecafd82d300b101b601b90730db2162c039406b801a005c00d83d900da0584035406d813200341ee801b002e000400c80951dae07ec1ec8037011a01b403d827300d6023c18892dd00dd023e857870d0d561b648b083b907fa0ffc8eb87d319b501ee0368017011a026400683dd0036000400c80951dae07ec1ec843500d235dc01b804b004a20f403794d9019e50ec06680a50296) (ReplayFast.packedGroup 6 0x19e006834a80c7003441f405f801a435a024c00d00910156006809c80a70034147404f801a09b201fc00d044d00ce00681aa806300341c5402f801a07e2015c00d027900a600681c4803b00340834015895a0072006c02b003200bc0388433000202fc0068083013215e40d3400d805600640178071000202fc0148075002a02640078111001a03e469981ef00620bd419280690af900360158019005e04440388001017e003401882f4801b00bc0148075002a0c742198099001e00b40f0807d10061fec3ff882d2052439c006803f2af900c620a8631073a32a2017c015040200bc085402b805600a4150807501ee03aa015c03102b600a404c800f005a00ac091832a806300541008099001e00a40168123257d00be01481230132003c01684b3171e054c086402b802a0802014c097007500763a086030576203c46c88ad0c562ca426e401b808e00ea00ac031012e006c01582d10052006405e801d0056025c014801905da005417a803105a20dac00d816104ba02bc5cb824b0ef6150c5fa40298132003c04b801b0056037c0178029011600c4168801505ea0ba42b283aa8057006c00a82f500620264007802d00560064088812f00ee20048b68033029a434c5c982908067005417a802b025e0264007802d00ee1ffc87382112a76408200ed2bd003a02ba015c097017e01c4000803300be00ac217804e806700cc0a68099001e00b400a82f5025e5b845c9404f882a0f02019d14f0001006e07280d7012e005417a80310132003c00d803304be01bc16840338062005417a801b06d21dc41b5854517e6092c61f401b802a0bd404b801b0062026400782e90522099c016807300ee129c401829710ba013a00ac097007600cc00a81412b46018a00ac067006608440148031017e0264035801500aa014c04381392926028c21a891b2a120ff420593fd21220b1433f828b0b62417438286a923524e12035c03129260b1c01981bd0f36150409c80670422006421a8029017e02641f38aff2dce0444137803d00d6455c114867e80cf00cc1088019005200c404c80570b2a019c2a0813900fe04441f490d32d322bfa03fc0bf042210d4ae8809100ae165404c81cd04dd019e01981410422015c2ca80638062150c00c8029013203941b7811107d2434c15e9123052100ce03a8029006200040a0801d00661a5401580a10a86044c17e86ff06de30f2019c001003a00c419c4029810200a403f868f0132003c00e8067012e00cc031407f810200a402f80310132003c00e854300ce025c06c80b100674d8c019405f8062017c116402b806202cc116402980ae10bc0408071005600c405f8099001e00742a1809700522afca1783d507ae172c2cf85a50baa044405b879d011e026c121803321a604ec231846b2c3e0a443608c0301f20ab403f409b80e202fc27c84f505bd023e00e80310a8601c405f8387078e5bdc0534029805600c400e8543012e0204014868f257a00cc0ae848b245a1aac35b80b90eda050404d80ad022100a600e9097085e00ac055820f011e02e404684c1023e00a43ba408fa12e1304916815d011e1dd40a084f702b102ae00e9097085e0204038802b017e024487e848b245a057c80980b50b4a100c05d80ab017102ee09f802a81571adc35580310eda02aca2840b5810201c405f842f012243f40af90130d761aac01584c119fe0f5c05a80b90a12162205cc031003a150cb5840b58d5600ac018801d0a86020403880bf0be21c2c157824d2d621aec08480ab8d6e1aac3b690fb1aa1020601882110d12020402b85a121fa08c482b8676810300ac96180ab0d120844018802b0982007404080b9012e026400795350a86038c05a40ab8d12084421a80310056130400e8081017219ec30b83ff0cee0c3c00c80bf0dae175c8ce876d015605046a8950d21f6093205cd091070a1fca040c01d04221a2421a802b006202ec0608081003a10d4015803101722c04437827127a6056496140c1803a025c0188099001e02d612782d126c6045a040c01d04221a241878435005600c405f80b501820f0c30b85f30cee168c062834f19260dec04040c5a58600aa060c01d04221a2421a802b006202ee1ff867b21224b0a05cc0310a8502d634480310a864f22015c01d0055013e027816105ea128c1b581e10e7a5952015c02b000101ce016813518520ef4148402b812e01cc0188541017e10d400c82110d120c3c04883c5005619dc33d85a307fe02e41bd941f016902e601880bf20aa0a2c1ba834f2bb2046a05ac03104e20dec151877105ea0564111832303c60ba2015c2110d120c3c01885f321220be405a837b05460bd411f802b0445017e02f8116816f02fc138820f080502d639380bf086a466c3c985a3010102ce07b8290816300c408b80d900c501ce0188541017e0264000843504221a24187809100e602c49d48aa28163026407c800e80e702fc000868904220c3c21a8091003200c42a08099001e01cc12f824f094e03e40188019052202fc3448211061e10d404885b7013230f45518101054e2f2404b90a306820b42039d3c901c60a4c9cf871f091650ac3b586e1151d00c600e8031000214fc345809700e60bd400c81ff00562eb2039c0730062000421a8211003a02fc345830f01220dfc16a86510a7e1e845f78bbb067e))) (q (q (ReplayFast.packedGroup 5 0x2fc02b80011f121fc43fb8fe121ca442431382250aba080ca1f948921fa114c23292fd058657f49ff95a704010046024811100720bd40088259001e003402d841300020054a1f948908a6119497e84a5002e006c1b380130e8204cc0e084dc802f003402d846500024bf4252845300ae0bd402780530e8204cc26e80f9114e227c24e847127fe4dccad3850b0066009c01f401585ea005c02780530266078c00a81890d8600ca00bc55d05ea003c00b801b84ce067415e401786ce003c02c801384c203e40284011801e012400681570056052414f8241035a07a43a0841300c246a2006c01d00220bd41b3801307760032008c3bb0026000c02e801b0022104c8d4855d009a16cc0ec82a10c06002407c903317150036001805d00ce00a41f38b4d00de03e40064013805a006c0088001086a104c026803d000601741dd80210286021454580130a8a005c01286a90d6a18542ce8575070250fc2ad8023003e0604017803101862dbca158331008254ac06581a5020900c621a806d01920234131867f258e091a017c05f063240740644025805a006c008804d08260eec000800300ba00f401081431516004c00b8545010a10d4012802f0886185c163821b07f61ca401884530076010c02f96e3006e40741578b1305de05a407882a10e722a9a021c33124b2069201dc00304be07bc013824e806f017c0388319031e0404079809280635124a1f85dd006d00be012803d151617a49b985eb2892071c05285dd0b960e3c2284025807a2a2c209850b26e617ac05480a5256d005e2a28001086a09dc14186a50dea1bdc165803107020692009c04d00e61a1c00b8013004a03bc046830e804300b400d80110002104c02683bb05ea0194017836703b614dc09081370076010c0398687002e142c0258021004a004e30a8012804b104c2858435007a4dcc2f5944900f6130c05492430112084c012404380d201aa01dc26503ea0c7c5c6402180c60082008c011007500b6008803b005a19440a2801b08d248449bb804d226a103c8e9800301d200bc43f8009068e15d475e83090a06010c3aa86190c6100b60a2801b08d248449bb804d226a103c8e9803d000601741dd83e701d203ac01783470aea10d41738ebd01ce593c281401b8222012400d8011805a00740228111000603a405f80750fe22bec008910d05ea5d741504075918e000a022c003008a5de49228002805b0004001802d00ea01e400c807680fb0124088405983d204cc3a094ad225a2052006c00d00b1010e006804280ef003476b4017801a005a039c00d097101c600690b680df00348dc406b801a027a034c00d0791) (ReplayFast.packedGroup 2 0x4442348db323a615749bb81d9012a003c0a28039001a001421a8067001200740ad80571f121fdc88487e92bba170c08280130b1a0a540e383d480274ddc0ec947d05e900160048047012a003c00e82a1000a03aa008c0d7003a0a840788009012a00440a1807d001e019c29b81d90826003402d860302b6)) (q (ReplayFast.packedGroup 1 0x221c00c80010006003402d800b006a0f6c2358463073a001a002c003037645cc0004003800a01740014005800a0152004c00d02b5001600880470092) (ReplayFast.packedGroup 0 0x1200140888049008e015400281110092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41875 : (runProg 6 (evenMask 217) (s41875,get4 s41875 0) p41875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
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
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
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
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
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
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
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
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h18 h21 h36 h38 h44 h48 h56 h71 h72 h74 h80 h82 h85 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s41875 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3376,(R Z7816 u104 104),(R u1 Z3 1)⟩,⟨(R Z1147 u82 82),Z4604,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1894 101),(R (R Z5757 u36 36) u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2708 37),Z6930,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u72 Z287 72),Z3651,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1388 91),Z5004,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2196,Z6037,Z2196,Z2196⟩,⟨Z2886,(R (R Z7311 u18 18) u82 82),Z2886,Z2886⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3868,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1524,(R Z5151 u36 36),Z1524,Z1524⟩,⟨Z2379,Z6499,Z2379,Z2379⟩,⟨Z3074,(R (R Z7522 u18 18) u82 82),Z3074,Z3074⟩⟩,⟨⟨(R u65 Z872 65),Z4320,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1650,Z5432,Z1650,Z1650⟩,⟨Z2588,Z6776,Z2588,Z2588⟩,⟨Z3234,Z7693,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3509,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1212,(R Z4672 u48 48),Z1212,Z1212⟩,⟨(R u37 Z1960 37),(R Z5796 u48 48),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2762,(R Z6974 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3739,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1404 27),(R Z5037 u48 48),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),Z6087,(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,⟨(R u57 Z2926 57),Z7349,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z671,Z4064,Z671,Z671⟩,⟨Z1541,(R Z5215 u48 48),Z1541,Z1541⟩,⟨Z2417,(R Z6572 u104 104),Z2417,Z2417⟩,⟨(R u121 Z3136 121),(R (R (R Z7541 u18 18) u82 82) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z989,Z4380,Z989,Z989⟩,⟨Z1712,(R Z5474 u48 48),Z1712,Z1712⟩,⟨Z2626,Z6826,Z2626,Z2626⟩,⟨Z3264,Z7736,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3564,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1242,Z4910,Z1242,Z1242⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R Z5849 u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56)⟩,⟨Z2796,Z6999,Z2796,Z2796⟩⟩,⟨⟨(R u74 Z500 74),Z3783,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u21 Z1467 21),Z5089,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u101 Z2311 101),(R (R Z6354 u18 18) u82 82),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2945 121),(R Z7372 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z707,Z4156,Z707,Z707⟩,⟨(R u27 Z1560 27),(R Z5320 u48 48),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6622 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3178,(R (R Z7563 u18 18) u82 82),Z3178,Z3178⟩⟩,⟨⟨(R Z1036 u82 82),Z4464,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z1787 u36 36),Z5596,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6850,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3298,Z7760,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3614,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1331 u10 10) u18 18),Z4954,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨Z2148,(R (R Z5975 u18 18) u82 82),Z2148,Z2148⟩,⟨Z2834,Z7023,Z2834,Z2834⟩⟩,⟨⟨(R u91 Z546 91),Z3825,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1506,Z5125,Z1506,Z1506⟩,⟨Z2356,(R (R Z6384 u18 18) u82 82),Z2356,Z2356⟩,⟨(R u121 Z2978 121),(R (R (R Z7504 u18 18) u82 82) u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u71 Z765 71),Z4252,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u91 Z1598 91),Z5382,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2547,Z6722,Z2547,Z2547⟩,⟨Z3200,Z7657,Z3200,Z3200⟩⟩,⟨⟨(R u21 Z1103 21),(R Z4539 u56 56),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z5713 u36 36) u56 56),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2687,Z6878,Z2687,Z2687⟩,⟨Z3314,Z7791,Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3443,Z7840,(R u1 Z9 1)⟩,⟨(R u21 Z1152 21),(R Z4624 u48 48),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1899 101),(R (R Z5771 u36 36) u48 48),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6949 u18 18) u82 82),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u72 (R u71 Z332 71) 72),Z3666,(R u72 (R u71 Z332 71) 72),(R u72 (R u71 Z332 71) 72)⟩,⟨(R u91 Z1392 91),(R (R Z5014 u36 36) u48 48),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2217 u108 108),(R (R Z6046 u18 18) u82 82),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2892,(R (R Z7316 u18 18) u82 82),Z2892,Z2892⟩⟩,⟨⟨Z628,Z3876,Z628,Z628⟩,⟨Z1529,(R Z5165 u48 48),Z1529,Z1529⟩,⟨Z2394,Z6536,Z2394,Z2394⟩,⟨Z3100,(R (R Z7527 u18 18) u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u27 Z945 27),Z4336,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1656 u80 80),(R Z5447 u48 48),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2592 u82 82),(R (R Z6796 u18 18) u82 82),(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3241,Z7699,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3519,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4688,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u37 Z1972 37),(R Z5812 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6980,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3746,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1424 91),(R Z5041 u48 48),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2281 37),Z6098,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2932 121),(R Z7354 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z679,(R Z4095 u48 48),Z679,Z679⟩,⟨Z1545,(R Z5281 u56 56),Z1545,Z1545⟩,⟨Z2424,Z6590,Z2424,Z2424⟩,⟨(R u121 Z3143 121),(R (R (R Z7545 u18 18) u82 82) u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z1006,Z4404,Z1006,Z1006⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5488 u48 48),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2633,Z6833,Z2633,Z2633⟩,⟨Z3277,Z7740,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u72 Z1246 72),(R Z4917 u56 56),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u121 Z2096 121),(R Z5853 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2802,Z7004,Z2802,Z2802⟩⟩,⟨⟨(R u74 Z506 74),Z3789,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R Z1494 u85 85),Z5093,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2320 101),(R (R Z6361 u18 18) u82 82),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2950 57),(R Z7376 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z717,(R Z4176 u56 56),Z717,Z717⟩,⟨(R u27 Z1570 27),Z5352,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2493 57),(R Z6628 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3183,Z7633,Z3183,Z3183⟩⟩,⟨⟨(R u21 Z1044 21),Z4492,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1801,(R (R Z5634 u48 48) u56 56),Z1801,Z1801⟩,⟨Z2675,(R Z6857 u104 104),Z2675,Z2675⟩,⟨Z3302,(R Z7770 u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z176,Z3620,Z176,Z176⟩,⟨(R Z1355 u82 82),(R Z4959 u48 48),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u74 Z2161 74),Z5990,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2840,Z7027,Z2840,Z2840⟩⟩,⟨⟨(R u91 Z555 91),Z3837,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1510,(R Z5131 u48 48),Z1510,Z1510⟩,⟨Z2365,(R (R Z6388 u18 18) u82 82),Z2365,Z2365⟩,⟨(R u121 Z2982 121),(R (R Z7509 u18 18) u82 82),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 Z778 16),Z4272,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1621,(R Z5393 u56 56),Z1621,Z1621⟩,⟨Z2562,Z6727,Z2562,Z2562⟩,⟨Z3204,(R Z7663 u104 104),Z3204,Z3204⟩⟩,⟨⟨Z1110,Z4552,Z1110,Z1110⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5725 u48 48),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2691,Z6882,Z2691,Z2691⟩,⟨Z3326,(R Z7803 u104 104),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3465,Z7851,(R u1 Z16 1)⟩,⟨(R u71 Z1184 71),Z4644,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u101 Z1937 101),(R (R Z5775 u36 36) u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u101 Z2732 101),(R (R Z6954 u18 18) u82 82),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u72 (R u71 Z336 71) 72),Z3690,(R u72 (R u71 Z336 71) 72),(R u72 (R u71 Z336 71) 72)⟩,⟨(R u27 Z1396 27),(R Z5025 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2222,Z6066,Z2222,Z2222⟩,⟨Z2900,Z7333,Z2900,Z2900⟩⟩,⟨⟨(R Z643 u5 5),Z3881,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1533,(R Z5175 u48 48),Z1533,Z1533⟩,⟨(R Z2406 u48 48),Z6550,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3105,(R (R (R Z7531 u18 18) u82 82) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u91 Z970 91),Z4348,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5457 u48 48),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2600,(R (R Z6801 u18 18) u82 82),Z2600,Z2600⟩,⟨Z3251,Z7703,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1232,Z4704,Z1232,Z1232⟩,⟨(R u101 Z1998 101),(R Z5828 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2783,Z6988,Z2783,Z2783⟩⟩,⟨⟨(R u74 Z489 74),Z3752,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1428 91),(R Z5066 u48 48),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2290 37),Z6258,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2936 121),Z7361,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u16 Z686 16),(R Z4108 u56 56),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1549,(R Z5295 u48 48),Z1549,Z1549⟩,⟨Z2430,(R Z6608 u104 104),Z2430,Z2430⟩,⟨Z3155,(R (R Z7555 u18 18) u82 82),Z3155,Z3155⟩⟩,⟨⟨(R Z1011 u18 18),Z4420,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1752,(R Z5492 u48 48),Z1752,Z1752⟩,⟨Z2644,Z6839,Z2644,Z2644⟩,⟨(R (R Z3290 u48 48) u56 56),(R Z7746 u104 104),(R (R Z3290 u48 48) u56 56),(R (R Z3290 u48 48) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3579,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4933 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2112,(R Z5869 u56 56),Z2112,Z2112⟩,⟨Z2806,Z7008,Z2806,Z2806⟩⟩,⟨⟨(R u74 Z510 74),Z3811,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R Z1498 u85 85),Z5099,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2336,(R (R Z6368 u18 18) u82 82),Z2336,Z2336⟩,⟨(R u57 Z2954 57),Z7386,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u16 Z727 16),Z4196,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u91 Z1584 91),(R Z5369 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2519 121),Z6676,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3192,Z7643,Z3192,Z3192⟩⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z4508,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1814,(R Z5659 u56 56),Z1814,Z1814⟩,⟨Z2679,(R Z6862 u104 104),Z2679,Z2679⟩,⟨Z3306,(R Z7774 u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z187,Z3637,Z187,Z187⟩,⟨(R u91 Z1379 91),Z4970,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2170,(R Z6000 u104 104),Z2170,Z2170⟩,⟨Z2847,Z7031,Z2847,Z2847⟩⟩,⟨⟨Z565,Z3854,Z565,Z565⟩,⟨Z1514,Z5140,Z1514,Z1514⟩,⟨Z2370,(R (R Z6394 u18 18) u82 82),Z2370,Z2370⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7513 u18 18) u82 82),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4288 u48 48),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u16 Z1626 16),(R Z5404 u56 56),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2567 u18 18),(R (R Z6765 u18 18) u82 82),(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3208,Z7675,Z3208,Z3208⟩⟩,⟨⟨Z1136,(R (R Z4564 u36 36) u48 48),Z1136,Z1136⟩,⟨(R u37 Z1882 37),(R Z5735 u48 48),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2695,Z6921,Z2695,Z2695⟩,⟨Z3352,(R Z7807 u104 104),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3472,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1201,(R (R Z4659 u48 48) u56 56),Z1201,Z1201⟩,⟨(R u101 Z1941 101),(R (R Z5783 u36 36) u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2748 u85 85),(R (R Z6958 u18 18) u82 82),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u72 (R u71 Z385 71) 72),Z3696,(R u72 (R u71 Z385 71) 72),(R u72 (R u71 Z385 71) 72)⟩,⟨(R u27 Z1400 27),(R Z5032 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2239 44),Z6080,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R Z2909 u104 104),Z7340,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z666 u69 69),Z3888,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1537,(R Z5187 u56 56),Z1537,Z1537⟩,⟨Z2412,Z6562,Z2412,Z2412⟩,⟨(R u57 Z3116 57),(R (R Z7536 u18 18) u82 82),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u91 Z979 91),Z4360,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5463,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2618,(R (R Z6805 u18 18) u82 82),Z2618,Z2618⟩,⟨Z3259,Z7721,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3547,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1236,(R Z4720 u56 56),Z1236,Z1236⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R Z5841 u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,⟨Z2790,Z6995,Z2790,Z2790⟩⟩,⟨⟨(R u74 Z496 74),Z3763,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u21 Z1449 21),(R Z5078 u36 36),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2299,(R Z6264 u104 104),Z2299,Z2299⟩,⟨(R u121 Z2941 121),Z7366,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4128,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1553,(R Z5309 u56 56),Z1553,Z1553⟩,⟨Z2434,(R Z6617 u104 104),Z2434,Z2434⟩,⟨Z3172,(R (R Z7559 u18 18) u82 82),Z3172,Z3172⟩⟩,⟨⟨Z1025,(R Z4444 u48 48),Z1025,Z1025⟩,⟨Z1763,(R Z5545 u36 36),Z1763,Z1763⟩,⟨Z2649,Z6845,Z2649,Z2649⟩,⟨Z3294,Z7756,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3598,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4944,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2122,Z5956,Z2122,Z2122⟩,⟨(R Z2829 u56 56),(R Z7013 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3817,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1502,(R Z5108 u48 48),Z1502,Z1502⟩,⟨(R (R Z2351 u38 38) u48 48),(R (R (R Z6372 u18 18) u82 82) u104 104),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨(R u121 Z2974 121),Z7395,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z737,(R Z4216 u36 36),Z737,Z737⟩,⟨(R u91 Z1591 91),(R Z5377 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2532 121),Z6715,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3196,Z7649,Z3196,Z3196⟩⟩,⟨⟨Z1095,Z4524,Z1095,Z1095⟩,⟨Z1848,(R Z5691 u48 48),Z1848,Z1848⟩,⟨Z2683,Z6873,Z2683,Z2683⟩,⟨Z3310,Z7785,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3644,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1383 91),(R Z4984 u48 48),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2177 44),Z6020,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨Z2855,Z7036,Z2855,Z2855⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z3861,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1518,Z5145,Z1518,Z1518⟩,⟨Z2374,Z6460,Z2374,Z2374⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7518 u18 18) u82 82),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u48 48),Z4304,(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R u16 (R Z803 u8 8) 16) u48 48)⟩,⟨Z1641,Z5420,Z1641,Z1641⟩,⟨Z2578,Z6770,Z2578,Z2578⟩,⟨Z3214,Z7680,Z3214,Z3214⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z4580 u36 36),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u101 Z1889 101),(R Z5747 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2699,Z6926,Z2699,Z2699⟩,⟨Z3359,(R Z7811 u104 104),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3378,(R Z7817 u104 104),(R u1 Z5 1)⟩,⟨Z1148,(R Z4608 u56 56),Z1148,Z1148⟩,⟨(R u101 Z1895 101),(R (R Z5761 u36 36) u48 48),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6931,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u72 Z289 72),Z3661,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u91 Z1389 91),(R Z5005 u48 48),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2207,Z6038,Z2207,Z2207⟩,⟨Z2887,(R (R (R Z7312 u18 18) u82 82) u104 104),Z2887,Z2887⟩⟩,⟨⟨Z618,Z3873,Z618,Z618⟩,⟨Z1526,(R (R Z5153 u36 36) u56 56),Z1526,Z1526⟩,⟨Z2380,Z6510,Z2380,Z2380⟩,⟨Z3089,(R (R (R Z7523 u18 18) u82 82) u104 104),Z3089,Z3089⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4324,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R Z1653 u80 80),(R Z5436 u48 48),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2589 u82 82),Z6777,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3237,Z7694,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3512,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1223 u56 56),Z4676,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u37 Z1961 37),(R Z5799 u48 48),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2771,Z6976,Z2771,Z2771⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3742,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1421 91),(R (R Z5038 u48 48) u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u48 48),Z6088,(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,⟨(R u57 Z2929 57),Z7350,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u16 Z673 16),Z4072,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1542,Z5260,Z1542,Z1542⟩,⟨Z2418,Z6582,Z2418,Z2418⟩,⟨(R u121 Z3137 121),(R (R (R Z7542 u18 18) u82 82) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z995,(R Z4384 u36 36),Z995,Z995⟩,⟨Z1732,Z5478,Z1732,Z1732⟩,⟨Z2627,Z6827,Z2627,Z2627⟩,⟨Z3265,Z7737,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u72 Z1243 72),(R Z4911 u36 36),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u57 Z2067 57),(R Z5850 u48 48),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2797,Z7000,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z501 74),Z3784,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1470,Z5090,Z1470,Z1470⟩,⟨(R u101 Z2313 101),(R (R Z6356 u18 18) u82 82),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2947 57),(R Z7373 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z714 74),Z4160,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1564 27),(R Z5323 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R Z6623 u104 104),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3179,(R (R Z7564 u18 18) u82 82),Z3179,Z3179⟩⟩,⟨⟨(R Z1037 u82 82),Z4472,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R Z1788 u36 36),(R Z5601 u48 48),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6851,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3299,Z7761,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3615,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u74 Z1345 74),Z4955,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u74 Z2150 74),(R (R Z5976 u18 18) u82 82),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2836,Z7024,Z2836,Z2836⟩⟩,⟨⟨(R u91 Z548 91),Z3830,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1507,Z5127,Z1507,Z1507⟩,⟨Z2359,(R (R Z6385 u18 18) u82 82),Z2359,Z2359⟩,⟨(R u121 Z2979 121),(R (R Z7506 u18 18) u82 82),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u71 Z768 71),Z4256,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1606,(R Z5383 u48 48),Z1606,Z1606⟩,⟨Z2552,(R Z6723 u104 104),Z2552,Z2552⟩,⟨Z3201,Z7658,Z3201,Z3201⟩⟩,⟨⟨(R u21 Z1104 21),(R Z4540 u56 56),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1867 u104 104),Z5717,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2688,Z6879,Z2688,Z2688⟩,⟨Z3315,Z7794,Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3446,Z7843,(R u1 Z10 1)⟩,⟨(R Z1173 u7 7),Z4632,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u101 Z1901 101),(R (R Z5772 u36 36) u48 48),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6950 u18 18) u82 82),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u72 (R u71 Z333 71) 72),Z3668,(R u72 (R u71 Z333 71) 72),(R u72 (R u71 Z333 71) 72)⟩,⟨(R u91 Z1393 91),(R (R Z5017 u36 36) u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2219 u108 108),(R (R Z6047 u18 18) u82 82),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2894,(R (R Z7317 u18 18) u82 82),Z2894,Z2894⟩⟩,⟨⟨(R Z639 u5 5),Z3877,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1530,(R Z5172 u48 48),Z1530,Z1530⟩,⟨Z2401,(R Z6538 u104 104),Z2401,Z2401⟩,⟨(R Z3101 u108 108),(R (R Z7528 u18 18) u82 82),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u27 Z954 27),Z4340,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1657 u80 80),(R Z5450 u56 56),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2593 u82 82),(R (R Z6797 u18 18) u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3245,Z7700,Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z35,Z3522,Z35,Z35⟩,⟨(R (R Z1227 u8 8) u56 56),Z4692,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z1995 101),(R Z5813 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2778 u38 38),Z6982,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z450 65),Z3747,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1425 91),(R Z5051 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2284 37),(R (R Z6238 u18 18) u82 82),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2933 121),Z7356,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z680,(R Z4096 u48 48),Z680,Z680⟩,⟨Z1546,Z5282,Z1546,Z1546⟩,⟨Z2427,Z6598,Z2427,Z2427⟩,⟨(R u121 Z3144 121),(R (R Z7552 u18 18) u82 82),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z1007,(R Z4408 u56 56),Z1007,Z1007⟩,⟨(R Z1737 u38 38),(R Z5489 u48 48),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2639,Z6834,Z2639,Z2639⟩,⟨(R (R Z3285 u48 48) u56 56),(R Z7743 u104 104),(R (R Z3285 u48 48) u56 56),(R (R Z3285 u48 48) u56 56)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3574,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u72 Z1247 72),Z4928,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u121 Z2102 121),(R Z5857 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2803,Z7005,Z2803,Z2803⟩⟩,⟨⟨(R u74 Z507 74),Z3792,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R Z1495 u85 85),Z5094,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2322 101),(R (R Z6362 u18 18) u82 82),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2951 57),Z7383,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z721 u80 80),Z4180,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1571 27),(R Z5359 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2497 57),Z6654,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3186,Z7637,Z3186,Z3186⟩⟩,⟨⟨(R u21 Z1046 21),Z4496,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1811,(R Z5636 u48 48),Z1811,Z1811⟩,⟨Z2676,(R Z6858 u104 104),Z2676,Z2676⟩,⟨Z3303,(R Z7771 u104 104),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3632,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u27 Z1363 27),(R Z4962 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u74 Z2162 74),Z5992,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2841,Z7028,Z2841,Z2841⟩⟩,⟨⟨(R u91 Z557 91),Z3839,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1511,(R Z5134 u56 56),Z1511,Z1511⟩,⟨Z2366,(R (R Z6389 u18 18) u82 82),Z2366,Z2366⟩,⟨Z2998,(R (R Z7510 u18 18) u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u16 Z780 16),(R Z4276 u36 36),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u16 Z1622 16),Z5394,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R Z2563 u18 18),Z6728,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3205,(R Z7664 u104 104),Z3205,Z3205⟩⟩,⟨⟨Z1111,(R Z4556 u36 36),Z1111,Z1111⟩,⟨(R u37 Z1878 37),(R Z5728 u56 56),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2692,Z6883,Z2692,Z2692⟩,⟨Z3339,(R Z7804 u104 104),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3469,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1193 71),Z4648,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u101 Z1938 101),(R Z5776 u36 36),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u101 Z2734 101),(R (R Z6955 u18 18) u82 82),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3691,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u27 Z1397 27),Z5027,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2226 44),Z6068,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2903,Z7334,Z2903,Z2903⟩⟩,⟨⟨Z647,Z3882,Z647,Z647⟩,⟨Z1534,(R Z5176 u48 48),Z1534,Z1534⟩,⟨(R Z2407 u48 48),Z6554,(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨(R u57 Z3106 57),(R (R Z7533 u18 18) u82 82),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z971 91),Z4352,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5459,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2606,(R (R Z6802 u18 18) u82 82),Z2606,Z2606⟩,⟨Z3252,Z7704,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3539,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u72 Z1233 72),Z4708,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z5829,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2784,Z6990,Z2784,Z2784⟩⟩,⟨⟨(R u74 Z491 74),Z3753,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1429 91),(R Z5069 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2291 37),Z6260,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2938 121),(R Z7362 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4112,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1550,(R Z5296 u48 48),Z1550,Z1550⟩,⟨Z2431,(R Z6610 u104 104),Z2431,Z2431⟩,⟨Z3158,(R (R Z7556 u18 18) u82 82),Z3158,Z3158⟩⟩,⟨⟨(R Z1013 u18 18),Z4424,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z1760,(R Z5493 u48 48),Z1760,Z1760⟩,⟨Z2645,Z6842,Z2645,Z2645⟩,⟨Z3291,(R Z7747 u104 104),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3589,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4934,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2117,(R Z5870 u56 56),Z2117,Z2117⟩,⟨Z2821,(R Z7010 u104 104),Z2821,Z2821⟩⟩,⟨⟨(R u74 Z511 74),Z3813,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R Z1499 u85 85),Z5100,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2339,(R (R (R Z6369 u18 18) u82 82) u104 104),Z2339,Z2339⟩,⟨(R u57 Z2955 57),Z7389,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u16 Z728 16),Z4200,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1585 91),Z5371,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2523 121),Z6684,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3193,(R Z7644 u104 104),Z3193,Z3193⟩⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z4512,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1815,Z5661,Z1815,Z1815⟩,⟨Z2680,Z6869,Z2680,Z2680⟩,⟨Z3307,(R Z7775 u104 104),Z3307,Z3307⟩⟩⟩,⟨⟨⟨Z191,Z3639,Z191,Z191⟩,⟨(R u91 Z1380 91),Z4971,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2171 44),Z6006,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z2850,Z7032,Z2850,Z2850⟩⟩,⟨⟨(R u16 Z570 16),Z3858,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1515,(R Z5141 u48 48),Z1515,Z1515⟩,⟨Z2371,(R (R Z6398 u18 18) u82 82),Z2371,Z2371⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7514 u18 18) u82 82) u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u48 48),Z4292,(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,⟨Z1628,(R Z5408 u56 56),Z1628,Z1628⟩,⟨Z2568,Z6767,Z2568,Z2568⟩,⟨Z3209,Z7676,Z3209,Z3209⟩⟩,⟨⟨Z1137,(R Z4568 u36 36),Z1137,Z1137⟩,⟨(R u37 Z1883 37),(R Z5736 u48 48),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2696,Z6922,Z2696,Z2696⟩,⟨Z3353,(R Z7808 u104 104),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3473,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1202,(R (R Z4660 u48 48) u56 56),Z1202,Z1202⟩,⟨(R Z1957 u104 104),(R (R Z5784 u36 36) u56 56),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2753,Z6971,Z2753,Z2753⟩⟩,⟨⟨(R u72 Z391 72),Z3716,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u27 Z1401 27),Z5034,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R u44 (R Z2244 u36 36) 44) u48 48),Z6082,(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48)⟩,⟨(R Z2910 u104 104),Z7343,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R Z668 u69 69),Z3891,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1538,(R Z5188 u56 56),Z1538,Z1538⟩,⟨Z2414,Z6564,Z2414,Z2414⟩,⟨(R u57 Z3117 57),(R (R Z7537 u18 18) u82 82),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u91 Z980 91),Z4364,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5466 u36 36) u48 48),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2619,Z6819,Z2619,Z2619⟩,⟨Z3260,Z7724,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3550,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u72 Z1237 72),Z4724,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z5843 u48 48) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2792,Z6996,Z2792,Z2792⟩⟩,⟨⟨(R u74 Z497 74),Z3775,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u21 Z1455 21),(R Z5081 u48 48),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2304 101),Z6270,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2942 121),Z7367,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z704 74),Z4136,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1554 27),Z5315,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2464,(R Z6618 u104 104),Z2464,Z2464⟩,⟨Z3173,(R (R Z7560 u18 18) u82 82),Z3173,Z3173⟩⟩,⟨⟨Z1032,Z4452,Z1032,Z1032⟩,⟨Z1765,(R (R Z5568 u48 48) u56 56),Z1765,Z1765⟩,⟨Z2651,Z6846,Z2651,Z2651⟩,⟨Z3295,Z7757,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3602,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4945 u48 48),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2128 44),Z5966,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R Z2830 u56 56),(R Z7014 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3820,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1503,(R Z5111 u56 56),Z1503,Z1503⟩,⟨(R (R Z2353 u38 38) u48 48),(R (R Z6378 u18 18) u82 82),(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨(R u121 Z2975 121),(R (R Z7501 u18 18) u82 82),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z750 u7 7),Z4236,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u91 Z1592 91),(R (R Z5378 u36 36) u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2537,(R (R Z6717 u18 18) u82 82),Z2537,Z2537⟩,⟨Z3197,Z7650,Z3197,Z3197⟩⟩,⟨⟨(R u21 Z1097 21),(R Z4528 u48 48),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1854,(R Z5692 u48 48),Z1854,Z1854⟩,⟨Z2684,Z6874,Z2684,Z2684⟩,⟨Z3311,Z7786,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3645,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1384 91),Z4988,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2179 44),Z6022,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2856,(R (R Z7308 u18 18) u82 82),Z2856,Z2856⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z3862,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1519,Z5146,Z1519,Z1519⟩,⟨Z2376,(R Z6464 u104 104),Z2376,Z2376⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7519 u18 18) u82 82),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z830,Z4308,Z830,Z830⟩,⟨Z1643,(R Z5421 u36 36),Z1643,Z1643⟩,⟨Z2579,(R Z6771 u104 104),Z2579,Z2579⟩,⟨Z3219,Z7685,Z3219,Z3219⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z4584 u36 36),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u101 Z1890 101),(R Z5748 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2700,Z6927,Z2700,Z2700⟩,⟨Z3372,(R Z7812 u104 104),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3380,Z7834,(R u1 Z6 1)⟩,⟨(R u21 Z1149 21),Z4612,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1896 101),(R (R Z5764 u36 36) u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2712 37),(R (R Z6947 u18 18) u82 82),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z298 u69 69),Z3663,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u91 Z1390 91),(R Z5008 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2209,Z6040,Z2209,Z2209⟩,⟨Z2889,(R (R Z7314 u18 18) u82 82),Z2889,Z2889⟩⟩,⟨⟨Z621,Z3874,Z621,Z621⟩,⟨Z1527,(R Z5154 u36 36),Z1527,Z1527⟩,⟨Z2381,Z6512,Z2381,Z2381⟩,⟨Z3096,(R (R Z7525 u18 18) u82 82),Z3096,Z3096⟩⟩,⟨⟨Z936,Z4328,Z936,Z936⟩,⟨Z1654,Z5441,Z1654,Z1654⟩,⟨(R Z2590 u82 82),(R (R Z6794 u18 18) u82 82),(R Z2590 u82 82),(R Z2590 u82 82)⟩,⟨Z3239,Z7695,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3515,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4680 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z1969 37),(R Z5807 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6977,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3743,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1422 91),(R Z5039 u48 48),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2276,Z6090,Z2276,Z2276⟩,⟨(R u121 Z2930 121),Z7351,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4080,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1543,(R Z5261 u48 48),Z1543,Z1543⟩,⟨Z2420,Z6584,Z2420,Z2420⟩,⟨(R u121 Z3138 121),(R (R (R Z7543 u18 18) u82 82) u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z996,(R Z4395 u48 48),Z996,Z996⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5481 u48 48),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2630,Z6829,Z2630,Z2630⟩,⟨Z3268,Z7738,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3568,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u72 Z1244 72),Z4912,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u57 Z2070 57),(R Z5851 u48 48),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2800,(R Z7001 u104 104),Z2800,Z2800⟩⟩,⟨⟨(R u74 Z502 74),Z3786,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1476,Z5091,Z1476,Z1476⟩,⟨(R u101 Z2316 101),(R (R Z6358 u18 18) u82 82),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2948 57),(R Z7374 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z715 74),(R Z4163 u48 48),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1565 27),Z5341,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R Z6624 u104 104),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3180,(R (R Z7565 u18 18) u82 82),Z3180,Z3180⟩⟩,⟨⟨(R Z1038 u82 82),(R Z4476 u36 36),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R Z1789 u36 36),(R Z5604 u56 56),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6853,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3300,Z7766,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3616,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u74 Z1349 74),Z4957,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2152 74),Z5984,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2837,Z7025,Z2837,Z2837⟩⟩,⟨⟨(R u91 Z550 91),Z3833,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1508,(R Z5128 u36 36),Z1508,Z1508⟩,⟨Z2361,(R (R Z6386 u18 18) u82 82),Z2361,Z2361⟩,⟨(R u121 Z2980 121),(R (R Z7507 u18 18) u82 82),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u71 Z770 71),Z4264,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u16 Z1614 16),(R Z5386 u56 56),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2553,Z6725,Z2553,Z2553⟩,⟨Z3202,(R Z7661 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u21 Z1105 21),Z4544,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1868 u108 108),(R Z5718 u48 48),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2689,Z6880,Z2689,Z2689⟩,⟨Z3316,Z7795,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3447,Z7846,(R u1 Z11 1)⟩,⟨(R u71 Z1180 71),(R Z4636 u56 56),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z5773 u36 36) u48 48),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R (R Z6951 u18 18) u82 82) u104 104),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u72 (R u71 Z334 71) 72),Z3670,(R u72 (R u71 Z334 71) 72),(R u72 (R u71 Z334 71) 72)⟩,⟨Z1394,Z5021,Z1394,Z1394⟩,⟨(R Z2220 u108 108),(R (R Z6048 u18 18) u82 82),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2896,(R (R Z7318 u18 18) u82 82),Z2896,Z2896⟩⟩,⟨⟨(R Z640 u5 5),Z3879,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1531,(R Z5173 u48 48),Z1531,Z1531⟩,⟨(R Z2403 u48 48),(R Z6540 u104 104),(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨(R Z3102 u108 108),(R (R Z7529 u18 18) u82 82),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u91 Z964 91),(R Z4343 u48 48),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1658 u80 80),Z5452,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2594,(R (R (R Z6798 u18 18) u82 82) u104 104),Z2594,Z2594⟩,⟨Z3246,Z7701,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u72 Z1230 72),(R Z4696 u56 56),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u101 Z1996 101),(R (R Z5819 u48 48) u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6983,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z486 74),Z3749,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1426 91),Z5054,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2285 37),(R (R Z6240 u18 18) u82 82),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2934 121),Z7358,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z681,Z4104,Z681,Z681⟩,⟨Z1547,Z5289,Z1547,Z1547⟩,⟨Z2428,Z6600,Z2428,Z2428⟩,⟨(R u121 Z3149 121),(R (R Z7553 u18 18) u82 82),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z1008,Z4412,Z1008,Z1008⟩,⟨Z1749,(R (R Z5490 u48 48) u56 56),Z1749,Z1749⟩,⟨Z2641,Z6836,Z2641,Z2641⟩,⟨(R (R Z3288 u48 48) u56 56),(R Z7744 u104 104),(R (R Z3288 u48 48) u56 56),(R (R Z3288 u48 48) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1249,Z4929,Z1249,Z1249⟩,⟨(R u121 Z2106 121),(R Z5863 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2804,Z7006,Z2804,Z2804⟩⟩,⟨⟨(R u74 Z508 74),Z3799,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1496,(R Z5095 u48 48),Z1496,Z1496⟩,⟨Z2325,(R (R Z6364 u18 18) u82 82),Z2325,Z2325⟩,⟨(R u57 Z2952 57),Z7384,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z724,Z4184,Z724,Z724⟩,⟨(R u27 Z1572 27),(R Z5363 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 Z2499 57),Z6660,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3187,Z7638,Z3187,Z3187⟩⟩,⟨⟨(R u21 Z1051 21),(R Z4500 u56 56),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1812,(R Z5637 u48 48),Z1812,Z1812⟩,⟨Z2677,(R Z6860 u104 104),Z2677,Z2677⟩,⟨Z3304,(R Z7772 u104 104),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3633,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u27 Z1377 27),Z4963,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u74 Z2163 74),Z5994,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2842,Z7029,Z2842,Z2842⟩⟩,⟨⟨(R u91 Z558 91),Z3840,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1512,Z5136,Z1512,Z1512⟩,⟨Z2367,(R (R Z6390 u18 18) u82 82),Z2367,Z2367⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7511 u18 18) u82 82),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u16 Z783 16),Z4280,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u16 Z1623 16),(R (R Z5399 u48 48) u56 56),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2564 u18 18),Z6729,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3206,(R Z7665 u104 104),Z3206,Z3206⟩⟩,⟨⟨Z1115,(R Z4560 u36 36),Z1115,Z1115⟩,⟨(R u37 Z1879 37),Z5729,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2693,(R (R Z6918 u18 18) u82 82),Z2693,Z2693⟩,⟨Z3341,(R Z7805 u104 104),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3470,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1194 71),(R Z4652 u48 48),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u101 Z1939 101),(R (R Z5779 u36 36) u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2738 101),(R (R Z6956 u18 18) u82 82),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u72 (R u71 Z380 71) 72),Z3692,(R u72 (R u71 Z380 71) 72),(R u72 (R u71 Z380 71) 72)⟩,⟨(R u27 Z1398 27),Z5028,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2227 44),(R Z6072 u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z2906 u104 104),(R Z7335 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z656,Z3883,Z656,Z656⟩,⟨Z1535,(R Z5177 u48 48),Z1535,Z1535⟩,⟨Z2409,Z6556,Z2409,Z2409⟩,⟨(R u57 Z3111 57),(R (R Z7534 u18 18) u82 82),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u91 Z973 91),(R Z4355 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5460 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2613,(R (R Z6803 u18 18) u82 82),Z2613,Z2613⟩,⟨Z3257,Z7718,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3545,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1234,(R Z4712 u56 56),Z1234,Z1234⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z5832 u56 56),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2786,Z6992,Z2786,Z2786⟩⟩,⟨⟨(R u74 Z492 74),Z3754,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1430 91),Z5073,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2294 37),(R Z6262 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2939 121),Z7364,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z691,Z4116,Z691,Z691⟩,⟨Z1551,(R Z5297 u48 48),Z1551,Z1551⟩,⟨Z2432,(R Z6612 u104 104),Z2432,Z2432⟩,⟨Z3160,(R (R Z7557 u18 18) u82 82),Z3160,Z3160⟩⟩,⟨⟨Z1021,Z4428,Z1021,Z1021⟩,⟨Z1761,(R Z5503 u56 56),Z1761,Z1761⟩,⟨Z2646,Z6843,Z2646,Z2646⟩,⟨Z3292,Z7754,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3591,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4942 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2118 44),(R Z5871 u56 56),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2824,(R Z7011 u104 104),Z2824,Z2824⟩⟩,⟨⟨Z512,Z3814,Z512,Z512⟩,⟨Z1500,Z5101,Z1500,Z1500⟩,⟨Z2348,(R (R (R Z6370 u18 18) u82 82) u104 104),Z2348,Z2348⟩,⟨(R u57 Z2956 57),Z7390,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u16 Z731 16),Z4208,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u91 Z1586 91),(R (R Z5375 u36 36) u48 48),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2525 121),Z6698,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3194,Z7646,Z3194,Z3194⟩⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z4516 u36 36),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1817,(R Z5676 u56 56),Z1817,Z1817⟩,⟨Z2681,Z6871,Z2681,Z2681⟩,⟨Z3308,Z7782,Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z247,Z3641,Z247,Z247⟩,⟨(R u91 Z1381 91),(R Z4972 u48 48),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2172 44),Z6010,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2853,Z7033,Z2853,Z2853⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z3859,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1516,Z5143,Z1516,Z1516⟩,⟨Z2372,Z6454,Z2372,Z2372⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7516 u18 18) u82 82),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u48 48),Z4296,(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48)⟩,⟨Z1634,(R Z5412 u56 56),Z1634,Z1634⟩,⟨Z2570,Z6768,Z2570,Z2570⟩,⟨Z3210,Z7678,Z3210,Z3210⟩⟩,⟨⟨Z1141,(R Z4572 u36 36),Z1141,Z1141⟩,⟨(R u37 Z1885 37),(R Z5737 u48 48),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2697,Z6923,Z2697,Z2697⟩,⟨Z3355,(R Z7809 u104 104),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3475,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1203,(R Z4664 u48 48),Z1203,Z1203⟩,⟨Z1958,(R Z5789 u48 48),Z1958,Z1958⟩,⟨Z2758,Z6972,Z2758,Z2758⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),Z3726,(R (R (R u72 Z405 72) u80 80) u104 104),(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨(R u27 Z1402 27),Z5035,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),Z6084,(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,⟨(R Z2911 u104 104),Z7344,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R Z669 u69 69),Z4052,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1539,(R Z5189 u56 56),Z1539,Z1539⟩,⟨Z2415,Z6566,Z2415,Z2415⟩,⟨(R u57 Z3118 57),(R (R Z7538 u18 18) u82 82),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u91 Z982 91),Z4368,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5469 u36 36) u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2621,(R Z6821 u104 104),Z2621,Z2621⟩,⟨Z3262,(R Z7733 u104 104),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3551,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u72 Z1239 72),Z4728,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R Z5847 u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,⟨Z2794,Z6997,Z2794,Z2794⟩⟩,⟨⟨(R u74 Z498 74),Z3776,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u21 Z1461 21),(R Z5084 u56 56),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z2307 101),Z6272,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2943 121),Z7369,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z705,Z4148,Z705,Z705⟩,⟨(R u27 Z1558 27),Z5316,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6619 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3174,(R (R Z7561 u18 18) u82 82),Z3174,Z3174⟩⟩,⟨⟨Z1033,(R Z4456 u56 56),Z1033,Z1033⟩,⟨Z1782,Z5587,Z1782,Z1782⟩,⟨Z2656,Z6847,Z2656,Z2656⟩,⟨Z3296,Z7758,Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z141,Z3603,Z141,Z141⟩,⟨Z1307,(R Z4948 u56 56),Z1307,Z1307⟩,⟨(R u44 Z2129 44),(R (R Z5973 u18 18) u82 82),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R Z2831 u56 56),(R Z7015 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z541 91),Z3823,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1504,Z5115,Z1504,Z1504⟩,⟨(R Z2354 u38 38),(R (R Z6379 u18 18) u82 82),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2976 121),(R (R Z7502 u18 18) u82 82),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u71 Z761 71),Z4244,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u91 Z1596 91),(R Z5379 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2541,Z6720,Z2541,Z2541⟩,⟨Z3198,(R Z7652 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u21 Z1098 21),Z4532,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1860,(R Z5703 u56 56),Z1860,Z1860⟩,⟨Z2685,Z6875,Z2685,Z2685⟩,⟨Z3312,Z7788,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3647,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1385 91),(R Z4995 u48 48),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2181,Z6026,Z2181,Z2181⟩,⟨Z2857,(R (R Z7309 u18 18) u82 82),Z2857,Z2857⟩⟩,⟨⟨(R u74 Z593 74),Z3864,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1520,(R Z5148 u36 36),Z1520,Z1520⟩,⟨Z2377,Z6488,Z2377,Z2377⟩,⟨Z3052,(R (R Z7520 u18 18) u82 82),Z3052,Z3052⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4312,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1645,(R Z5427 u56 56),Z1645,Z1645⟩,⟨Z2581,Z6773,Z2581,Z2581⟩,⟨Z3232,Z7688,Z3232,Z3232⟩⟩,⟨⟨(R Z1145 u85 85),(R Z4588 u36 36),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1891 101),(R Z5749 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2703 37),Z6928,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3373,(R Z7813 u104 104),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3441,Z7835,(R u1 Z7 1)⟩,⟨(R u21 Z1150 21),Z4616,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1898 101),(R (R (R Z5770 u36 36) u48 48) u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 Z2714 37),(R (R Z6948 u18 18) u82 82),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u72 (R u71 Z331 71) 72),Z3665,(R u72 (R u71 Z331 71) 72),(R u72 (R u71 Z331 71) 72)⟩,⟨(R u91 Z1391 91),Z5011,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2214,(R (R Z6045 u18 18) u82 82),Z2214,Z2214⟩,⟨Z2890,(R (R Z7315 u18 18) u82 82),Z2890,Z2890⟩⟩,⟨⟨Z622,Z3875,Z622,Z622⟩,⟨Z1528,Z5163,Z1528,Z1528⟩,⟨Z2382,Z6534,Z2382,Z2382⟩,⟨(R Z3099 u108 108),(R (R Z7526 u18 18) u82 82),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u27 Z941 27),(R Z4332 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1655 u80 80),Z5443,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2591 u82 82),(R (R Z6795 u18 18) u82 82),(R Z2591 u82 82),(R Z2591 u82 82)⟩,⟨Z3240,(R Z7697 u104 104),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3517,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4684,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z1970 37),(R Z5811 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6979,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3745,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1423 91),(R Z5040 u48 48),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2278 37),Z6094,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2931 121),Z7353,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u16 Z675 16),(R Z4084 u36 36),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1544,Z5277,Z1544,Z1544⟩,⟨Z2421,Z6588,Z2421,Z2421⟩,⟨(R u121 Z3142 121),(R (R (R Z7544 u18 18) u82 82) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z999,(R Z4396 u48 48),Z999,Z999⟩,⟨(R (R Z1734 u36 36) u38 38),Z5485,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2632,Z6830,Z2632,Z2632⟩,⟨Z3271,Z7739,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3570,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1245,(R Z4914 u48 48),Z1245,Z1245⟩,⟨(R u121 Z2093 121),(R Z5852 u48 48),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2801,Z7003,Z2801,Z2801⟩⟩,⟨⟨(R u74 Z504 74),Z3787,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1483,(R Z5092 u36 36),Z1483,Z1483⟩,⟨(R u101 Z2317 101),(R (R Z6360 u18 18) u82 82),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2949 57),(R Z7375 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z716 74),(R Z4164 u48 48),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1566 27),(R Z5348 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2490 57),(R Z6626 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3181,(R (R Z7566 u18 18) u82 82),Z3181,Z3181⟩⟩,⟨⟨(R Z1041 u82 82),(R Z4488 u48 48),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1799,Z5606,Z1799,Z1799⟩,⟨Z2674,Z6854,Z2674,Z2674⟩,⟨Z3301,Z7768,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3619,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u74 Z1352 74),Z4958,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2160,Z5986,Z2160,Z2160⟩,⟨Z2839,Z7026,Z2839,Z2839⟩⟩,⟨⟨(R u91 Z554 91),Z3835,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1509,Z5129,Z1509,Z1509⟩,⟨Z2362,(R (R Z6387 u18 18) u82 82),Z2362,Z2362⟩,⟨(R u121 Z2981 121),(R (R Z7508 u18 18) u82 82),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4268,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u16 Z1620 16),Z5387,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2558,Z6726,Z2558,Z2558⟩,⟨Z3203,(R Z7662 u104 104),Z3203,Z3203⟩⟩,⟨⟨Z1109,Z4548,Z1109,Z1109⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5721 u56 56),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2690,Z6881,Z2690,Z2690⟩,⟨Z3322,Z7796,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3449,Z7850,(R u1 Z15 1)⟩,⟨(R u71 Z1182 71),Z4640,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u101 Z1936 101),(R Z5774 u36 36),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u101 Z2729 101),(R (R Z6953 u18 18) u82 82),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u72 (R u71 Z335 71) 72),Z3689,(R u72 (R u71 Z335 71) 72),(R u72 (R u71 Z335 71) 72)⟩,⟨(R u27 Z1395 27),(R Z5022 u48 48),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2221 u108 108),Z6062,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2898,(R (R Z7319 u18 18) u82 82),Z2898,Z2898⟩⟩,⟨⟨(R Z642 u5 5),Z3880,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1532,(R (R Z5174 u48 48) u56 56),Z1532,Z1532⟩,⟨(R Z2404 u48 48),Z6546,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨(R Z3103 u108 108),(R (R Z7530 u18 18) u82 82),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u91 Z967 91),(R Z4344 u48 48),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1659,(R Z5454 u36 36),Z1659,Z1659⟩,⟨Z2597,(R (R Z6800 u18 18) u82 82),Z2597,Z2597⟩,⟨Z3247,Z7702,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3525,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1231,Z4700,Z1231,Z1231⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z5820 u48 48),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨Z2781,Z6986,Z2781,Z2781⟩⟩,⟨⟨(R u74 Z488 74),Z3750,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1427 91),Z5055,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2287 37),Z6254,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2935 121),Z7360,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4107 u56 56),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1548,(R (R Z5294 u48 48) u56 56),Z1548,Z1548⟩,⟨Z2429,(R Z6606 u104 104),Z2429,Z2429⟩,⟨(R u121 Z3150 121),(R (R Z7554 u18 18) u82 82),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z1009,Z4416,Z1009,Z1009⟩,⟨Z1750,(R Z5491 u48 48),Z1750,Z1750⟩,⟨Z2642,Z6837,Z2642,Z2642⟩,⟨(R (R Z3289 u48 48) u56 56),(R Z7745 u104 104),(R (R Z3289 u48 48) u56 56),(R (R Z3289 u48 48) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3577,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4930 u48 48),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2109 121),(R Z5864 u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2805,Z7007,Z2805,Z2805⟩⟩,⟨⟨(R u74 Z509 74),Z3810,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R Z1497 u85 85),(R Z5098 u56 56),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2329,(R (R Z6366 u18 18) u82 82),Z2329,Z2329⟩,⟨(R u57 Z2953 57),Z7385,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 Z725 16),Z4188,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u91 Z1580 91),(R Z5366 u48 48),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2516 121),Z6664,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3188,Z7640,Z3188,Z3188⟩⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z4504,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1813,(R Z5656 u48 48),Z1813,Z1813⟩,⟨Z2678,(R Z6861 u104 104),Z2678,Z2678⟩,⟨Z3305,(R Z7773 u104 104),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3635,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1378 91),Z4964,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2164 u108 108),(R Z5998 u104 104),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2845,Z7030,Z2845,Z2845⟩⟩,⟨⟨Z560,Z3841,Z560,Z560⟩,⟨Z1513,(R Z5138 u36 36),Z1513,Z1513⟩,⟨Z2368,(R (R Z6392 u18 18) u82 82),Z2368,Z2368⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7512 u18 18) u82 82),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 Z789 16),Z4284,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u16 Z1625 16),(R Z5401 u48 48),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R Z2565 u18 18),Z6730,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3207,Z7673,Z3207,Z3207⟩⟩,⟨⟨Z1135,(R (R Z4563 u36 36) u48 48),Z1135,Z1135⟩,⟨(R u37 Z1880 37),(R (R Z5734 u48 48) u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2694,Z6920,Z2694,Z2694⟩,⟨Z3351,(R Z7806 u104 104),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3471,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1196 u85 85),(R Z4656 u48 48),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1940 101),(R Z5780 u36 36),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u101 Z2740 101),(R (R Z6957 u18 18) u82 82),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u72 (R u71 Z382 71) 72),Z3694,(R u72 (R u71 Z382 71) 72),(R u72 (R u71 Z382 71) 72)⟩,⟨(R u27 Z1399 27),(R Z5029 u48 48),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2233 44),Z6078,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z2908 u104 104),Z7337,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z665 u69 69),Z3885,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1536,(R Z5183 u56 56),Z1536,Z1536⟩,⟨Z2411,Z6558,Z2411,Z2411⟩,⟨(R u57 Z3112 57),(R (R Z7535 u18 18) u82 82),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z977 91),(R Z4356 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5462,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2616,(R (R Z6804 u18 18) u82 82),Z2616,Z2616⟩,⟨Z3258,Z7719,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3546,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u72 Z1235 72),(R Z4716 u56 56),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R Z5839 u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56)⟩,⟨Z2788,(R Z6993 u104 104),Z2788,Z2788⟩⟩,⟨⟨(R u74 Z495 74),Z3756,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1447,Z5076,Z1447,Z1447⟩,⟨(R u37 Z2296 37),(R Z6263 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2940 121),Z7365,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4120,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1552,(R Z5308 u56 56),Z1552,Z1552⟩,⟨Z2433,(R Z6616 u104 104),Z2433,Z2433⟩,⟨Z3166,(R (R Z7558 u18 18) u82 82),Z3166,Z3166⟩⟩,⟨⟨Z1022,(R Z4432 u36 36),Z1022,Z1022⟩,⟨Z1762,Z5529,Z1762,Z1762⟩,⟨Z2647,Z6844,Z2647,Z2647⟩,⟨Z3293,Z7755,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3593,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4943,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2119 44),Z5954,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R Z2827 u56 56),(R Z7012 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3816,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1501,Z5104,Z1501,Z1501⟩,⟨(R (R Z2350 u38 38) u48 48),(R (R (R Z6371 u18 18) u82 82) u104 104),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨(R u121 Z2973 121),Z7392,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u16 Z734 16),Z4212,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u91 Z1590 91),(R Z5376 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2529 121),Z6700,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3195,Z7647,Z3195,Z3195⟩⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z4520,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1847,(R (R Z5689 u48 48) u56 56),Z1847,Z1847⟩,⟨Z2682,Z6872,Z2682,Z2682⟩,⟨Z3309,Z7784,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3642,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1382 91),Z4976,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2175 44),Z6018,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2854,Z7034,Z2854,Z2854⟩⟩,⟨⟨(R u16 Z582 16),Z3860,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1517,(R Z5144 u56 56),Z1517,Z1517⟩,⟨Z2373,Z6456,Z2373,Z2373⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7517 u18 18) u82 82),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),(R Z4300 u56 56),(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨Z1636,(R Z5413 u56 56),Z1636,Z1636⟩,⟨Z2573,Z6769,Z2573,Z2573⟩,⟨Z3211,Z7679,Z3211,Z3211⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R Z4576 u36 36) u56 56),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5743 u56 56),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2698,(R Z6924 u104 104),Z2698,Z2698⟩,⟨Z3357,(R Z7810 u104 104),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3508,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1206,(R Z4668 u48 48),Z1206,Z1206⟩,⟨(R u37 Z1959 37),(R Z5792 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2760,Z6973,Z2760,Z2760⟩⟩,⟨⟨Z406,Z3727,Z406,Z406⟩,⟨(R u27 Z1403 27),(R Z5036 u48 48),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R u44 Z2246 44) u48 48),Z6085,(R (R u44 Z2246 44) u48 48),(R (R u44 Z2246 44) u48 48)⟩,⟨(R u57 Z2916 57),Z7347,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4060,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1540,Z5211,Z1540,Z1540⟩,⟨Z2416,Z6568,Z2416,Z2416⟩,⟨(R u121 Z3132 121),(R (R (R Z7540 u18 18) u82 82) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z985,Z4376,Z985,Z985⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5473,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2623,Z6824,Z2623,Z2623⟩,⟨Z3263,Z7735,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z88,Z3563,Z88,Z88⟩,⟨(R u72 Z1241 72),Z4732,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R Z5848 u48 48) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56)⟩,⟨Z2795,Z6998,Z2795,Z2795⟩⟩,⟨⟨(R u74 Z499 74),Z3780,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u21 Z1462 21),Z5088,(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨(R u101 Z2310 101),Z6282,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2944 121),(R Z7371 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z706,(R Z4152 u36 36),Z706,Z706⟩,⟨(R u27 Z1559 27),(R Z5317 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R Z6620 u104 104),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨Z3175,(R (R Z7562 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨Z1035,Z4460,Z1035,Z1035⟩,⟨(R Z1786 u36 36),(R Z5591 u48 48),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2662,(R Z6848 u104 104),Z2662,Z2662⟩,⟨Z3297,Z7759,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3613,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1330 u10 10),Z4949,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2131 44),(R (R Z5974 u18 18) u82 82),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2833,Z7022,Z2833,Z2833⟩⟩,⟨⟨(R u91 Z544 91),Z3824,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1505,Z5116,Z1505,Z1505⟩,⟨(R (R Z2355 u38 38) u48 48),(R (R Z6380 u18 18) u82 82),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨(R u121 Z2977 121),(R (R Z7503 u18 18) u82 82),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u71 Z764 71),Z4248,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u91 Z1597 91),(R Z5380 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2542,Z6721,Z2542,Z2542⟩,⟨Z3199,Z7655,Z3199,Z3199⟩⟩,⟨⟨(R u21 Z1099 21),Z4536,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5710 u36 36) u48 48),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2686,Z6876,Z2686,Z2686⟩,⟨Z3313,Z7789,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u72 Z285 72),Z3649,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u91 Z1387 91),(R Z4998 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2188,Z6028,Z2188,Z2188⟩,⟨Z2858,(R (R Z7310 u18 18) u82 82),Z2858,Z2858⟩⟩,⟨⟨(R u74 Z605 74),Z3866,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1521,(R (R Z5150 u36 36) u48 48),Z1521,Z1521⟩,⟨Z2378,Z6494,Z2378,Z2378⟩,⟨(R u44 Z3069 44),(R (R Z7521 u18 18) u82 82),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4316,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1647,Z5431,Z1647,Z1647⟩,⟨Z2584,Z6774,Z2584,Z2584⟩,⟨Z3233,Z7691,Z3233,Z3233⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z4596 u48 48),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u101 Z1892 101),(R (R Z5754 u36 36) u48 48),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2706 37),Z6929,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3375,(R Z7815 u104 104),Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41875 ok41875)
