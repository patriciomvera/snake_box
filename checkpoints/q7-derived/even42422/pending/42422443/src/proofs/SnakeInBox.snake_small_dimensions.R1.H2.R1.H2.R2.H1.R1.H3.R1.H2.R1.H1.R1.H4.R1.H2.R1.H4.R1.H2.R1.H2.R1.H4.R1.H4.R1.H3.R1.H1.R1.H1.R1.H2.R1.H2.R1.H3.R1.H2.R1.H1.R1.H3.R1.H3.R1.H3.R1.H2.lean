import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s16329 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98418102501424) (lf 57349) (lf 57349)) (lf 93091568025198314593337380) (lf 15906676901) (lf 878297595452440606)) (node (node (lf 14161191059) (lf 666610815545278478) (lf 14161191059) (lf 14161191059)) (lf 35738221977629) (lf 2056403) (lf 1080971125838446656)) (node (node (lf 2080595983) (lf 90164651655204) (lf 2080595983) (lf 2080595983)) (lf 459410047710543878) (lf 8658083903) (lf 6198808653873847435288)) (node (lf 11879653541) (lf 2040021) (lf 3391859) (lf 8855274923874838855732))) (node (node (node (lf 73733) (lf 5369282611) (lf 73733) (lf 73733)) (lf 1515671) (lf 16175112361) (lf 1008913530189774888)) (node (node (lf 6641530511650192507012) (lf 78073916063758) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115557073053) (lf 16712114357) (lf 1026943873429831776)) (node (node (lf 2080612377) (lf 999895880608383024) (lf 2080612377) (lf 2080612377)) (lf 5436465223) (lf 70926889590897) (lf 8264952078723155656732)) (node (lf 401455) (lf 1794203) (lf 107212853870620) (lf 9371954901322555981888))) (node (node (node (lf 4764852231) (lf 846754799297871880) (lf 4764852231) (lf 4764852231)) (lf 4362543145) (lf 139104127639725) (lf 139651064365182)) (node (node (lf 3825410069) (lf 792714903646765076) (lf 3825410069) (lf 3825410069)) (lf 4228341807) (lf 13872528070710259515448) (lf 1144050657881211000)) (node (node (lf 29139809902627) (lf 5369282628) (lf 29139809902627) (lf 29139809902627)) (lf 6107603027) (lf 3522835) (lf 8855464061865049227292)) (node (lf 61575939866664) (lf 69825498701911) (lf 138551552508028) (lf 12013142024))) (node (node (node (lf 113810124972175) (lf 103359462211592) (lf 113810124972175) (lf 113810124972175)) (lf 8254890043) (lf 69276749381678) (lf 1080971125033140276)) (node (node (lf 8043618172539877081226) (lf 738675006653104154) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 8657575985) (lf 9372081034554964132026) (lf 105564660170816)) (node (lf 1368103) (lf 1745045) (lf 3522881) (lf 1008905284121002036)) (node (lf 132504104607889) (lf 8657838161) (lf 878297595318222876) (lf 98416223453204)))) (node (node (node (node (lf 297256268312133636) (lf 135801498239024) (lf 297256268312133636) (lf 297256268312133636)) (lf 101716973625493) (lf 6913024071) (lf 963877533244899358)) (node (node (lf 29139004497941) (lf 693632413309550606) (lf 29139004497941) (lf 29139004497941)) (lf 558481542260146204) (lf 8389599349) (lf 1008922877850550356)) (node (node (lf 6375596047) (lf 90165322760228) (lf 6375596047) (lf 6375596047)) (lf 1679555) (lf 1148555360443547838) (lf 9150287705672744402968)) (node (lf 103915728511141) (lf 16711950489) (lf 3375481) (lf 9371810779537410097204))) (node (node (node (lf 172037) (lf 129749620408371) (lf 172037) (lf 172037)) (lf 1466519) (lf 2040049) (lf 1116999921246863400)) (node (node (lf 7822230220957683957892) (lf 78073916080142) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 139100905971885) (lf 16443547829) (lf 1144037463741677664)) (node (node (lf 6510092317) (lf 1062946277673500720) (lf 6510092317) (lf 6510092317)) (lf 6375989319) (lf 70926889525313) (lf 7896071240443822080028)) (node (lf 385039) (lf 16846119067) (lf 107214061830190) (lf 9298276011418640646208))) (node (node (node (lf 180157179838382084) (lf 78073915621384) (lf 180157179838382084) (lf 180157179838382084)) (lf 8120639529) (lf 9298240007368016167116) (lf 963877534318641198)) (node (node (lf 101165338640532) (lf 8707709960891962720276) (lf 101165338640532) (lf 101165338640532)) (lf 12953575611) (lf 2056315) (lf 1143997877900525592)) (node (node (lf 450388552522678276) (lf 129749620490308) (lf 450388552522678276) (lf 450388552522678276)) (lf 1744981) (lf 3375413) (lf 1008900885134966814)) (node (lf 132503030849709) (lf 69825364418591) (lf 107213927677976) (lf 12013535240))) (node (node (node (lf 7600842271574514024582) (lf 122052099473416) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 8254873627) (lf 7584194609) (lf 878307492936286266)) (node (node (lf 4093878299) (lf 846761396904886298) (lf 4093878299) (lf 4093878299)) (lf 106115624304824) (lf 14020102025499227619388) (lf 1008905282241953844)) (node (lf 11745435815) (lf 14967038163) (lf 3473749) (lf 1116994973712973882)) (node (lf 434227) (lf 59930162520133) (lf 954848892238331932) (lf 98416626024474)))) (node (node (node (node (lf 1597573) (lf 103359462211635) (lf 1597573) (lf 1597573)) (lf 9002857885867424759972) (lf 16711999717) (lf 1135014319085289502)) (node (node (lf 1918587497650908708868) (lf 738668412804562958) (lf 1918587497650908708868) (lf 1918587497650908708868)) (lf 139101174472891) (lf 8389566565) (lf 1135023667417153620)) (node (node (lf 122606218076303) (lf 90168544067620) (lf 122606218076303) (lf 122606218076303)) (lf 1925327) (lf 70927023841377) (lf 9150296715071022415900)) (node (lf 103365905588388) (lf 6376087635) (lf 3416479) (lf 9150449853951027707962))) (node (node (node (lf 4630814725) (lf 16576938054) (lf 4630814725) (lf 4630814725)) (lf 1368215) (lf 1117024664420122792) (lf 107214867365946)) (node (node (lf 5838659603) (lf 1062927585975828494) (lf 5838659603) (lf 5838659603)) (lf 9298023808194401697964) (lf 1040503) (lf 1144039662764933220)) (node (node (lf 52780853346332) (lf 103362683502652) (lf 52780853346332) (lf 52780853346332)) (lf 6375989263) (lf 70926620958785) (lf 9371810766343270563868)) (node (lf 105015240155279) (lf 16980287645) (lf 116561319952468) (lf 9372063014101892137072))) (node (node (node (lf 21991843241988) (lf 84670985486344) (lf 21991843241988) (lf 21991843241988)) (lf 12416622745) (lf 9298226494919463764140) (lf 1116999921649516590)) (node (node (lf 261225272941174802) (lf 81369229738004) (lf 261225272941174802) (lf 261225272941174802)) (lf 12819325087) (lf 8255135803) (lf 783712106733486108)) (node (node (lf 125906229502117) (lf 129749620490310) (lf 125906229502117) (lf 125906229502117)) (lf 1531270608053633044) (lf 3506485) (lf 9150449838557864919070)) (node (lf 97318390276241) (lf 140202833862815) (lf 1080971123154092056) (lf 98415820701710))) (node (node (node (lf 1441937) (lf 129749620408328) (lf 1441937) (lf 1441937)) (lf 9224227824150620029082) (lf 70926084186193) (lf 1116999922454822970)) (node (node (lf 499741) (lf 84667764621338) (lf 499741) (lf 499741)) (lf 565315) (lf 16980598973) (lf 1116998270368809024)) (node (lf 22542605918217) (lf 14430150809) (lf 3408215) (lf 1008923975818674262)) (node (lf 1482931) (lf 59930162274341) (lf 1035935127148740636) (lf 135800692441124)))) (node (node (node (node (lf 1335443) (lf 7986610244) (lf 1335443) (lf 1335443)) (lf 93696104730989123072213014) (lf 2040039) (lf 878300894658461736)) (node (node (lf 99516339658901) (lf 846754799835119630) (lf 99516339658901) (lf 99516339658901)) (lf 139100906021037) (lf 7852564533) (lf 1080981571400237142)) (node (node (lf 999886538786652302) (lf 96762392510512) (lf 999886538786652302) (lf 999886538786652302)) (lf 1925259) (lf 70927023808577) (lf 954857689472204828)) (node (lf 129754989961380) (lf 8255135771) (lf 3359103) (lf 9371900858127027437632))) (node (node (node (lf 1543577607) (lf 129754385449040) (lf 1543577607) (lf 1543577607)) (lf 4362543157) (lf 68727060930661) (lf 125357413204068)) (node (node (lf 1253401) (lf 738671707312914452) (lf 1253401) (lf 1253401)) (lf 9298023808193998979228) (lf 2089207) (lf 1117024662070427760)) (node (node (lf 319523) (lf 999902477678149692) (lf 319523) (lf 319523)) (lf 7516856398) (lf 3383707) (lf 8855401011470265925660)) (node (lf 1450033) (lf 1135030266031079580) (lf 125357412974692) (lf 103366105989128))) (node (node (node (lf 42884040613894) (lf 90168543707144) (lf 42884040613894) (lf 42884040613894)) (lf 16711688377) (lf 8523751471) (lf 878307492533633076)) (node (node (lf 6862900449933387776138) (lf 81372451045396) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1581121) (lf 17114816747) (lf 1116978479159509020)) (node (node (lf 8412490009117514285188) (lf 1062971565098647632) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1745107) (lf 3424567) (lf 7084333443002902364200)) (node (lf 132503030833297) (lf 9371954918371161129118) (lf 878288799225069596) (lf 98415821193230))) (node (node (node (lf 5570207763) (lf 8590589960) (lf 5570207763) (lf 5570207763)) (lf 35738222026805) (lf 811091) (lf 963877535526600768)) (node (node (lf 12684861595) (lf 84670985928730) (lf 12684861595) (lf 12684861595)) (lf 46184119418884) (lf 16980484285) (lf 1135030261064368224)) (node (lf 10920724715757726105608) (lf 1761433) (lf 3506533) (lf 1144037462198173792)) (node (lf 1482805) (lf 13134604253569890156580) (lf 1135014318951071772) (lf 90167940087844))))) (node (node (node (node (node (lf 155655) (lf 999897535378866224) (lf 155655) (lf 155655)) (lf 93091568025198314593337364) (lf 16443547813) (lf 878300893987373086)) (node (node (lf 14161240211) (lf 8707529813608332689422) (lf 14161240211) (lf 14161240211)) (lf 68723839311925) (lf 2056371) (lf 1116999922857476160)) (node (node (lf 4228112411) (lf 90165322743844) (lf 4228112411) (lf 4228112411)) (lf 745551) (lf 115457138711704186634616894) (lf 6420169582758764707864)) (node (lf 376866) (lf 16711852185) (lf 3473779) (lf 8265006135112823734324))) (node (node (node (lf 1409359877) (lf 12013142086) (lf 1409359877) (lf 1409359877)) (lf 2023609) (lf 2040037) (lf 1026927928699289640)) (node (node (lf 7822122132367603810436) (lf 78070694854670) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 139101174472877) (lf 16980549861) (lf 1080987068958376032)) (node (node (lf 6509813789) (lf 1062946276331094064) (lf 6509813789) (lf 6509813789)) (lf 6376005711) (lf 70926889590881) (lf 8855247889082935050268)) (node (lf 3288719375) (lf 14967070931) (lf 107212988088350) (lf 9150666030031676768320))) (node (node (node (lf 4764917767) (lf 78070694395912) (lf 4764917767) (lf 4764917767)) (lf 4362543129) (lf 139104396091621) (lf 878300895061114926)) (node (node (lf 31337759285257) (lf 792714906867990548) (lf 31337759285257) (lf 31337759285257)) (lf 4228341791) (lf 1693419988264583224) (lf 1144052856904466556)) (node (node (lf 55528088969251) (lf 129749620408388) (lf 55528088969251) (lf 55528088969251)) (lf 5704933395) (lf 3375401) (lf 9150611967044938924060)) (node (lf 61576946524206) (lf 53332690001951) (lf 139651064135806) (lf 7986610184))) (node (node (node (lf 6420178585566483398790) (lf 1062952873400696840) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 67624059232283) (lf 1974385) (lf 1116999922052169780)) (node (node (lf 1286173) (lf 792718201376342042) (lf 1286173) (lf 1286173)) (lf 96718788228421268288241712) (lf 2072701) (lf 123156846215264)) (node (lf 3154452519) (lf 16443416725) (lf 3547567) (lf 1116991675178090548)) (node (lf 8855301943827497320616) (lf 1843423) (lf 878300893853155356) (lf 81371847065620)))) (node (node (node (node (lf 1106053) (lf 103358656905267) (lf 1106053) (lf 1106053)) (lf 103915996881045) (lf 6912794663) (lf 1008913529518686238)) (node (node (lf 46731190542357) (lf 738668408778031118) (lf 46731190542357) (lf 46731190542357)) (lf 558479892791328796) (lf 8121131109) (lf 1026937276360065108)) (node (node (lf 52228882915343) (lf 1062939679261245476) (lf 52228882915343) (lf 52228882915343)) (lf 1794253) (lf 140204243140798) (lf 1008900884732313624)) (node (lf 130304007577765) (lf 2039961) (lf 3408249) (lf 9372026952319524274228))) (node (node (node (lf 303109) (lf 129754385449030) (lf 303109) (lf 303109)) (lf 1564839) (lf 16712081577) (lf 1135014319756378152)) (node (node (lf 7822230220957885309060) (lf 999877188910710798) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 139100905971869) (lf 16443416757) (lf 1080989267981631588)) (node (node (lf 6510092313) (lf 103358791188540) (lf 6510092313) (lf 6510092313)) (lf 647239) (lf 70926889394241) (lf 8265006121918684200988)) (node (lf 3154436111) (lf 16980386005) (lf 107214464483380) (lf 9372062987713613070400))) (node (node (node (lf 13194743562244) (lf 81369229328392) (lf 13194743562244) (lf 13194743562244)) (lf 8120639513) (lf 9298240007368016167084) (lf 1008913530592428078)) (node (node (lf 1269787) (lf 81369229721620) (lf 1269787) (lf 1269787)) (lf 12953575599) (lf 8523849851) (lf 711654512695427100)) (node (node (lf 99517413499043) (lf 8590590020) (lf 99517413499043) (lf 99517413499043)) (lf 46734814781461) (lf 3391797) (lf 1144008873956327454)) (node (lf 106114751783081) (lf 4649011904371877330974) (lf 878300893584719896) (lf 16576937992))) (node (node (node (lf 1187982) (lf 129749620391944) (lf 1187982) (lf 1187982)) (lf 94905178124558541550665754) (lf 8657969233) (lf 954870335869190202)) (node (node (lf 4093878299) (lf 846761397710192666) (lf 4093878299) (lf 4093878299)) (lf 106115624304816) (lf 14020088513050675347516) (lf 1008908580776837178)) (node (lf 15503581351) (lf 1108007568553951382) (lf 3490133) (lf 1008911881190768704)) (node (lf 483379) (lf 59930162520101) (lf 954870333855924252) (lf 98416626106394)))) (node (node (node (node (lf 1335431) (lf 103362079621180) (lf 1335431) (lf 1335431)) (lf 9002857885867424759956) (lf 16712081639) (lf 1144021518340046878)) (node (node (lf 3099287206958400159748) (lf 792711604306575374) (lf 3099287206958400159748) (lf 3099287206958400159748)) (lf 103916399665309) (lf 8389566549) (lf 1144030866671910996)) (node (node (lf 122606218043535) (lf 1062939680603734052) (lf 122606218043535) (lf 122606218043535)) (lf 1794243) (lf 70927023841345) (lf 774711505353768988)) (node (lf 1062952877965025444) (lf 8255168603) (lf 3441021) (lf 9371810782835944980538))) (node (node (node (lf 11074183301) (lf 122057803939920) (lf 11074183301) (lf 11074183301)) (lf 2023591) (lf 15906726115) (lf 107215270019136)) (node (node (lf 5838725143) (lf 693635711039127572) (lf 5838725143) (lf 5838725143)) (lf 9298023808194401697948) (lf 974951) (lf 1117019164512288870)) (node (node (lf 52780853329944) (lf 103359462293564) (lf 52780853329944) (lf 52780853329944)) (lf 647183) (lf 70926084087873) (lf 8265096193911231774748)) (node (lf 104465417232550) (lf 1135030266031145164) (lf 117660831580246) (lf 9372081028500401651824))) (node (node (node (lf 1171595) (lf 90164517175304) (lf 1171595) (lf 1171595)) (lf 16711622837) (lf 9298240007367613317292) (lf 1135014320159031342)) (node (node (lf 405340461017030674) (lf 1062930883168223252) (lf 405340461017030674) (lf 405340461017030674)) (lf 17114325179) (lf 17114833147) (lf 810733704497758236)) (node (node (lf 125906229436549) (lf 8590590022) (lf 125906229436549) (lf 125906229436549)) (lf 1531287650685304852) (lf 3522869) (lf 9371810767442782191646)) (node (lf 132503030833321) (lf 140202699579551) (lf 1116999920173121560) (lf 98415820800014))) (node (node (node (lf 1204243) (lf 8590508040) (lf 1204243) (lf 1204243)) (lf 1126003273486450842) (lf 16175177905) (lf 1135014320964337722)) (node (node (lf 4093878293) (lf 1062934181703106586) (lf 4093878293) (lf 4093878293)) (lf 581699) (lf 16980549869) (lf 1144019868133081152)) (node (lf 26940786647049) (lf 1843415) (lf 3514795) (lf 1144031964640034902)) (node (lf 1532083) (lf 64328208785445) (lf 1080971123422527516) (lf 135800692457508)))) (node (node (node (node (lf 1597587) (lf 16576544836) (lf 1597587) (lf 1597587)) (lf 1515699) (lf 16711999657) (lf 878304193193394216)) (node (node (lf 99516071190661) (lf 846754799969337358) (lf 99516071190661) (lf 99516071190661)) (lf 106115557138605) (lf 7852433461) (lf 1117010368419266646)) (node (node (lf 999903581552459926) (lf 96765613735984) (lf 999903581552459926) (lf 999903581552459926)) (lf 8634058124478226382986) (lf 70927023743073) (lf 1008900885000749084)) (node (lf 1062952877965025444) (lf 1827035) (lf 3383707) (lf 8265105220901695832128))) (node (node (node (lf 2617319431) (lf 129750358917200) (lf 2617319431) (lf 2617319431)) (lf 3825639465) (lf 7517085796) (lf 131954482970736)) (node (node (lf 1677910037) (lf 738671708118220820) (lf 1677910037) (lf 1677910037)) (lf 4362592315) (lf 2023655) (lf 1135039060579942512)) (node (node (lf 811043) (lf 1062952873400860732) (lf 811043) (lf 811043)) (lf 61579094270030) (lf 3358995) (lf 9150548916650155622428)) (node (lf 35737416622121) (lf 1135026967093543068) (lf 126456924602470) (lf 12013043720))) (node (node (node (lf 42884040736783) (lf 96762392346632) (lf 42884040736783) (lf 42884040736783)) (lf 1531963) (lf 8523669551) (lf 954870335466537012)) (node (node (lf 8043492070650799079562) (lf 8707863083279293595668) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 4362575921) (lf 17114816731) (lf 94568604368926)) (node (node (lf 8412526037914533249156) (lf 122054381387856) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14295916693) (lf 3522871) (lf 8265006128515753967656)) (node (lf 106114751733905) (lf 1843297) (lf 756690508633669660) (lf 98416223354900))) (node (node (node (lf 5570256915) (lf 1062971565098647560) (lf 5570256915) (lf 5570256915)) (lf 35738222026781) (lf 111830139851395718072385586) (lf 1008913531800387648)) (node (node (lf 12684861589) (lf 792723698934480932) (lf 12684861589) (lf 12684861589)) (lf 54980212441092) (lf 1139548161054703804) (lf 1144037460319125600)) (node (lf 10920724719606218145800) (lf 1843413) (lf 3539301) (lf 1135039059036438640)) (node (lf 33538930286629) (lf 13134604257418382180388) (lf 1144021518205829148) (lf 846775148047990832))))) (node (node (node (node (node (lf 286727) (lf 1062947930162167856) (lf 286727) (lf 286727)) (lf 93091568007182266614972436) (lf 1099008066820260004) (lf 878307491057238046)) (node (node (lf 1220629) (lf 666610818766503950) (lf 1220629) (lf 1220629)) (lf 68723570810909) (lf 9224480056518695862450) (lf 1135014321366990912)) (node (node (lf 6375596059) (lf 1062939679261229092) (lf 6375596059) (lf 6375596059)) (lf 6040436802) (lf 140204511772894) (lf 6641530511643681980440)) (node (lf 475182) (lf 2040033) (lf 3506547) (lf 8855301945472603127860))) (node (node (node (lf 2483101701) (lf 7986610246) (lf 2483101701) (lf 2483101701)) (lf 1564851) (lf 16711983273) (lf 1035935127954047016)) (node (node (lf 7822230220957885309074) (lf 999877188910628878) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 139101174472861) (lf 16980549845) (lf 1117015865977405536)) (node (node (lf 4362330137) (lf 96765613834288) (lf 4362330137) (lf 4362330137)) (lf 663631) (lf 70926889590849) (lf 9150395794262824747036)) (node (lf 385063) (lf 16846151899) (lf 107213659177000) (lf 9298239982621621616704))) (node (node (node (lf 10134610055) (lf 999877188910170120) (lf 10134610055) (lf 10134610055)) (lf 8120705081) (lf 139104396091565) (lf 878304193596047406)) (node (node (lf 3825410057) (lf 846758098370002964) (lf 3825410057) (lf 3825410057)) (lf 8523341883) (lf 2040053) (lf 702645114417414168)) (node (node (lf 55528894308389) (lf 8590508100) (lf 55528894308389) (lf 55528894308389)) (lf 5839151123) (lf 3408169) (lf 9372062967922403770396)) (node (lf 106114751783085) (lf 69825498701855) (lf 878287699444989976) (lf 16576544776))) (node (node (node (lf 7600770206283894702214) (lf 103362683437064) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 4228341787) (lf 8657969261) (lf 1135014320561684532)) (node (node (lf 1946378261) (lf 792718202181648410) (lf 1946378261) (lf 1946378261)) (lf 106115557171377) (lf 70926889607277) (lf 139649520631934)) (node (lf 6912548903) (lf 1761367) (lf 3375445) (lf 864793394579767354)) (node (lf 8855301943827497287824) (lf 6913040483) (lf 878304192388087836) (lf 135799618797588)))) (node (node (node (node (lf 1204357) (lf 103366106054716) (lf 1204357) (lf 1204357)) (lf 134702859460757) (lf 135255434215590) (lf 1080971123556745246)) (node (node (lf 46732801155093) (lf 738668409583337486) (lf 46732801155093) (lf 46732801155093)) (lf 558481542260097052) (lf 8121131093) (lf 1080980471888609364)) (node (node (lf 87421577519247) (lf 999889283538616356) (lf 87421577519247) (lf 87421577519247)) (lf 1925325) (lf 70927023841401) (lf 8265006119719660945432)) (node (lf 130304812916909) (lf 1117015867253227672) (lf 3449251) (lf 8265006138411358617658))) (node (node (node (lf 565253) (lf 129750358917190) (lf 565253) (lf 565253)) (lf 1564823) (lf 1974441) (lf 1144021519011135528)) (node (node (lf 2080579607) (lf 1062927584633421838) (lf 2080579607) (lf 2080579607)) (lf 139100905906333) (lf 9298276040562678857908) (lf 1117018065000661092)) (node (node (lf 35186385584152) (lf 103359462277180) (lf 35186385584152) (lf 35186385584152)) (lf 5302181903) (lf 70926621089889) (lf 8412580074508629049372)) (node (lf 4228243471) (lf 15101239453) (lf 107214867136570) (lf 9372081002112122585152))) (node (node (node (lf 21990836584452) (lf 81372450553864) (lf 21990836584452) (lf 21990836584452)) (lf 12953526453) (lf 8855504637150434525356) (lf 1035935128356700206)) (node (node (lf 32437673631771) (lf 1062930883168206868) (lf 32437673631771) (lf 32437673631771)) (lf 12953575583) (lf 8389615707) (lf 756690508969213980)) (node (node (lf 125906229436579) (lf 129750962896964) (lf 125906229436579) (lf 125906229436579)) (lf 64327135043605) (lf 3424565) (lf 7084360459103108497438)) (node (lf 106114751783057) (lf 140202833862871) (lf 878307490654584856) (lf 806229005224329230))) (node (node (node (lf 11812348046) (lf 8590491656) (lf 11812348046) (lf 11812348046)) (lf 138001394393243) (lf 8657969201) (lf 1008913531397734458)) (node (node (lf 237589) (lf 8707709964190497603610) (lf 237589) (lf 237589)) (lf 106115624272048) (lf 16980599021) (lf 1008911879311720512)) (node (lf 8486285992611741450374) (lf 15101255893) (lf 3539285) (lf 1080969475228827712)) (node (lf 417827) (lf 55531981545509) (lf 963877533110681628) (lf 84670381948954)))) (node (node (node (node (lf 1597575) (lf 12013060164) (lf 1597575) (lf 1597575)) (lf 9002839869819446395028) (lf 1974503) (lf 107213927809064)) (node (node (lf 3099287206958601510916) (lf 792711605111881742) (lf 3099287206958601510916) (lf 3099287206958601510916)) (lf 139100906021045) (lf 8389566517) (lf 1008923977362178134)) (node (node (lf 122608365592719) (lf 846773491532791856) (lf 122608365592719) (lf 122608365592719)) (lf 1925315) (lf 70927023808625) (lf 7895963154052764991516)) (node (lf 129754184655012) (lf 6376087579) (lf 3473789) (lf 9372026955618059157562))) (node (node (node (lf 1105927) (lf 135804584968272) (lf 1105927) (lf 1105927)) (lf 9076653869361316282518) (lf 16846266603) (lf 116561320181844)) (node (node (lf 10671562903) (lf 693635711844433940) (lf 10671562903) (lf 10671562903)) (lf 9298023808194401632412) (lf 974935) (lf 1135033563021803622)) (node (node (lf 1335331) (lf 1062952873400778812) (lf 1335331) (lf 1335331)) (lf 14966972559) (lf 3514795) (lf 9150539909450900865052)) (node (lf 96768768655502) (lf 1008926177527169180) (lf 123154967126112) (lf 9372081032898448162936))) (node (node (node (lf 1269899) (lf 90165322481672) (lf 1269899) (lf 1269899)) (lf 12953526441) (lf 8523751527) (lf 1144021519413788718)) (node (node (lf 405355854314045467) (lf 999880487445594132) (lf 405355854314045467) (lf 405355854314045467)) (lf 17114325167) (lf 16980599019) (lf 864776900026302492)) (node (node (lf 6641602578041397330052) (lf 122054381387846) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12544308434414017740820) (lf 3359031) (lf 783720904437121064)) (node (lf 106114751766673) (lf 9371954918371161194702) (lf 1135014318682636312) (lf 135799216144398))) (node (node (node (lf 1543675923) (lf 122052099571720) (lf 1543675923) (lf 1543675923)) (lf 1126004372998078618) (lf 16175169712) (lf 1144021520219095098)) (node (node (lf 103914386186389) (lf 999883785980477466) (lf 103914386186389) (lf 103914386186389)) (lf 1728707) (lf 139104664527037) (lf 1080987065535823968)) (node (lf 31338833158153) (lf 16711950551) (lf 3391845) (lf 1026943871886327904)) (node (lf 1466531) (lf 13134604257418382426180) (lf 1116978478823964700) (lf 90165322604580)))) (node (node (node (node (lf 1597603) (lf 12013535300) (lf 1597603) (lf 1597603)) (lf 1564857) (lf 16712081637) (lf 878307491728326696)) (node (node (lf 117110136316053) (lf 846754800640425998) (lf 117110136316053) (lf 117110136316053)) (lf 106115557138589) (lf 16980582645) (lf 1135024766928781398)) (node (node (lf 999903581552459918) (lf 96762392526896) (lf 999903581552459918) (lf 999903581552459918)) (lf 1941709) (lf 70927023743041) (lf 1116987276057837596)) (node (lf 1433647) (lf 1794259) (lf 107212585435160) (lf 8412724209487914467392))) (node (node (node (lf 4764803079) (lf 12013535312) (lf 4764803079) (lf 4764803079)) (lf 3825639449) (lf 8322416749) (lf 136352529481848)) (node (node (lf 1677910025) (lf 8191093040436098662420) (lf 1677910025) (lf 1677910025)) (lf 4362592287) (lf 2023639) (lf 1144046259834699888)) (node (node (lf 11208532131) (lf 8707863105269526151228) (lf 11208532131) (lf 11208532131)) (lf 7516979281) (lf 3391763) (lf 9371909845535072895004)) (node (lf 62126769446959) (lf 1135030265628426396) (lf 131954482741360) (lf 12013060104))) (node (node (node (lf 351306061715726342) (lf 96765613572104) (lf 351306061715726342) (lf 351306061715726342)) (lf 4228358203) (lf 69276749578318) (lf 1008913530995081268)) (node (node (lf 8043618172539944263818) (lf 1062930884510711828) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 70922862567473) (lf 17114816699) (lf 837756401773658142)) (node (node (lf 8412526040113556504708) (lf 129750962896976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14295916693) (lf 3359035) (lf 1008901985586118702)) (node (lf 132504104607913) (lf 6510338129) (lf 878294296783290396) (lf 135799618699284))) (node (node (node (lf 82814444134824463330082835) (lf 122054381387784) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 33539064504349) (lf 2023669) (lf 1026927930309902400)) (node (node (lf 103364630364308) (lf 792723699739787300) (lf 103364630364308) (lf 103364630364308)) (lf 450406146856468484) (lf 2089087) (lf 1144046256412147824)) (node (lf 11342766245) (lf 16711950549) (lf 3482023) (lf 1144046258291196016)) (node (lf 33538930286613) (lf 15906676963) (lf 878294296917508126) (lf 98418102403120))))) (node (node (node (node (node (lf 286739) (lf 98418102894640) (lf 286739) (lf 286739)) (lf 103916265447589) (lf 1892455) (lf 954870333990141982)) (node (node (lf 46730922074131) (lf 693632412638461966) (lf 46730922074131) (lf 46730922074131)) (lf 288263915149099036) (lf 2007157) (lf 1144021520621748288)) (node (node (lf 2080563215) (lf 90168543969316) (lf 2080563215) (lf 2080563215)) (lf 1695949) (lf 140204511772862) (lf 7084252369413516525592)) (node (lf 475170) (lf 1843353) (lf 3539315) (lf 9150449850652492824628))) (node (node (node (lf 4630585349) (lf 122057803939910) (lf 4630585349) (lf 4630585349)) (lf 1466535) (lf 1876137) (lf 1080971124227833896)) (node (node (lf 7822230218758660702340) (lf 1062927584633339918) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 103915996946589) (lf 16980549813) (lf 1135030264486920288)) (node (node (lf 6509813785) (lf 999895882890199088) (lf 6509813785) (lf 6509813785)) (lf 5436465167) (lf 70926889525345) (lf 7822284264148849655836)) (node (lf 516143) (lf 14967070875) (lf 13087637648) (lf 9372026958916594040896))) (node (node (node (lf 11208351879) (lf 1062927584632881160) (lf 11208351879) (lf 11208351879)) (lf 3825541145) (lf 139104127590573) (lf 878307492130979886)) (node (node (lf 12416393365) (lf 846758099175309332) (lf 12416393365) (lf 12416393365)) (lf 4228243487) (lf 2039993) (lf 1080947483117223960)) (node (node (lf 234209173339127812) (lf 122052099571780) (lf 234209173339127812) (lf 234209173339127812)) (lf 8043744303020015894674) (lf 3457321) (lf 963864888861179934)) (node (lf 97318524526737) (lf 69825364451415) (lf 878294296514854936) (lf 129754385448968))) (node (node (node (lf 7600842263877932630150) (lf 5369266184) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 67624193450011) (lf 7584194641) (lf 1144021519816441908)) (node (node (lf 237595) (lf 792718205402873882) (lf 237595) (lf 237595)) (lf 869299194305118384) (lf 70926889492541) (lf 1080959577745129518)) (node (lf 6912598055) (lf 12618104422856248672278) (lf 3391829) (lf 1008908582655885370)) (node (lf 8855301943827363070096) (lf 1876069) (lf 878307490923020316) (lf 98416626008090)))) (node (node (node (node (lf 1335429) (lf 103366106071100) (lf 1335429) (lf 1335429)) (lf 6936804533563976614036) (lf 16175128805) (lf 1116999920575774750)) (node (node (lf 46732801187861) (lf 8191093037137563779086) (lf 46732801187861) (lf 46732801187861)) (lf 106115557187757) (lf 8121131061) (lf 1117009268907638868)) (node (node (lf 105014032031887) (lf 1062939679261327396) (lf 105014032031887) (lf 105014032031887)) (lf 1695939) (lf 70927023841393) (lf 9371810764144247308312)) (node (lf 130304812884133) (lf 1794139) (lf 3473785) (lf 8855301948771138011194))) (node (node (node (lf 2483200005) (lf 12013535302) (lf 2483200005) (lf 2483200005)) (lf 2023615) (lf 2039977) (lf 107214464712756)) (node (node (lf 5838675991) (lf 78073916162062) (lf 5838675991) (lf 5838675991)) (lf 7084401006900703232156) (lf 991351) (lf 1135032463510175844)) (node (node (lf 52778571628568) (lf 1062952873400762428) (lf 52778571628568) (lf 52778571628568)) (lf 778319) (lf 70926621089857) (lf 9150449837458353291292)) (node (lf 97318524477583) (lf 16980385949) (lf 107215269789760) (lf 9298276037806919712880))) (node (node (node (lf 21991843241990) (lf 84667764260872) (lf 21991843241990) (lf 21991843241990)) (lf 12416622761) (lf 9298240007368015970476) (lf 1080971124630487086)) (node (node (lf 50031738707987) (lf 81372450947092) (lf 50031738707987) (lf 50031738707987)) (lf 17114341567) (lf 8389615675) (lf 94568470151196)) (node (node (lf 99517413531813) (lf 122052099571782) (lf 99517413531813) (lf 99517413531813)) (lf 1531287650685304900) (lf 3473717) (lf 8265006123018195828766)) (node (lf 132504104607919) (lf 123710025162911) (lf 954870333587488792) (lf 1112479277443743758))) (node (node (node (lf 11812348046) (lf 5369282568) (lf 11812348046) (lf 11812348046)) (lf 1126004373065261234) (lf 7583965233) (lf 1080971125435793466)) (node (node (lf 4093878293) (lf 84667764604954) (lf 4093878293) (lf 4093878293)) (lf 106115490054320) (lf 139105067180221) (lf 1080969473349779520)) (node (lf 1384489) (lf 16711868629) (lf 3359063) (lf 1144019870012129344)) (node (lf 417811) (lf 64328745918533) (lf 1008913529384468508) (lf 98417297096740)))) (node (node (node (node (lf 1597579) (lf 12013142084) (lf 1597579) (lf 1597579)) (lf 9002857884217955877012) (lf 16175128745) (lf 878297596123529256)) (node (node (lf 99516071190675) (lf 792711608333107214) (lf 99516071190675) (lf 99516071190675)) (lf 103916399599773) (lf 7852564565) (lf 1026938375871692886)) (node (node (lf 855771350710796430) (lf 96761721421872) (lf 855771350710796430) (lf 855771350710796430)) (lf 1925339) (lf 70927023808609) (lf 783720903631814684)) (node (lf 129754989985965) (lf 6107586587) (lf 3539325) (lf 8265096213702441074752))) (node (node (node (lf 1006706695) (lf 129749620490291) (lf 1006706695) (lf 1006706695)) (lf 1515577) (lf 1941613) (lf 123158389948512)) (node (node (lf 14429708439) (lf 6936714443421567451156) (lf 14429708439) (lf 14429708439)) (lf 9298010295745849426076) (lf 2040055) (lf 1144040762276560998)) (node (node (lf 303139) (lf 103362683519036) (lf 303139) (lf 303139)) (lf 6443114574) (lf 3547567) (lf 8265105201110486532124)) (node (lf 104465417232526) (lf 1135030266031145116) (lf 123158389719136) (lf 98416625664008))) (node (node (node (lf 42882966872070) (lf 999889283538255880) (lf 42882966872070) (lf 42882966872070)) (lf 12953526425) (lf 7584145455) (lf 878304193998700596)) (node (node (lf 405355854179819538) (lf 1062930883168305172) (lf 405355854179819538) (lf 405355854179819538)) (lf 17114325151) (lf 16980598971) (lf 954848892573876252)) (node (node (lf 8412526040113757855906) (lf 129750962896966) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1531287650685190164) (lf 3408183) (lf 1008900885806055464)) (node (lf 132504104607917) (lf 8265145767599913156766) (lf 1144021517937393688) (lf 1062947927880466446))) (node (node (node (lf 1812111379) (lf 129749620490248) (lf 1812111379) (lf 1812111379)) (lf 1548349) (lf 958547) (lf 954870336271843392)) (node (node (lf 10537361557) (lf 1062934181703188506) (lf 10537361557) (lf 10537361557)) (lf 1859779) (lf 16980549821) (lf 1117015862554853472)) (node (lf 10920724719606218145828) (lf 2040023) (lf 3457381) (lf 1117015864433901664)) (node (lf 1466515) (lf 13134604257418382426148) (lf 1116999920441557020) (lf 98417297195044)))) (node (node (node (node (lf 7158066364012550996100) (lf 16576938052) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1515687) (lf 1974501) (lf 954870334661230632)) (node (node (lf 117110136348821) (lf 78070694838286) (lf 117110136348821) (lf 117110136348821)) (lf 139101174472885) (lf 16712114405) (lf 1144031966183538774)) (node (node (lf 999903581552427150) (lf 96765613752368) (lf 999903581552427150) (lf 999903581552427150)) (lf 1695823) (lf 70927023611969) (lf 7084360458003596869660)) (node (lf 3288719375) (lf 2056411) (lf 85771571781660) (lf 9150593972437638709312))) (node (node (node (lf 1543626759) (lf 16576938064) (lf 1543626759) (lf 1543626759)) (lf 8120639541) (lf 139104396091627) (lf 138551552737404)) (node (node (lf 1677893641) (lf 792714902841458708) (lf 1677893641) (lf 1677893641)) (lf 8523358271) (lf 2039929) (lf 1135043458626453624)) (node (node (lf 1351717) (lf 1062952874743267388) (lf 1351717) (lf 1351717)) (lf 5839167571) (lf 3490067) (lf 9150593952646429409308)) (node (lf 504438345926295592) (lf 1826911) (lf 136352529252472) (lf 5369126920))) (node (node (node (lf 96217938927759) (lf 103358791122952) (lf 96217938927759) (lf 96217938927759)) (lf 4094124059) (lf 61579496898606) (lf 1026927929504596020)) (node (node (lf 8043618171440365453450) (lf 738675005847797786) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 8657575997) (lf 16846119099) (lf 98967590404148)) (node (node (lf 8412526040113757855876) (lf 1062971566440939614) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 2007253) (lf 3440955) (lf 1080959579624177710)) (node (lf 132503030800529) (lf 8657838175) (lf 783712106397941788) (lf 81369229582356))) (node (node (node (lf 10403094675) (lf 129750962896904) (lf 10403094675) (lf 10403094675)) (lf 68723570860085) (lf 2056437) (lf 1035935129564659776)) (node (node (lf 1302559) (lf 846766894463025188) (lf 1302559) (lf 1302559)) (lf 387352453672615942) (lf 8658083935) (lf 1144050654458658936)) (node (lf 101716705222821) (lf 15101239449) (lf 3359091) (lf 8265006131814288850990)) (node (lf 33538661720085) (lf 16443613413) (lf 783713205909569566) (lf 135801497747504))))))
set_option maxRecDepth 524288 in
private def p16329 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x24ee1f183b2926713b450089c2925b094410948eb803201cc0ad81f90121231e1ae8a00913b044c08a823490c303dc03f80de829b053400f481384760802408c105072a17fa104c105072a034a0a0c1410011031e0638208872f043c4f24029805224ca133c3970732040e1a9807d8ad61562014c8610052227449d831d00fa038c07380ed11d6231c1d0807f138a0d8406f810f140901f6430893b007a0bcc0108811102624b44db89f702ae012c2b98247017a125c50b83ed02e2050c004834306a615942bf807d130a0e64081826701a9285e24b843706560b8c17f833f07ca0d4c1fb8a158aee15a249dc93b007a0bcc0108811102627dc02580bd125a26dc2b9849707d2284419f836706a60ca42b2857f14270e4c1824a1186560b8a1b3c33f06ce0d4c2b38570941f1284263821086630424198805a941b0ccc0848056941711cc2264a0986d20d1a503c041065a040402b4363863a13cc1b183ba940b158c1dd496f85a2158a014c0291265042e01b804a80530cb4020896f0052042c4634029805221844fbc0bf0095042e085805701fe04044fb496f90c20104196802112de012c08080bf11d603dc4634a0385960b9a500c43513ff10cc24249e9826e27a24f1c9e3090a10d418d49fd87ce15ca49cc16f0099042e1cd83a1127223ac198810a8aa700640ac40ab8aa6084a052c0ab001a02924fdc31d089227e627989d989da278c4ec848493ef2714475410b8216015a4fac13712ed26861ff89a093e70b5428349f1872a0c122c6c3330b1927be1838311089927b6200815889bf11cc200844c84e3137c13849eb826e060a4f4c1a90305279e12d8186938b01fc06d496f90c225ae01b805680b300dc02c45618ac213a21ecc3d90b371374169826e8b23000c02b458d806e279a2c3c55b069611ea2c2c059000a060a2c1c19f12c1057e010815e85f700b417d457d86420ce217cc2f105f10bf617882fc8ae70bc417d4367896a0d9a281c4b512d5130625784c0898712bc26143018962140a17fc2f3060108060f48200840b07a410242e385e60bfa15dc2bb05c5158e0f989c48a83158c2a042198b1a086229fc5730a7d15ae2b9856a8aef15f42bb45818b22160229ec5910a7915d62c8857480fb166c03e447b8b0e11ea2acc58508f5155e2c1847a8433156410c453b8aae086203ec53b00f914fe29f807c8a83150403e453d8a7a01f24b0c32d12dd1ebe02a87ae81bb015406e40d980aa036206fc05501bd038602a80e080c7014c031406980a601a2282c4b90a0909d60f9827484e707cc13940db80aa036a1a3c2f5068d084e0f88212897b12ec4b0440d89761032032c05300c90dae25e836a93cf06a402c49e3873e278a3d8c1af0f6126ee27f8460828305040484553806605620afc9bb0096091c2a94157807a26ea007c15f001e055a4f2c10d0469278e1ce848493970cac4e5455b8432158c2ad49e184be1baa4efc019014d27761bb843093b7127427d49d985ea0c6a1d3c055074d25960f9896493af19ec34385170d0509c60f982d104e11bc637986ed0a2e1bc24eac1f304e1274e10f81b293a30b6c0e145818b0211ea06bc0d7000e061a4e7c07f01512736009815880a303a407788b4809f0b844e4400180a20004027416982d206ca137c1f304dd1b5617586d493970c94197894e939306840e149c780360c6a4e2c4d704dd270e18d89c185ee1212104c209014d26fe02a807f0f5d0e9e03f83a701b526f625e84b907a926ee010804c8bff039c2ff49b986c203ec1db49b7805a0be24dac311062e0f5a4c3c4b905a6261a284c4b90a1126ce0f8809904a2084a4d8c361077526be12c82cf05cd26b6167825905d926ae10f82ec84d707ac066826a9353088410e81168b33166c2cc49a7845a0bb22ffc07701a5165e4d38053112e015447381010b2e06a42ff49a781fe014c44b833300b706a402d459780a606d22b0c5610ac6165a2a6c58d0a99269604682028abb166c2ae49a381ce22ca4d0c3fd090914d629a856b069d06de25c82cf036d263e0f4848f131d267e1ac848493230b34176498f895e08fc4c74971894626422b7c255059e07741734555895e12344b584c30aaa15ba2a9c177043225c42a145378a6e154a101c1e90405266e25c899a933b0d4c2c585678b22159a4cdc4d30a0926660f8829f049a129c109499783b206522aac59b0b1105ee12484af02f5151e2be85468a7308642aa85390b12130a10bc1f1042d265626984fa82f705ec26189938a8e15f42c74991888613ea4c7c4c3040226362a5858a823b0d840544119823208b408e498b867e14d42b5835293130b3c176457f8a7215fc23d454b8b22152a4c3c4dd0a11261629c85550431142e25c850a9307134c283c4b90a0d260625c82d50a15259e0f9896692ff07cc25c84dd090925f619f834e842307c4108421583e208524b3c4dd12cd06de2698506836b06d411581b68f6304f40b647af8742036a107c1f1041d0bbe0f984d704e50bae177821d05d51e8e3d187af0a261ec2033c05300cd25ee17883f100620bea4bcc03102e600f402649778342060a4bac25705d925ce234843a92e3166c2aa496f808201624b6c2d709a625a24b5c33f06cd25a625c83d10a11259e169827492cb0b4c26e827092c712e44b0c16b08190b8e11c827905c5) (q (ReplayFast.packedGroup 6 0x83a385c22d1431041e4a4846312860c84385403f807e041c02b4721894226ca38fc00b13991c3619584768e17253419dc3e106751c2610581548e0f0c84518455b861628ba1d4c1eb0586156a136c3e705f5015602a83a904da24fa380c127149511de01e82fe88bb0d2452243578802112a1a8c35708ee0d42171c11101c1048e27f845c814b029438084f3094a1274091886b1292008c4a18321007a0b8c025836501720e32381c327146d13061908a3682471304279812310ee0d361928a368247048c05284f313ee00f44a84123869a029426082df01de02fc091434d814a06e41a6412387c204ca052c4f30982048c05283e11291029627984c1024600b405280b907c221dc4a881d1807a012a052c0a509ee128c25284f3094e130409184e301c604a401682fb05be0f8446b81d112a2243c43b803d12ba01320e8c70b14b20744038412987c200a2091c4f309ee048c014893506420cda091c49d09ee13cc25384c10e020294091848702520b7c38182eb0f061e7c11e8707040a04fc0cd876a8e07127427b84a3094e130438080a502460b7c243812903721c2452d81d1038e1e0c3cf879d0eb61dfc11e87028e13127427b84a3094e130438080a502460b7c243870902511c2e01989df02b91c260dc876b0ec21ddc3ba81cd03b608f43ae87570e07058c0a2827182ee07ee4c984c2825304a416f870c8253296c38541238172038c51e8a510051029638084c1094e13cc25284f7014a1c0c1da839b0742048c49e88ed07be039c3844123894e12940fd812302520b7c3c18a5b0ec104a623f8487050209f409487970f1a09c44c3874f0f420de4531879a8253296c4ea87668247129c24e847f0e3e048c39081290f0d1c8652d876282470a0413e812314b627543b441238f2209c409187508e3f129c23f85310a2e14b438f827d0e420bac4cd879304e2048c3a947218e421c8c4c3878f03b21d92391c7a703b21dba390ca5313aa078416787948e3f1c7c1758a5303c20b3c3c5471f8f1224ac16b81230e9907ee253849d0e1207ec39285310a5a1c7c2b7872283f71294251849d03f60b7c24e84870e421cbc52d871c8e4308fc10287078a961c1a0fdc1fb0e8614c4296872d0e8215be0f082ea83f707ec24381450e420de42b747218e3a296c16f872e8adf14c428b852d0986162c2b3856f0e2a1c9c52d87188e2b0cfc1a9456f8e2a1ca439e856f0e711c2625384a5093a121c39f87330e4208fc1bc8737067e2672383c58b14691c161668a528e0713dc25284f3094e1304380849d014a1c1418580b908fe01ac38180f105be02e4099812d07be0f8407f895906f2288a381c06b00521c0c07389cf11da00344e280df021e09ba381c3e10e7e1c0c09940a5814a1c1646482df11ae0f84078872b14b61c6a380c4a5094e0e1c26084f309ee12741d787008e0714bc19e4701814a299c46d83db10f61c2438083e30052299449e47018e0a08fc16f81ff0e0e0bac0e681db03721c0c3808163146a264c0bb487b87b602fc1f1887714ca21ea46dc3db07c6235c53288da94cf029407680f111912996191833694c70f24530c0b306cd297e191833a94bb076c175499d933a28d2529c25705d12946235833c939f03b407388c9139e23b251ec2df0265271e26185750b1525760a2828c927f271c06f44c189e621fc26080b9129a294452546c5864a11bc19c44c189ee13cc49f84a7094a294c05288dd01de13044ae8704898313dc279893f094a129c52980a511ba03bc3628a3d0946127424381ff03fa244c007887f017e1c0438484c114b6163c383854705b605dc4948163038e1c0a52dc1d505d5294e27984a5093a294a52cc033014e00640ad4a57800a061a4aec0bf10fd1b16279887f094a13cc25384f7127e295c52c88dd0d8a0ebc24e895c94b3129427984a7093a0294529c3af10fe2576528838d06ca255c4ae832105c528f62798a5310fd1b4e1968a3c8d8b1b14369808d0dad295e07180f3014a2372529ca5312992956193833694a705bc013804d14a300f44ab4a4f81f60292526c3d105ae142a524c09d149117fe42585ff109d292e013804a949312ac10a4a47864e0ce250dc48f1435291601682f8948700dc0264a418066028217dc2f105f528fe234843c877b010417f43b7876e0c2c1de4a3d80820b8a51dc03d05c5155e2a3855682f305940bc4453883a0562225c44b061a114a51ac48f0985275616489d494670a7417442d585aa260a495c4d30a11217e014892b1466217c0148321146928e61a384d4946f0f8419b4a35866e0f8443249b5936a0f5416b8506945b04ec09c8a2c94670c94518833707c224da1a6c02705e202fc07689f7136e000c01d834d012200042b9823b028a08040bb85470a9d281650289c4945b05dc51683f6946300f44fb802705e2012c1718337017a0f744db8367092e15ca511c39b144528be18b844c945b15d42a24a2b87020ed2495c02912560c8419b83e1126127fe25b843089ab114c22684d513fd28a609b8186944f04dc004453d8a7a14ea512c03d13ef00844fb4a23866a0f5a50fc1a103090e9e08883a6895312a450f4a2180820cb402b4a1f82a2084250ec0df12de036a50dc23f0981286611881b2942f1374169850683cb0b640f24a0585a2037a4f2c023006e27da4e1c3f112e5) (ReplayFast.packedGroup 6 0x2092023c833106a235403f80c7046a011c3d884070e1a253a091c181005a0bc40c4878302fe24e400781f103f223f446c87e511aa0a4423283970246101c3d8454581e207b41ad87ed03fa23d2133c02d05f60f9c5228111077e03fc1f483ef05e2099c08883bf030206243c1800f144e07e449d87df0fc622d42a288d084cf00a40788267007a27dc23dc04b017a0352133c35b11e1034e3ad897b005a291417d83ef121200f44fb804b017a03543ad897b01a6242401e8a3105e21ddc51740d586ce24fa069c97b0eb61fe43fa802d05f60fa41f78a45035606e417880d3121a07f44bd87f90fea00b417d83e907de2914178832f060a284c1c8847b0afe14dc2b2835301da02fc49d88130001034e07f897b0ff21fd401682fb07d20fbc522811111c2039c484803d02ae27dc0258267017a03540698265000e26ec0af4545807a27fc4fb826683fb03c4197830514260e442c0857f0a8a15941a980bf13ee24ec000803b03fa05da4e2c387076d26fe1368782904303b405f893b104204b24ddc163030526ce075835a91fb03b449d435b84be061c00380d083571d6c0d58727108506ae3ad802d06b600dc4bd810b05f629141f789f7017a283408581b9066606ac1b38a3a86b700b447e818105f629141f38349114600f44fb88810f0600a41ad80f103f222bc146c4e705be0a3237bc4fd0de2146428f86f682ff06240bf4271849209c24cfc18903c525ce03b800883cb03ac0f2428989ce248a0f2c55904be06740f282889247119421e478383121e0a47ec97b11192086046827914ae012a393c3330b0b06a42c244038806129c00741ab806e2084412833300ae016405682c70356057a2acc25f030913361d9846186be267a098c0e7020a04c222fc02d07660d2417c443b874203e41dc40f5841603d21fbc0f7137d0f2e09a895c878f1ddc47843a784b6218215fc0fb076d05e607b83a6818b0f2c0bc8923078e0afc016891d027e216c17d870d127e29140ab803d07de102c38a804b0ad203142a38176878f0f2c0bc83c6857f23f41f882be878f2474512885a857f26ec21d429191aa03a445a41ef85920a442b141c183de15620bcc3f707960bc40bc845f05f629144bd83ef07d224243fa87f9007a24fc4ff8a3f13ee0cfc266810282f30f2c1fb8179057e11a44b981a112ee0f9c0e08005026a05bc4fb89c511a10afe1e583f702f20bec1f7802d007a012c52282f1065628ec18280af13ee0d9c23481a1078e11820bcc13f05e21f0c3df886f065627fc4b98a3f099a0fbc1f48469034226cc15f81c10e4e05e41c88556810f021c0254a31805a25ec02580bf1175031e01980c687ef0f2c1fb895087270e4c2bf43f790ee00f44fb802d12f22914386893f0ae60f9424b83f7131615e2517c0e911c123ae07688ea93e3092c2614329865227c2513c0ed01ce235408888b494330e84070420981ce0822505c4a308090f2e362875b064a0f2c19c4a09849a08d249bc25f143d098e16581b281d30cbc4f8407b81d2082449b826300f6040a4ffc32b06091bf637786fd12530b3c285435b8096013405c816f14b102061ad80808b330d842cc43cb88d624a21cac105072a0f2a4f1c0e913bf097c49b408181020e8a03ec33f00fa1c524eac2db1391273e054801902b9021e0438008938b00cc4e249cd854e056a4e2c15902b6082c0cb49c381f2037a2ccc20b149d117e4e18854857f11a40d0843d08c2117c0e081c30e4e0afc2cc817893830684230413185c20f7c09849bf87420eea4ddc465124903d603f80f5148126ce0d0845e933b03c40984861874221820a9c2df026105360a9814c9327003c4cc81e68aa700342a94939806a24e438f408381c207dc0418a0086170c2c18b844e92bb097c0c34793831a1e4a476c31d09f223b43c84959863a278a3cac31d08920c5c1d94307860e1e5249fc32b147524f6425884f102221d249dc0bf13ee000c048420788e60d5a0bfc17f040d24de1ca810501a924c60f881f3056d24b60fb81f301bd24ae1f0876691db0c5c1dc48db87ba297a464c4730f2521ee008801d02a9081e103800e90d70d641dd4865897627fa3cfc32f13751e7627f86e48f07082c007402b8056289a091c32f02451cf601187828a83122c261453f849a28ca26fc18b09bd07be0f7853e877b07bc2a04301847e1cf215fc2bf06010cb619683bc8f3708fc51a43a38746282239cc29f0e711e5e1288a488f2b0c44227479389f2112a3c8c18d0e570c7439540ab8156003a0f6c1eb03da061a08fc2cb14a502d605a811e8f1b0f9c505478b89f21da23c3c1ef03da00b4004470980661c223c1c1ef03d21dfe05f80908eef03dc4df4775864211da3b5c39b12751da61d080f90775068e0d181c080b70c9c02d47678eae219200fc097003d1d5e49880290e0e24da191c3230ead1d9618d876385ea27023b0c1730ebb06840e0475b864a119e23383388eaf0f7419b40d980fe03623a9c49904051d46255809d12591d3e1b082128e9b0e0c0504741892a080a39ec48f04011ce61268211894e0842180c51309960c02274c4cf092a13a2399c32712d51cbe16682e88e5b094c109428b81d6097c14545998b32150a395c4f9089d16d62db85b5003d1ca615082ea8e4f070412081c28e4b13dc2424723817e0b6c099420f84a2))) (q (q (ReplayFast.packedGroup 6 0x97413081a5071e0fcc1f680250056024404980430182161a012c07300f201d407085810a7603fc12082470259001e017894908e6001c18e8361012a0c740244007805e2524433803d05e6232c2398025102e0c7400380290f261e4427c83ff14020d6409b876912e623ba04ac0fb0f2213e408540498052031c514825f11dd001e07680bf004a20640ff8049012202540b88175000e01e403a8149092e252c1a782df0ada04b41d48286805f003401740d388ae11da017c02f12060bcc4ff838f05e6034c4a383e312960a24491802909c626e2069c0e901a623ba017c00d1196219c05f803d120600bc17980ed13fe0e3c024814100e6001c03b88ef03ea279c4e141fd849205da077c62f028a18e2048c02f01de07fc04841f580520a244a541ab83fe0522089c4f9063a044a09cc0fb11d9044e3b4837b018503ce18e839b09f20f8c22f40c389f210ea043c4f10e49016615380a6807f062c09c40378e4e00dc0168573148a00fc00682f10372220442188a3092e00f40ab8087009604dc06140378e4e00dc1a68848806f07f40fa8037007e03cc0fe81f501da00dc0c58059005a0d3444881ff127503ce18e802d0ae60f9c522834908e6044c2ad844b089a13cc02c831501e601ac09c81ab042e0ebc36f86e303fe0f8444841fd807e0d3444241f5805a15cc1f38037031a232209cc473030210044c9820680b30d343ab4037807e00340fa8139007e07d401b803f001a27dc02c88d683eb0034441884713ee00f445340c3818628b20f2c25f01ad034625e8430807f07d401f802d00d627f40fe847304ca079401480f10b1a213c12f810101ae164406841e588e600b41938103066e29141ed83490f2a138c49581e502de290c1f0887283cb0c9c19b805907c2079442841fd863a11cc0c680fb09f20c2c22e83ba81af0c0c06b41f5807e11cc016857307ce1e4c0fa81fd01e208d4132826706461c1c42242679156277c4444265863a21843bb82d102f508d64518323114907f6016857307ce1e4c0fa806b063a29141a4839b07c61e541da84e309da03dc13981fd046a210c2608848846b1c1c0ab888902de07920fec8a31152221c1f089e083eb21040148707113506be0828888835b097c51441ab863a0eec367859f08820c6a0bdc79304de158c21a844882170c5c1dd41038206291a01fc03f02f6042c0068139827221da0bfc33707c221fa085c00d037200b40858a4505e200dc09f8a430ae6091c24b8a2d00120d0c0428353048e28b42b48547137605da02cc02d008d00fe0bd8085001a00b402c8877064e0cdc52283dd007e15cc24b83670da621c202cc085001a00b4178810b006e29145218573048e125c02380bd121e05c40a1800900b20d0c41b883b06a615940d6898480b30ccc02c417b801a22b4006834d1161058627f86f28277156c51c41398e0621fa093c30b1361048e27c831d08a1044e23989ee821f03e406f82990ed104360f881f502a903762b982f907ce0d2406e410392c2115c19640dd8066062410580fb139d031e3bb886112de0fda05dc1f11411011e193810b12d6049c52a400d805a1d6c02380c712f621540c0800d017624f42b983e70246062407c85530f5d02ee023875b001a21bc063887505e20ca43bb884e801b0034023875b12f6215406387c10f8a06ac01680bb109603b449e8573021a043c1f383ef024606040dc818902fe03e438f87170e2608d40b1817b0f62106438e40bb81fe011c3ad897b10aa06040168033137e00a407889b305f2213c1a4807f01ee02a40fc8102801b011c3ad897b10aa060406388750f7e1f0c0d5802d05e206740d7832f0226212c49e83a114260c140c28183072215cc12d813b02720f9c1f7858102c2038406e800d01f223ac01480bb0182097429d41618f821f141cb817f024700a408ac28910f1044e43a80e9030a03561d3884e81a7218412d8a28818f1d6c02381ab066a25ec42a8181018e035403480d305f607e41f3871f031200a40788103851a21e206ac0470eb606ac4bd885503021efc3e187c10f8a00b407f8113022a044442780e70ae60be41f383ef07d20d6c014818902fe1e0c0078235109617fc0fc816100ee0d2c1cc80d10122160413280bb018214ea069c013001600b44fe815a818f06ac3ad804712f62154063819d066a060c002839b07c60f5c43783651421031e0d7819d0f821f140168111113a213c2ac802913fa05fa023c02d03560bec069875b008e060406383e907de29144bd81b905e2272c182834101aa03b405f89f70e7a24ec0008005007a00ec11d8187104a05dc268855681ab2914178802d13960c141a082fb07d20fbc1f3897b03da035450981230fc6040a091c0e903721e0c01483c70e1a12cc0fe40d5805a253c01e847a818f06ac3ad80d3008e06040168a4505f60fbc1f383bf066a031c034800b002600d438f815b13ee012c0c481f9017a00a4078828d01aa254a063c75b01a6031c014819d077e00b417d83ef148a25ec0dc81ed03060614002813904ba27dc02580bd02be035441240c7833a0efc0c0802d05f60fbc1f38a4503121e0c007818303f2001447e804b017a0354468404783020bec1f38267024600a407f802d148a0bec1f483ef12f606e41788545021e04340f68821069225ec0dc802d05e2011c0fe84b30e1a) (ReplayFast.packedGroup 6 0x13642824139864a28dc018413787a2046a018c91f026e230c0188897140e239c3bb80ff144100c648d8139124e04dc46188070b2e202401880c4827b13b421f84f30ec904e61918924826f2174512891e825b0d7c3b54127849e084208bc2530e9d04560a78a0e822304443b8874907921de2088c1110e8e0f043a5411187860f143b940cb819e1e8c06587a6819f13f4067410d84fe13a203fc07f140902c624d80b081e700bc41c40e9805224bc4318707126900ae1fe802a81cb0b843b340d5939a0562069c0cb0f46034606580d0819f034c3d180cb019d034e28a851d0a1e1ea2068c5290f69032e29785190195033e28a850d0f49032e29287b2818f1db43bd85130ef9030e01682fc81830e8407b83b4816308f40468204806700cc105815c812b1bdc37d4093805e205a048c2cf01030b24270407b83160604200800e80f305cc0ab402f8d8a00ba02dc2db0c65015e07287e6805f00bc03c805b00ae1f5c00687d080af015c0808a210e661ef202bc0810082015c023c021008d015e3db832700f6015a040c7e90f7a1ccc03dc0ff03e607dc50c405b80f200bc02d807b0101020e07d808280f7040439982250452032c08b81f300d61b7412f87b9031a1b6a02dc07903e607dc03d83a101c203fc02d8081864a28dc3ec407b8f9a16343db4079864600bc040809100f21c1c03d407983e607dc413839b05c601e2048c7bb0fb6289440a408389f224c2040c02f01022054190833707c22072040c1f310c201e6006807900f61c1c3f480e705f60f9c0408337067a118c3c981e5101d02061f0882e80f71ef41908a370f9101e641587070f8d00be0178323100500be1f1802e807f03e401f404988d6236a017c22504360bb4038804900f21fec0f981f1005e1bac374807b099e125404085610575020624182250a26141c37d407b8df213e4403880508e211d437a404980e2012403cc02f0dd9012616f8806807f0e84496402f87c2201a015c3ff12b100961928a3710e5006600c8325000e003451b89448033001c0068940801303ec1dd400780a600940048007003200bc239832b005611cc19b83db07c204e43b3402b869a0c8c01f87bb005621a201fc2fb07ce099442881ad10b100be18e8473006606040c584df08022194103810d06220c5418b843302b2154c2018959027a0d741a3840d13b9006600c832b02fd00661958466800f0024012800700661f043e280530302006443b84730092062c200802904ca05641e5884e80330d8408a802901f60062015c053005d0026012803f005601ec004818d08e60c7407d84f9024d0026015803f004a02140dc80790afa07b43ba800908ae27ac47f4079837204fc03c885e80f71d6c2be846b1299006601981890302082c00c402b807e009403d802b01f6082c0c4803306c2060400cc0a900321c22004c021007a0cac1798079127e0bfc0ab804b026e27ac51484b5081605d405e8009034e097c1a2853c80f700fc015813f005206e403cc03d065600840f68477009612cc20580bd02be069c12e8184809b02e42cc402f866a0e6c1f189bd005d00fe013803d004a021419582f30f0e26dc17d8497060a11dc49f8341009612cc2048715017a15941c9836680630cd4017c39b063a0d84040876b09e624ca015c04d1205001e42a87c5000d0096015802f006200fc012800d10ed010e18883e306d226d2012c181004900fe018802f030200ac01e800d0086062c01f840108e6081c00785530ab6138c4cc81f903c606c402f8a25063a23240bd802901c20a2c45a40318056219c0158a25119500960c5840108e6081c18e88c9001e100c4cc84df0426078c2198024805700ac017870706560034179833905f626dc23583e706920c8c43f818108c621940c58207001e154c20181f1063a13541d1887c805700bc018832b005500c651280310eb62332018c181031600fc2008473040e003c4cc81e30362017c20081810316003c0fc82070806138c239855b10ca0c743c9817b09be2314041828b116500be017803100f222ec512885480f30cac383833908d62162018c031000e1f1451287e4806300bc3838031001a0cac19c833708c611ac1ed83dd0ae60f9c43f8a4506922134029831d0f261e5427184ed09e61f243e5876710fa1d8c0ff828b14520cd41cd885104b60c6c088808280eb0c7406140738ed60e8c043402f805e214c51288b8805f00bc026832b0afa04dc0698182809b206c003402f8656219c015ca3710d9009626380d0800f0094003802f00a600ac02680fb00e6063427c8931009101ce01e803106560bcc09b8009060a28a4067825b10c223da026c085005200f4018832b05e607b44db82fb07e60fb423b893f00960134259833f0e2a02f40a1856d06ce002403d83bc8057009401780530f8221dc0158029009313e407d818d063a11cc464879106160c1c1fe83ff062a0eec1ae8958805706b406a8a28804b001c0178025007a010c01584f9063a0bcc5128a4506921da40798290805700a409b803d05e607b4015895d05f626dc512834307e60fb43f18a29127e098405881c0808727dc46b402580620cac179887710960c74012818d09f20c141c788c907ce0bf41a4876907660f8c49e402581da1efc3e1803106560bcc01481ff026e257451489eb060a06ac0a3884f04b6)) (q (ReplayFast.packedGroup 6 0x1494314410f8d66149433f4091862a11cc3c88090821b00f435e86b90a321a02048c47300120244111822f096e12e440d846b0d7a1ae428c82e90d0103f60ea85bc8123024442f404b862a0c240254091861e0c2404982f7062a005c4fc809308e60c5418484df00120bd4227844907fe26840878217021a10942088091029a0c4c18484c706fa0eec09780fc829b0c4c18483b901fa131c097c261003a0054187806b038e01a40b68396821f002408683130612004400d836104a60e241d94091862a0c4c12c809105d10436086810f006700cc35d86b90a4a1a02087c015061e07140ea8066821b01ac00685bc80df01bc35286a70a421a8a03cc5f90be601ce29085f680df01bc35d852d0d7d01be29385230d71016601e86bd0a321ae2026c65d0a3e199a025c2f7002e0c3c4fc403d807a147429786c0807b1a1c28a8682806700cc34285210d0500ce29785290d7d00b629786a4801b16fc29085c080130c5418482f7002e0c3c004804d001a207440f894d009611cc132400d809a0034004801d005a21fc51288dd00b200c401e8979122600cc213870880b300dc003800c805b002402c802c80b7001c01b402d805a0c54004830913fa113202cc473008d01360258009029a169a006c945005a002418a8309009a00c400685730f1a255a026c1b900970024023c0710b4d00f6018805b0013011c1898309003600240268349021d0026004804b007a23e43838850809b291401e4009807a1174073804d008e0164038826b0011016613b83130612005418780650b4216c407f82ad054e0a8414b83b30b8216ac2d785ad07b6124c11c810d025e164c2a689a480130024023830905ee006c41f883d11b22044039895a801300f4016804b0022006c023805901720744189830905ee0bd43e587c9010e0022025c953007a011c522834906462554418882f00950136037803d006e00c42c1803d008e0c5418488af06420ce406284630361012e18482f7003601ca01ec86d031200c44a28047004200f403c89f70096241c02688ce831325140238189120e27a4070c007114101be39388a8808f0384142806f006200dc450804710d90a26253815a850b03843b3828504d70a1c1358007128909ae0168573001a09aa143c015061e07240ec806684d70f9c01782870e0e1f2c1354287862a0bdc00b830f106227ec4ab426b862a0bdc00b830f13f621fa070c26b0036254c4578a2101fe0c4c50388f901c20104506895b061e0f8c1ec406f8ece06e416d82eb00de16ba135c76704d60a1601882eb05b60a0e03885ae84df10040c8426b800e254a132c44d04ca113a02dc76705d6016a0fbc3130036179c14281f70d09099e31982790c5d09961ff89d884c316bc2e082830b55088611089a684bb006c50e409f8766027c1dc4253814e0164507425189a6276a127c08d044d091e14f824d039e280a120c27b05021e0211ac6530a4a19420e5c2cb03960bb2114c98b0aa1050e1548142844f08f43a04211811e022c2e5420f83c201c2103c0ed134508162a5858b0f35059e2598167015906ae126829b05cd042e27c872b0356042a101c39f077507f6169827483f711ac01840f3869203ca0fcc08f0405016602c80a283ef287417741f5831e00ca0f2ca4d0cf5078e1758632838713bc27a87628383129c10941b1805a13e44fe84488133026410741ad864e16120d5c31706c6231a0d3c48d067e16020d2c49505060802055c253094202ac507418b867e02341aa4185874a0f520bfc4a10e5905ce25082530429057e0a0899b089d03ce1f380c280f705cc017815f02ea03cc0c2802902fe07c403d87f703e621840d687ea830b05cc079815f031a020c017817502ff1f84512882282eb00bc3e04173801a057a0a6c01900d5034e06780d30f59003e007814d08e603ca0a6c00f003200bc3e9858d0f81003e017800f02de118c3ae8800801f00bc0af814d08c607c43e081730fee205c0628401107a003c0c781a1005205ae16e81c282bf00bc400414d844e089410d8475005e200441e81b3034227d43aa87f7031e0b9c01482dd0eb1052e2e185190b7d05261e982d7016e1424240836a815b0b1c0568984828f13843b1410b82161caa08fc2cb039e0bb206cc249098502ee2c584c2813b163c2c585770ace0fe423c834e803f0e1c00f829d053e09441db809d0191026e184831508a1025e161826a803f0bac00f8739013605d200fc11f02fe02ec25f813f012e026c0a381b90ea206040c2814901b2007c0a5815e829307340e781490862167c0a6411f830202ec25f813f0136051c0dc8751023e1c7c0ea816a823f047c12884a9017604fc04d814703721d440af41858bba17ac0c2848d029209c40b285f082bf1c4c38c815f0e2d06162f085dd02be17aa05dc17f0136051c3a8825107161cd405d84970e8612a438e40bb8136051c1c583870e7e0de439d818501761d141e087510e6a021452982cd14c21c420c2c22b14a503662f485f50bb6057c2ef409b8136026407e409b813605fc04c870501b105fe12880c882d707140b5417b86120c4c1da41758ea227120b8c16304e105ae36686d70da21b640afc16303fa092424681fa82170c3408540bb89720b3c05d4149859612ec0b580ba828f03c442f409b8592294a00fc09b003d050e0a781268283) (ReplayFast.packedGroup 6 0x141c49483cd149a137432486010c8a02cc16182ed095e0bdc10f840d0c9a059429c405580aa050c04880670596274c08f40678122019a0a6c14d033e1aa428686a6833f145c29186c2829b1afc36085110d4904f60a6808100aa003c0a180910536093404d813d05d905360cf8142827b0c5418982f5045e0b3c16484e11341020602a800f028600f40b783130612005c1878445088606f439c80ef0fe204f2039c055001e050c04884b704a6015425b800f00e613143b1407380aa050c20e83150612114412c8091062601cc04040558286024402a825904660c5418481bf08920ffc02a8143096e113c0488763029a020612c8315062626bc04082e6829b096418a81e280e70a3c0e24055862a0c240df844907fe050c039809100120bd402a8239046e05344d04237846e0baa11cc143012208ce11282ec829b08bc11981b30342053211bc3150612113c0f1c28f062607164c484e080ab0c54184844f028602440048011061e006c111821b04ae09343b182eb054201540e1c0a1040e01e20dfc1bf0c7601cc2368008837f050c04882a305d5052630281490cf106f600e801113d9050e0a18091050506ae17b84bc83470334474419f81220baa039c09100e60c240cf831508922464231857d122d067e04887ff0ffa012a039c0910ffe1ff40a180730386111c0f140738012059c04887fd0ffe0bd44d083ff00120c54189830905ee006c211841f089e01cc35c86bb0a1a1af4167897f035619bc330827f122a0a842f980df01ce238a039c09100120c54184830f05d61ca402a88e301ce01cc2fc4167883e067a0a1c09102ce245c0a18009062a0c240d1844908c62464195833a8347107c0a182d90012067e211803282fb05f4361851f0d4d05f629585130d5105a613086bf0a621a9a0a1c0910012050c0b481c305c21ff20b4c2e10ffd050e0488009034606fc0488009062a0c2417b8017061e0b740be406d803a0044200815a807b0244004806d033e050c01e8381037a05a4217861e837b127425b801d03e2070c3b18a0f09a610040de80ab0c5a111428e8626837b04541354169885e05a20d1c7fd05ba20320b4c4b70022006c30c81a30c420e242e380a7011a05a416e88be8347147c16a862c82d323143ed81c280b309e404688c4807b067c03682d5007901061bd868c807b01640a1806d008210dc00482f7007a05a425e81a3085a18a20d1c2450a321ac435b848b07ca271c1fa4169862a0c2422681690d7101660a1819f008200242218059033e0bd425c84d3012626820a1c0410c66010430e819f001211143408143007a1a1c20d84550cfd050e020819f0c3a050c32c84470cfa1264036843705ee12e44b184d30cfe0f941fa85750b161e6c341849d01261d8a0cfc0410012067c0d1842d006506c636085130d7d067e02080090c3a18ac0b685290852189a036c0410122002400a830f00da187430b81b10c5608e42958621149a067a0d8c00901220104036861d036212dc30b849d046e189c28e81bd0c5a1ff40e2423780da08da0d8c6170c3a0054187816d0c5214c428c86210c5a25b40cfc069032105a629285190d86111435e406d8082002403681690c8e067c0d18188833f00240cf86550972070c1128982833f147428c864f085619420b4c06d0082024400481b1033e05a425b81c303421ff20cfc091002a0c3c25c81e5038601a43fe819f0fa105a601e828502d21a02142c03d050a146435c84450c790a1635e84450c81079616b8982836301040488009002a0c3c0d1819100d2049c0d886bf0a6214643538a4d0d8506c600482610a4a144c52686c0824f002434286830a1a148c0f2868680db0104048800900da049a0d1c315061210ac2128448832306a40d0889282d31a1c20b845b0cfd059e1708008824f0054187819104d60a14319863d024e14c428c852f0c6e19042cd896d0c6201a4133891503462262036c041012200240b3806d02d105f63ff89f882d305f40b481b104cb0b7c0dfc2e1122906c6340864708ae19fa0b4c2f7081901b6222806700da169a033c015061e019a0b3c401062a0c2400a830f089210ac0b3806780e2019a0b3c06d036101762e085250b7d010604882eb02ce099414282d9012200240c7804111f611b40d081be8083006c0b38265050a0a3c18982a101be09540488015061e27d448b88e302d20104449899100d1010619580410352017432280cd0bc105a61658168850b0c54184844f0842026a132c16704aa024413282ec84d70c54184842b084a1132132c091045e0894129416782ce08dc135862d04ca189c14282cb08b2185a142c09105d909ae132816701220b3c17382a30c2909960b380910446086c129c1c305d508de222861482cf024400482f70c56094c314850d0a4618b431082cf0a0e293426e85fd0c3607ac4c4821f046e095c126840d0b8e1864312879b0b12059c0d9861684a7002404882650c5610dc18a83090826107412c862508a2188c1f2849107ea15dc2ca826b140626bc129426b84ee0a3c30d84cf09d5099631586270a42143c31489ad0c590986292852b0d49094e30b845b0c5908e631585130c59071e25c81c589a61d8a0d2c239034906c62e085bf0a4a16ba0c4c2350c8d05b6097862a82ab10940aa414d8c9e19442908652821f043c35a412f8c3a)))) (q (q (q (ReplayFast.packedGroup 6 0x13404c8059007a002408380d9075e04be2538995050d041e153863c81b3002401e80fd029200ca026c09900b203f401e800901b201340b8803302d2041c12986bf0cc606c4273863d132e019409788ff028a074c0b6412f81f2065409781451202237c503888a84a7013406c83e702e20164004809902d20eb425680fd00660bdc17a85250a321994361897f0ce609e412982830561094e47f81450c56074c31f4171809a026402c8009075e05c4016c1bb005a1a8a0ddc5330a621ae20b8c0090132013402c83af050e12e406c82f705ea003c04381710a62198c0dd814504a618f40e9c1d304c906ee16f88fe82e3003c00482870972134c3b1848705aa1974352864b051218840a281bb02e10a2601e863703a611d2143c2870d52146435242878a62147c36042538c4214c4314404d8132016401e800903160ebc026819904a2078c21586210a3e18b20f1c03d0332094402c83af013200240f182398d7a147c3514199896e0bdc17a80ef8126021a026c18b093a01641d780d907ce026401e8009009a120c3f784fb055a03ba026c49d096e0bdc17a80870ec6094426b804d028a23fc13c866d0a3e19d20c5c31306120e041c283b281b3026402c80fd007a00240cc80d90472062c357852b070a1a8211cc03302da108435785250d59066617b83af0332282c0cdc6a10a621ab20ccc2f705ea12dc0c586a10a66147c35582530d61036604c8059007a002406c86af0cbe14a4292852b092a1aac35686a1075a0dd43458697067e16e41a789970ada03bc29b81a481b303f401e8009031600cc06c81498c7a265c2df40d9801200f404c818b0a4a0a0c31f409981fa00f400482f701b2026420284a302cd026606c805901fa00f400482f705ea19f411c800f01321a141d7867b0292187421586830a2e1a1c25c80870c66074c0cd414981fa19f404c86850472003c06c805905ee0bd40a482ad051a021c07787f0829303f402c80990d0a0ec433b8497075e19ec06c81490cb205140cc82910d05066606c80fd01321a1402c83af0cf6052432c814511fe00f424e84fb09ae19a40cc8266829303f401e8009094e283c27d868309a6145c3434099807a08e408380d900b203f4004849109ce139431982890d0612bc28685230d0e19ec1d68677051618740e482490c8e058c14388ff10160fac0a286590132173426185890b1602b40d381488517036401e819583a60652144c0fd007a08e4083800909ce036402c828908561872144c28b050f0a241438900851723fc50781450cb10a1e31980f90512237c503888b050e065211cc0d900b203f401e80090d020a2c342803308722414217861d028a196411c863285170ebc33d851b0a5a1a1c3418251055a18ca06cc059003a004414580d905360a5c15582ad02b90a6e02c828b01b209dc07e867d051a196424c82bb050a1a0a146c2a70c65036607e828b0cfa04fc02c803d00120a343428491052e041c273863305361a0c291867b075a19dc15d814f0c3a027406c42bb8cfa04fc00e80110cb2056c18084170a9e19fc2bb829f87ca0fe214dc28d08520a5e07e828b0cfa1a14248813f00b2002434080330a4e10e433d8375075a19e433b833f07f614d42bc428d8516016407e803d00120ebc1d8867b0cee0a34340851b0a5a1a1c1288682852302743cd428d81fa19f424b813f007a002414686830a2e1a1c04e84d30f3613ec2538658851b19f424b813f003a0044215841302b619fc0bf83e5010a0fe450a83508517016407e803d00120a2c14683af094613ec33d84d30d0e146c28b8681083a1a0a145c05905160ab4146c0fd02ce0022145c0fd0c650a260a28633054e1962142c01d0022107421580d48393072423a4065802a0c3c52680648507002407e8033007a265c2e0426b854e098616f885e84730a9c507418b85ee08e2095c423027e007400886af025619940ad849904c21a9c1be86910712175405885510ad60dd40c5869c84c30024299842b0d7504ae15387210baa0e1409586a68473127c202405981fa179c004831305ee0bd400a830f003608e402c85f70a62146429785ef0bf617cc25c82d512da134c007806901b61764043876312ca129c2f285e304f223a4080889880b303f42f38239007a002417b82f5096e01642f785330a3e17cc2fd8253801e021c128405981fa179c11c849d096e0bdc00882f500360eac1c480a30bd6171404980870ec605fc26b85e300b2179211cc00906260c241dc85f9077614941be85f684571ae435e850d0d75070e28b86b8827b1f6c04340fd845604f431d822b038604f407e4237803a00442518288846718dc296863c845700f400481e388ca11ac4a441c586fa0eea0e1c13d00120c4c008801b05d60714394829b051e0a8c06f81e305da096412b81c283c7005418782cb059e0b3403481910c9e19542878652838b04f417b8015061e0714176822b05960b3c166806903221034327865508aa19320e2c2eb027a0024111821b04b202440dfc63f037b18f4290863a836b0f8c08d419f8bee050e30781210ba504f601e808108e9024617b82f5010d02060eb81e10b4d01ce1e8898680cf004400d80a106fe02a202ac0ef0c2900f60488055036a015409e808100e6050c01e80910012064432186530ca207a411d848f0a1a148c32a864b059e) (ReplayFast.packedGroup 6 0x47c359825702ca174c04487410a9215744c28097015f02bc307869b079e046a077c0090a1a18f200fc0d900ae0024026850d0d0613f4071822b003e0a7407582ea803f0934004850d0bee03ac1768221059a007c0a140eb83c216fa026c00901b213f4071822b00ae1a14075804d053a03f4175404d809a036402b8685001213f4071822b01de03f60f085c081df13f400480d901c608ac00780570d0a03ac25580ef049a0bb2077c315062608bc164814681d7036402b8685001213f4071822b01d6095420b86b508b6072c32940eb8c56036433280570d0a03ac31586af028a1afc247823f0a82162c2a582010c7e170413b8a5a81d703ac34880d90d7e1994247823f03d2002427e80e30456053420786b502ca12c41bf836d0986175434e8589015e14044c240eb81b2199400484fd01c608ac0a680eb083e18ac35f823f091e130c2c5854b0d5e05141c380b10ba903ae00480d909fa038c216822a81c7145428786be81b30024214838501b2143c28886a281b31aec28d86a6819b06e4175405780120b6406684fd01d60e1402b40cd81b21b0c00480cd02d20b6435f824501c61abc1b9869d091612bc5268a170c2219cc15e81eb016614e4004803301de10b40b640ef82ca058c08781ab0311038e00482d902cd03361c280cc81b3036407180cd801210a406640e3870a0366004852500120b6401985bf01b218f206ac2d712d1013618983090775011e108865b0112173a01ec04701c6013401e80d481d705f434386850a2219ea054c09f0d0e146c340403d809a12dc17b82f501de013424e80a9008e038c01e8313003613ec26b80df01da231407588b2815303f4026804701c6004400d80a881fb03f402684a103e212dc02380e306260c2417b801105ea006c043817f022e028c1c483b481531d3405440fd808e038c02680d586260c240e283b8819b033435d85330d4d0336294852b0d45026625381c680bf0a1c4eb404d808e03f402f8009009a1a1434185230cf6026404ec1270c090266071807386260c241dd812106fe173202fc04701c60024026816900ae01744b3805f009a011c07180fd0566026202fc04701c60024026816900ae017407e8033007a081c0398099056a082c52681c90066038c00a830f046a01a40c881d900be1e5c18480e306260eea02fc05f033d026602380e3001201340b4805700ba293404c85250ce2041c30740998ce6041c308407385ee0bd44b2820d12fd0176189801b01be01cc06d40578362149428c86c2809b013402b803d0132011c07e80090036038c18980df013a0174154863280bb03c402e409d83e2129c0e3801b01c60c4c06f85190cea09ec02e81f1094e071c154864080af011c07180110036047402b40598972134c007876280af03f404e8659001203f4023805701c6033434385170cf60eac33b808f00b2231413e81f70cd1015e0718313125a015c3ed40cd89a612e4071831306120bdc17a801b010e1d8c2528677076a023c4b688c501b609f44b28668813b002417b85310a3214bc04e83ab050e1a8c25c84d3001e118204ec04701c600241898309076a033404e82df118902760718313003602744b680db12ca03540838657011e19aa083c27b03450356301808f0c0d0336189830901c60ed417b82f5003613dc02c809d097225b44bf808701b6003c3f3860d019a19ba04ec693011e199a02cc2f705ea1f7409e404d808e038c07e800905ee004417a801b0d0601341d5868f00b2198c0548281011e1f743ed809c80b3011c07e8683007a026402c409d810e231204cc4a709ae0a5427d405981c60c4c00d80df0ce209ec02c805d81ce23a202cc2a90c790136071831306120a1c35284b909a606ec0078763094a0ed2023c0fd00120bdc17a805901320134023805d01aa0ebc14384b909a6027435281bb001e021c3b182370302099204ec00901fa016404c804d008e017406a83af050e134c25c83b1027e0bdc17a82450a6214bc3518689001e123404389710336027426140d5827e0074008803302d20eb406a816d02b621ec207810f02ca041c29286910cca123413882dd131d041e01985bf01b3076403840d58066108420b810f01aa15ec2ba85370b16036433181a50d7d0366292879b0cc9035606a85250d221abc1f2848d07f1035635686bf09220a7a02ec05d007a002402380590132041c026814f01a9017601e8009008e03f402c8099020e013402e815101ab18fc292863c80bb00cc00e801101aa056413281d900b9017e29285c0808f10a402f809900b200f40048047075e094404fc2390a6614743544047808e013407e8009003a004404f816702b5027e02f8313061205fc1c2809e808f017c02680d9022a060402340d9801210ac04c81e3084a013409f805901b204ac294852b025d017e02f800900b2066402680fd003a00440b380d480bf013402c8285084a026400480590332013402f80d9025614ac294813f025f198435186ab093206941d683750aa21a3434c856b12f9036600e801102aa057202fc19900b212dc02680fd062a0c4c18481f109420a9c1498763050a13840238181133e079c06c806b0ed60f8c02f836f144503660c08981133d013602c804d01b2283c07d817281b3013404c8059007a002406c8525020e09ac31f410780120ebc155812e81b3)) (q (ReplayFast.packedGroup 6 0xc3c0448379070e266c0f283d6811312e426980930022006c05380bb0112111c01787e10c6a18bc04685c8817712e418a830905ee005c18780bb005e27e205dc4b909a6024c05d8055088a006c00880a7062a0bdc00b830f13f613e410d822500f61f84004802905ce07fc16e8658817712e4269809300da0c5418482f7002e0c3c4fc80b3805e1fda058c1d50c7d02be0388032815317ec2fb85190bcd027607586c101661af204cc0990d52027430940998132182c1e0860881330f141e4869481270bdc17a80a880b301ec0dc822500b1023e0068033059e07543948975044217e402e85d5024204dc308406f80de0022045c00d0c7d022625181c680b3086c176403380b20e1404585b10112003c01984a5038e02bc0a58008811702bc02c838506e60e1c0458243048a174a045c0330116023c25185b8811f02bc0448009011e146420f86ac811f02240078033038e107c358408b80b200cc049808b011e02341d785c48117024c02c80330132174c04583af0bed026605780090a3202c4044800f0066172c04c85d681630164019808b075e1682049c089001e00cc04985bf017602c40e340bb801202bc28c85c2812716fc24b80af00b200cc261858b0a96159c3a9828101260ebc2f640898012016404480330b5e16f405d852f12da16fc2d18389024a167205dc009011216bc2de851d0b8502a60f884a70909016602c8008813f0bdc221840480b3022402c85af015216da016c02d0cf61a0c296868080b300cc24e80590b6d026e04d809f0cf502c625385aa815f02242d74059811216bc01985330a3e16f402c85c2815314c42df4089815200cc05785b101120c24008831505ee007400b8015061e006c1d585b5016208bc11289f9032e169a058c0a9006602bc2d884a501120024173821b04b2071c2df85170b8502a60588032811306e4019803d00f6035425281c70b8603bc18780d903ba075c0dc803d00f600cc06a84a5038e038c004801101760bdc00e82f50036145c2df84b7083a0e0c1b78453090a061439c80550142167405485ab0b42022445e40ef81c616da075c0eb0a36145435240eb83861a8a06cc0eb01c6002406c85b681d706e401e807b0066035425281c70b85038e05785b1075600ca06cc51b0b79035605785b081a312940e340bb806602bc1d885b08167145429686a8815f00cc0db80ae81630a8c2d340af8012170c05785b7016216f428a83850b7d02c620f80af0b6e02c42d4845b082a16ea058c3850b7e02ec246816f0066073c165824712ea16ac059859d016226344f840af8012145c28d85bf085216f2054c0a9015d02ee01985a5036e170c21685bd0012145421785be81530efc1e080a90b6502ce2d285ab028a16e2057c3c50b4502b60d081a9112902a617a80b706d5015e02b800d0d09007e006801f0d8502761e1869e80870e74021409b87b602a204bc02703a1024e2468714810308f44d2404d8a3a013203cc07b01250036271800c80e70e7443540438902010a026c46301a1008e011877e80830cbc50940338b82003601980090316003431e85230c6d00ce01980090316003403783130612075c39483b8801b0e1c020800d006602040268729041e167409085a0809b00cc0068081001a107c04d8474808300340198041009a020402e80f905d50136006818b0066007c3608613009a0b3417582ed04ee0954126862d0cce107c4c781450d61019608980c480830034019801f0082184c166804d044206d2020c033001a01044c4820f00ca26a42d1404183c229342d1400d831600cc00f800900e60b3c00685210082198429f8079070e17440908a4d0c19010600680090a4201041c385d080830034004801f031601cc2908033059e025c1748277040a010204bc00d0012062c290809700660b940df8a5b0b7901061278040801b00240c586b9013a01c4006409d83160024019809d031616fa04ec1d50379025e00485210066007c0c58073059e0bac176827704ae09342e886610f3606fc2c582a10a9601e4044822680e71b0429086bc809b075c3204033809a002402b801f0d0e00cc32c84950d0608fc291867b00e6261c334827f06e619e41c3837b0b9a19dc0468229134901ce02b80090d06148c33d80330cb2125400f8687077e0f341e886790c0a02cc04b866904fe01cc2e680ad0a060272056c0570d0608fc2b8854b134a02761bd8676812f015c00f8a170d0d01ce02b801f0d0e002434185230cf60f3433c83d10c0a02cc1df80330cb208fc1bf85550ced00ce02b804d013a015c026868309120024291867b006601cc2f3403380ae1a0c004801f0d0e0eb433b83730cf200cc23f80d50c0a02cc1c385cd049615541df850480671a0c1b98679095e00cc0f884b905ee0bd43b1897f099219a40f58167085a105433e816d021e0f9412481a70175013602b800908521a0429383850cf5007e02b800909fa03640a680e3045601342868683003e002428680eb012e0bac147863c812f00242868663099612c4189801b0ce20b1407582eb01de0a842fb80df012e18a412a8417023e1acc22d8650812f088413f849503d208ec07e865102c602b417682cd0c1e025c2af854d043204840fc80b30ba61a3c1b8869a815b07a410e82570ba602243a08549015a02bc4c240fd847609fc0f482cb0356) (ReplayFast.packedGroup 6 0x291417d8349092e0fb41f1895707c20cdc06b825f04d203a403680fb00de1cdc38d8379002100c601b802980fa01e4014801700a600644a18473005a00244a24029835a00f200ac0f907421ddc03f80b501e9002600a8009069a2484236804e802b0c74004834d002a217c16f802900620f6c01f88d506c2030201fc875144a253a018c0f1133a04cc07f877711aa02fc43a402980120d3400a885f01e223d41ad81011156001c4a7401580120d344a3826d0f25002602c8009063a0f7c02484ff002a00fc01482eb00620144026846d0f4e142c4c3814100b9013601480f100620bac1d0831d00ae01340a0899b04de1122026c2eb0e6203dc1d783ad118201343cc838902fe01943874051863a057c3b7403f89f2014403a837d00ce00fc02a4067844608bc25c82ed009900560248009065e13fc1ef8395002a2392032c08d0f11015e3d081411336015a02cc00900922464170846d09fe01c437e40098092002401482df07be0164003806501e2267409980ff0eee234405f886e80cb001c19784ff07be019202cc03700b100261ef84ff0012001c089832f00cb0e54478400989fe0cc43c88319063a06340af84f9060e06e403c87d50012019408c874a80b30124033802900b2001c4a0405980b2227a033c81b037201e40c6879100ce10d421988cb102223bc230805080130c7427c879301f201cc004405580a20d7c1ac8a0100a901764cd821d00ba12a4224401588da005203ec017122d019e041806680f7068403c406f86c20afa036c4b500f9019e07d810a80bb0b7402e4065821206ba02fc6f10dee025429886fe80bb1e3c3c2827f0f49013606780d30196013429087aa80b30424078805880b70f841ee895480b30f7c0a94057863a112407983b280ab0c7427c805101e61122028c31d0f15012e27c80fb031e082c15b82b9059209d2023c18f024500be21a802e808714140a0839f003d005e00b805b0206005c190833707c2038201ec34d114100be1d2801e805b0cd41f1839b137a0c7400f831d005e00b2018c02b04c200c2019c39b066a007a017c4f3025900b60218a0080570b6c0724009801200aa00fc009063500760c78356802f005c2be401b88520e3200bc46f03f500560d0879e80230aa4527400d85822612004c03d0012015c0048011001a023c045400d801a002400a806e801b0024008800d135a02c40194015841e00ca008c01f001300b400b8011005e0022008c04700660a9400a856f0021005602382a514ba00ca008c047054a033402382a505d601ec02382a50066005c0168313061200740088015061e006c0e681d50012027425b849d04b20ddc1c0838b08461cbc1ea813b02b202ac03480990096215c44780a713ca22f2025c13f01221ce402a4047808e005c016831306120024515809c808f10a400b802d00660024107805e805f026c214805e802f005c01782a906f60e1c008801b008e07041d780a2808f002400b8385005e00b4019824d021a07642228474805f005c00d83af070e00441bd80a3133200b400e8009070a0434017841f085a0562017c4a703e20bdc17a8217042a088c0434017875e0e1c0168017005e011c26b837b0bd6178c2f385c509360144040854b0b160e142fb80a91435011e004801b002202841bd8047005e135c23f8017005a012c02c84ed0189016601981d903be0abc43d809f00b9012e1c2810c805f004400d804b00f60e1c050837b00b2011c01787e080b3006c00880a1001e17ac2f185f30b8a11bc04687e08097016400b802d0066012c00480a9021a0e1c1bd8067085a107c0238065088a07640624065855e017600e801102b602bc02a88b680b307cc02c82f705ea09d4139822f010d0166189801b01be016414c8a1c80b30c4c496801b01be135c02580db01fe005c0168009021a016402e80651439017623e803303be21ec04f80550fe6288400387ce80b30c4c49682f705ea021c189825c809712dc24e8762802f0c4c00d801703de037a00bc03300ba016402584f90066005418782eb039a005c034806a802f0c5418482f7002e0c3c397822313f101761518a5a809700cc17b8015061e01c40f081db039a21ec048808900d20b341c28431081a08c40da402d8066005418780b312da00b403881cd00d200da016c0b312da00b425c84d30126006c0258277015e25941d787ae809702cc269802d0972024c025806d00ba0292036c3af0165012e004804b09a601b425c809309f603a401484a304a211c435586b90cc20fc44c740b3809602cc24e81c700f606e406240b3801200b403682330c75024617b8a0a80db00b425c84d3012600cc004809100da166c2b780af025218da057c2670c6102960fe82ae81230c3c16a801512da01a4044c037015d00b602584b909a6024c019801d002200b4216841f03b2056c0c9806d8972003c0484051850209e42f2402d809600b412882ad07020e140bd402d805a012c062402d837201ec00d84b909a6024c0688011001200cc0ea802d070e029c3b182f705ea021c05283af07c602cc02e898710be01b4238805080db0904340404b89720c5418482f7002e0c3c02581b900f627e2025c06d011212e402540b38be617dc29785e6811305bc017882302ae1f02036c08901a200bc41184b909a6024c03680b300f625e43e040898626))) (q (q (ReplayFast.packedGroup 5 0x9600382ea8047001c1764019800e013200bc0610001004619a8000800f001c2398010800f001c0dc8079002200560028001005a0022003c001000e0122008c0010032022c000400580a60006000807d002200dc002401180d6009c00b81b90022217c16d80f1002a027c014809b0e450056008885f004e278c02e4011802a00444fa8024802b01ac013805d0232082408280e700ee1b2c07d80288023005404c400d85c20582000c03d007201ac0068001004600a2000c3e300220014234843d09c601bc42f800113a10036002831d01320f8c0488361001a00ac175876b08da1bbc22286e0807f1db43af82cb1356098a01ec03700f900be19a802e80631d84018403980a2028404a885f007e014401e831d09f21da402d89f50072012c039403f812a217c02880a5002e014c0ba803f005a021a01fc047063a005c02983bf013a00e40c78071007e010c3ce4047807a0c4402380a2814b0d241f380c30111028e4fa803880e701cc408876b010d025604a80510079025604a89d48067014c01940a1818a0222028c051002d027e07b86d4813b27d401e409b87be003204cc029002e008e512802281130264044807d000e020a04cc099139211b403f409985c201fa03ec72700f90176393805c80531c9c01440278e4e009a012c7270049008e3938022802f1c9c00b40118e4e0042006c727001900163938004812b11b401f4093862e10cc21a843f0999012e18e80fb009613e4101409189f201ba001c1590006056a045c007011501460038050811f266c28284db0765000600080ac811b000441f408b80022542044c0011231021e0008874810700044a040818002251a03fc001129501f6000889e80eb000446a40738002212a034c00111b1019e00088c080cb000445a405d8002222202dc001109d016600088f080af00044a7405580022342028c00110dd013e0008908809b000448e40498002254a01fc00110f100f6000885a80770004488403980022152018c001117500a60008880804f0004455402580022232011c0011145005e000884280230004456400d800222ba002c0011129000e0c782128003005c01286c5027200c403c80010006005c4e5805b066d000e029802c800300c4000801906460c9419b83e112bd000601880290022006400b882d105204fc01388d313ee02fc0768005000600ec01c8001004608ec0bb8543030600340c34027802e0cd4013817911e6039c06e80e90ab20d6c12f819d01fe035c0348337006a1c02008c017006200a4008801911a6242c4fb80bf01da000c17d8023028a0002008c017006200a40428179003220a448588f301ce) (ReplayFast.packedGroup 4 0x3c025831d003e0c7c00084630012020403f84ff000d0026002800f00960c7400f8009002a0d2401082f8802b0004002831d0766023c22280390036022405c809700ae012427f8111002e1b92004c31d000a003c025801f063e00041b280090766023c2228039006e1b9451d801180ae13fc024400980020d641b5802b045a08c405b8037008d001e4e0801880030014007831d00020e6c1f180110095001600a84f9003200144fa801d0075001600c8007007211b40d080050061001e00c846d004e00e2002c01509f20c740c78009000e1d7c00282d913e6031a013c019034200cc01b80bf0dce1b1c013803d019100a60178028802b005401c8041144a012200ac85f00320054236807b02d5010e0218088804f087c10e8026806300cc018404b861a024a023c0270059004600889bc808b00cc03a4041806601a201fc03300c900a60198054803300e40198029144a0062019c0330032020c021803f009e10044bb8a1f026a096c0fa885f126e218402c403f806627d400c4033810a0224017c03900420bcc0f6832b08ee28ec04b82f905f60f9405e849706ce01040364007800e00fa000c03300010016002802f0001010e00380c4807b001c3854037800e01c2016c063000100ae0228000803f001400f4029800e019a013c0070365)) (q (ReplayFast.packedGroup 2 0x2452685051302142c23f802d043a002c0098035000627dc0184009800e0dec1c38019006e000418e800d008a01040048131004a1e2c01f400d817e289400886c880130064022800d0081001e00384b9096e08bc1118023006e017c04640078072001c1d08001011200a4512805710220162003c039000a) (ReplayFast.packedGroup 0 0x218039000e006401b800500660004231842d083e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16329 : (runProg 6 (evenMask 217) (s16329,get4 s16329 0) p16329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h16 h21 h22 h38 h46 h52 h55 h70 h80 h85 h100 h108 h110 h116 h119 h128 h134
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u134 := posOk (f:=f) (i:=134) ((endpointIff z 5 (by decide)).mpr h134)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u57 := Z2912
  have u121 := Z2913
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u162 := (R Z3641 u204 204)
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3415 u197 197)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3491 u197 197)
  have u149 := (R Z3517 u193 193)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s16329 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6462 u104 104),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1329,(R u116 Z2580 116),Z4200⟩,⟨⟨(R u65 Z441 65),(R Z7045 u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1512,(R u121 Z2940 121),Z4540⟩,⟨⟨(R u16 Z726 16),(R (R Z7522 u98 98) u99 99),(R u16 Z726 16),(R u16 Z726 16)⟩,(R (R Z1788 u36 36) u163 163),(R u55 Z3220 55),Z4905⟩,⟨(R u116 Z1028 116),(R u108 (R u100 Z2263 100) 108),Z3835,Z5594⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z6569 u99 99) u104 104),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u91 Z1381 91),(R u116 Z2686 116),Z4288⟩,⟨⟨Z506,(R (R Z7136 u98 98) u128 128),Z506,Z506⟩,Z1540,(R u121 Z2976 121),Z4652⟩,⟨⟨(R u16 Z778 16),(R Z7662 u104 104),(R u16 Z778 16),(R u16 Z778 16)⟩,(R u37 Z1959 37),Z3275,Z5120⟩,⟨(R u55 (R u21 Z1152 21) 55),(R u110 (R u101 Z2311 101) 110),(R Z3980 u8 8),Z5737⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6737 u68 68),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u27 Z1399 27),Z2788,(R Z4368 u22 22)⟩,⟨⟨(R u16 Z577 16),(R Z7230 u104 104),(R u16 Z577 16),(R u16 Z577 16)⟩,(R u27 Z1564 27),(R Z3074 u52 52),Z4728⟩,⟨⟨Z885,(R (R (R Z7733 u98 98) u99 99) u104 104),Z885,Z885⟩,(R u57 Z2070 57),Z3410,Z5179⟩,⟨(R (R (R Z1224 u8 8) u22 22) u152 152),Z2388,(R Z4044 u8 8),(R (R Z5998 u68 68) u104 104)⟩⟩,⟨⟨⟨Z335,(R (R Z6831 u68 68) u104 104),Z335,Z335⟩,(R u21 Z1456 21),(R (R u55 (R Z2830 u53 53) 55) u183 183),Z4456⟩,⟨⟨Z670,(R Z7312 u104 104),Z670,Z670⟩,(R u16 Z1626 16),Z3155,(R (R Z4802 u8 8) u22 22)⟩,⟨Z936,(R u110 (R u108 Z2156 108) 110),Z3619,(R Z5436 u22 22)⟩,⟨Z1247,(R u16 Z2455 16),Z4136,(R Z6202 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u129 129),(R Z6492 u128 128),(R (R (R u1 Z18 1) u5 5) u129 129),(R (R (R u1 Z18 1) u5 5) u129 129)⟩,Z1347,(R u55 Z2606 55),Z4224⟩,⟨⟨Z471,(R Z7060 u104 104),Z471,Z471⟩,(R (R Z1524 u22 22) u158 158),(R u57 Z2947 57),Z4596⟩,⟨⟨(R u16 Z733 16),(R (R Z7531 u99 99) u104 104),(R u16 Z733 16),(R u16 Z733 16)⟩,(R u101 Z1890 101),(R Z3260 u128 128),Z4918⟩,⟨Z1132,(R u108 Z2268 108),Z3858,Z5607⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z6589 u99 99),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u91 Z1385 91),(R u116 (R u100 Z2690 100) 116),Z4304⟩,⟨⟨Z510,(R (R Z7144 u99 99) u128 128),Z510,Z510⟩,Z1544,(R u121 Z2981 121),Z4672⟩,⟨⟨(R u16 Z793 16),(R Z7686 u128 128),(R u16 Z793 16),(R u16 Z793 16)⟩,(R u37 Z1969 37),Z3279,Z5140⟩,⟨(R u55 (R u21 Z1164 21) 55),(R u101 Z2322 101),(R Z3996 u8 8),Z5750⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u132 132),(R (R Z6747 u68 68) u128 128),(R (R Z162 u8 8) u132 132),(R (R Z162 u8 8) u132 132)⟩,(R u27 Z1403 27),Z2800,Z4392⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z7245,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,(R u91 Z1580 91),Z3105,(R Z4750 u8 8)⟩,⟨⟨(R (R Z908 u22 22) u146 146),(R (R Z7745 u98 98) u104 104),(R (R Z908 u22 22) u146 146),(R (R Z908 u22 22) u146 146)⟩,Z2117,Z3563,(R Z5215 u22 22)⟩,⟨Z1231,Z2401,(R Z4064 u22 22),(R (R Z6026 u68 68) u128 128)⟩⟩,⟨⟨⟨Z352,(R (R Z6843 u68 68) u98 98),Z352,Z352⟩,(R u21 Z1467 21),(R u55 Z2863 55),Z4472⟩,⟨⟨(R u16 Z674 16),(R Z7343 u98 98),(R u16 Z674 16),(R u16 Z674 16)⟩,(R (R Z1655 u80 80) u128 128),(R Z3181 u46 46),(R Z4831 u8 8)⟩,⟨(R u91 Z967 91),(R u108 Z2197 108),Z3712,(R Z5451 u22 22)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2547,Z4154,(R Z6258 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6501 u104 104),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1355,(R u116 Z2675 116),Z4248⟩,⟨⟨(R Z480 u138 138),(R Z7094 u128 128),(R Z480 u138 138),(R Z480 u138 138)⟩,Z1530,(R u57 Z2951 57),Z4616⟩,⟨⟨Z765,(R (R Z7545 u104 104) u128 128),Z765,Z765⟩,(R u101 Z1896 101),Z3267,Z5070⟩,⟨(R (R Z1142 u70 70) u85 85),(R u37 Z2287 37),Z3875,Z5660⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6600 u99 99) u128 128),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 Z1390 91),(R u116 Z2695 116),(R Z4324 u22 22)⟩,⟨⟨(R u27 Z528 27),(R Z7171 u128 128),(R u27 Z528 27),(R u27 Z528 27)⟩,Z1548,(R u57 (R u27 Z3012 27) 57),Z4692⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u144 144),(R (R Z7696 u98 98) u128 128),(R (R u16 (R Z801 u8 8) 16) u144 144),(R (R u16 (R Z801 u8 8) 16) u144 144)⟩,(R u37 Z1973 37),Z3283,Z5147⟩,⟨Z1182,(R u110 Z2374 110),(R Z4016 u8 8),Z5870⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u36 36) u132 132),(R (R Z6778 u68 68) u128 128),(R (R (R Z167 u8 8) u36 36) u132 132),(R (R (R Z167 u8 8) u36 36) u132 132)⟩,(R u91 Z1423 91),Z2804,Z4412⟩,⟨⟨(R (R Z639 u5 5) u141 141),(R (R Z7257 u99 99) u104 104),(R (R Z639 u5 5) u141 141),(R (R Z639 u5 5) u141 141)⟩,(R u91 Z1591 91),(R u57 Z3124 57),(R Z4754 u8 8)⟩,⟨⟨Z927,(R (R Z7773 u99 99) u104 104),Z927,Z927⟩,(R (R Z2139 u44 44) u46 46),Z3569,Z5265⟩,⟨Z1239,Z2418,Z4108,(R Z6130 u98 98)⟩⟩,⟨⟨⟨(R (R (R (R Z405 u68 68) u70 70) u80 80) u104 104),(R (R Z6853 u68 68) u99 99),(R (R (R (R Z405 u68 68) u70 70) u80 80) u104 104),(R (R (R (R Z405 u68 68) u70 70) u80 80) u104 104)⟩,Z1496,Z2873,Z4504⟩,⟨⟨(R u16 (R u6 Z685 6) 16),(R (R Z7362 u99 99) u104 104),(R u16 (R u6 Z685 6) 16),(R u16 (R u6 Z685 6) 16)⟩,(R u37 (R u1 Z1666 1) 37),(R u110 Z3194 110),(R Z4856 u8 8)⟩,⟨Z992,(R u108 Z2253 108),Z3718,(R Z5481 u22 22)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2560,Z4172,(R Z6364 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6539 u98 98) u104 104),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z1377 27),(R u116 (R u100 Z2681 100) 116),Z4264⟩,⟨⟨Z497,(R Z7118 u98 98),Z497,Z497⟩,Z1535,(R u57 Z2955 57),Z4636⟩,⟨⟨(R Z772 u80 80),(R (R Z7644 u98 98) u104 104),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u101 Z1903 101),Z3271,(R Z5093 u22 22)⟩,⟨(R (R Z1146 u70 70) u85 85),(R u37 Z2296 37),Z3880,Z5724⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6618 u104 104),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u27 Z1395 27),Z2764,(R Z4348 u22 22)⟩,⟨⟨Z565,(R Z7205 u98 98),Z565,Z565⟩,Z1552,(R u121 (R u91 Z3038 91) 121),Z4712⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z7707 u104 104),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),Z3341,Z5168⟩,⟨Z1201,(R u110 Z2379 110),(R Z4028 u8 8),(R Z5986 u68 68)⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),(R (R Z6805 u68 68) u128 128),(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,(R u91 Z1427 91),(R u55 Z2815 55),Z4428⟩,⟨⟨Z665,(R (R Z7271 u104 104) u128 128),Z665,Z665⟩,Z1606,(R u121 Z3142 121),(R Z4765 u8 8)⟩,⟨⟨Z932,(R Z7809 u104 104),Z932,Z932⟩,(R u110 (R u108 Z2144 108) 110),Z3575,Z5329⟩,⟨Z1243,Z2432,Z4124,(R Z6166 u128 128)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R (R Z6862 u68 68) u104 104) u128 128),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1501,(R u57 Z2926 57),Z4524⟩,⟨⟨(R u110 Z707 110),(R (R Z7376 u104 104) u128 128),(R u110 Z707 110),(R u110 Z707 110)⟩,(R (R (R Z1734 u36 36) u38 38) u162 162),(R u110 Z3204 110),(R Z4887 u8 8)⟩,⟨(R Z1013 u52 52),(R u108 (R u100 Z2258 100) 108),Z3782,(R Z5493 u22 22)⟩,⟨Z1307,(R Z2565 u52 52),Z4184,(R Z6371 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6474,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1330,(R u116 Z2582 116),Z4204⟩,⟨⟨(R u65 Z450 65),Z7050,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1513,(R u121 Z2941 121),Z4544⟩,⟨⟨(R u16 Z727 16),(R (R Z7523 u98 98) u104 104),(R u16 Z727 16),(R u16 Z727 16)⟩,(R u37 Z1879 37),Z3234,Z4907⟩,⟨(R (R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53) u149 149),(R u108 Z2265 108),Z3839,Z5601⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z6570 u99 99) u104 104),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 Z1382 91),(R u116 (R u100 Z2687 100) 116),Z4292⟩,⟨⟨Z507,(R (R Z7137 u99 99) u104 104),Z507,Z507⟩,Z1541,(R u121 Z2977 121),Z4660⟩,⟨⟨(R u16 Z781 16),(R Z7664 u104 104),(R u16 Z781 16),(R u16 Z781 16)⟩,(R u37 Z1960 37),Z3276,Z5123⟩,⟨(R u55 Z1158 55),(R u101 Z2313 101),(R Z3984 u8 8),Z5747⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z6740 u68 68) u104 104),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u27 Z1400 27),Z2790,Z4372⟩,⟨⟨Z579,(R Z7237 u128 128),Z579,Z579⟩,(R u27 Z1565 27),(R (R Z3076 u44 44) u52 52),Z4732⟩,⟨⟨Z887,(R (R Z7738 u98 98) u99 99),Z887,Z887⟩,(R u57 Z2074 57),Z3508,Z5180⟩,⟨(R (R (R Z1225 u8 8) u22 22) u152 152),Z2389,(R Z4048 u8 8),(R (R Z5999 u68 68) u104 104)⟩⟩,⟨⟨⟨Z347,(R Z6836 u68 68),Z347,Z347⟩,Z1457,Z2859,Z4460⟩,⟨⟨Z671,(R Z7333 u98 98),Z671,Z671⟩,Z1628,Z3158,(R (R Z4806 u8 8) u22 22)⟩,⟨(R u27 Z941 27),(R u110 Z2162 110),Z3620,(R Z5440 u22 22)⟩,⟨Z1249,(R u110 (R u108 Z2462 108) 110),Z4140,(R Z6203 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6493 u98 98),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1350,(R u55 Z2613 55),Z4228⟩,⟨⟨Z472,(R Z7085 u98 98),Z472,Z472⟩,(R (R Z1525 u22 22) u158 158),(R u57 Z2948 57),Z4600⟩,⟨⟨Z739,(R Z7536 u99 99),Z739,Z739⟩,(R u101 Z1891 101),(R (R Z3262 u119 119) u128 128),(R Z4959 u22 22)⟩,⟨Z1134,(R u108 (R u100 Z2269 100) 108),Z3859,Z5649⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z6590 u99 99),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u91 Z1387 91),(R u116 Z2691 116),Z4308⟩,⟨⟨Z511,(R Z7147 u104 104),Z511,Z511⟩,Z1545,(R u121 Z2982 121),Z4680⟩,⟨⟨(R u16 Z796 16),(R (R Z7688 u98 98) u99 99),(R u16 Z796 16),(R u16 Z796 16)⟩,(R u55 (R u37 Z1970 37) 55),Z3280,Z5141⟩,⟨(R u55 Z1167 55),(R u110 Z2367 110),(R Z4000 u8 8),Z5751⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u36 36) u132 132),(R (R Z6756 u68 68) u104 104),(R (R (R Z163 u8 8) u36 36) u132 132),(R (R (R Z163 u8 8) u36 36) u132 132)⟩,(R u27 Z1404 27),Z2801,Z4396⟩,⟨⟨Z618,(R (R Z7249 u98 98) u104 104),Z618,Z618⟩,(R u91 Z1584 91),(R u57 Z3106 57),(R Z4751 u8 8)⟩,⟨⟨Z914,(R (R (R Z7747 u98 98) u104 104) u128 128),Z914,Z914⟩,Z2126,Z3564,(R Z5221 u22 22)⟩,⟨Z1232,(R Z2406 u175 175),Z4072,(R (R Z6028 u68 68) u128 128)⟩⟩,⟨⟨⟨(R (R (R (R Z401 u68 68) u70 70) u80 80) u104 104),(R (R Z6845 u68 68) u98 98),(R (R (R (R Z401 u68 68) u70 70) u80 80) u104 104),(R (R (R (R Z401 u68 68) u70 70) u80 80) u104 104)⟩,Z1470,(R u55 Z2867 55),Z4480⟩,⟨⟨(R u6 Z679 6),(R Z7345 u104 104),(R u6 Z679 6),(R u6 Z679 6)⟩,(R (R Z1656 u80 80) u128 128),(R Z3183 u46 46),(R Z4842 u8 8)⟩,⟨(R u91 Z980 91),(R Z2222 u99 99),Z3713,(R Z5457 u22 22)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z2548,Z4156,(R Z6262 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6503 u104 104),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1356,(R u116 Z2678 116),Z4252⟩,⟨⟨(R Z484 u138 138),(R Z7108 u98 98),(R Z484 u138 138),(R Z484 u138 138)⟩,Z1532,(R u57 Z2952 57),Z4620⟩,⟨⟨Z768,(R Z7565 u128 128),Z768,Z768⟩,(R u101 Z1898 101),Z3268,(R Z5073 u22 22)⟩,⟨(R Z1143 u85 85),(R u37 Z2290 37),Z3876,Z5662⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6610 u104 104),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z1391 91),(R u101 Z2732 101),(R Z4328 u22 22)⟩,⟨⟨(R u27 Z531 27),(R Z7178 u98 98),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1549,(R u57 (R u27 Z3014 27) 57),Z4700⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u144 144),(R (R Z7697 u99 99) u104 104),(R (R u16 (R Z803 u8 8) 16) u144 144),(R (R u16 (R Z803 u8 8) 16) u144 144)⟩,(R u55 (R u37 Z1974 37) 55),Z3284,Z5158⟩,⟨(R (R Z1196 u85 85) u119 119),(R u110 Z2376 110),(R Z4020 u8 8),Z5871⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z6796 u68 68) u98 98),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R u91 Z1424 91),Z2805,Z4416⟩,⟨⟨(R (R Z640 u5 5) u141 141),(R Z7262 u99 99),(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,(R u91 Z1592 91),(R u121 Z3132 121),(R Z4755 u8 8)⟩,⟨⟨Z929,(R (R (R Z7775 u99 99) u104 104) u128 128),Z929,Z929⟩,(R (R Z2140 u44 44) u46 46),Z3570,Z5267⟩,⟨Z1240,Z2427,Z4112,(R Z6138 u104 104)⟩⟩,⟨⟨⟨Z406,(R (R (R Z6855 u68 68) u99 99) u128 128),Z406,Z406⟩,(R Z1498 u85 85),(R u116 Z2898 116),Z4508⟩,⟨⟨(R u6 Z688 6),(R Z7367 u99 99),(R u6 Z688 6),(R u6 Z688 6)⟩,(R u37 (R u1 Z1672 1) 37),(R u110 Z3201 110),(R Z4858 u8 8)⟩,⟨Z1001,(R u108 (R u100 Z2254 100) 108),Z3763,(R Z5487 u22 22)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z2561,Z4176,(R Z6368 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6540 u98 98) u104 104),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z1378 91),(R u116 Z2682 116),Z4268⟩,⟨⟨Z499,(R Z7119 u99 99),Z499,Z499⟩,Z1537,(R u57 Z2956 57),Z4640⟩,⟨⟨(R Z773 u80 80),(R (R Z7651 u98 98) u128 128),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u101 Z1904 101),Z3272,(R Z5095 u22 22)⟩,⟨(R Z1147 u70 70),(R u110 (R u101 Z2304 101) 110),Z3881,Z5725⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6619 u104 104),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u27 Z1396 27),(R (R (R (R Z2776 u22 22) u38 38) u53 53) u182 182),(R Z4356 u22 22)⟩,⟨⟨(R u16 Z566 16),(R Z7207 u104 104),(R u16 Z566 16),(R u16 Z566 16)⟩,(R u27 Z1554 27),(R u121 (R u91 Z3040 91) 121),Z4716⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z7709 u104 104),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R (R (R Z2035 u8 8) u38 38) u168 168),Z3401,Z5169⟩,⟨Z1206,(R u110 Z2380 110),(R Z4032 u8 8),(R (R Z5990 u68 68) u98 98)⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),(R (R Z6821 u68 68) u104 104),(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,Z1447,(R u55 Z2824 55),Z4436⟩,⟨⟨Z666,Z7284,Z666,Z666⟩,(R u16 Z1620 16),(R u121 Z3143 121),(R (R Z4769 u8 8) u22 22)⟩,⟨⟨Z933,(R (R Z7811 u104 104) u128 128),Z933,Z933⟩,(R u108 Z2147 108),Z3579,Z5366⟩,⟨Z1244,Z2435,Z4126,(R Z6194 u98 98)⟩⟩,⟨⟨⟨(R u1 Z424 1),(R Z6875 u68 68),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1503,(R u57 Z2929 57),Z4528⟩,⟨⟨(R u110 Z716 110),(R Z7502 u98 98),(R u110 Z716 110),(R u110 Z716 110)⟩,(R (R (R Z1735 u36 36) u38 38) u162 162),(R Z3206 u128 128),(R Z4888 u8 8)⟩,⟨(R Z1014 u52 52),(R u108 (R u100 Z2260 100) 108),Z3783,(R Z5504 u22 22)⟩,⟨Z1318,(R Z2567 u52 52),Z4188,Z6450⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z6482,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1331,(R Z2592 u98 98),Z4212⟩,⟨⟨Z459,(R Z7052 u128 128),Z459,Z459⟩,Z1519,(R u121 Z2945 121),Z4548⟩,⟨⟨(R u16 Z728 16),(R Z7528 u98 98),(R u16 Z728 16),(R u16 Z728 16)⟩,(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53) u165 165),(R (R Z3258 u119 119) u128 128),Z4908⟩,⟨(R (R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53) u149 149),(R u108 (R u100 Z2266 100) 108),Z3840,Z5604⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6571 u99 99) u104 104),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u91 Z1383 91),(R u116 Z2688 116),Z4296⟩,⟨⟨Z508,(R Z7140 u99 99),Z508,Z508⟩,Z1542,(R u121 Z2978 121),Z4664⟩,⟨⟨(R u16 Z783 16),(R (R Z7666 u104 104) u128 128),(R u16 Z783 16),(R u16 Z783 16)⟩,(R u55 (R u37 Z1961 37) 55),Z3277,Z5124⟩,⟨(R u55 (R u21 Z1161 21) 55),(R u101 Z2316 101),(R Z3988 u8 8),Z5748⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6743 u68 68),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u27 Z1401 27),Z2794,Z4376⟩,⟨⟨(R u16 Z582 16),(R Z7238 u98 98),(R u16 Z582 16),(R u16 Z582 16)⟩,(R u27 Z1566 27),(R u116 (R u108 Z3092 108) 116),(R Z4733 u8 8)⟩,⟨⟨Z898,(R (R (R Z7740 u98 98) u99 99) u128 128),Z898,Z898⟩,(R u57 Z2080 57),Z3509,Z5191⟩,⟨Z1229,Z2392,Z4052,(R (R Z6000 u68 68) u104 104)⟩⟩,⟨⟨⟨Z348,(R (R Z6838 u68 68) u128 128),Z348,Z348⟩,(R u21 Z1461 21),(R u55 Z2861 55),Z4464⟩,⟨⟨(R u16 Z672 16),(R Z7335 u104 104),(R u16 Z672 16),(R u16 Z672 16)⟩,Z1643,Z3160,(R (R Z4812 u8 8) u22 22)⟩,⟨(R u27 Z945 27),Z2170,Z3707,(R Z5443 u22 22)⟩,⟨Z1252,(R u57 Z2490 57),Z4144,(R Z6204 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6494 u98 98),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1352,(R (R Z2646 u99 99) u119 119),Z4240⟩,⟨⟨Z475,(R Z7087 u104 104),Z475,Z475⟩,(R (R Z1526 u22 22) u158 158),(R u57 Z2949 57),Z4608⟩,⟨⟨Z761,(R Z7541 u104 104),Z761,Z761⟩,(R u101 Z1892 101),Z3265,Z5005⟩,⟨Z1136,(R u108 Z2272 108),Z3861,Z5656⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z6591 u99 99),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u91 Z1388 91),(R u116 (R u100 Z2692 100) 116),Z4312⟩,⟨⟨(R u27 Z518 27),(R Z7149 u104 104),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1546,Z2998,Z4684⟩,⟨⟨(R (R u16 (R Z798 u8 8) 16) u144 144),(R (R Z7689 u98 98) u104 104),(R (R u16 (R Z798 u8 8) 16) u144 144),(R (R u16 (R Z798 u8 8) 16) u144 144)⟩,(R u37 Z1971 37),Z3281,Z5142⟩,⟨(R u55 Z1168 55),(R u110 Z2368 110),(R Z4004 u8 8),Z5752⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u36 36) u132 132),(R (R Z6763 u68 68) u128 128),(R (R (R Z164 u8 8) u36 36) u132 132),(R (R (R Z164 u8 8) u36 36) u132 132)⟩,(R u91 Z1421 91),Z2802,Z4404⟩,⟨⟨Z621,(R Z7254 u98 98),Z621,Z621⟩,(R u91 Z1585 91),(R u57 Z3111 57),(R Z4752 u8 8)⟩,⟨⟨Z918,(R (R Z7767 u98 98) u128 128),Z918,Z918⟩,Z2137,Z3566,Z5236⟩,⟨Z1235,Z2414,Z4080,Z6106⟩⟩,⟨⟨⟨(R (R (R Z402 u68 68) u70 70) u104 104),(R (R (R Z6847 u68 68) u98 98) u128 128),(R (R (R Z402 u68 68) u70 70) u104 104),(R (R (R Z402 u68 68) u70 70) u104 104)⟩,Z1483,(R u55 Z2868 55),Z4488⟩,⟨⟨(R u16 (R u6 Z682 6) 16),Z7350,(R u16 (R u6 Z682 6) 16),(R u16 (R u6 Z682 6) 16)⟩,(R (R Z1657 u80 80) u128 128),(R u110 Z3192 110),(R Z4852 u8 8)⟩,⟨Z985,(R u108 Z2250 108),Z3715,(R Z5460 u22 22)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z2551,Z4160,(R Z6263 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6534 u98 98) u99 99),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1357,(R u116 (R u100 Z2679 100) 116),(R Z4256 u22 22)⟩,⟨⟨(R Z485 u138 138),(R Z7110 u104 104),(R Z485 u138 138),(R Z485 u138 138)⟩,Z1533,(R u57 Z2953 57),Z4624⟩,⟨⟨Z770,(R Z7633 u98 98),Z770,Z770⟩,(R u101 Z1899 101),Z3269,Z5080⟩,⟨(R (R Z1144 u70 70) u85 85),(R u37 Z2291 37),Z3877,Z5704⟩⟩,⟨⟨⟨Z88,(R Z6612 u104 104),Z88,Z88⟩,(R u91 Z1393 91),(R u101 Z2734 101),(R Z4336 u22 22)⟩,⟨⟨(R u91 Z544 91),(R Z7180 u104 104),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1550,(R u57 (R u27 Z3015 27) 57),Z4704⟩,⟨⟨Z830,(R Z7702 u99 99),Z830,Z830⟩,(R u101 Z1999 101),Z3337,Z5162⟩,⟨(R (R Z1197 u85 85) u119 119),(R u110 Z2377 110),(R Z4022 u8 8),Z5872⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z6798 u68 68) u104 104),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R u91 Z1425 91),(R u55 Z2811 55),Z4420⟩,⟨⟨(R (R Z642 u5 5) u141 141),(R Z7267 u104 104),(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,(R u91 Z1597 91),(R u121 Z3136 121),(R Z4757 u8 8)⟩,⟨⟨Z930,(R (R Z7790 u99 99) u128 128),Z930,Z930⟩,(R Z2141 u44 44),Z3572,(R Z5313 u22 22)⟩,⟨Z1241,Z2429,Z4116,(R Z6140 u104 104)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z6858 u68 68) u104 104),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1499 u85 85),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4512⟩,⟨⟨Z703,(R Z7372 u104 104),Z703,Z703⟩,(R u101 (R u65 Z1703 65) 101),Z3202,(R Z4885 u8 8)⟩,⟨Z1003,(R u108 Z2255 108),Z3776,(R Z5488 u22 22)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z2562 u52 52),Z4178,(R Z6369 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z6566 u98 98) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u91 Z1379 91),(R u116 Z2684 116),Z4272⟩,⟨⟨Z501,(R Z7120 u104 104),Z501,Z501⟩,Z1538,(R u121 Z2973 121),Z4644⟩,⟨⟨(R Z774 u80 80),(R (R Z7652 u99 99) u104 104),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u110 (R u101 Z1939 101) 110),Z3273,(R Z5099 u22 22)⟩,⟨Z1148,(R u110 (R u101 Z2307 101) 110),(R Z3976 u8 8),Z5732⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6626 u104 104) u128 128),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u27 Z1397 27),(R (R (R (R Z2777 u22 22) u38 38) u53 53) u182 182),(R Z4360 u22 22)⟩,⟨⟨(R u16 Z570 16),Z7210,(R u16 Z570 16),(R u16 Z570 16)⟩,(R u27 Z1559 27),(R u121 (R u91 Z3041 91) 121),Z4720⟩,⟨⟨(R u65 Z859 65),Z7724,(R u65 Z859 65),(R u65 Z859 65)⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),Z3403,Z5171⟩,⟨Z1210,(R u110 Z2381 110),(R Z4036 u8 8),(R (R Z5994 u68 68) u99 99)⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u135 135),(R (R Z6828 u68 68) u128 128),(R (R Z326 u5 5) u135 135),(R (R Z326 u5 5) u135 135)⟩,(R u21 Z1449 21),(R (R u55 (R Z2827 u53 53) 55) u183 183),Z4444⟩,⟨⟨Z668,(R Z7291 u128 128),Z668,Z668⟩,Z1621,(R u121 Z3144 121),(R Z4772 u8 8)⟩,⟨⟨Z934,(R (R Z7816 u104 104) u128 128),Z934,Z934⟩,(R u110 Z2150 110),Z3589,(R Z5424 u22 22)⟩,⟨Z1245,(R u16 Z2444 16),Z4128,(R Z6196 u98 98)⟩⟩,⟨⟨⟨Z429,(R (R Z6877 u68 68) u128 128),Z429,Z429⟩,Z1506,(R u121 Z2930 121),Z4532⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R Z7504 u104 104),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,(R (R Z1737 u38 38) u162 162),Z3211,(R Z4900 u8 8)⟩,⟨(R u116 Z1019 116),(R u108 Z2261 108),Z3830,(R Z5505 u22 22)⟩,⟨Z1319,(R u116 Z2568 116),Z4192,(R Z6454 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6490 u128 128),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1344,Z2594,Z4220⟩,⟨⟨Z463,(R Z7059 u99 99),Z463,Z463⟩,(R (R Z1521 u22 22) u158 158),Z2946,Z4552⟩,⟨⟨(R u16 Z729 16),(R (R Z7530 u98 98) u128 128),(R u16 Z729 16),(R u16 Z729 16)⟩,(R u101 Z1889 101),(R (R Z3259 u119 119) u128 128),Z4910⟩,⟨(R (R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53) u149 149),(R u108 (R u100 Z2267 100) 108),Z3841,Z5605⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6582 u99 99),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 Z1384 91),(R u116 (R u100 Z2689 100) 116),Z4300⟩,⟨⟨Z509,(R Z7142 u99 99),Z509,Z509⟩,Z1543,(R u121 Z2979 121),Z4668⟩,⟨⟨(R u16 Z784 16),(R Z7681 u128 128),(R u16 Z784 16),(R u16 Z784 16)⟩,(R u37 Z1962 37),Z3278,Z5139⟩,⟨(R u55 (R u21 Z1163 21) 55),(R u101 Z2317 101),(R (R Z3992 u8 8) u22 22),Z5749⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6745 u68 68),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u27 Z1402 27),Z2797,Z4380⟩,⟨⟨(R u108 Z607 108),(R Z7240 u104 104),(R u108 Z607 108),(R u108 Z607 108)⟩,(R u27 Z1570 27),(R u116 (R u108 Z3098 108) 116),(R Z4747 u8 8)⟩,⟨⟨(R (R Z904 u22 22) u146 146),(R (R Z7743 u98 98) u104 104),(R (R Z904 u22 22) u146 146),(R (R Z904 u22 22) u146 146)⟩,Z2112,Z3512,(R Z5214 u22 22)⟩,⟨Z1230,Z2394,Z4060,(R Z6018 u68 68)⟩⟩,⟨⟨⟨Z349,(R (R (R Z6840 u68 68) u98 98) u104 104),Z349,Z349⟩,Z1463,(R u55 Z2862 55),Z4468⟩,⟨⟨(R u16 (R u6 Z673 6) 16),(R Z7342 u128 128),(R u16 (R u6 Z673 6) 16),(R u16 (R u6 Z673 6) 16)⟩,(R Z1654 u128 128),Z3173,(R Z4822 u8 8)⟩,⟨(R u27 Z954 27),(R Z2193 u44 44),Z3708,(R Z5447 u22 22)⟩,⟨Z1253,Z2541,Z4148,(R Z6254 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6498 u99 99),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1354,(R u116 Z2674 116),Z4244⟩,⟨⟨Z478,Z7090,Z478,Z478⟩,Z1528,(R u57 Z2950 57),Z4612⟩,⟨⟨Z764,(R Z7543 u104 104),Z764,Z764⟩,(R u101 Z1894 101),Z3266,Z5011⟩,⟨Z1139,Z2276,Z3862,Z5659⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6598 u99 99) u128 128),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u91 Z1389 91),(R u116 (R u100 Z2693 100) 116),(R Z4320 u22 22)⟩,⟨⟨(R u27 Z522 27),(R (R Z7151 u104 104) u128 128),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1547,(R u57 (R u27 Z3003 27) 57),Z4688⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u144 144),(R Z7694 u98 98),(R (R u16 (R Z799 u8 8) 16) u144 144),(R (R u16 (R Z799 u8 8) 16) u144 144)⟩,(R u55 (R u37 Z1972 37) 55),Z3282,Z5145⟩,⟨Z1180,(R u110 Z2371 110),(R Z4008 u8 8),Z5869⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u36 36) u132 132),(R (R Z6771 u68 68) u104 104),(R (R (R Z166 u8 8) u36 36) u132 132),(R (R (R Z166 u8 8) u36 36) u132 132)⟩,(R u91 Z1422 91),Z2803,Z4408⟩,⟨⟨Z637,(R (R Z7256 u98 98) u128 128),Z637,Z637⟩,(R u91 Z1586 91),(R u57 Z3112 57),(R (R Z4753 u8 8) u22 22)⟩,⟨⟨Z920,(R (R Z7771 u99 99) u104 104),Z920,Z920⟩,(R (R Z2138 u44 44) u46 46),Z3568,Z5261⟩,⟨Z1236,Z2415,Z4088,Z6116⟩⟩,⟨⟨⟨(R (R (R Z403 u70 70) u80 80) u104 104),(R (R (R Z6848 u68 68) u99 99) u104 104),(R (R (R Z403 u70 70) u80 80) u104 104),(R (R (R Z403 u70 70) u80 80) u104 104)⟩,(R Z1495 u85 85),(R u55 Z2869 55),Z4500⟩,⟨⟨(R u16 Z683 16),(R (R Z7354 u98 98) u104 104),(R u16 Z683 16),(R u16 Z683 16)⟩,(R (R Z1658 u80 80) u128 128),Z3193,(R Z4855 u8 8)⟩,⟨Z989,(R u108 Z2252 108),Z3716,(R Z5463 u22 22)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z2558,Z4164,(R Z6362 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z6538 u98 98) u104 104),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1358,(R u116 Z2680 116),Z4260⟩,⟨⟨Z488,(R Z7117 u128 128),Z488,Z488⟩,Z1534,(R u57 Z2954 57),Z4628⟩,⟨⟨(R Z771 u80 80),(R (R Z7643 u98 98) u99 99),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u101 Z1901 101),Z3270,(R Z5088 u22 22)⟩,⟨(R (R Z1145 u70 70) u85 85),(R u37 Z2294 37),Z3879,Z5718⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6617 u104 104),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1394,Z2753,(R Z4344 u22 22)⟩,⟨⟨(R u91 Z557 91),Z7204,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1551,(R u121 (R u91 Z3029 91) 121),Z4708⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z7704 u99 99) u128 128),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),Z3339,Z5165⟩,⟨(R (R Z1198 u85 85) u119 119),(R u110 Z2378 110),(R Z4024 u8 8),(R Z5966 u68 68)⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),(R Z6801 u68 68),(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,(R u91 Z1426 91),(R u55 Z2813 55),Z4424⟩,⟨⟨(R (R Z643 u5 5) u141 141),(R Z7269 u104 104),(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,(R u91 Z1598 91),(R u121 Z3138 121),(R Z4759 u8 8)⟩,⟨⟨Z931,(R (R Z7795 u99 99) u128 128),Z931,Z931⟩,(R (R Z2143 u44 44) u46 46),Z3574,(R Z5320 u22 22)⟩,⟨Z1242,Z2430,Z4120,Z6158⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z6860 u68 68) u104 104),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1500,(R u57 Z2917 57),Z4520⟩,⟨⟨(R u110 Z704 110),(R Z7374 u104 104),(R u110 Z704 110),(R u110 Z704 110)⟩,(R u101 (R u65 Z1704 65) 101),(R u110 Z3203 110),(R Z4886 u8 8)⟩,⟨(R Z1011 u52 52),(R u108 (R u100 Z2257 100) 108),Z3780,(R Z5491 u22 22)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z2563 u52 52),Z4180,(R Z6370 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z6568 u98 98) u128 128),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u91 Z1380 91),(R u116 (R u100 Z2685 100) 116),Z4280⟩,⟨⟨Z504,(R (R Z7129 u98 98) u104 104),Z504,Z504⟩,Z1539,(R u121 Z2974 121),Z4648⟩,⟨⟨(R Z775 u80 80),(R (R Z7659 u99 99) u128 128),(R Z775 u80 80),(R Z775 u80 80)⟩,Z1958,Z3274,Z5116⟩,⟨(R u21 Z1151 21),(R u110 (R u101 Z2310 101) 110),(R Z3978 u8 8),Z5735⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6628 u104 104) u128 128),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u27 Z1398 27),Z2781,(R Z4364 u22 22)⟩,⟨⟨(R u16 Z576 16),(R Z7228 u98 98),(R u16 Z576 16),(R u16 Z576 16)⟩,(R u27 Z1560 27),Z3052,Z4724⟩,⟨⟨Z883,(R Z7731 u128 128),Z883,Z883⟩,(R u57 Z2067 57),Z3408,Z5175⟩,⟨(R (R Z1223 u22 22) u152 152),Z2382,(R Z4040 u8 8),(R (R Z5997 u68 68) u104 104)⟩⟩,⟨⟨⟨Z334,(R (R Z6830 u68 68) u99 99),Z334,Z334⟩,(R u21 Z1455 21),(R (R u55 (R Z2829 u53 53) 55) u183 183),Z4448⟩,⟨⟨Z669,(R Z7310 u98 98),Z669,Z669⟩,(R u16 Z1622 16),(R u121 Z3150 121),(R (R Z4800 u8 8) u22 22)⟩,⟨⟨Z935,(R Z7847 u128 128),Z935,Z935⟩,(R u110 (R u108 Z2155 108) 110),Z3593,(R Z5427 u22 22)⟩,⟨Z1246,(R u16 Z2445 16),Z4134,(R Z6201 u104 104)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z6882 u68 68) u128 128),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1507,(R u121 Z2931 121),Z4536⟩,⟨⟨Z724,(R Z7512 u98 98),Z724,Z724⟩,(R (R Z1787 u36 36) u163 163),(R u55 Z3219 55),(R Z4902 u8 8)⟩,⟨Z1026,(R u108 Z2262 108),Z3833,Z5535⟩,⟨Z1324,(R u116 Z2578 116),Z4198,(R Z6456 u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16329 ok16329)
