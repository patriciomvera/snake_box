import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s23957 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131954818351128) (lf 57349) (lf 57349)) (node (lf 1532083) (lf 9298167921729048674362) (lf 1532083) (lf 1532083)) (node (lf 123710025195679) (lf 8707800028486463782924) (lf 123710025195679) (lf 123710025195679)) (lf 8523849825)) (node (node (lf 774704907278172292) (lf 131954818383900) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35738221977629) (lf 9127223304) (lf 35738221977629) (lf 35738221977629)) (node (lf 131407277777123) (lf 103365099356196) (lf 131407277777123) (lf 131407277777123)) (lf 3522871)) (node (node (lf 121508719730829) (lf 7084333443002902364200) (lf 121508719730829) (lf 121508719730829)) (node (lf 127007083520135) (lf 1071955128611618852) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104127590573) (lf 8707908146763358076998) (lf 139104127590573) (lf 139104127590573)) (lf 3383707)) (node (node (lf 11745419427) (lf 1144019870012129344) (lf 11745419427) (lf 11745419427)) (node (lf 1108007568553951430) (lf 8117306057544056471560) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16443547861) (lf 1117009265149542484))) (node (node (node (lf 1335443) (lf 9150611964845915668504) (lf 1335443) (lf 1335443)) (node (lf 1515687) (lf 1008923977697722454) (lf 1515687) (lf 1515687)) (node (lf 794719) (lf 114358739402766) (lf 794719) (lf 794719)) (lf 3211529)) (node (node (lf 1712265) (lf 9298194926834138529820) (lf 1712265) (lf 1712265)) (node (lf 139101174472861) (lf 990866692798906376) (lf 139101174472861) (lf 139101174472861)) (node (lf 66527500738601) (lf 129755660517446) (lf 66527500738601) (lf 66527500738601)) (lf 3244363)) (node (node (lf 105014032031887) (lf 9150422822457658785832) (lf 105014032031887) (lf 105014032031887)) (node (lf 1044949476249747592) (lf 1071978769118249054) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 131407411994799) (lf 94568470110236)) (node (node (lf 128104447385737) (lf 139654084264062) (lf 128104447385737) (lf 128104447385737)) (node (lf 1794139) (lf 8707800026287440527368) (lf 1794139) (lf 1794139)) (lf 1121531563521933496) (lf 6198808653873847435288))) (node (node (node (lf 1543626759) (lf 8486258964412544385052) (lf 1543626759) (lf 1543626759)) (node (lf 8120639541) (lf 1144046260975550548) (lf 8120639541) (lf 8120639541)) (node (lf 15504007331) (lf 8117306060842591354894) (lf 15504007331) (lf 15504007331)) (lf 3375385)) (node (node (lf 7895918115861830975622) (lf 8264952079822667284510) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523341855) (lf 1044933529236733964) (lf 8523341855) (lf 8523341855)) (node (lf 136905372803273) (lf 8117414153830718210074) (lf 136905372803273) (lf 136905372803273)) (lf 3277151)) (node (node (lf 1335331) (lf 1080987067146305576) (lf 1335331) (lf 1335331)) (node (lf 6375989263) (lf 8781280757807751200776) (lf 6375989263) (lf 6375989263)) (lf 132506990739664) (lf 963862688562855976)) (node (node (lf 103365704188044) (lf 131954818531374) (lf 103365704188044) (lf 103365704188044)) (node (lf 1810525) (lf 8707502790911056789516) (lf 1810525) (lf 1810525)) (lf 68727732019293) (lf 8264852997332330070040))) (node (node (node (lf 1188972293469052932) (lf 9150368772665060474908) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 4094124059) (lf 9150621013826612281444) (lf 4094124059) (lf 4094124059)) (node (lf 134706081112293) (lf 8781587005880947834894) (lf 134706081112293) (lf 134706081112293)) (lf 3178801)) (node (node (lf 8043618171440365453450) (lf 9298167906335885885470) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 13960110160) (lf 581699) (lf 581699)) (node (lf 16040943843) (lf 8191345250811324891172) (lf 16040943843) (lf 16040943843)) (lf 3162479)) (node (node (lf 95119098552453) (lf 131953073684526) (lf 95119098552453) (lf 95119098552453)) (node (lf 14698586323) (lf 122054918258696) (lf 14698586323) (lf 14698586323)) (lf 1859763) (lf 1135002772938129454)) (node (node (lf 131404458745999) (lf 1080969475765305396) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709890928797) (lf 7674584201973245181964) (lf 123709890928797) (lf 123709890928797)) (lf 1139548161054572732) (lf 6862972505321892069400)))) (node (node (node (node (lf 548871) (lf 9150539907251877609496) (lf 548871) (lf 548871)) (node (lf 93091568025198314593337380) (lf 9150548936441364922432) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 140202699612319) (lf 8707854071681992327180) (lf 140202699612319) (lf 140202699612319)) (lf 8523620417)) (node (node (lf 1216014783430647814) (lf 8486466129995403804700) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 11658900736126696767516) (lf 738665109102297096) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 128108608413863) (lf 122056797306916) (lf 128108608413863) (lf 128108608413863)) (lf 3522875)) (node (node (lf 10551960982613777399830) (lf 8486285992607378423848) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 126457260597382) (lf 1062958375723958342) (lf 126457260597382) (lf 126457260597382)) (node (lf 1135037413930598572) (lf 8781641085360360095824) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 711652313336627224)) (node (node (lf 8486285992611741450374) (lf 131955623821396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9076798001593970114710) (lf 7305757404690416893960) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1040503) (lf 131956428505155))) (node (node (node (lf 2483101701) (lf 1117024659184746520) (lf 2483101701) (lf 2483101701)) (node (lf 1466535) (lf 131956429357152) (lf 1466535) (lf 1466535)) (node (lf 6510321745) (lf 129751902421006) (lf 6510321745) (lf 6510321745)) (lf 3178765)) (node (node (lf 14161240211) (lf 9298275991627431346204) (lf 14161240211) (lf 14161240211)) (node (lf 7084401006900703232156) (lf 1071955126732570632) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 132506789404901) (lf 127557308317776) (lf 132506789404901) (lf 132506789404901)) (lf 3178833)) (node (node (lf 12953313437) (lf 131954818482216) (lf 12953313437) (lf 12953313437)) (node (lf 1925339) (lf 1071986465699643500) (lf 1925339) (lf 1925339)) (lf 1080995317913796782) (lf 954848892238331932)) (node (node (lf 1044928033423917192) (lf 8486313017503677579310) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6376087635) (lf 8781641045777941495816) (lf 6376087635) (lf 6376087635)) (lf 8389615675) (lf 900805697581842456))) (node (node (node (lf 11208302727) (lf 9371702679952213475356) (lf 11208302727) (lf 11208302727)) (node (lf 8120639513) (lf 1135039061855010902) (lf 8120639513) (lf 8120639513)) (node (lf 59930430972003) (lf 7305757407988951777294) (lf 59930430972003) (lf 59930430972003)) (lf 3195163)) (node (node (lf 1261038683667218440) (lf 7822257243650597011486) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12819325103) (lf 16577052686) (lf 12819325103) (lf 12819325103)) (node (lf 9150666052579048063176) (lf 8191291202118238208026) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424613)) (node (node (lf 11208532131) (lf 1080989266169593896) (lf 11208532131) (lf 11208532131)) (node (lf 184724396580942) (lf 6936615357632695353352) (lf 184724396580942) (lf 184724396580942)) (lf 111830139851395718072385586) (lf 95669055479854)) (node (node (lf 1062952877763625100) (lf 1080987067548958766) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 68725987057693) (lf 103363488743436) (lf 68725987057693) (lf 68725987057693)) (lf 68727329366109) (lf 9297870665461944008728))) (node (node (node (lf 11342651529) (lf 8264952078723155656732) (lf 11342651529) (lf 11342651529)) (node (lf 855787295844221082) (lf 1117024664419237990) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 134705812644005) (lf 8781650056275731136526) (lf 134705812644005) (lf 134705812644005)) (lf 3309873)) (node (node (lf 51129237069837) (lf 1117024659587399710) (lf 51129237069837) (lf 51129237069837)) (node (lf 15369674885) (lf 15570722920) (lf 15369674885) (lf 15369674885)) (node (lf 1639378441399517284) (lf 8781650068370359042084) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3309935)) (node (node (lf 125906229502117) (lf 837768498280611892) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698569875) (lf 6051225685288554807304) (lf 14698569875) (lf 14698569875)) (lf 8121131061) (lf 1008908580441292858)) (node (node (lf 130854635823246) (lf 1117024661063794740) (lf 130854635823246) (lf 130854635823246)) (node (lf 1008927827197329564) (lf 8781388846397831544844) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 2089087) (lf 8412526029114077249560)))) (node (node (node (node (lf 1106053) (lf 9150548914451132366872) (lf 1106053) (lf 1106053)) (node (lf 134702859493557) (lf 9371954901322555981888) (lf 134702859493557) (lf 134702859493557)) (node (lf 1144037465621479582) (lf 8781650055176219508748) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 8120967233)) (node (node (lf 783713206178758790) (lf 9150593952646429409308) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103916399665325) (lf 846775145363636232) (lf 103916399665325) (lf 103916399665325)) (node (lf 9076870068535266394310) (lf 108864268189756) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162439)) (node (node (lf 10671579279) (lf 8264952085320225423400) (lf 10671579279) (lf 10671579279)) (node (lf 15638012103) (lf 999913472794427443) (lf 15638012103) (lf 15638012103)) (node (lf 13503516619794991923246) (lf 8781695128555888640080) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 837753102903230488)) (node (node (lf 7046766629) (lf 1026943871886327904) (lf 7046766629) (lf 7046766629)) (node (lf 8120967255) (lf 7674737322161552801800) (lf 8120967255) (lf 8120967255)) (lf 2089207) (lf 1135033559263707238))) (node (node (node (lf 11074117765) (lf 774706007795548188) (lf 11074117765) (lf 11074117765)) (node (lf 2023615) (lf 138554572865660) (lf 2023615) (lf 2023615)) (node (lf 15101321425) (lf 7674539167076483022862) (lf 15101321425) (lf 15101321425)) (lf 3293453)) (node (node (lf 5838675991) (lf 8264898036627138740254) (lf 5838675991) (lf 5838675991)) (node (lf 9298010295745849426076) (lf 9396215820) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 132506789404873) (lf 129757136912476) (lf 132506789404873) (lf 132506789404873)) (lf 3293521)) (node (node (lf 1286297) (lf 8265096200508301541416) (lf 1286297) (lf 1286297)) (node (lf 5436465223) (lf 5682227753418909384712) (lf 5436465223) (lf 5436465223)) (lf 132507192107241) (lf 1116978478823964700)) (node (node (lf 163831125229602) (lf 8486340039101441851438) (lf 163831125229602) (lf 163831125229602)) (node (lf 16846135515) (lf 5682236762817187397644) (lf 16846135515) (lf 16846135515)) (lf 16980598971) (lf 8486204919017992585240))) (node (node (node (lf 13355835527) (lf 954857689472204828) (lf 13355835527) (lf 13355835527)) (node (lf 16711622837) (lf 9150621011627589025888) (lf 16711622837) (lf 16711622837)) (node (lf 64328745918501) (lf 8117459183229922230286) (lf 64328745918501) (lf 64328745918501)) (lf 3440927)) (node (node (lf 1269787) (lf 9150422816960100646942) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 936847138313863182) (lf 17114325167) (lf 17114325167)) (node (lf 1925227) (lf 8117459195324550135844) (lf 1925227) (lf 1925227)) (lf 3457383)) (node (node (lf 55528894308389) (lf 9150620980841263448104) (lf 55528894308389) (lf 55528894308389)) (node (lf 22549364817) (lf 8190993954647226564616) (lf 22549364817) (lf 22549364817)) (lf 2007251) (lf 123156846174304)) (node (node (lf 385039) (lf 9298194936729743179822) (lf 385039) (lf 385039)) (node (lf 12839492374438441861148) (lf 122055186694156) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139105067180221) (lf 8264898033328603856920))) (node (node (node (lf 1155211) (lf 7084387479601361141788) (lf 1155211) (lf 1155211)) (node (lf 1126004372998078618) (lf 1144050660901109880) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906676901) (lf 90170288537626) (lf 15906676901) (lf 15906676901)) (lf 3424565)) (node (node (lf 1279072875734867980) (lf 109962706878504) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 125358554284164) (lf 846761400327438362) (lf 125358554284164) (lf 125358554284164)) (node (lf 139104396091627) (lf 8117504250012521594950) (lf 139104396091627) (lf 139104396091627)) (lf 3539315)) (node (node (lf 8412526037914533249156) (lf 864793394579767354) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16443482325) (lf 8117261021547782684680) (lf 16443482325) (lf 16443482325)) (lf 7852433461) (lf 1116998270033264704)) (node (node (lf 20401471528) (lf 8265006138411358617658) (lf 20401471528) (lf 20401471528)) (node (lf 1826911) (lf 8117459182130410602508) (lf 1826911) (lf 1826911)) (lf 140204578824415) (lf 7896044216647034552344)))) (node (node (node (node (lf 1138823) (lf 1080987066072563736) (lf 1138823) (lf 1138823)) (node (lf 1098981675319574692) (lf 9298276011418640646208) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510338141) (lf 84671925010446) (lf 6510338141) (lf 6510338141)) (lf 3514795)) (node (node (lf 1712271) (lf 1080989265364287516) (lf 1712271) (lf 1712271)) (node (lf 106115557138589) (lf 1112497968739041288) (lf 106115557138589) (lf 106115557138589)) (node (lf 1908841) (lf 129754989428796) (lf 1908841) (lf 1908841)) (lf 3293511)) (node (node (lf 14966579351) (lf 9150395800859894513704) (lf 14966579351) (lf 14966579351)) (node (lf 128106595147913) (lf 1112516665268830288) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507192090799) (lf 8781713156148537688168) (lf 132507192090799) (lf 132507192090799)) (lf 131951597019160)) (node (node (lf 128104447402149) (lf 1135030262943416416) (lf 128104447402149) (lf 128104447402149)) (node (lf 6510256153) (lf 8781541966586139164680) (lf 6510256153) (lf 6510256153)) (lf 991337) (lf 1135043454868357240))) (node (node (node (lf 1006706695) (lf 6641584557038233780252) (lf 1006706695) (lf 1006706695)) (node (lf 9076653869361316282518) (lf 1080981572540874836) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15504023779) (lf 8781343811501069385742) (lf 15504023779) (lf 15504023779)) (lf 3244303)) (node (node (lf 14429642899) (lf 7895990176750040891422) (lf 14429642899) (lf 14429642899)) (node (lf 4362592287) (lf 1112497969007476748) (lf 4362592287) (lf 4362592287)) (node (lf 132506789388489) (lf 130857453863016) (lf 132506789388489) (lf 132506789388489)) (lf 3277149)) (node (node (lf 1581209) (lf 8412679160297501147176) (lf 1581209) (lf 1581209)) (node (lf 6375989319) (lf 8117197971152999383048) (lf 6375989319) (lf 6375989319)) (lf 132507124990184) (lf 1116979578335592478)) (node (node (lf 103915460010125) (lf 9150449847353957941294) (lf 103915460010125) (lf 103915460010125)) (node (lf 14967070875) (lf 7674485122781442850828) (lf 14967070875) (lf 14967070875)) (lf 16846250171) (lf 6198817661073102192664))) (node (node (node (lf 1122313) (lf 1135001674567352348) (lf 1122313) (lf 1122313)) (node (lf 16711622825) (lf 9298276029010826690656) (lf 16711622825) (lf 16711622825)) (node (lf 128108474425509) (lf 8781541969884674048014) (lf 128108474425509) (lf 128108474425509)) (lf 3162411)) (node (node (lf 10404369013426501148690) (lf 8412724190796216795166) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 532537) (lf 10335739930) (lf 532537) (lf 532537)) (node (lf 909419) (lf 8117504231320823922724) (lf 909419) (lf 909419)) (lf 3178861)) (node (node (lf 125905424130211) (lf 9372062974519473537064) (lf 125905424130211) (lf 125905424130211)) (node (lf 16175079633) (lf 103363220307976) (lf 16175079633) (lf 16175079633)) (lf 2056419) (lf 864786795295408174)) (node (node (lf 7449468943) (lf 7822257255745224917044) (lf 7449468943) (lf 7449468943)) (node (lf 139103053766869) (lf 7305604284502109274124) (lf 139103053766869) (lf 139103053766869)) (lf 139104664395965) (lf 963864888458526744))) (node (node (node (lf 17985282052) (lf 9371783744745506291740) (lf 17985282052) (lf 17985282052)) (node (lf 68723839311931) (lf 806221308240166920) (lf 68723839311931) (lf 68723839311931)) (node (lf 61029942616135) (lf 120956614574106) (lf 61029942616135) (lf 61029942616135)) (lf 3408183)) (node (node (lf 121506572230797) (lf 131952939434024) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027664488512300269574) (lf 1112503468176310308) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104127639725) (lf 8560280150977884684358) (lf 139104127639725) (lf 139104127639725)) (lf 3219847)) (node (node (lf 6912548903) (lf 1008911881190768704) (lf 6912548903) (lf 6912548903)) (node (lf 6376054855) (lf 8781343808202534502408) (lf 6376054855) (lf 6376054855)) (lf 16712114357) (lf 123158725222496)) (node (node (lf 1466419) (lf 8486457139288823463994) (lf 1466419) (lf 1466419)) (node (lf 105785658228184424664121374) (lf 8781541968785162420236) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 1148555360443547838) (lf 9150422813661565763608))))) (node (node (node (node (node (lf 286725) (lf 1117002668952191000) (lf 286725) (lf 286725)) (node (lf 1466531) (lf 9150611983537613340730) (lf 1466531) (lf 1466531)) (node (lf 140202833862871) (lf 8781587004781436207116) (lf 140202833862871) (lf 140202833862871)) (lf 8523849793)) (node (node (lf 1171471) (lf 1080980469271134236) (lf 1171471) (lf 1171471)) (node (lf 68723839311925) (lf 12013600776) (lf 68723839311925) (lf 68723839311925)) (node (lf 128108608643271) (lf 108862657576996) (lf 128108608643271) (lf 128108608643271)) (lf 3359035)) (node (node (lf 990895282651873420) (lf 900815594260381736) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 127008023044231) (lf 1071960077420576828) (lf 127008023044231) (lf 127008023044231)) (node (lf 1135039063399416036) (lf 8191345275000580702288) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3277185)) (node (node (lf 15503515811) (lf 16107765932) (lf 15503515811) (lf 15503515811)) (node (lf 1108007568553951382) (lf 8191093033839028895752) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16443547829) (lf 1135023663659057236))) (node (node (node (lf 729663413244969092) (lf 9298185917435860516888) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1515671) (lf 1035945575461994582) (lf 1515671) (lf 1515671)) (node (lf 6510338129) (lf 120955809267726) (lf 6510338129) (lf 6510338129)) (lf 3227913)) (node (node (lf 114358739894408) (lf 1117024659453181980) (lf 114358739894408) (lf 114358739894408)) (node (lf 103915996946589) (lf 1044933528968298504) (lf 103915996946589) (lf 103915996946589)) (node (lf 1621353597059760168) (lf 130855172161606) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3260747)) (node (node (lf 122606218076303) (lf 8265006128515753967656) (lf 122606218076303) (lf 122606218076303)) (node (lf 876623) (lf 1062977067421630568) (lf 876623) (lf 876623)) (lf 140203773485231) (lf 783712106397941788)) (node (node (lf 128105521160329) (lf 1135043457082949752) (lf 128105521160329) (lf 128105521160329)) (node (lf 6376104027) (lf 8191345235418162102280) (lf 6376104027) (lf 6376104027)) (lf 136905708339384) (lf 774704908015468568))) (node (node (node (lf 4764852231) (lf 1080956280014962716) (lf 4764852231) (lf 4764852231)) (node (lf 4362543145) (lf 1080987070233313366) (lf 4362543145) (lf 4362543145)) (node (lf 15772442787) (lf 8191093037137563779086) (lf 15772442787) (lf 15772442787)) (lf 3408153)) (node (node (lf 1253401) (lf 8412526032412612132894) (lf 1253401) (lf 1253401)) (node (lf 12953575611) (lf 1062947927746248716) (lf 12953575611) (lf 12953575611)) (node (lf 136905372803241) (lf 8560136011600552755226) (lf 136905372803241) (lf 136905372803241)) (lf 3318163)) (node (node (lf 303139) (lf 9150593959243499175976) (lf 303139) (lf 303139)) (node (lf 7449731087) (lf 78074452492296) (lf 7449731087) (lf 7449731087)) (lf 1007733) (lf 1008898684836642856)) (node (node (lf 129754989961380) (lf 1117002670428586030) (lf 129754989961380) (lf 129754989961380)) (node (lf 68725718605853) (lf 8781289767206029213708) (lf 68725718605853) (lf 68725718605853)) (lf 8389501021) (lf 8412426949922274918424))) (node (node (node (lf 11342520455) (lf 6862999529118679597084) (lf 11342520455) (lf 11342520455)) (node (lf 4228341787) (lf 1117024664285020260) (lf 4228341787) (lf 4228341787)) (node (lf 15906709733) (lf 8191345238716696985614) (lf 15906709733) (lf 15906709733)) (lf 3211569)) (node (node (lf 8043618172539877081226) (lf 9150611968144450551838) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15369674953) (lf 16577593424) (lf 15369674953) (lf 15369674953)) (node (lf 16846282987) (lf 8707854084876131860516) (lf 16846282987) (lf 16846282987)) (lf 3211631)) (node (node (lf 125905692598437) (lf 1116988376643207214) (lf 125905692598437) (lf 125905692598437)) (node (lf 14295916691) (lf 127552476479496) (lf 14295916691) (lf 14295916691)) (lf 1728691) (lf 1144009972192886830)) (node (node (lf 104465350049934) (lf 1080987067951611956) (lf 104465350049934) (lf 104465350049934)) (node (lf 139103322218653) (lf 8117306059743079727116) (lf 139103322218653) (lf 139103322218653)) (lf 1139548160517701820) (lf 9297942723055982067736)))) (node (node (node (node (lf 286739) (lf 9298113859841822457880) (lf 286739) (lf 286739)) (node (lf 11363716799950966136882) (lf 1080987068756918336) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 140202699579551) (lf 8781641047976964751372) (lf 140202699579551) (lf 140202699579551)) (lf 8389599329)) (node (node (lf 1216014783430770703) (lf 8412724189696705167388) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 106115557187765) (lf 806234502379896840) (lf 106115557187765) (lf 106115557187765)) (node (lf 131407143526599) (lf 127554355527716) (lf 131407143526599) (lf 131407143526599)) (lf 3178813)) (node (node (lf 10551960982613777399822) (lf 1080959579355201576) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1035945575462789254) (lf 1112519963132674118) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1135039063399366828) (lf 8560289163674697580624) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 756688309610414104)) (node (node (lf 1384489) (lf 1117009267364134996) (lf 1384489) (lf 1384489)) (node (lf 6510272597) (lf 8117414143935113560072) (lf 6510272597) (lf 6510272597)) (lf 974951) (lf 1117015862219309152))) (node (node (node (lf 2483134469) (lf 1135039057694261272) (lf 2483134469) (lf 2483134469)) (node (lf 1466519) (lf 1117015866312949856) (lf 1466519) (lf 1466519)) (node (lf 794705) (lf 130851414065166) (lf 794705) (lf 794705)) (lf 3195149)) (node (node (lf 945853788618670227) (lf 9372062967922403770396) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 9298023808194401697964) (lf 806222408020246540) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 128108608659657) (lf 129756331606096) (lf 128108608659657) (lf 128108608659657)) (lf 3211601)) (node (node (lf 1302681) (lf 1117002670025932840) (lf 1302681) (lf 1302681)) (node (lf 1794187) (lf 1112519965682810988) (lf 1794187) (lf 1794187)) (lf 1144046262788374702) (lf 963856091493089308)) (node (node (lf 1044936279962468488) (lf 7822257252446690033710) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6376087579) (lf 8560289124092278980616) (lf 6376087579) (lf 6376087579)) (lf 17114833147) (lf 7895909108658213191704))) (node (node (node (lf 13355786375) (lf 810742501396086812) (lf 13355786375) (lf 13355786375)) (node (lf 12953526453) (lf 1144046261109768278) (lf 12953526453) (lf 12953526453)) (node (lf 59930162520101) (lf 8560136005003482988558) (lf 59930162520101) (lf 59930162520101)) (lf 3375389)) (node (node (lf 10268893321) (lf 8264979101420431556638) (lf 10268893321) (lf 10268893321)) (node (lf 12819325087) (lf 806234502782550030) (lf 12819325087) (lf 12819325087)) (node (lf 9150666052579048063144) (lf 8707800036183045177370) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359079)) (node (node (lf 15235063971) (lf 9150611973642008690728) (lf 15235063971) (lf 15235063971)) (node (lf 22549241934) (lf 7305550239107557474312) (lf 22549241934) (lf 22549241934)) (lf 2023669) (lf 105564660129856)) (node (node (lf 1433647) (lf 9150593962542034059310) (lf 1433647) (lf 1433647)) (node (lf 68725718556701) (lf 108861046964236) (lf 68725718556701) (lf 68725718556701)) (lf 68726792364093) (lf 774711505085333528))) (node (node (node (lf 13490135177) (lf 8486313007608072929308) (lf 13490135177) (lf 13490135177)) (node (lf 1126004373065261234) (lf 1135039062928752742) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15638241445) (lf 8707908115977032499214) (lf 15638241445) (lf 15638241445)) (lf 3326257)) (node (node (lf 51131384569883) (lf 1135039058096914462) (lf 51131384569883) (lf 51131384569883)) (node (lf 15302557896) (lf 15839158380) (lf 15302557896) (lf 15302557896)) (node (lf 200118431989860) (lf 8781713118765142343716) (lf 200118431989860) (lf 200118431989860)) (lf 3342703)) (node (node (lf 6641602578041397330052) (lf 864790096044884020) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 981902380739747986) (lf 6936669400828223897608) (lf 981902380739747986) (lf 981902380739747986)) (lf 8389566565) (lf 1116994971498381370)) (node (node (lf 1071961176664227982) (lf 1135039059573309492) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1135030266232520860) (lf 7305757406889440149516) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8523833439) (lf 8486313005409049673752)))) (node (node (node (node (lf 1138821) (lf 9298122867041077215256) (lf 1138821) (lf 1138821)) (node (lf 134702859460773) (lf 1117024661869101120) (lf 134702859460773) (lf 134702859460773)) (node (lf 1144037465621446814) (lf 8707908114877520871436) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 1729451534465302592)) (node (node (lf 1171597) (lf 9298167905236374257692) (lf 1171597) (lf 1171597)) (node (lf 139100906021045) (lf 891787497708085256) (lf 139100906021045) (lf 139100906021045)) (node (lf 9076870068535266394278) (lf 114361826410556) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211591)) (node (node (lf 12819095707) (lf 8412526037910170271784) (lf 12819095707) (lf 12819095707)) (node (lf 13490512009) (lf 999913478498795600) (lf 13490512009) (lf 13490512009)) (node (lf 13503584176538449985582) (lf 8781650099156684619868) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 864774700667502616)) (node (node (lf 57727112224777) (lf 1035951071141085280) (lf 57727112224777) (lf 57727112224777)) (node (lf 6510272537) (lf 8117459179931387346952) (lf 6510272537) (lf 6510272537)) (lf 2023655) (lf 136355549110392))) (node (node (node (lf 1155205) (lf 7895918118056491204636) (lf 1155205) (lf 1155205)) (node (lf 1368215) (lf 139654084493438) (lf 1368215) (lf 1368215)) (node (lf 15101305041) (lf 8117261024846317568014) (lf 15101305041) (lf 15101305041)) (lf 3326221)) (node (node (lf 5838725143) (lf 9150341752166807830558) (lf 5838725143) (lf 5838725143)) (node (lf 9298023808193998979228) (lf 16577036300) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 132506789404841) (lf 127558247841886) (lf 132506789404841) (lf 132506789404841)) (lf 3342673)) (node (node (lf 1581213) (lf 1080980470076440616) (lf 1581213) (lf 1581213)) (node (lf 6376005711) (lf 6051162634893771505672) (lf 6376005711) (lf 6376005711)) (lf 132507192107217) (lf 1134992877333479452)) (node (node (lf 163834346455074) (lf 9150422825756193669166) (lf 163834346455074) (lf 163834346455074)) (node (lf 14832853147) (lf 6051171644292049518604) (lf 14832853147) (lf 14832853147)) (lf 17114816747) (lf 1080949682676662296))) (node (node (node (lf 13355901063) (lf 1008900885000749084) (lf 13355901063) (lf 13355901063)) (node (lf 12953526441) (lf 1117024664016584800) (lf 12953526441) (lf 12953526441)) (node (lf 13134604255219359170596) (lf 8191246159524894654478) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3490079)) (node (node (lf 32437673631771) (lf 8265096195010743402526) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325151) (lf 1044933529370951694) (lf 17114325151) (lf 17114325151)) (node (lf 7449976939) (lf 8191246171619522560036) (lf 7449976939) (lf 7449976939)) (lf 3539303)) (node (node (lf 10773132748219717271556) (lf 1117024660258488360) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 132506252353737) (lf 8559928836122088685576) (lf 132506252353737) (lf 132506252353737)) (lf 2007219) (lf 16107536523)) (node (node (lf 909359) (lf 1117024660661141550) (lf 909359) (lf 909359)) (node (lf 12839492372788973043740) (lf 127552744914956) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139105067049149) (lf 8486258962213521129496))) (node (node (node (lf 1171595) (lf 8264979100320919928860) (lf 1171595) (lf 1171595)) (node (lf 1548349) (lf 1144052859924365436) (lf 1548349) (lf 1548349)) (node (lf 16443547813) (lf 103364428267546) (lf 16443547813) (lf 16443547813)) (lf 3506485)) (node (node (lf 10537361549) (lf 954857690277511208) (lf 10537361549) (lf 10537361549)) (node (lf 15302557828) (lf 936847139119169562) (lf 15302557828) (lf 15302557828)) (node (lf 132507057873069) (lf 8191291226307494019142) (lf 132507057873069) (lf 132507057873069)) (lf 3252619)) (node (node (lf 8412526040113556504708) (lf 1008908582655885370) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 134155184283858) (lf 8191047997842755108872) (lf 134155184283858) (lf 134155184283858)) (lf 16980582645) (lf 1135012668542779456)) (node (node (lf 20401618990) (lf 1080969476167958586) (lf 20401618990) (lf 20401618990)) (node (lf 69825364418591) (lf 8191246158425383026700) (lf 69825364418591) (lf 69825364418591)) (lf 140203773386943) (lf 8264979098121896673304)))) (node (node (node (node (lf 1204359) (lf 9150593950447406153752) (lf 1204359) (lf 1204359)) (node (lf 93696104730989123072213014) (lf 9372081002112122585152) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332690051153) (lf 90169483231246) (lf 53332690051153) (lf 53332690051153)) (lf 3547567)) (node (node (lf 1155209) (lf 9150611967044938924060) (lf 1155209) (lf 1155209)) (node (lf 139101174472885) (lf 936847137911209992) (lf 139101174472885) (lf 139101174472885)) (node (lf 66527500755045) (lf 114362497499206) (lf 66527500755045) (lf 66527500755045)) (lf 3342663)) (node (node (lf 12819095695) (lf 8264979106917989695528) (lf 12819095695) (lf 12819095695)) (node (lf 15638077641) (lf 1062963873282097232) (lf 15638077641) (lf 15638077641)) (lf 140203907735783) (lf 1116976279800709144)) (node (node (lf 128104447402121) (lf 1144037462198173792) (lf 128104447402121) (lf 128104447402121)) (node (lf 8120868889) (lf 8117504215927661133832) (lf 8120868889) (lf 8120868889)) (lf 136905708437736) (lf 1144050654123114616))) (node (node (node (lf 1543577607) (lf 6862945485923151052828) (lf 1543577607) (lf 1543577607)) (node (lf 1515577) (lf 9150548947436481200212) (lf 1515577) (lf 1515577)) (node (lf 15772459235) (lf 6936714440123032567822) (lf 15772459235) (lf 15772459235)) (lf 3260687)) (node (node (lf 10671546503) (lf 8264925058224903012382) (lf 10671546503) (lf 10671546503)) (node (lf 4228341807) (lf 936847138179645452) (lf 4228341807) (lf 4228341807)) (node (lf 132506789388457) (lf 7305649328194964455450) (lf 132506789388457) (lf 132506789388457)) (lf 3342685)) (node (node (lf 1843353) (lf 9150548923247225389096) (lf 1843353) (lf 1843353)) (node (lf 7449731143) (lf 8190984947447971807240) (lf 7449731143) (lf 7449731143)) (lf 1085498367919587536) (lf 1134993976845107230)) (node (node (lf 130304812884133) (lf 1008916279371497518) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698569883) (lf 8117206980551277395980) (lf 14698569883) (lf 14698569883)) (lf 16846119099) (lf 6420178589958019465240))) (node (node (node (lf 1188963496369373188) (lf 7895990175650529263644) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16711622809) (lf 9372063005305799114848) (lf 16711622809) (lf 16711622809)) (node (lf 15906676963) (lf 8117504219226196017166) (lf 15906676963) (lf 15906676963)) (lf 3195179)) (node (node (lf 6862900449933387776138) (lf 8486511167091189219358) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575613) (lf 11006271524) (lf 12953575613) (lf 12953575613)) (node (lf 16040960235) (lf 8191291207615796346916) (lf 16040960235) (lf 16040960235)) (lf 3195245)) (node (node (lf 99517413499043) (lf 109962841129006) (lf 99517413499043) (lf 99517413499043)) (node (lf 131956429430984) (lf 108860778528776) (lf 131956429430984) (lf 131956429430984)) (lf 2056403) (lf 1008901983371526190)) (node (node (lf 3154436111) (lf 8264979113515059462196) (lf 3154436111) (lf 3154436111)) (node (lf 121510733455517) (lf 7674539165976971395084) (lf 121510733455517) (lf 121510733455517)) (lf 139104127525053) (lf 1008900884732313624))) (node (node (node (lf 17985404941) (lf 8265006121918684200988) (lf 17985404941) (lf 17985404941)) (node (lf 33539064504349) (lf 630578722608611336) (lf 33539064504349) (lf 33539064504349)) (node (lf 108203214782563847118798886) (lf 127553684439066) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424567)) (node (node (lf 12684861581) (lf 1116987276863143976) (lf 12684861581) (lf 12684861581)) (node (lf 12027736546106338197510) (lf 990882084149420068) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104396091621) (lf 8781641079862801956934) (lf 139104396091621) (lf 139104396091621)) (lf 3375485)) (node (node (lf 6912598055) (lf 131954281644096) (lf 6912598055) (lf 6912598055)) (node (lf 122609976631495) (lf 6936714436824497684488) (lf 122609976631495) (lf 122609976631495)) (lf 16980549861) (lf 16107765899)) (node (node (lf 434227) (lf 8412724206189379584058) (lf 434227) (lf 434227)) (node (lf 105785658228184424395685918) (lf 8117504218126684389388) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 1148553160883421374) (lf 9297996766251510611992))))) (node (node (node (node (node (lf 548869) (lf 7896161310237346398232) (lf 548869) (lf 548869)) (node (lf 1466515) (lf 9150620990736868098106) (lf 1466515) (lf 1466515)) (node (lf 140202699612375) (lf 8191345237617185357836) (lf 140202699612375) (lf 140202699612375)) (lf 8523817057)) (node (node (lf 1215997190170861574) (lf 9150539909450900865052) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 68723839311901) (lf 9127780360) (lf 68723839311901) (lf 68723839311901)) (node (lf 131407277777095) (lf 114360215797796) (lf 131407277777095) (lf 131407277777095)) (lf 3440955)) (node (node (lf 1302559) (lf 8264925063722461151272) (lf 1302559) (lf 1302559)) (node (lf 126458200129735) (lf 936857586157355078) (lf 126458200129735) (lf 126458200129735)) (node (lf 1080994218402152620) (lf 8560280156475442823248) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3342721)) (node (node (lf 11745419399) (lf 963886880033259604) (lf 11745419399) (lf 11745419399)) (node (lf 1108003719927611542) (lf 8707601867903835865096) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16443416757) (lf 131955757768790))) (node (node (node (lf 1089541) (lf 9150620972045170425880) (lf 1089541) (lf 1089541)) (node (lf 2023609) (lf 131955758268502) (lf 2023609) (lf 2023609)) (node (lf 6510321745) (lf 122055320911886) (lf 6510321745) (lf 6510321745)) (lf 3293449)) (node (node (lf 10403111059) (lf 1135039057962696732) (lf 10403111059) (lf 10403111059)) (node (lf 139100905971885) (lf 1112516660436992008) (lf 139100905971885) (lf 139100905971885)) (node (lf 1621361843598311464) (lf 120960238452816) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3293515)) (node (node (lf 122608365592719) (lf 1080969474959999016) (lf 122608365592719) (lf 122608365592719)) (node (lf 876635) (lf 1071984262045827123) (lf 876635) (lf 876635)) (lf 140203773452463) (lf 810733704162213916)) (node (node (lf 828755251310133384) (lf 1144050656337707128) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6241869907) (lf 8560280116893024223240) (lf 6241869907) (lf 6241869907)) (lf 2056315) (lf 6420169582758764707864))) (node (node (node (lf 9597689991) (lf 9150341751067296202780) (lf 9597689991) (lf 9597689991)) (node (lf 4362543129) (lf 9150593984532266614870) (lf 4362543129) (lf 4362543129)) (node (lf 1053968771944571042) (lf 8707601871202370748430) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3490073)) (node (node (lf 1677910025) (lf 9150395795362336374814) (lf 1677910025) (lf 1677910025)) (node (lf 12953575599) (lf 1071955127001006092) (lf 12953575599) (lf 12953575599)) (node (lf 132506789159081) (lf 7674737332057157451802) (lf 132506789159081) (lf 132506789159081)) (lf 3514795)) (node (node (lf 319523) (lf 9298167911833444024360) (lf 319523) (lf 319523)) (node (lf 1712209) (lf 5682236760618164142088) (lf 1712209) (lf 1712209)) (lf 958563) (lf 131952670171176)) (node (node (lf 129753983254668) (lf 1144024268192858158) (lf 129753983254668) (lf 129753983254668)) (node (lf 68725987057749) (lf 84671790792716) (lf 68725987057749) (lf 68725987057749)) (lf 8389500989) (lf 8486213926217247342616))) (node (node (node (lf 13490004103) (lf 7084360458003596869660) (lf 13490004103) (lf 13490004103)) (node (lf 94905178124558541550665754) (lf 1135039062794535012) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 130307766132901) (lf 8560280120191559106574) (lf 130307766132901) (lf 130307766132901)) (lf 3244337)) (node (node (lf 1286173) (lf 9150620975343705309214) (lf 1286173) (lf 1286173)) (node (lf 14295834757) (lf 14764925020) (lf 14295834757) (lf 14295834757)) (node (lf 1126030764565946594) (lf 8781641061171104284708) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3260783)) (node (node (lf 125905424130181) (lf 1135002775152721966) (lf 125905424130181) (lf 125905424130181)) (node (lf 14698602707) (lf 129751499767816) (lf 14698602707) (lf 14698602707)) (lf 9224480056518695862450) (lf 1116991672963498036)) (node (node (lf 130854635823270) (lf 9298167918430513791028) (lf 130854635823270) (lf 130854635823270)) (node (lf 139103053717661) (lf 8191093036038052151308) (lf 139103053717661) (lf 139103053717661)) (lf 9335178535360133824700) (lf 6862999526919656341528)))) (node (node (node (node (lf 548883) (lf 8265105198911463276568) (lf 548883) (lf 548883)) (node (lf 11363716797751741530148) (lf 9150593972437638709312) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1144037465621479638) (lf 8560289126291302236172) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 8389599297)) (node (node (lf 11745222791) (lf 8486511165991677591580) (lf 11745222791) (lf 11745222791)) (node (lf 106115557187757) (lf 738665113665699848) (lf 106115557187757) (lf 106115557187757)) (node (lf 127008828350631) (lf 129753378816036) (lf 127008828350631) (lf 127008828350631)) (lf 3350935)) (node (node (lf 10551960982613777367054) (lf 9150368779262130241576) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 126458200121478) (lf 990906279244038224) (lf 126458200121478) (lf 126458200121478)) (node (lf 1957999) (lf 8781650092559614853200) (lf 1957999) (lf 1957999)) (lf 94568201674776)) (node (node (lf 2751782921) (lf 1008923975818674262) (lf 2751782921) (lf 2751782921)) (node (lf 8120885333) (lf 8560136001704948105224) (lf 8120885333) (lf 8120885333)) (lf 974935) (lf 1135030260728823904))) (node (node (node (lf 11074084997) (lf 1144046256949018648) (lf 11074084997) (lf 11074084997)) (node (lf 1564839) (lf 131956832010342) (lf 1564839) (lf 1564839)) (node (lf 123710025212113) (lf 6051225688587089690638) (lf 123710025212113) (lf 123710025212113)) (lf 3244301)) (node (node (lf 1237015) (lf 9372080982320913285148) (lf 1237015) (lf 1237015)) (node (lf 9298023808194401697948) (lf 9395658764) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 128108608659625) (lf 130855843250256) (lf 128108608659625) (lf 128108608659625)) (lf 3244369)) (node (node (lf 1581215) (lf 1135017068535447592) (lf 1581215) (lf 1581215)) (node (lf 1925259) (lf 5239505895649074839560) (lf 1925259) (lf 1925259)) (lf 1144046262788341934) (lf 1008892087766876188)) (node (node (lf 1044936279962452104) (lf 8264979110216524578862) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14967087323) (lf 8781695088973470040072) (lf 14967087323) (lf 14967087323)) (lf 16980599019) (lf 8264843990133075312664))) (node (node (node (lf 10134610055) (lf 837764099160358940) (lf 10134610055) (lf 10134610055)) (node (lf 12416622761) (lf 1080989269927690336) (lf 12416622761) (lf 12416622761)) (node (lf 64328745951333) (lf 8781496933888400261134) (lf 64328745951333) (lf 64328745951333)) (lf 3490077)) (node (node (lf 12416393353) (lf 8412553054010376405022) (lf 12416393353) (lf 12416393353)) (node (lf 17114325179) (lf 846775145766289422) (lf 17114325179) (lf 17114325179)) (node (lf 8855486620552901755048) (lf 7305757420083579682852) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408231)) (node (node (lf 1017911383462019235) (lf 9298185926231953539112) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 184724396580942) (lf 7674485120582419595272) (lf 184724396580942) (lf 184724396580942)) (lf 2056437) (lf 13423181963)) (node (node (lf 385063) (lf 8486529190285791756334) (lf 385063) (lf 385063)) (node (lf 12839492374438441861204) (lf 114358605185036) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 114852565098911132447113276) (lf 6641584554839210524696))) (node (node (node (lf 13490266249) (lf 9150395794262824747036) (lf 13490266249) (lf 13490266249)) (node (lf 9224227824150620029082) (lf 9298276032309361573990) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443613413) (lf 8781695092272004923406) (lf 16443613413) (lf 16443613413)) (lf 3375413)) (node (node (lf 51131384569869) (lf 9298275992726942973982) (lf 51131384569869) (lf 51131384569869)) (node (lf 14228717700) (lf 16577822828) (lf 14228717700) (lf 14228717700)) (node (lf 200119438647402) (lf 8560181066288524214332) (lf 200119438647402) (lf 200119438647402)) (lf 3482023)) (node (node (lf 8412526040113757855906) (lf 131953476337716) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1744981) (lf 7305604282303086018568) (lf 1744981) (lf 1744981)) (lf 8389566517) (lf 1008911878976176192)) (node (node (lf 4362461225) (lf 1144046258828066868) (lf 4362461225) (lf 4362461225)) (node (lf 1135028616763703452) (lf 8117414146134136815628) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8523735135) (lf 9297969744653746339864)))) (node (node (node (node (lf 1204357) (lf 8412724187497681911832) (lf 1204357) (lf 1204357)) (node (lf 1098981675520925874) (lf 1135039060378615872) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1144036915530088606) (lf 8781695091172493295628) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 1729451534465105984)) (node (node (lf 14026924173) (lf 9371954881531346681884) (lf 14026924173) (lf 14026924173)) (node (lf 139100906021037) (lf 891811141637423112) (lf 139100906021037) (lf 139100906021037)) (node (lf 9076843046387410583718) (lf 120958896275516) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3227975)) (node (node (lf 14966579355) (lf 8486313014205142695976) (lf 14966579355) (lf 14966579355)) (node (lf 128107132035271) (lf 999913474472263760) (lf 128107132035271) (lf 128107132035271)) (node (lf 13503584176538181550126) (lf 8707908158857985982556) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 954846693215076376)) (node (node (lf 7046766601) (lf 131956429127776) (lf 7046766601) (lf 7046766601)) (node (lf 8120885273) (lf 8191246156226359771144) (lf 8120885273) (lf 8120885273)) (lf 2023639) (lf 138554572365948))) (node (node (node (lf 1351813) (lf 8264852999531353325596) (lf 1351813) (lf 1351813)) (node (lf 2023591) (lf 1135043458961997944) (lf 2023591) (lf 2023591)) (node (lf 123709958095056) (lf 8559982882616152113166) (lf 123709958095056) (lf 123709958095056)) (lf 3162383)) (node (node (lf 14429659287) (lf 9297915704756752678942) (lf 14429659287) (lf 14429659287)) (node (lf 4362592315) (lf 806234502648332300) (lf 4362592315) (lf 4362592315)) (node (lf 128108608430249) (lf 129757271130206) (lf 128108608430249) (lf 128108608430249)) (lf 3227993)) (node (node (lf 1843357) (lf 9150539916047970631720) (lf 1843357) (lf 1843357)) (node (lf 7449747535) (lf 7305541231908302716936) (lf 7449747535) (lf 7449747535)) (lf 132507192074449) (lf 783713205909569566)) (node (node (lf 163834346553390) (lf 900825490267832366) (lf 163834346553390) (lf 163834346553390)) (node (lf 14967070931) (lf 6936615359831718608908) (lf 14967070931) (lf 14967070931)) (lf 17114816731) (lf 9150287705672744402968))) (node (node (node (lf 13356032135) (lf 131952939335708) (lf 13356032135) (lf 13356032135)) (node (lf 16711688377) (lf 1135039062526099552) (lf 16711688377) (lf 16711688377)) (node (lf 130307766132963) (lf 8560181040999756775438) (lf 130307766132963) (lf 130307766132963)) (lf 3195173)) (node (node (lf 50031738724379) (lf 8265105202209998159902) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 1062947927880466446) (lf 1581121) (lf 1581121)) (node (lf 7315742819) (lf 8707755005684329529380) (lf 7315742819) (lf 7315742819)) (lf 3211625)) (node (node (lf 10773348921001831055364) (lf 1135039058768003112) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15101206729) (lf 84671522357256) (lf 15101206729) (lf 15101206729)) (lf 2056439) (lf 810743599766863918)) (node (node (lf 3154436111) (lf 1135039059170656302) (lf 3154436111) (lf 3154436111)) (node (lf 123709890978005) (lf 129751768203276) (lf 123709890978005) (lf 123709890978005)) (lf 139104664527069) (lf 9150341748868272947224))) (node (node (node (lf 1269899) (lf 9150422815860589019164) (lf 1269899) (lf 1269899)) (node (lf 35738222026805) (lf 98415686901772) (lf 35738222026805) (lf 35738222026805)) (node (lf 9003074085041039229092) (lf 108861986488346) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3522869)) (node (node (lf 12684861595) (lf 1008900885806055464) (lf 12684861595) (lf 12684861595)) (node (lf 1630279) (lf 891811143516471332) (lf 1630279) (lf 1630279)) (node (lf 139104127639781) (lf 8560226107782356140102) (lf 139104127639781) (lf 139104127639781)) (lf 3449251)) (node (node (lf 8412526040113757855876) (lf 131953878990906) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1761367) (lf 8559982879317617229832) (lf 1761367) (lf 1761367)) (lf 16712114405) (lf 1144019867797536832)) (node (node (lf 167130062766120) (lf 1008916280176803898) (lf 167130062766120) (lf 167130062766120)) (node (lf 105785658228184424664186958) (lf 8560181039900245147660) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 1148555360443678942) (lf 8412553050711841521688)))) (node (node (node (node (lf 1335431) (lf 9298167903037351002136) (lf 1335431) (lf 1335431)) (node (lf 1515699) (lf 131955624050772) (lf 1515699) (lf 1515699)) (node (lf 6510338141) (lf 103363622961166) (lf 6510338141) (lf 6510338141)) (lf 3383707)) (node (node (lf 14026907785) (lf 9298185919634883772444) (lf 14026907785) (lf 14026907785)) (node (lf 106115557073053) (lf 990866690986631176) (lf 106115557073053) (lf 106115557073053)) (node (lf 57731273498665) (lf 120959567364166) (lf 57731273498665) (lf 57731273498665)) (lf 3162443)) (node (node (lf 14966579343) (lf 8412553059507934543912) (lf 14966579343) (lf 14966579343)) (node (lf 14027399305) (lf 1112519963803762768) (lf 14027399305) (lf 14027399305)) (lf 132507192058031) (lf 1134990678310223896)) (node (node (lf 101716168319113) (lf 136355549380728) (lf 101716168319113) (lf 101716168319113)) (node (lf 8120967193) (lf 8191291192222633558024) (lf 8120967193) (lf 8120967193)) (lf 1121531563521933496) (lf 1144052853146370172))) (node (node (node (lf 2617319431) (lf 8264898035527627112476) (lf 2617319431) (lf 2617319431)) (node (lf 3825639465) (lf 9150593983432754987092) (lf 3825639465) (lf 3825639465)) (node (lf 15369789603) (lf 7305649321597894688782) (lf 15369789603) (lf 15369789603)) (lf 3293455)) (node (node (lf 14429708439) (lf 6862999530218191224862) (lf 14429708439) (lf 14429708439)) (node (lf 4228341791) (lf 1112503466565697548) (lf 4228341791) (lf 4228341791)) (node (lf 136904835899593) (lf 7674584209669826576410) (lf 136904835899593) (lf 136904835899593)) (lf 3162463)) (node (node (lf 1843393) (lf 8412724196293774934056) (lf 1843393) (lf 1843393)) (node (lf 5302181903) (lf 8559919828922833928200) (lf 5302181903) (lf 5302181903)) (lf 132507124990160) (lf 109962438205480)) (node (node (lf 130303739076749) (lf 1026930677881012270) (lf 130303739076749) (lf 130303739076749)) (node (lf 16846119067) (lf 8190993956846249820172) (lf 16846119067) (lf 16846119067)) (lf 9372081034554964132026) (lf 6641539518842936737816))) (node (node (node (lf 1188972292462395396) (lf 8264925057125391384604) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 9150449853405299277976) (lf 9372081019704308629600) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 130307497681061) (lf 8191291195521168441358) (lf 130307497681061) (lf 130307497681061)) (lf 3309867)) (node (node (lf 8043492070650799079562) (lf 1080987066475216926) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559225) (lf 12013830180) (lf 12953559225) (lf 12953559225)) (node (lf 15906726115) (lf 8707800041680603316260) (lf 15906726115) (lf 15906726115)) (lf 3309933)) (node (node (lf 125905692565667) (lf 1008901985586118702) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107619411) (lf 114358336749576) (lf 6107619411) (lf 6107619411)) (lf 2056371) (lf 131953073414190)) (node (node (lf 7449468943) (lf 9150422829054728552500) (lf 7449468943) (lf 7449468943)) (node (lf 139103053766813) (lf 8559982881516640485388) (lf 139103053766813) (lf 139103053766813)) (lf 1139548161054703836) (lf 131952939302936))) (node (node (node (lf 147336437276676) (lf 1080969474154692636) (lf 147336437276676) (lf 147336437276676)) (node (lf 68723570860085) (lf 1112466082901360648) (lf 68723570860085) (lf 68723570860085)) (node (lf 108203214755541699262988326) (lf 129752707727386) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473719)) (node (node (lf 14832345229) (lf 6641611585233067819048) (lf 14832345229) (lf 14832345229)) (node (lf 127008023060679) (lf 990882085961695268) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057823917) (lf 8560289158177139441734) (lf 132507057823917) (lf 132507057823917)) (lf 3416479)) (node (node (lf 11745435815) (lf 1116998272247857216) (lf 11745435815) (lf 11745435815)) (node (lf 122609976631447) (lf 7305649318299359805448) (lf 122609976631447) (lf 122609976631447)) (lf 16980549845) (lf 136352864755832)) (node (node (lf 483379) (lf 8486511182484352008250) (lf 483379) (lf 483379)) (node (lf 123710025195735) (lf 8191291194421656813580) (lf 123710025195735) (lf 123710025195735)) (lf 9408965512754617893054) (lf 963880281621315608))))) (node (node (node (node (node (lf 286727) (lf 8265096191712208519192) (lf 286727) (lf 286727)) (node (lf 11363464596172608782372) (lf 9298276008120105762874) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 122610245099679) (lf 8560280119092047478796) (lf 122610245099679) (lf 122610245099679)) (lf 8523817025)) (node (node (lf 1216014782356905990) (lf 8412679153700431380508) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 68723570810909) (lf 16577003528) (lf 68723570810909) (lf 68723570810909)) (node (lf 131407277777063) (lf 120957285662756) (lf 131407277777063) (lf 131407277777063)) (lf 3506491)) (node (node (lf 52228882915343) (lf 8412499016312405999656) (lf 52228882915343) (lf 52228882915343)) (node (lf 117661167575174) (lf 1112503470458011718) (lf 117661167575174) (lf 117661167575174)) (node (lf 1135039063399415980) (lf 8707854109065387671632) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 702645114081869848)) (node (node (lf 15503581351) (lf 1008922876307046484) (lf 15503581351) (lf 15503581351)) (node (lf 1108007568553853078) (lf 8781388844198808289288) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 991351) (lf 131956428857440))) (node (node (node (lf 872488965) (lf 9298194924635115274264) (lf 872488965) (lf 872488965)) (node (lf 1564851) (lf 1117010368754810966) (lf 1564851) (lf 1564851)) (node (lf 794717) (lf 127552879132686) (lf 794717) (lf 794717)) (lf 3326217)) (node (node (lf 14161207443) (lf 1144046257217454108) (lf 14161207443) (lf 14161207443)) (node (lf 139100905906333) (lf 1062947927477813256) (lf 139100905906333) (lf 139100905906333)) (node (lf 1621361843598295080) (lf 122059750096976) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3342667)) (node (node (lf 1302685) (lf 1008916278968844328) (lf 1302685) (lf 1302685)) (node (lf 1486246157188972610) (lf 1071984266676387944) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1144046262788374758) (lf 837755301926486044)) (node (node (lf 1044936279962468516) (lf 1144052855360962684) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6241869851) (lf 8707854069482969071624) (lf 6241869851) (lf 6241869851)) (lf 8389615707) (lf 6641530511643681980440))) (node (node (node (lf 10134560903) (lf 9297915703657241051164) (lf 10134560903) (lf 10134560903)) (node (lf 3825541145) (lf 1117024663345496150) (lf 3825541145) (lf 3825541145)) (node (lf 1876069) (lf 8781388847497343172622) (lf 1876069) (lf 1876069)) (lf 3162395)) (node (node (lf 3825410057) (lf 9297969747952281223198) (lf 3825410057) (lf 3825410057)) (node (lf 17114341567) (lf 12013649934) (lf 17114341567) (lf 17114341567)) (node (lf 136904835670185) (lf 8560181047596826542106) (lf 136904835670185) (lf 136904835670185)) (lf 3391845)) (node (node (lf 811043) (lf 9371954888128416448552) (lf 811043) (lf 811043)) (node (lf 184724396580942) (lf 6051171642093026263048) (lf 184724396580942) (lf 184724396580942)) (lf 1007715) (lf 1116985075893731368)) (node (node (lf 129754989961356) (lf 8486511175887282241582) (lf 129754989961356) (lf 129754989961356)) (node (lf 53332555767837) (lf 90169349013516) (lf 53332555767837) (lf 53332555767837)) (lf 8389369917) (lf 9150296712871999160344))) (node (node (node (lf 13490004101) (lf 7896017197248293535772) (lf 13490004101) (lf 13490004101)) (node (lf 138001528610971) (lf 9298276031209849946212) (lf 138001528610971) (lf 138001528610971)) (node (lf 16443580645) (lf 8781641049076476379150) (lf 16443580645) (lf 16443580645)) (lf 3260721)) (node (node (lf 33537051025421) (lf 9298194927933650157598) (lf 33537051025421) (lf 33537051025421)) (node (lf 15369576581) (lf 14899634270) (lf 15369576581) (lf 15369576581)) (node (lf 1941613) (lf 8707863092075386617892) (lf 1941613) (lf 1941613)) (lf 3285391)) (node (node (lf 99517413499013) (lf 1144009974407479342) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430134419) (lf 130851011411976) (lf 14430134419) (lf 14430134419)) (lf 2007157) (lf 864793392365174842)) (node (node (lf 130853629116558) (lf 9150620987438333214772) (lf 130853629116558) (lf 130853629116558)) (node (lf 1135030266232520916) (lf 8707601870102859120652) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 1139544861982818492) (lf 7896017195049270280216)))) (node (node (node (node (lf 548899) (lf 1080981568514342936) (lf 548899) (lf 548899)) (node (lf 103916265447589) (lf 9298167925027583557696) (lf 103916265447589) (lf 103916265447589)) (node (lf 1008928926708973726) (lf 8707863078881247084556) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 8389402689)) (node (node (lf 11745353871) (lf 1080987066340999196) (lf 11745353871) (lf 11745353871)) (node (lf 139101174472891) (lf 1112479277041090568) (lf 139101174472891) (lf 139101174472891)) (node (lf 131407143297191) (lf 130852890460196) (lf 131407143297191) (lf 131407143297191)) (lf 3547567)) (node (node (lf 10671579287) (lf 9371729708147047514152) (lf 10671579287) (lf 10671579287)) (node (lf 14027399367) (lf 1112510068198965328) (lf 14027399367) (lf 14027399367)) (node (lf 13503584176538450182222) (lf 8707908152260916215888) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 810731505138958360)) (node (node (lf 2751766537) (lf 1117010366875762774) (lf 2751766537) (lf 2751766537)) (node (lf 5839167513) (lf 8781496930589865377800) (lf 5839167513) (lf 5839167513)) (lf 2040055) (lf 1144037459983581280))) (node (node (node (lf 1122437) (lf 9298275989428408090648) (lf 1122437) (lf 1122437)) (node (lf 1564823) (lf 136355549610104) (lf 1564823) (lf 1564823)) (node (lf 15101321437) (lf 7305604285601620901902) (lf 15101321437) (lf 15101321437)) (lf 3260685)) (node (node (lf 2080579607) (lf 6862945487022662680606) (lf 2080579607) (lf 2080579607)) (node (lf 9298023808194401632412) (lf 12013633548) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 136905372803303) (lf 127558113624156) (lf 136905372803303) (lf 136905372803303)) (lf 3260753)) (node (node (lf 1843359) (lf 7896161319033439420456) (lf 1843359) (lf 1843359)) (node (lf 15705260170) (lf 76974940848136) (lf 15705260170) (lf 15705260170)) (lf 1144045712696983726) (lf 1035913685531148316)) (node (node (lf 7181131823) (lf 8412553062806469427246) (lf 7181131823) (lf 7181131823)) (node (lf 14832853203) (lf 78074720927756) (lf 14832853203) (lf 14832853203)) (lf 16980599003) (lf 8412417942723020161048))) (node (node (node (lf 11208351879) (lf 864785696924631068) (lf 11208351879) (lf 11208351879)) (node (lf 12416622745) (lf 1080990369439334496) (lf 12416622745) (lf 12416622745)) (node (lf 59930430971941) (lf 7674737325460087685134) (lf 59930430971941) (lf 59930430971941)) (lf 3359007)) (node (node (lf 101165338640520) (lf 8486340030305348829214) (lf 101165338640520) (lf 101165338640520)) (node (lf 12819226783) (lf 891811142040076302) (lf 12819226783) (lf 12819226783)) (node (lf 9150666052578913616040) (lf 7674737337554715590692) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3424615)) (node (node (lf 1351717) (lf 1080990365681238056) (lf 1351717) (lf 1351717)) (node (lf 184724396580942) (lf 8117206978352254140424) (lf 184724396580942) (lf 184724396580942)) (lf 2007267) (lf 116559776407636)) (node (node (lf 516143) (lf 9150620984139798331438) (lf 516143) (lf 516143)) (node (lf 12839366271999406669852) (lf 120955675049996) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139105067180253) (lf 6862945483724127797272))) (node (node (node (lf 7379454317793297612932) (lf 9297969746852769595420) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1126003273486450842) (lf 1135043461646352504) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 134706081079461) (lf 8781713106670514438158) (lf 134706081079461) (lf 134706081079461)) (lf 3391797)) (node (node (lf 1279072875734867994) (lf 837764099965665320) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 15302459524) (lf 15972810803) (lf 15302459524) (lf 15302459524)) (node (lf 200119438647396) (lf 8781541995173441486908) (lf 200119438647396) (lf 200119438647396)) (lf 3391859)) (node (node (lf 8412490009117514285188) (lf 1135006073687605300) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14832804051) (lf 7674539163777948139528) (lf 14832804051) (lf 14832804051)) (lf 7852564533) (lf 131954281373760)) (node (node (lf 167130062766120) (lf 9298276004821570879540) (lf 167130062766120) (lf 167130062766120)) (node (lf 1135030266232471708) (lf 7674737324360576057356) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8523604031) (lf 900822190256504856)))) (node (node (node (node (lf 1335429) (lf 8486511163792654336024) (lf 1335429) (lf 1335429)) (node (lf 1098979476296319140) (lf 1144046259633373248) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1843297) (lf 8781713105571002810380) (lf 1843297) (lf 1843297)) (lf 3318163)) (node (node (lf 1171593) (lf 8486529180390187106332) (lf 1171593) (lf 1171593)) (node (lf 106115557138605) (lf 891787500996575240) (lf 106115557138605) (lf 106115557138605)) (node (lf 9076870067985174806694) (lf 122058407919676) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260743)) (node (node (lf 10671546511) (lf 1080962877890134056) (lf 10671546511) (lf 10671546511)) (node (lf 114912455614601) (lf 1044949474772582480) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203907735787) (lf 8781713150650979549278) (lf 140203907735787) (lf 140203907735787)) (lf 1008889888743620632)) (node (node (lf 92919941079177) (lf 1117015864433901664) (lf 92919941079177) (lf 92919941079177)) (node (lf 8120967253) (lf 8707754990291166740488) (lf 8120967253) (lf 8120967253)) (lf 2039929) (lf 139654083993726))) (node (node (node (lf 1105927) (lf 9150296715071022415900) (lf 1105927) (lf 1105927)) (node (lf 2023575) (lf 8265105231896812109908) (lf 2023575) (lf 2023575)) (node (lf 6913040483) (lf 8707556835206096961550) (lf 6913040483) (lf 6913040483)) (lf 3211535)) (node (node (lf 10671546515) (lf 1008900885134966814) (lf 10671546515) (lf 10671546515)) (node (lf 4362592303) (lf 891811141905858572) (lf 4362592303) (lf 4362592303)) (node (lf 136905372803301) (lf 129757942218856) (lf 136905372803301) (lf 136905372803301)) (lf 3195229)) (node (node (lf 15101075613) (lf 8265105207707556298792) (lf 15101075613) (lf 15101075613)) (node (lf 5436465167) (lf 7674476113383164837896) (lf 5436465167) (lf 5436465167)) (lf 132507057856721) (lf 1008893187278503966)) (node (node (lf 163834346553378) (lf 1080969475362652206) (lf 163834346553378) (lf 163834346553378)) (node (lf 16846151899) (lf 7305550241306580729868) (lf 16846151899) (lf 16846151899)) (lf 17114816699) (lf 9297861658262689251352))) (node (node (node (lf 7305658333200028598407) (lf 1116987276057837596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416524441) (lf 1144046261780856928) (lf 12416524441) (lf 12416524441)) (node (lf 15638241507) (lf 8707754993589701623822) (lf 15638241507) (lf 15638241507)) (lf 3326245)) (node (node (lf 10404369013426366930962) (lf 9298122870339612098590) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 532541) (lf 1071955127135223822) (lf 532541) (lf 532541)) (node (lf 893035) (lf 8781541981979301953572) (lf 893035) (lf 893035)) (lf 3309929)) (node (node (lf 95119098552483) (lf 1144046258022760488) (lf 95119098552483) (lf 95119098552483)) (node (lf 16174948553) (lf 90169080578056) (lf 16174948553) (lf 16174948553)) (lf 2023603) (lf 837765197531136046)) (node (node (lf 4228243471) (lf 1144046258425413678) (lf 4228243471) (lf 4228243471)) (node (lf 139103322218715) (lf 130851279847436) (lf 139103322218715) (lf 139103322218715)) (lf 139104664527037) (lf 954857689203769368))) (node (node (node (lf 1155085) (lf 9297996768450533867548) (lf 1155085) (lf 1155085)) (node (lf 35738222026781) (lf 630578718045208584) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 114359544709146) (lf 1892455) (lf 1892455)) (lf 3359031)) (node (node (lf 14832345243) (lf 1026915284315570216) (lf 14832345243) (lf 14832345243)) (node (lf 12027736550504854511682) (lf 936847139790258212) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 130307900350637) (lf 8707800060372300988486) (lf 130307900350637) (lf 130307900350637)) (lf 3187075)) (node (node (lf 3154452519) (lf 1135009372222488634) (lf 3154452519) (lf 3154452519)) (node (lf 6376054867) (lf 8707556831907562078216) (lf 6376054867) (lf 6376054867)) (lf 16712114389) (lf 117661167083606)) (node (node (lf 20401618984) (lf 1117002671233892410) (lf 20401618984) (lf 20401618984)) (node (lf 105784551419033653416149022) (lf 8707754992490189996044) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1148555360443678910) (lf 8486340027006813945880)))) (node (node (node (node (lf 1335435) (lf 8486529178191163850776) (lf 1335435) (lf 1335435)) (node (lf 1564857) (lf 1117009269243183188) (lf 1564857) (lf 1564857)) (node (lf 6510338129) (lf 108861181181966) (lf 6510338129) (lf 6510338129)) (lf 3178761)) (node (node (lf 1712269) (lf 9150620974244193681436) (lf 1712269) (lf 1712269)) (node (lf 139101174472877) (lf 990890333439754248) (lf 139101174472877) (lf 139101174472877)) (node (lf 66527500754985) (lf 127556637229126) (lf 66527500754985) (lf 66527500754985)) (lf 3195211)) (node (node (lf 14966841503) (lf 8486340035802906968104) (lf 14966841503) (lf 14966841503)) (node (lf 15638012041) (lf 1071977669606621276) (lf 15638012041) (lf 15638012041)) (lf 140203907735727) (lf 711654512359882780)) (node (node (lf 128105521160357) (lf 138554572636284) (lf 128105521160357) (lf 128105521160357)) (node (lf 1549304248956272724) (lf 8560226073697495678984) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 136905708437688) (lf 5829873772398985314328))) (node (node (node (lf 4764803079) (lf 8412471988117571960860) (lf 4764803079) (lf 4764803079)) (node (lf 3825639449) (lf 1117024663211278420) (lf 3825639449) (lf 3825639449)) (node (lf 15772475619) (lf 7674584203072756809742) (lf 15772475619) (lf 15772475619)) (lf 3326223)) (node (node (lf 14429642887) (lf 7896017198347805163550) (lf 14429642887) (lf 14429642887)) (node (lf 4228243487) (lf 1112510063635562508) (lf 4228243487) (lf 4228243487)) (node (lf 136904835899561) (lf 8707601877799440515098) (lf 136904835899561) (lf 136904835899561)) (lf 3211615)) (node (node (lf 1008911880251736216) (lf 8486511172588747358248) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 7449862223) (lf 8707493781512778776584) (lf 7449862223) (lf 7449862223)) (lf 132507124957392) (lf 954855489308098600)) (node (node (lf 130304812884109) (lf 1035937877135769646) (lf 130304812884109) (lf 130304812884109)) (node (lf 9224371956933029675162) (lf 8559928838321111941132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2072701) (lf 6862900447727854010392))) (node (node (node (lf 1188972293469052934) (lf 1080959578549895196) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1531963) (lf 1080990369707769956) (lf 1531963) (lf 1531963)) (node (lf 15369789605) (lf 8560226076996030562318) (lf 15369789605) (lf 15369789605)) (lf 3326251)) (node (node (lf 8043618172539944263818) (lf 9150593953745941037086) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115624304824) (lf 11006828580) (lf 106115624304824) (lf 106115624304824)) (node (lf 16846266603) (lf 8781587017975575740452) (lf 16846266603) (lf 16846266603)) (lf 3342701)) (node (node (lf 99517413531813) (lf 1035923583350390830) (lf 99517413531813) (lf 99517413531813)) (node (lf 14430150867) (lf 120955406614536) (lf 14430150867) (lf 14430150867)) (lf 1859795) (lf 1116988374428614702)) (node (node (lf 131403384938639) (lf 8265006135112823734324) (lf 131403384938639) (lf 131403384938639)) (node (lf 139103322218709) (lf 7305649320498383061004) (lf 139103322218709) (lf 139103322218709)) (lf 1139548161054703804) (lf 1116987275789402136))) (node (node (node (lf 11611119757) (lf 9298023790048298139676) (lf 11611119757) (lf 11611119757)) (node (lf 68723570860061) (lf 806222407751811080) (lf 68723570860061) (lf 68723570860061)) (node (lf 108203214782563847118569510) (lf 130852219371546) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3506487)) (node (node (lf 14832607389) (lf 6862972514117985091624) (lf 14832607389) (lf 14832607389)) (node (lf 118210990497927) (lf 1062947929356861476) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104396091565) (lf 8707863110767084290118) (lf 139104396091565) (lf 139104396091565)) (lf 3539325)) (node (node (lf 15503532199) (lf 1135012670757371968) (lf 15503532199) (lf 15503532199)) (node (lf 122609976533143) (lf 7674584199774221926408) (lf 122609976533143) (lf 122609976533143)) (lf 16980549813) (lf 1008922874092453972)) (node (node (lf 1482931) (lf 1080987068354265146) (lf 1482931) (lf 1482931)) (node (lf 140202833862875) (lf 8560226075896518934540) (lf 140202833862875) (lf 140202833862875)) (lf 8523849849) (lf 1008916277895102488))))))
set_option maxRecDepth 524288 in
private def p23957 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e46ae81f69c93087c0f24e47838e267a71fc599181909b610082cb04d938262ac84e3092a14ba5a5cb4b1c7e2d2c19e83311842024c70446cf8dea1b3a704cb4b0662025c7048b5c9c8b2f340768ca49c1332ac2e28e09179919ae346866a9c870d7c2b24e41832a351271fc33119251bbe37785488ca71b143294e3d879e38ee35b86aa96972d2c64846db8db61be435540619c0a01e202fc0610002017a71bce3707cd38e61b8836f1c4938de1b88e3586de38ba6e0c40d0b2a3702719c53506b50e162068595017a0e12718c17d03c909ae100826a9b9b0eb46e64e2f9c4a0cba6dfc5951b7d389627184e10ac92d2e5a585c519412d2e5a58c909c1f0eb46c984109697383c04f8b4a9a7b34f436d4e0f9c1e326a701c5f308212d2e7078e251936028470186f90cc60b5c0f981d118ae2edc7048b4a9c5b15f42b24e2b8b6209aa714c25305bd389e6ad86d89c4b024c7078097013233dc5f78e091721388e34686329c43198c0f946598cb21bdc33046b78df21ada70fc413076a38762ca83849c370eb42084e1988520d4270bc42f01fa0eb420883e907d617c470ac57d0bbd384e0198e1188d60bba707c3231942383627686db0df2382e3558e069c13009c6fc4e0788560d42702c6330d1a1acc1a84e038c561b6c19184ed172e2fdc700c02700f137fe1a88dfd83ee37ee33486b09bf30c8c6f34df78b2a164420a4df58b2a16442064df3845215842494df1804e01726f7c04b06260c226f6c1e30a5d37ae0c88d629bd3053c0e24de79bc601e26f2c2050406008a6f1cd2909d937862128c049bb3009c6ec4ddf890a377618883089bb7009c0e58dd9832a3582334c6c30cd1375e08e840e9bab108421584271a05374e08b811b047137460bc8d1c8dbb1b0c36e4dcf806a0bc26d2c329081d360e28b832e9aff02e41c1479d8b220b346c145f98b2217e23cdc1ff049e08523bac07504d3080413447738f361e743b985ff0ee91e76303860d0f3932566d287928c6b18d437b861e8ee31dc464a8d7f0f15373621783ea80b701e431586f90c42016a353c6a7064d372e03c83490d0718cc34686b284d30b2c134459f8b1e167a325c6830e02192c077472784c2039c39348118b1e2042311c6f30c45368e6d187308b47163c12a84c10b4537262c785a29b8f078c0c385269b8b18dc6a0c6f90db51ce62c78d408e131c241ce873884cb07f406982649b8707f41324771992a1dc2403c58f100d204626388109b8302f46dfc35f070936f634a86f30c7136ee35e86f70d5119c637a86709b730b3c0f14db78c86082a6d9c2c51b6536d622a85648cf707f415e80d30b0e0924057867a9b6705f40f14db18b1e09642b984c30b3936be2ad85e09b5b0b442944dab8f0e1e4c308876e89f715ec27d4d8f80e2363a404c2530f2f0b1c16f476d8eda20223c7c7870c0a1e5a33dc109043619ec328476d8eda1e3a6d1c72d0c161cca33ac2cd1b45186e30d8674841707ec1054da98b2216ac2fa4da783fe0a6c125857f042936963ca860d0edd368e03a8da1840216dc1384d9f80e2071c038801f002613f46cec1710381366e27f85e28f1f1dd4308878e9b2b01cc6ca4d998af6178210cc1ff04311db630286070ed912e625c8d9786ae15026cac51f03cd1bb603a82010dd9364e2d585de9b2307fc12582149b1f13fc0e34d8d89fa05c227dc4fb0bbd325664a878d0c1a1db264ac60b0c221dca639cc7301d232526c5c57f0bc13626130876a8ddb0b0c13446d18dda1b426c3c58f0af209442ce46438cde190a6c2c439092919be37e866e9b0716dc2fc46779a72083230ec61d0cee086a365c7010d9519162c182168c331864322421783fe085a6c0c0ff0bbd1e6e3cc879b0c061dc26bfc60f0f3135f626b84ec83d316ac2fb41e783ce08b40f44d7b8fbe0e5c3eb4d79816a033a0c4c1490311179e1d980dc8bc7179c2a685e29aef165405a835f070535d62c78575100d35ce10082688b43163c2d04d718afa179239fc7430e8e0e5c39f4d6f8b26060c22084929adb15342ad83728b4309642bb85a09337284c537860314e11b5e4bc86071335185e30b86d69ad7094c0d58d69845a0b7a49dc2550b4524d601982ee8cf71bd433d481b8b1e204612c85a290131e6c3c586090ee11b5636d86f90da906b62ca8517065e0d9420285b5070608bc2fc41a9835208840d6480784b216821c5c807101220441c5881a9263096c2d1492f925e24ec4a1838b126924be4978937071a24c2497c391072e24ba403c805101a0e34403480587220e5c4024d67830e10e42494d658aea166a6b1c02b1ac301e46afc1f11abb18ac37c86629ab71bdc32c46b98dce1ae26acc57b0ac9355e014819300b9197630b865c9aab136c1974d53876a15926a8c53309b6141232dc6f90cb5353e0218d4d83b202226a5c0891a5734ac32d4d4987720cba6a3c18f1a8b00fc02e4d4389b2074c0d94d418ae6167a348c6f70d2134fe32a8d3d8df2188269dc4d709d534e610d866d0e0219da69bc6590dee18a269ac043011134ce0448d31864606ca697c6f70c6934b606582388c8f1bdc3234d2b8df218da694c6dd0d8618c2693c44f09d505962c9817f047105660ac8165004534960c384969a4729a424e89529a4305fc2494d1f816a0e0a68ec43708f5346e0ab81610045) (q (ReplayFast.packedGroup 6 0x14142d68ee69ee3118c6964e9b806a399474d43279d160e8c1934f6f8abe13927b6c03508d60bca7b5c4df09ba0dc47b4c36f0ac93d9e31f86b29ecb04142084f6389ae113c2758f5f0caf195c36f4ef580523bd43778f618c4e1aca730c4711cc13d7e0a181549ebb1a543564f5b89ae3d6627586db0ddd3d5e6a084ea9eab1b74358834a9ea7009c7a8c4eb1a5201e27a7c0271e9b1bbc7a5c68300f13d261d3869e9e8f04742084f4583e2022c7a1cd2f0cc13d0621c83089e7f07446978d5b1a9a3cf60038f269e77136c2954f398622384a79bc321126934fe69f81549e6b0de41fb4edd86763b72799c3b7076a3c7a34ec4d709d61b7434e443d887a3cc60c0814c9e5f135c33f4f2d80860cf404346a18d2a1a82795c4d70d3d3bbe18f8eee9e5307640454f2789ae06ca77bc0e11dee03726a6c3431a993c9611981e48b6f0fac1f4857d0b5a1592166c5b7059a17da6a5cd4b1ced3c8e1af83729e430ef41dd8f1f88b611b42b24f1d8b821b82193c6b9064d3c6e6a081a29e331444361863c9e2f11ac0b84f15830611040a641a389a613aa0cdc19b034515ee2bd84749e270cfc33f4f118282350a787c1df03c208e2786c3671c393a6e74d8ee89e1700fc73fc33906f239fa784c3ad07cd1a2633682088a93370c34485489e0f052411c4f05809a3c0e02782389cdf0cec7374f019dd20cba77fc01d02e13bf602a82389df7136c6a4c0751a913be61f680e11def0b2c3474ef583263512779c1d1028634ca778c1bd0062020276bc5791dad3bbe2318d849ddb11e45114eeb8682041c0454ee989be3b9e26e85649dcb0de417c4e7789b2050c73b4ee38b32108452246a789b2380471186a69dc31ba42b284df065d3b7e11781e89da301cc29884db08ca3b4276ec4d90d3d3b6e29f85049db30d047154e6989b614c47344ebb86823aea76bc2510b3d3b56010816e9da711c47284ebf831e3afc0ba4ed188b23b1a767c18f1cab380472a8df09d9b04440484ecb88b611b417186e907da13d41974ec987761592763c5031d8b1754374832e9d870b243474ec19d7e3902716c3611c593afe72a8e009d7b18ac7004ebb820e021a75ccd2f1d551bc631886290cba34bc3784eb7862611c46c24eb58056050c03e8d379a6e350a759ceab0c6e18ac03d4e2d8b5e38b2758c03508e20bca757c127012136d62308db49d5b10e42494eab83a234d2698cd311c553aa6368867c9d4f072c0f843d38b7e0f4a752c35f070539f61a18e7c9a5b136c29885048f3716143cd40cd819a34b2745c3a31d153a8e711807c9d430fdc36086969d3f11b4284857d05e53a762be85e09d370dbc1794e998d22187a74bc007010902ee05b80bb00453a566a08e938b8613ba748c14303653a3e24283049d1b113c2514e8b88320f3a744c58108e93a1e223836d05e53a1602580229d07170c2764e8183a23a0431b80889d03196c26b81d10d3e003c0d94e7f8c3e1a4417c4dd183a2352c6e84e7d8072353222cc14b08b139ee37086cc9cf3377c188801105e139de0ee81b29ceb05240114e73864a0f42738c45f08e61592006c647074e035c006867e9cdf11e417d4e6d85f6144436186989cd70de437a4e69890a14a222cc4591ccf12042224e2b80720222704c051012137ce03c80010111374626b8d1d83a206d2402c5b7059a09aa381c1d91a691c0626981d90a251bf62178e1a8df3121418446f780a2377a37ac04305f11bce01c86291a5e0222378c089000e06ca2aac5551c111bbe198834a8dcf162c6e846c9873a2012362c58b1a3911f62c5847c88ff162c23f447b8b1611ea17bc2e105ed0bee17082fa840f07ec103420983f60822106c1fb04190be617082f88d1f080471546898d1e1a22346c6f50d91197e346865e8caf1a3432b463f8d1a18fa34fc6f90d3d195637c86548c9b1b1432646e18dfa1bba363c6fd0d8d193e380864e8d7b1b9c38146b58de61ad234ac6f30d2919fe37b867e8d4b1bdc37046a38dee1af22a4c6f10a910c9e35183268d431a84193469f8d3e0c9a34ec6a5064d19fe34e8326843719fc10d467d8cfa086a33cc679043534d619e8d349b0b00bc1774d7f86ce35fa0f4c59103d135d62c98d848bcf01d42f349318b1e24c26b2c58f1ac924ee2c7893a9acf164c6b340df80ea037a06dc07501b5038603a80e081c701d4071409180e602422fac5910be909c6100827084df080413745fd8b2217f22fbc5910bed037603a80dc810301c4040459d8b1e16722cdc58f0b3517ee2c885fa81570814055421583fe085224ac593092934962c98d24892f164c24b44918b261242690c5931a41124e2c98492829b080c0a64d1f8b2a347a1c0c59507010e262ca8388870716541c143878b2a0e1a2abc5571be512fe25f8d748dcb1b94360c6e70d81399601a83711caf11cc17946e98762395a361c6c30dd1398e22b84670ac9398619082ee9cbf17b42894dd7875a10bc6eb4049808e012411c4e5d875a10bc20746278d1a189a72dc599145518ce319868d0d660d2a0cfc02b190105d601f8df082db067c11c401782ea005c0b64e5986c20efa72bc3af0ac9068e0d182388d03086c34786808c931be43244e558c4218ae37c862a9ca7058c0d44e51806a0bba720c0271c81393e1d683e89c9b16d42fc4e4b8b9613b26aec027032a) (ReplayFast.packedGroup 6 0x35943234e6b867a39aa7d2c33d1f49400624e9000a00b15a480246e7893a1b9a84ec12505a2024214cc2990f19426e01982ec816b02d46df445989c211626bfc5951afd084e2b2821302e542661d9832ea12f0ecc07b83eaa12b0b140f550939e963eca848c3a307ed36b66d68526895b10e42568d20a11f0eb421783e89b9f11ac6e7508d80660202845c3131b09422618e8d84a10f0cc417d4e6f822a0ee407a80dc9a9f010c19e8e6f1a9d421612d859ea1070cdc7bf50818d5234bc355865b03a23cf679e900a87af0f5c197507f837a14227b1c0291ec541f6014818f204d41ee2bb859aa0f3001c0aa507786de0f547175075888e3942839c31b20e311ac7284f6383263d8a837c03f1dc93e2618d8f88a0db0c6c23182ee8d5f00fc31486911dc90f3e1e783330d721aba835c02f06260bb2834c0292025419e0c7803900523bce02e861f1a5e188432d8ef29a670744699506586be0e02761c2951d8539d602a8e749dcb0ce477250638bf61e7416382aea0c3148c197505f8ade082a6e3c32d00e6371c0f3505d83a2308a82dc0af1b6f36dc0644de99bd2082282cc56d0415206e261881aa0af095439c50558ae6166a829c671041541462d48dc2a09f0b442fd504d859209c2825c2c90a5541266b68fcc8c8f007c0098ed7103605c206bcd5b0c8e06d40d883250016035a6c8c42f027d1e3e3c787928e471d6409987229a6318a469786310cba34c23c6c5851b211e0e3c1878d07961dfa823c32b08660fa2822c5db0a0d1e0e82283c707921e0a822c729078a1cca821c0bf05fe36fa3cbc2550f2d39be6de8e6e8dcb08bc1c145158a2a1b941fa408b81163d0c0f950418d561bba79ac3a31e69090e0f8824303e540fe080902aa07b03b403d503b8286350a807c33700720654807503980f218ac35586988bb317642b25035875a40d281bc051004540d62168410a05f39f40ec902e9f7b402c6978fbca0670744818d00b205f3d0c0f8502b806240aa816c1d103e140ae0dc808085130b5c14446f989b21be2814cf6106a1409e01f90110ddd40960a68022a01313640a18511203606ca287c0510d62402436183250a1d408e0218e6e801b098426c800ca04338ec1e8501f803a35bc184501d86760bea80dc65f0dd5406618b901780960c226c0c3e707d215442ad8d80a02b10e42485013866e00e41a590119ec20172807c34b1ec237c26a2c03f1a8a3a64737500d9abe01ea144c5c70511043e052810f01b9402e0e8808888df11bc22e8564a0131ac435486c30d460fe41fa810506ea024418681cb08ee1452803c12f01213ed620d8fb485e300bc178500584820832801c1fd057a1a02800c17908fb10dc23e4fff853e178a7fec05109160c227fdc3350699021e19e80869fe311940de8d2c9fd7135c1a686db09d53eae18f8d848deb0c3c17540878d2234bc02186f5010e0dd47d54f7b9ef61b1217dc03f05f538467f58cad1fe218b43118099185602845b3809f17ae009c01c8e11006a323c7fcc18f00b938467f58cad1fe218b4311809918560cf465180a116ce027c5eb80270072384402e4ff19fd632b40508ff116cd3fde05e83829feb0c3c1764ff39d461aea7f8cfeb195a027c7008bd69fdf10c41ad4fed8afa0dca708c195031e32e464783111c213fae7f58bd7066e024c6154feb9fce2d9c19b8fe9812e30aa7f3c02700f218ac7054efd80a63bf27f2c6830ddd3f8e09180e2869f10ac1a74fe180660bca7efc9970736261a357c6af06913f7602883069fb702d470e4fd980223bfa02dc039004e016a7ebc2fb1eba0d2a7eac02102e13f4e26281a89fa300bc1794fcf867a1bd27e6c3df0afa17727e5c10101013f261848e1c92d739c44b4c03505e509de4b48277109609d4427427792d209dc13d896a92d321344b4828112e13f1e07f82ae92df3f1c4bf896f04ea25da7e3cfc712e209f44b54fc784f20a0c4b44fc598aa041c6634fc3866e02227e0cacb00722a2a7c7cf8f14fd3efe0c889489f7b1aa41a5445588aa1ba27ddc03900862cd27dcc0431f1d289e05c80229443122c18647ff8b2616442974085807202123fec7fd14421ffc1c8880294430e541c98a2a8ffb28843fe839d144d3ede20f8fb586660d3a7d9c33706953ec61948a3d8b2616442934a3b805228de01c805c8d93014c184438b87161b2451b8393071e28f251bca3b07322912364c39b0d920e5451b4faf809201ba7d6c4d3066a19fa1fdc10506ea0fea7d5c105081d3ea6355834a9f4f0e8c199869e9f4b010c17d4e9783a207cc33186610cb634bc74b8f269bc7378c03e45e781ee179a7d1c3b9022a103a7d0c4d7036d3e7e01f82f89f3b061c2494f9b8772037a0c0c0231bca060411c45ad8b5a16bc1974f99802200740b946f983a606d218cc31900961be27cbc0fd07d1168625f85a105e13d46015844f1ea13e5628d85fa9f27360c2fb4f918c9e19027c7c33706963d9c0444f8d89b6141a7c5c5ab0bf13e2629b835a9f0f0eb41974e61806a39827c2c02b00f13e0e19184ea8d330cd41a544a38946185c34c4f819eba1bba7bfc429068d0dae1b58ee69efb369420682d30bed3dee0a2817b03653be677c80dc9ef30ca42824f7781ee0ecc1f44f7586520fa206ac65b0c56135c34f807b00f2035400181b69ee7163c2654ee78a16))) (q (ReplayFast.packedGroup 6 0x38e671c8f869f9f422c744906a8883101487441838306110424a4ea186820de47508fcea36315dc79140ef841603bc3268672a35f12dc2ce44af895e166c6e4854f0442124a8d6c4b71ac946ae0738c18a353137422251238466448a8d3cf1f211546967b383509dff00b477f806ea3470ffc19751a188e200d40b7519f86ce02e4055519d8aee167a7c0cf81210d03563158079000a03527a8c02b1ea20c8c7a5519b80a20c22779c18f1de5466607d8ef0a32f01cc19751958d321aac7a5865b231b000c6a150ab87720804102918c9de700e477950378bb644527dec19520252bae34c8f671cf92b9e0c78d62955f01cc1018205206d2a5607b90aa8e8f136c7c3406795d62a540338a830e8300e419b8fbc8e1708a410e81ab2325019e5738067155e2b72033ceef15d24654114821d1dde053c0d383130ac608ac70e85530b3a0644033806b0e8e1d041ca870aa32b36140a78eef045208740d38191125213f44784aed8056424a54aca95158d2abe769806d23252a565738aed152a2abc101820500e6008c01b91771caa2a0a54acaaf04060814039802300a245dc0c59193152a3d3c5415193840607fc2388170955f024c557519188c60c441774ae795ce00bc019918f868a028a8c6c11501c52b9e573802f15052b9e0198aaf004a01e431586ab006a2b740c78033155e00446b181cb221e3edc573518b9a86074c8c4c65903e145de0399176a30f1bbc56751858d561aa43158d2f1be5460e0e991829e87118c28141ef9e8607ba8c1c1d115ad460601c900a9f1f29fc0e88f8ea2ff0cdc84086eea04f34ac8694af5832a409a54aca95031e2bd27dcc1d11f7145ee01981bd22f545f603880331bc92bb61148227043a08ac576517b840607fc23881729e2f080c0ff8f16a2f30c448b44e85840608147425177808a459243fc3b901c521c643f827d10e1019e03280671bc902060df8080a2eb1ac470350ab876642aa866c20103fe43348ba8a0104ea27928bac20103fe09e414189daa19b08040ff89df13e209f45074ee79dce1754285502580a201cc7ee83091afe12248124d299a52068a80fc05100e63f7480f90cca2e717b45f2517186420bb28b7c31120e13dbe2ad8f6ea2db3a941f6516b887e124a81cc6dd0d623dfa7a6c02b1e991186013903888ab118422a50a78d623ed27d3cfa7214d440e881906ea2d3118c175501d8d2e1b041fa46a185c20e8c350906e894711e40c9844f094640728b3c0031e4d45960178de4a2c7166452951038d2a440a8b0c55b0bbd457e36d81a295db2bb45758238949717b45254a6988f216645344b2b866a0ccc6084b2996522cac11c4daf8aa236ba639cc7301ce03b463c4a1d943a20041cd8a2ea16f038c06e80f504d517662e985d890f721ec4498603112928b65178a2d093e24a27b2d0b716b13b562f48f648527005c76a8292862f012c18b8306a2bb10a42118ba2a2b70ca41f65159866a31a28abc39b10ad393e2168e4ea2ab061c265436b9ef20daa8a9c5db0a1145461be840ea29f2e040748b68a29b0b1c295514b83fe080c0b55149815215928a3c7390b3e15dc1f65145877e0cba8a1c4950ab217e28a0d10d0d861ac434c513f8bfe0fd289ec423068d44ee2e190ec8617012c18551398ab61772552caa5154608e289bcefd06fe0c3289ac87d0c1a228a899c43307d544c62c8852ca25f0e8c1e64487890e1a62149c29301c144b60ff8201055144ae19283cca2530c8c27651278d2239aa378c6f100f13cf603c86310c5219746978f3ca24b18e434a8e6aa24708840674f09885a3c22890c5bf1af9035e13080d6a23f0ccc65a50c981ee432288ec2c3051e1a3a6f1c5c31bc5446e14f813e9a8b06546a251198296008a0cdcaf715f2066a44cc4a11131443619a910ca22f09e40f9511581fe0fba7d8cfb11bed444e21783ad1c05444613086f8a21f0474048510d89a614427aecfb71eba3b92885c5950b22104a884c5cb09dd441e3568e06a20b04442f351038d5a3eda880c2c505bd43fe16281e4a1fb414c34250eb9a86196487550fb89a60cec33f50f989a60cec34f50f7858e17ea87ac3751f3d43ce247830ca1e3052c22250ef8b9643b626984eca1d7074c0f950e98a4a0c32873c5e90a5d43961518170a1c70e1c1c54f25845e3c92870c6d90006356c7934e498442392286fc1ff040605c286ec4d109d9436e23c90c6a1b30d2c86bcdfb03e143560ce8197047107360e681cf0cf1434e26b8e9085930b240f250c789b2431a868c1e11c11433e36e8d3aa19b35fc0114fada19a13ba092c1e1024a0242243cfad0d5105b60cc816c8313121c0c450cd83ee432e6a08662a1930ecc06f50c783a61442862c02d0389430e35286d8a18301cc022802d1bc93b5600a8ed4a17f07fc101817287a30e9c07483d0a17b16442ca811d082942ee2c9859500a20c3285cc11101bd42de0738b549a270cd41998d12a16b0cd41988b989e973d2c1a550b38b260c32858c50306520f9a857c33b1f3d42b619983ab0cfd3c4e1d184d91e2542ae102820101c142a619a8e109d930ef476450a78d563ed2359c57f0429197e32f86b2a14b083c00b50a38b2a02f411c4f738b263dca850c5db01fe373272fc33f1cbd0036075800ca0c736a48314df3866e37ca84fc3351efd1e0e07287828c8f) (q (ReplayFast.packedGroup 6 0x1884312807f1a8219a441f84ef03ee09ec2df82d5055a324a1c8d17d1fc2410c01b8add0aa60874049859d0e8248dc56589391296355c1c890289f1f2a6c0498f8e9f070c3c49a4f59813e2ba26c6c2f5045208ac04a805722f92bce04d8ae99eb22b1c0fc8f5915d23e0c80781d1247a2c5c5798b0500860cf475590310c6e3634315865b1636459e8b3807895e707e47ac8ae91f06403c91e8229044e078c579523d83a2019c19b84d71e7a000c00081b31f8734ac7e14af3962e07441008deb15ee00b474280750e921d5c5798261192606ec58d923b088e422a807cabb15562a0c0334f8395d23d647c18abb14f21d045554f8395d23d640fc8f8300ce384c58b840b1bb13e0e5748f5903f23e0c58b840b1bb22a6a7c1c1f91eb23e0c5518ad3004e1a0a7c1c1f91eb2087411481ab1f0629fc8bb923a9f073804013900f0c623d2c91b86dd1f05433e275844721112ba605085331eb207e45748ac31646384c8c38ad495d3087411481ab15d2433c53c8a7f247734ec36c86df1a5e356c71192399a6601e2867d239219e2aaa91cd2391582433e70090cf0c6148e60ca90ca9eaf40c40f883231eae198a865c1d11a76432c0f84ae9a46e2ba48bbc4470452089c10e822b154a113c8bb8a8aa46f111c569844f22ee2b2a574cae9088e113c8bb8ab5230f07446ec5177806a437a7accf59210314cc808c4e71f67019c5704f818cc63a4632d8e909b1b139c033820303fe062c0c88af7005a36340b54f5983f202642a04e1380ce2a6c2998aa695bb473c1148227043a08ac552819115151b8601890de83f314c429a8add03f2384c3704f179a5e3f0a709c5310a6a2c6c0498e13150629fa709c093045208ac78b917d006e015c1888e131596381c0c7802920213c5e298853516362a0e19b9081069529d621189c48dc314d457041f983f2028a341c3371e7907e658d850d0dee07e21aec6831c0107e6570849903f22a0c55b8a7514f20b84198803f1f021bbc26b86ab0d523d646a0865b1e561a447bd84371afa169c17c86cd0ad60d743704a839fce2a0a56ecadd03423c5a56ec09b15b91b6e36d834c95bb0c64298853516362b745828af722ee409c5684adda46e025c56e862b0d563ecc8c3523796362adc55a91771556409e0e890271d552b767c28adc88170744568438988160b4c05e85f90ab60e22271cddf00220c4474784e305da0bbc1af8e62a46b0afc057861c9e0311b4780523394aa17fc52b4bc9911e2f244515231858e17e21e2c883111e0f14452522f8b6a354a0a4c02d0291022e0e8808aa45b0cac011522b858a0602914c3b3075e02aa8b6c36522d905260cb814898f7166463d4265857a099243ad22910ea226a914d229107e126c4205229893e128444b522788ca132a455c60b0c0222aa912c32b07d143ce64980eb18ed348e64b8423192522b630288ac912b224444985ff112931ce02a90f29793182c45246cf8d9e11ea0a4c14902dd21e66398bc918e62f140758bce90eb227c24e884490e721cc43a860510f125264a48d2314c5488e161826aa443138c197521f8056372a8afd15f0d3148766d68f8aa437166c6b285730a05271619b9081069926d64da89bb937618244e2505f84f6417a90cc5b30be90e7e1bc8421073d485e299835aa42b01cc6aa514784aa451a8e6d145239a2e028a2c191031e2e92507c9e504ea283a52fc55f0ab20efa4a7c2550b391a8619c86a0888705342af8559088645124a4ca5f1292126c4a74a5f8942127c52f43039afe008c18180bf070d3d7e116821f0349195e7af86571a753c067998f00907703ac130883aa4273ccc27b832e89e313c419752118232047c86a520f8a56149c0c38494a41b457c7fd520b9c4a3e1a904c42d06b5481e0f08090849b07fc1268238a40b10cc1ad51af8efa0e543bb42b7856e0ad447f4a738c0e254a4cdd1af133629cc50b520388b63b82900c0fd1de147fe028910e9a8f00a46a351ef805e0c4c025806e971b2e348e7c18f239b06546454b8d971a06445bd51af8bd2473a385c6072399066601a870a831306640c4509980ea426276ec2e11db91c061a187009f2f10bc7cb445d88ba47ba8c9c255235d3c5e01a8f16a22700d48c94f0d823e444a05cc0b91e192c6e0338b1a8a2b0cfc28a450f867e143a2dbc3290b6d47f62d9832ea3f7079c4e051f98b020dca7cbc3ad1f2d36f66de8fa4a1f70b8487d51f78c561aac70c4d338002000c69951f5869a0db471e51f388d6422a7fcc0291ff147c60199190a3df052c24591a89477063c51d51ed804e3d2a69fc0291a7e28da8f5cddf002246428f4c55f08e9479e6d681e2a3cb149c6d68e4ca3c707646f551e18abe153c1b951df863638ca794c3431e51477618291db8d923a928ecc599145d475e0748c74a3ab11e4269833b0a213a860838ea0a1cb43940b751d38a3e0b442fb4fc59f8a33f28e8ca731335473e4cd91cf14e7181c53951cf8bfe2852539c60d14e547362ff8605141d472e1158563070547261299100a38f0cf481841ef83a207bc80551c58a42061c8b54fcfa1160c4c0258f411f9d470e2238fe0a3833f84846850107d946fe2a085289e7b074479e51bd80ea0cba8ddc1bf1f9546e66978d4ca36f3dac19751b58cd207ca756c01100aa3ab417751b3822a179a874c5770b39) (ReplayFast.packedGroup 6 0x2bde7998d5495e7092c129817095d33e040f84add8b5a385256bc22d043e06aa56ac4071fed1a1e15e8dc30212194c3434ad389b614cc90d4acf87420f32565c3b901b90f3e20d83a3079d2b162f4852a9587074c0f84ab5831e40ba32fc65f0d312aa61b28405077d2a9e2d48264954b35b47f04213806a39c41094a9f86f60c3254dc3b5065d2a461878ed294ff065481749c19382413c5194a2786de480a50dc59912a5286602a848f0611272e299852a937f11e44dec1d3201126ee80d8d42936b15f44b3c36106e5257e8c4903a929700e451b86351a9924e618f9070923b135c72549139eaa43b21f0c3e107b60f9471b490f86e241da484cff500220c1a483c31b05dd240e8c680788de7017c1ca84a48dc30b1c72645798aee4212128c57904a2085a05fc0bf144d158e1af8fc88abb48646d4850689673bc42388eb11ed60f9483f44b186da470a251c337066a2f0a102c201040a0ee47f14475826628521a9c5630aa60dca101c59d129107ae0138de682c710bc08e8e1a82c31bcc700409d804e351204ace5f218644ea042c0850132080a042c229044e02540f582030aa608741158085096612648c1809d02c21b845944161813a0254101808509660d4c80c84a323061264114822703d6154c10e8d4f1612167418e8162813b02541018161010a12cc1a990190946460c23a809d0962134c86744b18db21b7c35291b91c4647540008079156d11d6114822703d611d44898447013a48ec562447589ce12642b0855308ea2c040c8844f120d128e101808506a6406425981610452089c04a81eb159e460c04a8ad708f224244af81911596244c22384fd15aa475478d86e286a70214259849902c208a4113809503d6080c2ae8553043a128c2588ad514fe06542fb859d2306243c0b1890d06a6181448244b18946021425984990452089c04a81eb0406154c10e822b1206065401c81f9165216748c184b09207128c04284b3093208a4113809503d6080c2a9821d15522a9c0ec86e18b3a12c61ab8162894712cc24c8161012a128c25886e1155245dc53c876389a613ac36c86df1a5e388c6a6800100f11b860ca803903f22b148c18dd889632b5c53f9237155634a470044a3896602540b08229044e07ac101822b09461b8401884472306452c8be81b9006e015c18784b114fe065448144b189622aa454883431e7e374436c8661222e13ba258c1951ead128e24c809515ba128c258844f16023f040fc44b1812a139c24c85530ac211d456e9183120d128e27384990aa6158423a8ad714fe2b2c2518f83159d02165638203012a155c2549089040602542ab8537095212c40428aa9154e076448e893514f10216113855d012a080c2ab85f70a6e0584114821d04561d8c594894b158a38043148d2f0c621b748c184d71c5602147418341020a24e24a5c557095212c449a44b384060d5c2594763807207640fc894b03e6063c3b1491d89a641cc4b347639cfa18dc31e862b1a821b0c7008763013e2ad23b1c7630e02180c876476395860b5c0188c990372452a259c2270aba02542fb84b3045207ac101821d04561d8c5938ad3154a076473e863d0cd207cc1ac89ba8ec71d8c48e4967951600ac6f38f850c6219a4361895b83e6180c3804763840614dc1138095045207ac8c1876315522a9c10081ff1e7e1b64330913b03e62a7c16a82d7152203fc89082ac8ec714dc04a894b03e60b54113855d012a17dc3b1494b8072089c2ae85f70452087411586630cc235046978e7d010a0224594810506460d047418939964240d458f491d8406025453f891d05aa460c04f81f315563af4331491d812a080c113855d0bee08a40f591830ec70d644da44b38142080a0b1c9bf12b6270c27e849b137905860b08095043a08a40d581a7044e07ac2598163012a08148c1874900c60562259c20302c2087411490890355058604a818b040615742a98229044e087411584bb098614dc2fb891d034205845948aa909660b7c2ef8b0305ae17141ac8a1b0e162862259c4b312722b12259c031037242fa0b0c095040612cc25d84c3098a14dc48e81ff02c20c247cc80370342089c2ae85f7031608740fc8a7f06b2252c16f8762929706e45558939a306357c700476395aa15742a985df159a0b5c2e290cd1436181450c41f983b20d0c81841618316080c29b8095098624740d081f906b2134c114822703d608ac02b855d0bee460c0c581f10cc63504276893902c2252c3b18de4929717fc30089ca9273258c2ff8966923b08a410e80a1034907e656a81f9161112ce2598556922700b486f4901a00223de21b86c78d9a1b1c229439185ae07ca101cae1012a019c273853c83f3010c19e81d920610256840809482d700a47798ad0812b2bcc57481f9045208741c88b1b1c262c8c0d58d8d032a2c240b58aff163602540148ef315a905ae1148227043a080c0ff803102d62abc0dc81e315aa074416f8c9905ae24021c8caf315d207e4114821d03563d641c88aa3162e024c5698039066e23dc56e903291ef1b842238d3b1b8a402a1c8cf5915e607e4574821d045206ac1c886e1088e45f401b88f71536024c69d8a7f0db2074478b48f7832a024c8658ac68723087411481ab0ac2154c10081ff15ba11d449a917d006e3e3c1c88af7089e355c47b8913123a)))) (q (q (ReplayFast.packedGroup 6 0x11a4336866f0c9e126c446851b1f2a12bc1f88891021a161c0ed867888d308fc82c417782ee04f409c8717058e0f2e8fe8f9282ef08340bb80d3058e03c4139828d053a04b406f813d015e0f2c87b85f707e2169434343cb8a3e145c19791970eb6074460c417782ee0b1c078829d053e04b409e88d307d61cdc6b68f9282ef0b1c14b80f104e60a3414e829f041a04b406f82dd027a04e42f482d506da0fbc0bb87370f822304470823f0ae216a41e590590cde186c37f85cd08d222ec262d1fd23a511a657281fd0b2202140e58e97039a308c0568f03012105de0fe80d302ee20741e58c7882ef31e456c83cb13ca185411f85710e0a082c335866d03ee05dc0f942bf9a724162106c12d01e20a7c1468273058e0a5c10682bf08d227744688a070ed607ec11f90590cda13ec8e985f71366146c502849b8b16165a234c2bf058e03c41468297027a11a424d85670a9a15dc2ba91d30bee143426285a313b60e644ec45a3827a03c414682730b4619dc35e866d0d961b140bd89ad073226aa35ec23f041519de24c893a8b4708fc0fd858b135e082c0bd8676898b15dc46583991191126e12a859e88d30954163859f0a9a15dc2fb851b13fa0e644fc42bf81e20a3409c820d0ff2168c3f7420d858e04e4078829f051a0a5c35e91d30bee146c09e849b04e6092410684c5057d0836106846913b508362b481fb0b0e082c336820d123e22bc47f859782f648d2106c569041619b40fd8587041a233c4d8817782ee48d2106c569041619b40fd85870b2e08340bc9235073a26b235ec13d01e20a3435e84fa898b01b42628fd30376365a35ec769073a1c4233bd2350cd911a61ce846881e30b1c40482971b3e13ec078464d815e400a27dc5b3047716d419741c38a66027c0e340f1858e0a5c4048133027204b440282df047604f43cb82d50bf2474c2fb83f11f36146c07887f70fa6111c27e84fb1b9a070c33b8a5113ce227c4728a6d079219342b680d301dd19de33b86bd04fe09f443546bd9932170c3058cc111b6034c44646779142239c4e88e2b104d193613d827d1141070e49f891512a21f0c32640f1858e0a5c4048d9f027204b440291d30bee17e416f823b027a1e5c07881c309fa13ec25c89f7057e126e3f984698c161fea15fc39d13e9083646888cb073a1efa0e1c50d0386083445e88d1119a1b9c0a886cd0cde4012106c1790b1614341068a0313ba1fe44d986e703f602bc15f420d841a276c1ce87e4841b05e42c5850d03f60834057839d13f626b437382bf857e3aa2106c1790b1614343fa87e10dce0afc6c186d3080a1a0405987f083871f3c48d839d124103c61638297101204cc6cf8139025a20148e985f70a1a17e47cd83f105be08ec09e87970bd20b54078849b038613fc27e8d83080a05e410682bd03fa162c3e680af0436194c08480d3110e0e4c44541c385aa17a416382970f2e2024099813d02720b7c11d91d30bee17e41f88d9f025a20147cd850d01e2126c04281c70386027c70b85411ffe11646c1814f02f20af40fe858b07e21644202922f041a159c23486bd0f9a02bc33b47cd9046205430588208d7b1fa4333c2bd03fa162c057821b0ca60424069861390ce0e4c434420d82f2162c37386d3200602bc05987e70dce1b3433781510ade083224dc2bd03fa162c33386130936211448687d502f602bc69c905e8937126c35e87a1073a20f235ec27b01a6330c0fb85310a6a198c3348c991926350435883510696182c894466790721f3448c87eb11f9184e3e181f70cce1f4435e88451286184c06983c91c351f46326883d0fa224143f5c17b0cf51f0e13d827d108e13ec41f464d8c1607dc3318d4109de326427f84fd129903c607888b311620e743dc40f18fd6205c32688df11c620dc27e84fb04f623b41e480f120b119362b487c3106a236413d84fd09f63264470820b0b8603c6339864d01e201dc0e347c38c160e743e184fb0f91205e46288c1118613ec30588c68fd71b9c366866f0fd61ef4462839d11811fae2b78151041209ec41a8837073a1e7a3e9c5f70a3617e47cd83f123a61fdc3e988e50f8a0e7446d47d38fd624fc4a8839d0fa51fae3f5881714c2207c4e68e2b112d205e15e81fd102e273c44f882502ee09ec069905f015e2bc469c4817894226a440b87b104f6034c661842b0a6a324a4d4c9a9073a22324d4c67b02ee0e744e347eb9352279c43587eb1c5705dc33d47f78fee28141ce89fc852f092c14b82de9c3715b414380ee9c2b149c0c3852a9c2711c42824dd18306008a6e2c4db0a62149a6c6ce7d03b20d0c78c4d5f85ae43aa695c1d11e7a135c0018001036634ac8054981805e0bb24bec97d13011b6e21486db1d25351622a9214873f0de489f839e9a5306ec2854bc3876216b41f64b299c0a3e12593c3371b952c8e32e86b106a12c865298a550c1a282a58fd06b06de0dc4845804b062600bc19583b114b63a147a085649613359483d82f28cff34bc269867f00123532511d01514452c0e2cc839e960307446b14a5d8dd20fa252dc5950b260c12222c3af0762398c175837106521ba42418445003a0c22508ca5b14ba18345084aff891643c24d3c035134b3994235845905e6268e3748e3492ff0f1c077497d934625fc2ff897c9347181c30189a29303269c4c0860d1349) (q (ReplayFast.packedGroup 6 0xa9c0d7423d86820e8c740420d83f207640008d6084170c4474742099a821adc21485c322563a0a0fec33b1cd9076e2d585730bbd06be1f28e9c831335ec1cc839d131505ee2c4858712b105de26b8ae882130d1c35580f19a8235f2069c08f03c502ce1d683ea816318cc03d40ad8c964142045c2c701e20b7405686e1080a16d42fb851b025a474c14683f1053a0a7c6e683b9027a083409c8273052e0624045805902ee02c405987c10f920f242158ca48167034c63c80b3101a0f2440940b381a602cc2cb85a902f62072058c0b1021205ec0698393117d05ee63c842918ed042646089e501a602bc30e40b183fa08fc08481af0576076c46a88e111b61634058846902f634e20edc393078e235a0d7c8bb072622e2084c23f057a034c05781091f2203220bbc0ad0b6a474c3708405027a04e4078829d0ade0b1c05685b50bee146c3708405027a04e4078829d02ee22343d88393111105de10682bb01e20a7405686e1080a0b1c2da85f70a3606bc09e812d03fa04e414f8273052e05ec0bb81db0f6e1e9c3d580b3057e0b1c09c80f1053a0a5c3d38241047a0f2a0edc613015e08fc0dcc49b0c820322045c189010a164416380f105ba02b437084050b6a17dc28d84fb0a1a04b48e9828d07e20a7414f83b907420ca409e820d027209cc14b82d5014606fc0dc91bf098a022c0bb8263035e15bc105886b114222343d8823f0ada076c1ce866d113e082425b84c3112e0544420420b893207f40bd820b0f4e1eac059823d0d021b4c36287af09721ea211ec241047a1ed426187a0841705ec24c820b0cde199a105c17b03fa08fc24d864d0cda1b4c23d8545041515be42e87a50726216a0d7c58b0b1a2222045c08b190a32ac61090271935022e069808b06620b8437786ab0d621a7c33481af03e5022e60f8337011513ee77e830c898b131427d8b6d197630bc2b3c18f0a8f00e419b903289f713ec65f917f185913ee19884fb16ee30dc01f8543831e40ca27dc33105c23cac82044c5997a332c66290271861062616380ad0b6a17dc3708405027a04e41ab8535031112be2bb894e879724ec3da418992761ff20bbc83510660e4c3cf40ef995e2f3c5af8ec1193902b60568d95098902b607882c7053a0a7c0968189095e05dc16e80ad051a028c1e5913301de1cec39a83c787924172146c2c70b22021433c4189837e027c335853c81df12bc10680d302ee0b1c0788273051a0a7414f812d01be0b7409e813918f20f1c1e4841d01de06242d28597015e467440541898bf217dc28b840f23621e0c19740ef825a03c414e828d01be05dc257820d01a631e420e83c9057a0b1c09c829f04e60a5c077882f13de02bc11f85970212150c829865081df05dc257812d01e20a7414680df041a034c63c83c9015a0b7409e82c702720a7c13982970b2202141ce87ed01de151c2a685f70a6a19e405140ef81a631ea056c4af02ee03c4146829d053e083409680df027a04e405080ad0a7e146c1f58d8312761c240698c79079210743c8876102f6034c63c83c90f3219ec38e40ad8136164416380f105ba02842578177052e09cc14e829f041a04b409e8139015a13ec2b3859f04e6151c02c818901a603bc1e4864b154d03be4178a67047e15bc0774567810a13f425d84b9218a3eba077c0ef20b620ba077c0d3079203ba0c4c2730a8e23b43e385a9079215b411f820b0c361bfc2e684e70311151e1ce85470c161f222a3c241073a15a42c8808501a625fc2a38aa704ca202c2d285f90bee14c43278e43081d151e2b4824121f913ee163829704e60a7c16e80ad053a0b7414f82c7052e167c0c484f3065e1d941ce870e8313164404280490a7a193c27d82390312071227dc5470be2375427d91148a8f16442fc91510ac902b624c80590b2215442b3854d0bf217dc1f8850d0a3614c418c840f218a387405685470aea18541ce87bd0b461fb230ac9ef0b4623122bac085103613047d745478a8e08fc6db45478c2a19dc15d857502f6090411e868701a6165c08485470d9e1942343c7c710361ee233bc7bb0b461f8a30ec5a90d0d185641387c50b4716a42cbc0d30d0d15d615d81fd0b1605ec30e8574895f05dc163829701e209cc14e829f041a04b416e813905aa12bc2d186770b2e1c1c6c14597810a164428f86790ace19ac28b851b03fa08fc30a8689014614cc19787230e3e165c39746898a2e147c28d81fd014246fc2738d830e661c8c38f872f0b52126c37d84270b99185611f851f0a36143424c8615073a227c43088370b1605ec32686d307321b144428581113519e678280908c2b15dc30a46778e4a360a337c249048e21b440d88388b4703c414e829f095e19ac28f851b027a19bc6c1812d041a07f4163813901e20a7c14e8273052e0b5438387250e461c7c39781c5047e168c0a7849b0d1119be2988d83129e368a335c0711b05185630a8d828c9f11640e246158e0e0e6439444af858e03c414e81390bee16cc2578707065d168e2b7856d0ad222748c988a8895f0b1c2fb85b302ee03c414e829f027a0cbc1cc84fb0e51076e05782bb03fa193c24d810d1112076c2c6923482ef0b1c14b80f104e60a7414f820d025a04f409c81770e5a1eb441a889310d21314257885c8b2f126c2bac66d1bd113ee1f58d6c895f08fc15e80af03fa) (ReplayFast.packedGroup 6 0x25c0e782fb0c3e0bdc3128dd702c60eb42179061221e01346df8d811c391896005907d1675187e273806708a90bde286800b06621fcc53d8a77167e0de420f834d0d561aa434882f685f70cc459986ef22061aa45f2869121ea375a0e7c39f012e002c3f881cf09b614c45978331031e351c312861f0cd21a4417d84771d4e14a20e7c00b06620b840e787688fe70de43fc41cfa0fa2ce453d8a77039d0e7e005833105ea2ecc55587f7177610ac1a886ab0d521ab46a086a30c461ad46a38b2d1dde00bc18f8d8517820bb4223836d0fe613bc2758bbd064a0e7a3fcc3311a8e3a647cf47f780162ecc198842506921ab43118d47165a3bbc18f86db17811fd60138dca8ed3002c83e8b3e839f0d2c3b481ce8fe70eb41b7842f1bea398c2f88dc10df91fc60058bc68fdf3ae43144429805610a459347ed838a260a36dc429069a1aac36d820905e3111c17847eb8106028a3f4c33101611f4e0058b2e87a70f4c39b400b8136002a1e9c9a50641002e7dc83d3001601c417a80930fa6309404991031685120601084808fc718f40e891b48fab39fc6a347d3a3663e1c2178115017236921e9c7d507a61f8c3e980f30fd11f5604987e30fa91f961d1841b20423ed23f1c7d3001603cc77880930fce1e4461483310ed230723e9cfb90fc9169e1d68df51c71077671c8f968017024c00581dd1831002e1e980930662002c1a586ab1a821aa407e82e103ba135c6be90ad0b7e373461241dd9506002e0058c7d07a6024c04d80fd1de2002c03881dd1832419c63841dd96d22d1402181dd0fa5002e1e980fd0126002c7788fb91851002e049809b00161fac614400b868a019c17a80fd211a026c2d380930fda002c3f18c1b0e0a30aa3f1d0670792323a005c033237601c47c3800b0fc63c2c612400ba0ce07443e1800b19011fb67dc8b428fd72d948338c8c8fd33bc465843d387a63ee40498c228fcf03ec815408181f602022c1c5831fc11f8604b8c2887a73ee43f48fb90fce1bbc35586b7074e0b841988f4909a20f4c1d3833105c23cac3f043d39de23ac423880e506da0f4c83f47e9812630623f3c7910fcb026c37786ad0c46024c3f1cc1b1a8e2d0a3f0c09318511f565418c228fa72d145bc8eab0e8e34bc5b986a91f6d1f4619089288ed703ac3b547cf884a1f223e6cd411d263a1c10447c98b9644ac72547c7876e0cba3e2ca8318cd0ea61d486ee8f633ae4354472980e6136c2988eb11e860cbc1b685bf159d10de1978e2d1e850ea635584d71a8234ec6be85c90d521a44355865b086e421a17bc3a905ed115626d8531242a28f439484550f610e961d28eaa8f8732343a38c888e47136c2988a3d0e45169e27b8f370b4e3f823e0ceef18d91efe0a18d5e8f7b40ec63645a788c613cc7b58549844a08d40d28f7288a340a47fc444b8f6e0d421d2c1d11d2218da0e7c6ab0cb635040a184d71a7635f48698f2b1f423d2422584510b82073c1d2854887530cc41708f2b0752196c6a0833105c23fac6be84d71e563dec22584510b4e39ea3ddc1d31e4d120624091a88f73354c19747b78d56196c81d47b59c0a01ea3d8c5db0a051ebe212921e8f5b135c8698e271a4d1eae6a080731e5634ec6be83a1088e16fc179890f1c6d102620486ca8f53196c6a08d7d01aa3cac7938fa1078602b60e780ac8e5314c490a84550e511e9e0c1852e8f4b074400547a181f202a477c464987563a8206cd1251d55002e13083ab020e3bac31b86490cb6002c06c479fa3c20bca3ccc42513891e463c88eaa8f2f1aac354865b1a5e350c0038d4c8f2334bc35490828ed7109471e90828017002c0d84769a07224723b2cf2b1f511d6e2dd826e8e770644746465f8cbe40ea39bce6500e60bbc176845f13451c8e26d92150a6201c43a3872308aa12042818735a43a3712399ce631ccd1cbe2c991308d8f0b1c7c54437886e1b1c7bd472d8b8a35f2394c1c11ef11c9616b81f68e47136c0398d451d8d07760ee8fc31ced1c7e2a883be8e23386416b8dfc8e1f3dc41904709829605ca382c1d3031e257a37fc16f002e052c2c285648df701d41de8e2e8dcf160472144ad862e4064844861d095a35dc8f742f186da0bc2369c4d31b191b3e16687470f391b361b783e88d9739348fe85f88d3f0cc47eb4689975a06445c34687861e0c1c75683048d033a24177467b9326264424e88f48cef04d4156466f80da06aa336c22504620b7a335c2250d65199e1538d9a8c9f088c11981aa8c9b387405e84108c970ca47be461584561852259d17b0965190616a91d084b7096c6bc46338ae6253a30ec31d1301186e1b28ad48c2b088c89b419b8342066a309c3451ba9173617090f885170b0c125828b05bd16a611182de84cb43f413245a5898241ea2d1c4c702e1167e09e83ea8b2f0b148a6458d827201ba2c5c2c503c507a616981e88b0f04b40484575844235a22b7c21d0aa616722b6c33d1a5515162c98231046a16446f644fb80e6059e1db922082b7056c0b38022819302bc06444c590e209d41418876898708ac10e80ce897301d41d98d54896f15448b0449b81ea11a608a8f9a8797136c4e543c98e063d9c34c43c783a637621a3ce151aea149a15fc5930b1e28b215ec3b508dd0aee4ce89a10c0a265214ec2d712f50a3611684951b59098e57b82ee8483))) (q (q (ReplayFast.packedGroup 6 0x14c47b88f430bb6070426d85311e86173c2ea83c908b208de5718ae10ac9066e2c982370462163c57c819b244d1fbe08f8e028cbf197c149882700163bbc5ae87ef1c01209e32f82930a62136c0058c2100e6025c5ae803f004e3d0c19780790c5a188c4138ff91909197e32f8293106a20bc3774837a0ce2dba417cff1001620bc642483581361bba32fc00b0cbe3082419c32f1e86209e4da8eb09047449475d47a9900a3cea35ac4db1d3e1ea428442938526002c652429390460a4c35a800b0136209c417d06716b9209e0058c84904b00cc04048238d6a0a4c3778043067a002c80588218c6e18ac3c8cf8519090a4e14984db08e241fc77880711d621f9c2d681ae85271ad400586ef0526324c0768eb285271ad437780351d6211c426d81bb1d3e14241b9836100860cf40058eb303a20394074903118ee062c14946b58f22002c61086b5012e002c7608b5c88873cc49164369877e110c1b48022903f13a474e8eb0903b0a9c88d481ba39e205e0c88b328fc71f8c8054529a3ce14a240ac07f10791f861dd87e11fc2204e7f685028e3f16b438f85e0901b002c61047e99b72078c209822f1b7d1f8603a8f21065d1ec68e787b1173d1f4e0b8818312911c3e3878fe08f63473c0c88b7e8f5316b42f04791801632a2394c3690155048677d85f90242481c00d80da8e1f26d428146ef80162f3215ed21509f60af235ac00b0d6a308404f8bae8d6b026435a46c5845a35d46d646b58016197e0498bcc8c4b00d475884db1d3e1892274c4db0376384a056c435027d002e0058f4f0dde1ec47f280ac87a711c427440ad815a0f4c39444d581d22d521e9c00b06620b8432f86ee815b0bd4056800b09aa1ad403d806700f2000c01a83451eca2a1c5a18b5900ea03b45af83d31abe2d9a35ac4d516ca02b40dd80ad1da613540058331068a0bd48ca870f16cd135639486ef0016135419882e10cbf1aac30fc62b00f2000c32d8d411afa3e8413f87a889ab13540058331232913567dc87e11f7202b432f84711d623bbc7f4836d015a136c21b809700161bbc35686b50e52187c8d58efb09aa2c0c612465f9fd2197c04b86c48e531fa400546c580160cc405886ef1e961aa400086911dca307407680e718c63bec619465f815a3b4c26d81bb1d6200b474f837306c201b40dd91a1003e3552312c37306c2485230fc097183913a62ed8d28889b01cc01a83d2886f06ec8a943a98be215520e7c5c9089a13a2077ce65006a0bcc8788f6880173ee40058baf039e00fc7ae80ef0fa61bba1cfc42b0f0d073e005839f165d03be077800b0f222f3a077c61f01de002c21b8bcf0932073c28680ad029e0ea221bc1cf015a116400580670c4a2afc5dd84371811189605681cf00160cc42128f7f0d561adc5ea8729175d10de26d85311d6201cc21b461f8c4a2a0c30f46258c3e03bc005879116723bbc604461f81de073c056800b0662187c40986c48c3f1164033861f0c4a01cc04b84db0a623ac453e843681df002c17a880d00b203bc17a80ad068a01641908ed30cbe073c286814f07520cc417a80ad068a016419086ef0d521a447cf86ad0c461ac430b8035032a017c1ca84a7088e0bba406cfb900161b14406800b0d8a0cc4409c34b0ff71fec355480d801602b417a81cf0c4a1bbc71d880c8c4b18945e0480d868a136c76984711d620c841b6880d0b7e14240dd85c7012e2ed2406c80b084a0f341d083a7242a2ec477d8bbc9017106c89747fb9a821fde26b8e828d8b2eec04b8b388c4b025c59f43c986de3ac20e7c625039e0f2436247f19a9e2eba3e9c00b06621aa43488f9f06ea375c5e847c3802a3f520e7c00b17ae073c3e183310dde1aac35886a90d861a447cf83750fee04743e947c789be1f1a3e9c4d903a63b7428983a10bd210523e1d103039f025c3e940ad839e02b43f842f986ca0e020e7c1cf1dea3ee417c80ad00160e7e04b8bae85f31f4c056c1cf015a009c57a40ad9f7202b437786ab0c56196c17c8f4d066201e448180b1000203a47ae87c30ff63bec1cf47fb9886025c5c147c3970e025c623469f81d202c21cfcc2d012e2da217ccfb9015a3d3419882e10dde1aac31580790162000c07687a9170a025c62240ad9f7202b47a683310dde3d2c35580030002196c6a18f5d190e139c6478c1b00e61f0a056cf4d06621bbc7a580b10d56000c6a0865b05f2338c6be8fa101aa3c9c13f80ac85f31a7c7a68c1b05f20e7c5c242f98662073c0058f4b0dde1aa4348800105f200940e28499068a15044c1806b16121f741ca899c8d3f002c0e281cf09320d1429d8f4d039e1264198834505ea1bbc7a589830d56000c000832100da196c6a1869f11f233ac24e8f5a8ff30ec419747f780162f42362c00b175d197e0058bd489ab025c613447b88f61b1426a84ea839f197c7a6865f039e323c3f9c6990f571aac3b4c62b0cb6240a32fc7f1039e197c312c00b17ad187e5968eef17810d262c2837285ef3a6485741cf839e0bdc7a68348873f0cc41708f4f1e961bbc5458a8f004a1eac3554349812e3d3c5ab42f7839e3ee417b42fb80563d2a17bcf4d1835073e7dc800b039e2efc64582fb180e0bdc6068dd7012e0dd43fc8b3c85ef002c1bc87f905ed0bee0058331084a0d2435686231a8e0bde04b8b3c839f0bd4005839f00e6) (ReplayFast.packedGroup 6 0x20e4411803309b601c46aa870f08da47c40d4830300aa14a4180896721350c0e1b485b50a4e38542958f1503c60c0c10f83070b3a0b8c21a818f125d21868e78928830b121442d81850a51216e2428dc5061a16d455448398d1620e429881a900fa01c46aa83bb077200a4411884909fe13f40a88fe1239e375421a837306a225142c286ad1222188c1438a3718392126079908c82a313f47f08dd5086a0dcc2c2807f107a222c0a88868908b0b5c6ff47e380720b5c3f1483980fa139c03387e09047024c03e47e189b628f403887e11aa90fe61698f8a80fb01f41fc8c848dcb050c0e88d3088ab097c24d407d87f200fc64d91eb07f22f3434580a3005601e434583f908aa01f43d886310cd248541d783b100a2176c1fc81f103963824097861b222a28841b8823680fb00ac22a83f9192612e441f807d0c6219a4411445588aa1b923bac9450c06251a372c3f91799115634580a30d1606a41fc87b108aa2e7c5cd877516de03a46f581cb1c1247fc09781270dca2e723bac68b07f211543ba8b9e8dcb107441e445588aa0fe4652445590721154039868b03520fe43d886e51bd635740e58e0923fe046c09781270d96211420e88f5128e13fc42d4845999203a441e860910911b9602888450dca10746f589410396401a422cddb23fd1b9666480e90dc920e63ba8454906b0144766477580a220e476646e59bb2210c0e58eae88ab32a41fcc3f9178e0fe43458fe716ad114616b84231bfd0fe61fc88350d16028c372868b07f201cc3a3877516c10fe61fc803f1fce2f2a1fcc6e509ce019c34583f908aa028a1fcc8451fce0fe4211845100722eba1fcc68b1fce211490a91cf17a606a41d080510666136c7db84230d621aa433486170d4607c40e583f8908b21147f386e500e61d1c5e846e58d161b945ab86e5190e1b945e38061804e109403046e58dca21062158b288de70c941fa46e5979e1b94379884090bb0dd41fa485b8c062512379c425108a01cc26d86e50d1620d424c81a90de60cba423d0d706a11bce0c983510d621ab433486170c463a9c0288e09200e186c186893708ee1bca422c68b014521068f58bd2906b1a2c597480b8b32486c21a8a528dcb1b9401f8c9c8dcb202c41a43f987e201cc0489007020a046c09683f90d96248c29786070dc920e60e58dea906f0cdc7bf8f61147520d601f8bca8d17025c3454387987e0e1c66d481b8b322ffa409c5e903963cea345c09b0d150da61b483bf06ca31ca3bac33305f51d4619b810703a23d12377c1d123091b9623b84a48a170704285468b9dde1a2c3a88313009641ac6f78b1f060e286452d84b906de355437790a103821b948d380850ea51b962e784db03823e3428d85bd0eea35cc37e86e48ea31a2c777803f0ea2333c6278bef0d3e33d23a8cbcb0ea242844098c828ea32f2c64188130e8e10bc0e0842b0ea1204e01582891e951a2e345880d8626012c835908b060e11b479146ef9aee47bc0d3822307051a2e345803f19351a2e01f8eef0d1633446288bf119f21a7e0c88b008d1700fc377868b1df6203461e8cbb066e1a7a406c68b101747dc7c2468b9dde2edc5fa8bdf03220cdc3458f7e8ddf1bbc01f880b187a334c7db86ab0c561aa4697865b2471202e01f82890f5d1bbe01f8eef176e2fd45f98bdf03223ed4345c6b10cd240b222cc4db147a0cbc57b845885130ccc19b8c5281af074413080d681d71aac35b880a81af03ac14480d70d15197e13088ee8903206c59e4459876a204c17943f7a35630721d4c1bb21490a4e2d68d8a81ef14c426d80f707660a4c2408ef6852703dc1d988410a05066e0158c84807f00fc0cd8ef11fe203f4149419b83361bba01fc03f0cbd03660b38db51a5900fe0058c850752066c06c86ef09b601c47c3809300162d3462e803f0fa90ea606c819b0136002c17a84db17722af455d8073242a11547c383af07622ffc5fe8f1f07023f441bc890f20f63b8a06cc19b00160ea477d83f701b220d21fbcefb0016329c19e800b01362f841bc842102863aac1d281d10c6e18ec192865b0d820fdc0d8810504be43221d4c4db03360ea422c80711f0e002c4068835973a419c66d480d83360ea422c800b101a2094649480d80160e1c3d2800b106d11660058be120ce2cda1d4c19b10690e1e3d28cbc852f06fc822419b80160bd41c3865f10720a5c1d4880d152a03dc0cd845918ba0de4422445980160364653419b8766053c26d853108b21194281819b086e21062ea85cf22923bda406c83910822032422cc5d09b63ac42389065086e41ec4178c9308420b5c504813d1489210632f83a90016136c238843719263acc41fc0e718ed0ea641c880d052e0ea2411cc851952064439247918086208a1d4c00b194e002c89386290f210a5e41c83870cbe01dc00582f509b63e1c78690a11a920eb42178013003e324c6b98df5107e070414b8eb108e23b4c732907b108201b48898171042a088c1108dbf03c639741d4810501de3cb423b8dbc908330c44178d88852f007c009853108ca06840b88ed7052e36aa41fcf0d09b642846498f87085e0b5c3a5812d02660b7c72e9225044636fa41cc097070d20be2cc8c5e904f3b4422a46478c8e1df21c3c00b16ba3afc41340bf817e0e1a413c65f00160bd44138e611909209e03b800b09b6)) (q (ReplayFast.packedGroup 6 0x39d42d6805501b603e420480d30a5506b61a88c928243028c08980730b5a207c01d4113821e06b203ec11300f9043e75b803a81c3012c0c2802d09b6043c07087c321aa03e409080de81c303740708e751b721ea2134c87d108607b442f41ad8076028c028827904fe3ac483d8269020604cc7578efb0a3e06b2134c03b1d6209e404280a32176136c039832f06c211746b685650b0a41ec01a86b504fe09a40968d6b0116488c3e180db10f207ba141c729242909a6039813f023a046c088887904d209d469186cb10f509fe028807309b6401c28e830d086a0ff4197427989b6140a13ac4c510c621bc13c886484cf028c09590d084c726644cb860d12f1092e3bf878b07361c5a10dc7a322ae21420f7c895115622b445441bf992606c62158192835b37540c9ca110e1629643018a0c830b1654859417ba17615120b5c16b141e28020b5c16b050609f44f8416b93b609e44ef41519926325c19983cf01622fb2090c26700a9043670a81e30a55040688082c71e7503e616982cf0a5503de52b8a530c0e282a06cc8431132228a05dc7310e560e54383407da1463bf4183403b807600fc64d807d017601c46aa83b109b6426406c81bf0202176c8a980f704e203dc10f82c30c8a0aca07bc2b1055e092c32240d980761a2c5ae803b192601f405d84db213201c43a38823070e208c01d80d8807b074401e40d9a0ce308205dc07d017601c46aa80d910b601440c240d980e235541dc812081771a2c01d8b5d00fa209401d8c8500fa208c05d803b0d161ec40d480711aaa1d6c07b8167076a136c2a2807d0076324c0b5821b20ce036207bc07d00e2355405d875b0d16208c01d87b1035203dc2238c93021a03e4649865f1861043606c80f9828634fa07bcaa51cb23f8206cc07f18b620ec61840bb80761a2c3d881a9104601f40388d55077200ec64980bb03fe08041138229081645f45688b1303c600dc1a081ef11fe09d447e40bb89b601f4424854500e235541dd83bd077200ec6498f1f0fc23f8427f81511baa10d41b989450b0a0a1c488403d80720d0451b8635011100ee03e8071007e136c273806700761d1c01e80d90a621c8c14b80bb19a630f466680f70f4a32ea05dc68b007a00fc5ad803f007a00ec03e80bb01b103de26d803b00fa0364298829709ce019c34584631e86152407b40bb89ce019c39180710e8e136c05d818f005214c414b901308a2312206cc03f007a320c03e803b01b200f4345803f16b61a2c01f807d007600f40d480710e8e208c07c810d03263cdc07e908d09fa1f42086cced19fa331c3d28c5481f300fc01e807d00761a2c0d483b301f2327c0c98f371092470427e82e3125100f603e803b007a03660df80331f9500f6411807d00e2355426d803b09ce019c2a283af07621d1c0198f1f05e60dc41f0890f07b21ba4281848b235200745108d1f0c360e0c0d6813f04464404297403b807e00ec641807d007a06fc273806700e235540bd80d9021905ee01d868b16ae208c01d8c8b00fa00f40408025036105362eb8508807b00ec01f803d1905035e2dd826a807b139c033807d029a3bec06b803d0309035e0a6803b0d16208c0bd8b8116f62d1c77d80d716d105ee01d817b190d086e03880331e3e1ad20a6c14d0d1600ec5ab414d80fa04840a6403d80e23554028803d10b5053603e803b0d1605ec8e68ce10666024c0a68c4082f7208c01d8e19239e1ac433481f103a205ea0fdc1d1188506c67de8c1a82f730ec8e7872481b3136c038832f076a14c451e80d8807701f4412803b02f600fc3458b5a81d70db4075417b904600ec01f817b104600ec01f81b120ce31220d8c18f0e2103ae0758fb482f7419c628414d807240ca05dd06718a500ee411807d017600ec3458efb030a01c46aa83a109ce019c26d854515ee05348a28b8b16e22d3c0a181d104c240b432c81b0829b3f841b6814d02f62d4c3b58b74829b2d240a68dfb210505ee0c8871081771a2c03e882302f606140d4803b00e235543ad81fb017606448ae871f086a246c47a894504fe20520fdcb49192e2dac5c68750830b01c46aa84db1cd214c40c2417b904600ec03e80711aaa0e8427380670d1604843f0884909fa3f841b6915d06a21aac35886b70cd205340bd9145205a2d3a0bdc5c7079905365a48b8d205904860388d55021b136c298848523c902ee5a98bab0f4a2dd202ac805209609aa01ec0711aaa0eec1de90bb1cd214c42428db503c23de46e2826b00fe048201dc07d00e2355441c882300aa0ed427380670d16136c2a2803323e22bdc13181a91fc21ad422c837323c215dc01e8c73029a473c63984ff00e235543ad83b50052136c01d836903c60434209852f01760c040a9c0ab2459043628d830d006e01743119106807b0bfc17e8405233e110c297403b87e200a40388d5509b6105c20091a307fa0d440bd86ab0d5a1954311805d00be28dc0038037007600f40a9830d03f608fc28e8dff056e086c329810d116a18344594369823e17cc20940558d1601f48f891cf107201c46aa81a900aa014c21a91f10a520efc1c1854d1ada0da2294c55106ca0d841b4c59b125d0c0e3ba892280ab1a2c03e8839006601548f881a900e235541b4854d154a13f484681351baa166c38f83690b6a473c4a389450bfe250a02ac68b00fa) (ReplayFast.packedGroup 6 0xec031803f00623b4c01a80df09ce011c00e80ef09fe0334036826681df136c40f85590b560a3408640cd89b6005c0b7857f0a8a007c0a587c70f7103062a785590bc102ee11282350355022e1ae835080c700ec03180311da601b4730406381be139c01f8031008e007401d84db00c613fc00b91a10306022c2e785db0cd603ba045c03f006200ec2738047003a018c27f91a1003e3ac406f80171b0e15fc21a8dd506e60d846c186d7132d01a633d8fc5116d018e273803f0062011c00e803b09b613a4758907b0afa018c1ec83df1b560cba031c5e1086a37542d580f6808f019c582401d817601a4018803b09b6099c01680df0a0614240dd8575003a3ac404b812d027a022c03287e90822104c297832b0172374200ec0310076136c06f826700d202ec28481bb012e15d477d802d003a055c7148db3101208bc29784950abe04f43f7806302a5007626d80310076037c1338069017614240dd80970a8a15d4016858d00320074023832f15e608e41da813d1c3a0da205dc267017601b40df40498092159205dc03b01be136c28481bb1d6241ec1338069005a00fc01880c1003e05c43cd80bb085e1dc205dc03b09b614240dd8efb20fe1dcc3b88403026a21e405d40c189b614240dd8efb1d6200b483f8747065e0ed43ad80a701820d247ec40c182b6374443c810304ea21d467640a786921f0a024c19d032e43549088049019a0df405380c080d3099c04d8069012e099a034c03b04fe06ec0a882670062136c0348eb108e23b4c3c6802d02ca0194036832b07621f0c2a28dd101dd01a601f803b0062054413f81bb00d2105c691821b212e096c0b5842119e505ae14480b080d3054426d803f007600c413f80690a0606ec133802d1d623b4c1b88b0906de01ac1c082870b22146c87881ad134604d403a80bb050605aa143c03b1d62136c3b9819307aa0cba141c25b17e62edc3d28bd884b7039c63a4069837605a427e825b1a460b5c0348a150f3a180450b425b9aca266c3ce806902d506b63b881930b221ba46c1415184ce026c01d827f0376037c13384db1d623b4c281806d00d6169421a8dd502a204cc096808b03de06b43c687c304b506b66b6922282d7324c5f58c490dde06b20a8c03b04fe06ec1b680df09b6140c0c987710b221e7428d8d830d9643c42da836105a6159409f858501ca05ac0a8427f81be136c284427989b605cc6d987a680d30b5c03442778b1614b2133c031064206fa12dc0db10f1086e5f9842317dd06fe769803a835f1b143658346806300ec2738031035e3ecc2428dc50b5614c426d8dad147a119422e81bf0c2a05b42658ed70ae63f6454f8564837f14c426d84850e6906be018853109b600ec2328502806300ec75b803082fb04b46d5417b8b321d7a0b2c1330b3d053628087528243165c08640318076037c09081bd0062136c21b84b909ce053410e8229010a019c55d856f0356140c6498b17107e05941ee80d882cb00ec0de8164829b00ec06f812100620534732803b037a00c422e817a824300ec01884db029a11742828509010a3b140398120829b08c40a6417b8dd2059690a80a2829b136c11a90bb03c61ffa07ccfdf0fb500c601d8eb7006101be02581851432033403740e1a466294a018c03b006206ec22e84db01c205942828509010a175c2e8814d02f60dec1da8c73065e06ac07c414d89b600ec0dd85090ba2175c282808508ba08942b283b502990596070803b006205f4808816482f705ec2b2416582ca028a0bed1990075059685d82bc821f094c1d440e1821e00ec01881bb09b6404406f85090ba20a6c918801704a60382087c435021d053626d832f242a048603880a2821f043c01d80310376117426d80751aaa05ec1dd83bd20223b24237814c821f00ec01881bb09b6037c28485d70ba2043c0908d55077e0d8475841218026007c3b6816f15ae3e2a089c88f1146184443e410f9b0e201c00b410182220372070cad70c9e06ac0b2817d0a5d015652b8a550c06282a018c0df00aa01c401d8031037a1ad206fc4710075034e13b8c9280ab00ec2388054815b3914649407d81ba037c14587c280d327cc4f0827d1429015603e8055021e04c401d84db0146099c09c813b02560144704851d0a3e0c3412d8d791d62093c6bb8d6d1a923a74135887904ea06fa02ac07d015a01a401d8279026200b402a887900d62202056c2790076028c03980ac80fb00ec089807d020601d42d681af1d6102b62d6881e80fb044c01d80d301c213fc6d88101005a067435981730042007c2d68e9d00fa447409680db10f2086a03ec4db0226038427f803b01a60404016819d0d6605cc00f832f009601b4183807d0e3e101c1fe813e80fb0384089803b01a604040ce804b00da06140cb80851df601f40564101814635ac039827f242a04fc08e81110e3d03860698113007604840ce806d012e038408082de81c3012c1838375007600b40ce86b3032e136c51e818b110221e403a8e8501c201f41d083b9027e105c14188451c890a0e6498c9706660d3435886a90cd21a8c0f8881307e9048608980d30076136c051864f00a2048456b868f1ad642e408883b90159048670980730506346a069c1130076034c27f80171b1616b407cc013003e05ba069c03b1d6e048202ac075052601d426d87c31dee))))) (q (q (q (ReplayFast.packedGroup 6 0x389457f426580162fcc7a88cd284b724d484d919b08723a22129ce710096160418386fb009635dc8cf815923dd0926188848523b6082a121cd6d029108fe1af821b8706088c1178117041b3c9433c41bf801633fc18c8d17066a47cc3d78ce6835b08340c581d90ec6111c2668477221a1b8c375862b0c7e37ca0bcc1d9221905ae18880510612120c8b780332049010626981d906861d8c1068d4d0e021c0c79482430a2205e4800804105823aa2096c1e71391041e0c590e481d717946b88e56815f135c6be81d121c2379a01dc01700760adc07585ed0842295a01dc017007617b4057403b8076015421080171a220af42ed8c9305ae282c31991628077005c02a81070bda0cfc01d841d002e09e400b827b0376094a083c01700aa05ac083801702d634444ca84f91015041e00b834881d7015412d40af884200ea02ac05501d602bc00b8da90016041c2f68135027a229c50b84350bb617541ef8eb122f208644f682811921041e005805501d6041c05783330846005c0d683df1d6245e409641ad886a03ae211800b002e01546d48a570bda1e1c057846309ce019c07581bf23e23f8458581ac837f002c77784e700ce005c051828d1946065e05d91b722f103ae005842314ae17b423185bf002e065c8f88fe101d633ea0cbc0170846295c2f6800b0bd616fc0cb8daf03722fe4677827f19f506e67f69178832f086c82b87391416088410f8259128207b40f289c8825b335c90f8bf8820f041c28081352119041e01982f307be10d2057c0af002e01546d481070bda04ec41682d30869041e08380af0016005c02a8da9027a04b40dc85d507be166c7e8906b09ea33bc16b8196837310d4057412d815e04f400b80551b5210d42ea83df0b363ac40d4814b0475041e05780550bb610d2057c017084600ec2f685ef0bd6162400580551b5208fc05785d50372025c2cd8a5301ee0b0c09681bf11ba35fc08385e718fd06e682a826514a603dc22d8d6b149a25042508cb8815f005c21180551b52002c01d85eb0bda08fc2f785890182099402c809715de415452980f7025a04e42ba909511ba206424989c9015e09240dc8a4e84cb415452980f7025a04e42ba8d6b11ba20642498941015e0924527849f02f211fc5928ea8847f175c2cd821b84e6294c07b82a105360a3c0968139111e278c4ff88dd103208fc2b4826480ab086c7a18017056e118c273806700aa0b3c21a858f1ed63ac47f0915b01fe142a02ac00b1e86134421180170f1201540708a571f4e17b412a8f430652059467d919d22f1086e00b842306920bfc16790f704350af652a803b057a17fc1988a5285f72fe417d8cd68693295401d82bd0bfe24ec5294331895e253c23690b0860311b428142ff802e41ec6b2921b1b92166c5848fd105d6088c110855100220c841c1916b061900ee52b90f71b5200ea169c5d507be166c520839b14e10b3e09e899a858716643e042bd80aa00ee01d8b20856f48646d48f42852f074c3b48e20852717b450b428da1762c2a145d18506a10a1e02885ed0666108c35482870a1e1a8c0e584771c120fec186427b99260b5c0e9827b209e0a2a129c25319b10a2e50b857503a643fc4eb4289a0762f7a143c05108460cfc2f686b10d52143c36186a308ee397c186832510b90a0e6e4899a84ff03b43f2427b93ae43dc4db425383a61364129903a84f315744d042778072150a133c02b164d096e00b8cac84a7406c289423b924a29cc4ab4231802e266c10dcc950313486411d85f481f3062407c41bf94ae23741f98a42835b3dac1ec832e83571ecc451839b1105067642a896d04f625d20cbc0f70ede0f5a0b9c88f13fe09ec4f140f781ee05cc308860914e105ce07b8a170c0a284a0b5cd09083a343209bc3e7026e0fb20a9c7970d31035e5178a330bfe28c203ecdd51329011e09e80e0807f035c8de8d72807717ec2fa821f0a9a1672018d07b1d61005e01f8031002e00ec29884e7008e01f426d8073147a054c419401d803a32720abcdd5086a28a203ec07d002d054e391882682a30ebc3d0414ba39e1a220a4c5950dcd032612280c8821f2b4c00b410d86620a22077c6750d9d037e2b886bc819b005c76d40bb86221112024c235009101f601d8ff11dde028a034d185069d018e1448cf30682313a024c23103c61cba00ed1d71795005e03184e7007e00c4023801d00763ac400b8073242a16b41ec881f09fe025c05d401780763b4c238803500c6139c01f8031008e007400b80490bb61d1c6d3807d01bd012626d803b0a8a11c401a806309ce00fc0188047003a043427f80cd0176052402480ee802f00ec769847109ce00fc0188047003a018c26d80690b9e176c9188da700fa005c27f812080fb15d4129866e80d300fc018803b1da611c4758806309ce011c00e810d09fe02ec0a484351baa043c74e85590b5e12540368133025a01f4034410f89fe3b4c238810f053619bc00b40bb88e200d46d3801702e6094c05d864f15ae3c1a086c81f09d215642d58575092a09da077c4ff239220242aa8d8b04f1012601685d70ba20a6c16d87090091037e00f817080c7018c273803f0062011c00e803b01be01cc27d8747103e13fc31240df8076018c7588ed320f600d406f84e7007e00c4023801d01de39843a383df1b5613fc03680cc81df) (q (ReplayFast.packedGroup 6 0x2c24732817320d6391c2ef83df0b561e3c2d6417380d60074017817912722c247328b4b0306177c2d8842b127200bc584818300160d343558d4109de111c7e883df19220b5c0b94183801629bc0c182d7085608220c1c59919d901ae00e802f02f224e4584806b0b7e171464980ff1b9a02bc070812f027a0b3c64a879d1f8e0ab486481691b0a3f44032836f02b602ac11786ca81c30fac59086e101c102be2df84170c16183c30083eb14261b84538406b812e0074017817912722c24732806b211641ac22f836f015e060c2e98236815f422c2238b1f19260b5c7d6818b23de04c409d813907d6364c07b406b812e02bc0bc801d127200bc5848097035608f4035842f048e0f7c179844709de1b643488c211cd6329a123ca6f10361664123406b805e24e45848a5514a601ac40d423d9cca324c16b8209096e177c2d88173085e04ec1ef82c282e7282c6d3813302e5082623a8a548357025c00e802f02f224e45848209035602be5f780af189d06ae07f8417012e00bc49c8b09084206ac0358abb157a2ee440d8bff17fa353c3c9908f1c72300a035c097127208f407f8097005e24e4584899d053e0a9407b8247145e01ac036881d0fa60fe4171908e848f15b462f41ab94de18440d5420999260b5c20b8e650356177c2d581c7057506ae5378a15073a04e4415401d82f2082400e85c30b7e06ac04b800b08ca012c189842b048e081e4988206848f28a421a82cf08060c1a103c28d23dd03262cc83bc803b091c13981790412053c02c801d019241ac2be8d6d0bb9032621580c8803b08240058097048e09cc0bc81ab029e016421580c9077a41542cc801d00d628ba0d5c31f034100762158059029e09cc00580c9012e0ef42cc899d052a0a9c8b1843509360074248836d0355032652a8435025e04f409d88eb142a20ac16c827f1dae27ac1038643019109fe53782cf08060e5452442478bc6391a104c179029e016404b820904e609fc2df828306260c7c035806d088a415411e882912a626741238fff054a284c4f482070ce61864064842711d204bc5294283812e05e413f85bf034208f482a8a2e84ff082404b81790306170c5868b0f18b61114150804b06260d041a181a1202e0c1c6818d09091e0dfc01682db043e17cc1414183805e28c4189831f00da08f44aa8a6f1dae35940b88a65030632a424e8a6a847b206c057882e834306842358dcf099e3b5c2bc8efe8413178c64985c505ae0b720d6cbb917de08f45fe4179813609fc0d681792116111c04b8fcf0632128c2158fea82f306b413f82a902f206b413f82bd001610ac104831f06a22fd4358861705e10826215800b15722adc0178d8505da111c9068bf91c72025c0868fea82f306b413f820917c6170c154809706262ecc19b8f7f0d621b0c253831917d205e423b9016894f322c2cc8a2f20aa28c2154c00b17bd08260d6827f0552025c1048bbb066e10ac1a686ab0d62350433486c30c2e0bc46038319181612860ec895b21d90bc60c88599089e129a104c3130412382a154c1ad04fe0aa418f800b17e22fd470c844f1d2a1aaa154c1ad055209fa104cd4105e20822154c00b17e2025c15441ad84fe21041e68097062606b21e6c00b19050e0619b833317790aa600586db066e2eda13fc7ed00d61fb418f802f079a0c4c1548b09094203fc1c084af1916166413f438196120bcc160908f05870e041618599105228fc1c78a4685870b0c68544af863e00bc58482e3195216642278a628943324c0e485c50fba26744cf839d073626541ef898885533364682859900da0aa224fc44f1d251246441888f209222921e6cc85084e0f3418f8ca90322166424843cd879a2f32248c44f094e1b5474942a983220aa46b28952851b00bc14643cd8b8600ac7c28de70c6218bc19286dd0d720f34178c2f11d250a2e0ec828a87c30cdc21583e0890710ac19a921e88ff2a0c5db4475827a285216ec0ad05b911be79786d91af90b7623a88a485b70b7416d823888cb2fc4628845d866e34aa225c017089511668f18cce88a30d0c19d8c4e88971004656428d851a1682222cd0719e2316c19e82a08887002c6514439a02a1e7c2484437866e4562200c1d9068613643b486f10c6e100220ecc4f18be26fc61f440b83b247ea10bc2ad055e06ec10b41b797de353c5ff406f83a6352a024c4d706663edc35587650cb6003c0db40418cd21b0c6978040805b00b402490d500dd015e115822900ae3792204c09b1799101e8d28e7c880300046a643fd950631421fdcdcb0d56001479543f3801632820a8d09909c20ecc038903f1cca38bc4d1815087db3f8449984470736129a1f0d21f19190f5e5f3844b182d0f3e3548d2f0d56196c315923918dd094e835908b0626012412943bfa3ea3f821dec9c518a90ea6620844f18c90e1e20f8fea86fb442425887c886bb002c5e5434fa43e320a0aac191089e05520d6cfcf0632306c0d68c8e8693113c83c8d5686630ccc20f8fb71b961aac05880050c3d0bfe1ca8a2485a73e1464342c399ea0de44078a47073628e2160c55123d108f6021823d17f50af60e28752847b08f45dc42a185422fea154c44f1f7d034e15480d2856f00e411e42a19a56316a14dc6af1c010a3e8138bb8851b12fc7d5406380c634aa13fc1c5133909ee1b782799346) (ReplayFast.packedGroup 6 0x3ac41e48f6b1dc20cbc88c9229044608bc05b820c841301448ff8073075a0cbc8e2830d06f642ec7808ee90baa428429f850a840f20d47048117025e049c0cd83e883db47fc188919b091207941688162837f377c1058311002200642ca82ed1c7209220dbc0ff211d06b60058b96835708641b88582834300a4647419f945e0bfc400419b80a201cc1b780ab0706008c1728fdc830b107c6064183a3421bfc6b78a9e82f346448bc8013236d05ce08a90c880ab0d1402a8c0c82d3107c6f041659b7e25aa0abcad71c6103d60288ecd022203d479281571f3a359c0c382c901b600543cf415780a20c346bf838307760372096c3b5081d022669786a301120fd40e590e681ab1b0c3588ffa819303545aa40699b7601a2035c31122f2118c8d884ce807f09ac2dc803e80d30ccc20d909080c70d1402a8c96808f0c4449a8457213601c4105824902ce052200ec01d00d2011c035812d010a0c7c6c28457005e0bb41b780c9012e24e4777809b00c60434005842b069e2edc4e28bf6819303fc1d68dcd085e37d42ec4063812e3bbc04d80c900c62fba064c09712723bbc04d80c917c20a3c600412d82ae025c023806b1dde026c096800b17e22edc3cc8bf6825b011c0348157025a025c0358eef013630045f78bfb17720b8419e84d70b863a0c23786d9074e356c5ed84551a39055e023806b02ae3bbc04b800b183e002c22e8ca082af011c064c06b1936011c7778097019104b6023806b1dde026c04b812d02ae002c5f98bb714ea2fda0abc047012e01ac096800b183e011c035812d0016327409680471dde055c22e81be82af04b4023806b1dde0cc41f9412d808e025c0358eef013604b40d68c00825b011c777809700d6018c064cc21067a0322065cc1120762f92031cc4f00c633da064cd2b195501a604b806880d73bbc18c80c880d301ac0968069101a032600e853b019247bc06581570952422a0abc31300960c2c2b1906a80d301a4035412d803a00c4835836f0626361402580c9095247bc18580cb1f9101a6034801c819312ec845406b808e0c7c096806b013624e46c280c9088e3bbc0058c5702ae2eda035c12d008e3bbc18f800b013624e40358beb033e424a035cd85088e026c0058bcb001601ac0abc00b0b8a13bc36f8e231f0a320a096c047063e3bbc04d89391b0a111c5e68c931956066c03c86310dba171427740c980163122057c333086d01b60e98c6c80d30c64018406586be0f9a023c0310039010601680788063150400b853e805b18c40208628803b00c4025801d09ce026c75b906b211600b4033806506de011c85081851e0207043a9404780620074777806502d241ac1b78b1f09ce00b40338017008e176c2e783df1b52469c33680f680cb00c4406801c808f05941184031812e00c4057801d002e026c215800b06a22edc3d58c58806300740578017008e3bbc01880830016026c215844303b20a2c5fa85990191011e00e801701063bbc057800b01360cdc017806516120bec0ec804700d22fd45ef8beb032210ac4224069866e002c04d82fb03b201a2032c00b00ca10045f8806d213d0196005806517f103861ef80f6815f038400e80171dde02bc04b812d0062079c0e9882f13a504b677780af012e114420e40af802e025c6304047802e42842ed80ff03ce2754118875d031202bc02340e1803a3bbc070809b025a10040db412d9dde00c404180171a2216640f381d113a5038600e809b01063bbc0708451025a2fbc5f089bf17fd04b677780e1025a116467a412d90421c0a070c0171806344434f8cde80db1aac32d828880cb335c2148cfa805b025c610801d0136112c5e6401d803a00bc036831300ca00b4070916f1612476465b40e1812e026c7e7831901c2305c5e081d90856055c217812c82af0c6460b8313181e17b44e040e186320384622848318dd038618c842b04ce1004675402d80ca01b404d801d012e0c4c07081a102d2055c01691d91825055e8ec8c6a805b0074036831300ca2c6c04d80e1034205a40b9802d02ad05ce8ec8d1482d30c4c103402d813610ac19b834d0d6219a4355862b0626038404b903d193200b420583ce805b0c4c0d0804b060e0dfc0c28097143200b416d821f0be6372407b813b23de062c816415780da0c4c0ab40e1812e10ac0b9831907ae03840b48c4482e70c4c0b98be7182606448ec828d125105ce04b83e1108231120b4d21f066a31ba070c267191903260f389d280db007401780650136032449c8b09012e002c62b8bf71a0210ac2cc8e0723b2294c8c2806d027a254c0f68a128193026c032801d012e002c62b8bf700d72bb466a40659956007604d80c90b7e0074017817912722c247328065163e422c835816508be0dbc4cd8c950b223a148fe856480cb01ac0058097019217142df801d005e05e449c8b0902e603fc6e680af01c204bc09e82cf192a1e747e382ad219205a40af83bd1b0a3f444a4806506de3744055822f0466450a0b9c00b02132a0c62440c9812e01ac00e817902e603240258313211641ac22f836f02120f7c0c1839f22c9060e2e985d90292164c1854109a0d60dbc49c908b163e03fc0178b090f2a37340b28e8504a6266c3ce906302d20ab2064c00b005e24e45848109085e10ac0648a5282130434215810882e7007401781791272))) (q (q (ReplayFast.packedGroup 6 0x2c1fe800280cf00cc03340b780060d3435586b71a820df2033c4250102000c4e2806701631f34355408f8212000a040c0931fce0d72033c00b1c323142031c8f708f9015619a8287227900b60168e008007000c02a81ad00160d1400b8055000642d403380631de22a642598b9301ca11c421283bf074e03cc5b6406780aa000c5be80550006018c0198345002e2e640338b9323761efc5c4406780aa000c1a28017173242d43db8f7e80c70d1400b805500062e6485a91951669015600580031942000c14480550016000c049828a80ab000c144800300161fcc5e540098e0a30f2001c00916ca0d1400b800300122d9c0a98b428007024c033800916ca000c02a807300a2000c1a2801722de00d47588471016e42ec8ff87c702ae060c8f081bb1f3a0c341bd85651fda029c2c28e75059243fc047887f165e21e408181ab04ea0cd45c74003800608241a280630bb642ec039819700a203fc0408e09200e0fac81b861b03360c32040c01700a23c940c3830d22da0e0a031d0bb00e6000c0cb820900a2018c41a83b3065e47141868d7f2209018e0e08003217601cc0cb820900a20d14031919b0336050a031c345002e01cc03181cb1d5e401c76580cd1ed63dd2031c0810379000e00181b100c645741a2801701ea2cbc702807b09aa0b4a031c003068a005c0d891ff03960204031834523fe005c02890bb00e60ee46a48123238a39bc24d830d002a0d9c7808ee905e6175c2bb853f059a0b3c208406380c62cf4599819121b1018e0588f4b0056453a001c1b1068a005c0e0806322ba000c7048835025e049c43c885280c706c41a2801723fe000e0e580810296018c0018ba9239a462a0d8c345002e0c448cd84891fba45e48d8835f00a2086c0dc837323fe16140f282c921fe42740ee82ad026a06c20eec1c112f906f60d58b3d16662cec0c8841f108d06ae7b280b08297018c7a58b3881030cd45a08b870296358a031c34b21b21aac5c6862b207a1202006c07103b9002600680090e8230a2006c00d047e47c490091cf0a8e00241a28017047e47c40068033240202040d491cf03ce019c0de823101fa06ac1338417027a37fc29f806304d20a0448b4267868a005c0e98c69189a107c14241bda40247c40d48345002e0a3a006c009047e00cc04082671de206f409a80f30e820d1400b8295001a074c633400d9c321aa461590a9183a003460c429598460d1400b81e7084a2572133c26705290a164a088f51bfe01fc27f883d050a2512133c1d1047e47c40048345002e01b40d491cf04ce386435886ad0c2e188c02f853f07da41ec50d4295868a005c11f91f1068a00240d481e7239e0a3e29f890a84cf099c633406d83a201b211fc34501460026049800880c311048304009801201845ea911f23d9087e01a8e6500a242ec039851d0a320c341978d7f22321ba210bcb0914350856803858701ed05be0e291cf035223e2065ce650419018606591ff00e601840b185231f0d018600480510196377c8ff81cb02de304c0308d1482df37645ea40cb801247fc0e580cb22de085419a816f032a436210acc171bb234620b7c4611825032e1a291ff0012071406581570a76473c47c40cb801207141a283110a7a260a004c093051e019c0048055868a005c01a916f1d6211c405b80512176478402a823f061901566b78d21092605c40b782210b0a06ec10a4009851e019c1508009068a005c85d80730196085c8548054842f344c8f68c0a81970d1400b90bb00e60cd4065805580aa3dac1b8832f0dd20f6422d853f0a05068630d813e833701cc85d8f6b065e0ecc1b886e91e2a061c246819b1c12088c6e940558352473c02880730286466c18680551c123abc803861b07d101566bf8345002e3c941c18551075e0cbc0d082e7042e105c3fa853f0b36252402a421787ce13c427c88f883430bcc21e8022828742ec0398345002e014478a8143002a061c7048eaf200e081c5e183ef206e0ebc30d853f0baa070478f836a830f005c8e28f9d1ace061c2a780cd03ca0b240e0821f058a176c07f82168287014485d8073203e0bcc7658d671d5d032e19a91ed054a050c5f1400980120d1400b81a1084a0d44355862b05290026150828f066a0d1400b869900121aac26c9195000a196c7d380ca80130cd48e786990d561aa4356865b0c46017400491951e26032a150c28f00ce086e8bc83111fba0d7c1a280172176086a147c093051d060e758847100e61f1c02890bb03050a3e1a2801700ce47fc0e5828f016e11c4758916f02ae0a82152c33523da301c0ca918a85430a845eb8dd919710a8601a805100e60cd434c86ab0d62196c36190c708ee0c341bd80a71e22008a147c34523fe072c00b806704120a3c1508c0b15ce3392150c067051e47fc0e58e190d561ac431586690542473c0f842a1868a005c8c88025052b01e45eb428f84120cd41478705232a2f8a104c345002e42ec039819704110a3e84f86ab0e0a1da45e3406980d23ed2146c4770a290a2e5758c1e8513002c1a2801719450a0e8c08c2a846301c41d6832f09ba1f1c07e842f0c9637d4118427fa1520d2a133c7051881094e19b833316a1091e07e8dcd1f2e01c456e423d866e0cd4633423186f616da106d0bb00a201cc7c391ff2416148454f40b7a1760144732803500e6) (ReplayFast.packedGroup 6 0x2e9469d84fb0dba429c5d54049a33611dc004804900be2cf45a08b2b22de26f4599405f806605ac80f4049a33611dc004800301262cf45a091ff03da072c59c910d084a0352014cd411d050026001805f004e00246ae91ed0116183c6fc40098006017c013804900520024005868318a901861db8164809300a4024800900060d14190806d032a017c70091ed1bb2395431883230666072c01b86dd09d60244223811d05de00d4132405f805201241ae4029868a0124051805f00c6018401480b1006a39945578067039606540f8866922e9019e85d805100e638240978117024e020451086e913460fa2014c06100a201cc03181950092002400184e7068a14ec0c48029006a2c2410a81cb00ce07d433186690c561ac47008b2b0695019e028821505aa055c11d4029868a000c27380090a7601440ca81a900ce072c6ec800300922cac1a5802917ca01545f4406792ae161c80389250c122502030c05f00a201cc03180490012000c1a291ff00ce01840b1406780a247fc03983ad065e4714186837b2176139c29d8067006a3994557815702c60b442d981e51ce20884101406789ce02ba02fc063068a017c6ec808b039647fc6ea405f8092019c0b483510d561ac43568d410cd2188c5e78063032a017c0f881f7048a072c704810500c6065402f8049000603145e88aad156201a426b8d3b1afa07341bb81cf08923c72033c049179e47fc0e58063032a050a031c00900ce01f40318067800601cc85d808f00ce009c7008f4b0c620c8c36e84eb088e02dc01a8e6512d22abc1b78279215102de0138f4b066600248e78c8b1ac6072c8ff8cb280cf01240048ac1011e42ec039800301623994033820d181a06141998feb088e09ec4b440678162053c02480090016000c60a833500ce1a62058c0490012000c2738345006205ba057c53b02dd023e7f380090092301c00187fb1c3102061c1861b0d9901f60139093184d018e024800900062a0c5df404980062a0c0498ac70006018c049807d010240fc60e84e7048e2b246128151183209840244081812600248e785470102000c7b18c1a81030024613407d80062a0c0498c230066000c0588e1880930eac02440298d5a188c3558655032a00a41a4406d8016002464f406380fa0cd4031819503a64362031c07d066a024c040814f00060024005806d0d32457c86c91410d5606346a0806280fb01f4049800300e203f404780b7015e0d2c3548d2f050502de1d68dcd065e16fc86e408f8dba1ac413f4081868a000c27380090a7606a48e780810d32457c35586b1088e35043348fe121da07dc83d860d12a5020600491cf035200cc04983450006139c29d82170012473c645906918d901f6049800900fa08f41a586b10d5219a469780811cfa31940ca8ac281031f14001407d812601f404087e7066a109420380b718390206049807d0fce000c2128e190d561adc6a0837d1506313203ec009000601f408486990d561aa46a08d2f1cfa0ea40d1407d868a002400184e70a76473c0d4807d00061d142128e19090e250435581351a82210c1e190ec80fb00240018e190d56196c07a8081089e20dc3de400d83522182004cfe70012003403e808f06ba033610591cb037d023e7f3800d00162f2c00180091fce0034047838100fa184c1a686ad0c461aac6a086a9062212146ef820b0492296c6e7803706ea472c73c84e3088e03340868089064a13aa086cff9176503365de8be5106e3012047c00b1fce003403e86f7179501f6006918f1fce00340058bcb22de003403e831123363c5424484771fba42ec0048fe72396048c05d820680fb000c7f38009001a0d1418884e7038a466c244847700a2048c803853d00f9018e876856b00c5019e35586b11a82196c3618066801b024c004800d021a002c001814506961aac6a080cd207e1cb404740cd81260024006810d000605141a586ab1a821adc00580cd0c260df43f3808e828b024c004800d021a002c1a586ad0c460f3451d8c1e801b024c00483111e7224d484d8447049202bc00684231fd6000a006c0af00060d2c35586ad1a82188c0d18c69147633a2004c00d068a028c004800d0622466c23b91ff03961bdc7f3800322822f5a0a1d0d71c31048e0e5800309ce07140f28f5f000623c48a0818f17d10036038800d075a0cbc26880fd1b9a16fc7068002801b00240068033008e0c441a982ec821333942b38c6681eb000c0408029031e195a040c0030f32311a006c0090006139c019831105de119c22b82ed00e235b41b984e506c20cba004cfe7001600340408009176e2bac5fc400980120204006800301ea048c19a80fd1b9a16fc48940f58012003407a4009810200340848143001600246288ab519a100260058009084a101a0a1c1090247002c62c856719ad0426005800309ce0d14235896906da1f9c5a5834b0d561aa435b8d411a5e042473e8c5121de3122084c00319f61f3c67740f58932002c00184e7068a053c81f8b4b06961aac3588d410cb61b0c22180679a7635f42b587bb218e0514031400d9fce002c00180f508fe03d40338071075a00cc02b842f1bea003207ac0671fce002c001834500e6024c55c8ab71c7211345ef8029031e05dc32b81cb088e443c00882f280cf02047f3800b0006019c5db879917e1019e0408067019b)) (q (ReplayFast.packedGroup 6 0x40ec0b24001868605a405884d3000226f41d2802b021211dc06580371bb9022e004808300ee022c1018e7d0c6e3504103d0ef02ad080e04d80688013020c004409b8106026c0044089868202220fcc085043d03ae01a80ea83ef0ce479a41e9861e07a201dc3f1007507b619491e483c30cec86d41d98796005a0dfcd51002d064e90b801681e314cc00b40d386e2268a053c0350e6d02561b180a680df16b42ee406ba0f635944b4405f884e064a004c401001100b600e806880130024016802880830e9c740402da0e6022c1e0850d005a01040ee8bca808314345e5907303d900b63f88bd280570d0c037402594621dec2d685dd1f9a119c17540098406034c0128401011600ac016831b0142017c83680090a6e00440208309060e1224752806b04460692020c08b00be00246b685370a1a010483285f5156a2cd41bc8a4a80bf07640208ab5167e134c04a4041956a2cea016c02b0116028455a850d16762cf41d1841903b217b41048b35061e1a1c0f48375051900ae045834317ca0e8c20c80a1166639f431c863b0d2a1b048378bdf061e00ac016906d00220c1c8b9885c805b0c3c02f847703d100ae0d491cf124e0d64006402581a6080c21880a1037e3e240168025156a00ac18d834303b23e1431886290d8634bc6a68703006e081c18484770a22134c5b2402588623e240508343004a07640b0402583ee2e1401281e10ec500b601684311f1202840208ab506862cfc2698e830db234bc352867f1e521c041d08ed4808310c47c480a116662f9c73e85c301e218da016c4311f120284045802d00562ad402041bf81a602840fc8401014206a4218820d037e2ad40508431167a07640c88217166a0c3c1ad84270b32250c3a1890520aa24ec3e391d30605085e6a78b3c837f06a459991cf037e0c3c2138926841b2f1c55a80a1167e000459e41f98406022c0fc8ab523c62e920fcc1f9170101065d38aa1153a0102016cce315fa2bec0168b8084130d0c81183792039081e5cb8a9715260102101c0d303ea080c03e8209156a009c10384331f1108265ab8a85150200ac21980411f122d92069c1f501a601a2103cc8d15be2b6c020420383ea080c6458ab516c5080e0fa807d03f2478c5ab41f9804e473c4a541f7970a2a34544804083eb028400e41f3867626fa0f6c0350d0e0c3c7fa837b23f239420f4c30923ba00447fa41e1888e241a0eec30f1ca200d43438ff508be0d7c1c1823309261b220e7c615047106fe6458d4f17bd002618d916880030644004800103f100260c881d9001102ce21680b2811701f4045809f00a9022e5e7807d811601f404f81bf011d073677880d2837f01a473e81d901a618f481f86690722065a0ded1110219034e55a80a280fb01f4069802880c3018420740d381162ebc0698b2e8373049c81a40d3956a41cc5e340038006034a056c003015906d6001883e8363000c3d841ad8006206a0d5c003046d066e00190f2832f000c649418d8006300a0c3c003162906160018b108307000c5704177800632a20b7c003163905ae0018d0e82d3000c5d04165800633720abc003195505560018bfa82a7000c683415180062c320a5c0031a0505160018bfc8287000c5ce412f8006329a091c0031959045e0018ae2821b000c63b410980062e7a07ec003163103d60018cf281ab000c64d40cb80062e42064c003160d02de0018b9a8163000c5bf40af80063362051c0031909023e0018c2081170284001840880fb01f404f808b17a62ebc53f8b2e8117028403ec003005232a40018c2114fe01b6001809b16b901a60018b5c801307e40f880070012198a033d1e10485018e166826d0df901860f4840c80bf2f9c5d986d3166501560018ca48093187418e908920ca288a014c0031799002e12882aa801319540aa4003868a0074004800b16b6017c199800916c2000c02f8337009200240308b42800710ac02f833300520024001806704a62e8c1a886ab00c618ac32d805509a9019e02f8337005200240018067169e47fc0e583510d5618ac32d916680cf017c19b8009168647fc0e5805f064600a4004806301ca1354234825f164606d2031c7b50051017e02f8003001200a46958b4280bf002c004805f16b50186039811d075a1bf483091fe80bf10ac0018029069a1aac315865b0012032402ac8350396459a024c42b009200a400483510d561aa43158d2f00f200045b38d4d1685012685480290016000c004921f069a1aac3588d410cd21b0c024832509d613b42b58b5b00be072c02a8b6680bf47fc5b0883507562d5202ac00b000607c4886849d12010126001802907f60d32019c41108260ed403040298052002c0048b5a805300a4004800315062d0a014c0730012000c01984990052024c53c8b3b0666012402a8b3900be2ccc73280670696107c0e581e1043e1aac3588feb1a8219a42238d7d03e625a4365907b0b7e190202fc3330006113c1c340558052024c0048b3b00061fec7da404980122cec02a8b40805300cc0048003012629e48ff81cb00921eb459980cb0126002400184d7167210941a880290d550126019800901262d0400186990d621b0c3558d41066a34ec0e990c7093a4362019c033062200245b14033a176002400184e71fba012437b8ffd15462cf412d8033126a426c39b84470292) (ReplayFast.packedGroup 6 0x4f409a806700fe0824175407f81e2136c23181ae80cf03c40f684db002e28f4245806704121bd2033c46d0a0236648968ec91e3e39641b28908808f009407884db002e28f40418f8d0a063d0c23880670326028418782e705c6394c1a386c500fe0cac058873f07ce04c402391cc80ff0cbc02b85b5242617e2033c02501e2005c26d850308e23e342198431016e004c0e080eb05da04f409a813b03fe01fc009801900ce0c1a075c025019b0d5400b40b7804a136c00b80f1147a10cc218832f0a063d0c0d7813d061e140c1048ff500220c1c8e583651e3e16d44cd40b1849602c43c0839d0e2902c606183970e350226363812080ff41948d7871b0e26183438e406d9d861e740ec405b83420e2a023c7830789010e10b8102808308cc89190e2805b3b5c2d14025804a027c0ab8025013e01040128071008600b402c87e700da03ac02a80470fce01c40b3826f032e066c08685cb04c2016a023c7e700e2059c079811521560ee42348df71596201413580a9082a39c44b580b9012a011c56b406d8fce091a02dc97700fe21da021c12f005a010c1a087e3032d010e01287e7008300b483380a2805b01b4012c025005a10c48ef8041196e0094016843123be01045ea9187004a00b4050843123be2d94020c04300b6010404480b1016e031e013823c816f15b467c40b18082461c044c02d004a010c050805b007a01040e6808789aa170c213807b0c6218bc36e86b91ce63a0a020c05b00860094016803d01423eec0438bf5180e01045ee4087810e06540f84041867a0102043c025005a028402d8043007a2ce45988b35074e0b8419e824480b7010c02d8087230e380431886dd0fee32ba043c05b004a00b402180a1007a0c3c218835b04a2021c2cc8b62810f2d7c2e1842709aa29644488667132d016e012802d008610c4187825117a616645158427179d010e012802d08620eb4021805b011238048c38629010e327a044c0a102c9016e016804301423eec10f8bcb02d22f4a021c02d004a0c3c12880890086016c70086310dba1b9469d90751915016e904808508620eb46fa859900b61df451583991c72287a021cf0d075a020c1878a1903c609449048085086237d40508b630b32010a044c0251e1a00b4041830f1432078c1288bd30b3207444e1405ba412021421883ad1bea1664401877d026238e4727404383a21d7c4b18f871c6e38e40e182a71ee900f62188075022a42ac1dc8fa302ce37dc3f790b70162005403380b88073154489c4025804a32d4021805b0072009401e806f0a6a0c6c8398e33240a105c0448341007202dc1bc906f0d2e1a6c36086270c7e3b640e580c707460fd411886a0818f3fe467140b79d9e3352044cbf70faa2f9a01ec05b004a022405b803d05363402062d06f0d36189c72040b7804a2f52044c04300b600941878251011200f465b40898486304a02dc02503ea2d92021c157004b020c01280890322126402180b70072016c8398e010c5218b46978623018a34d47fc81fa818b3fe4669405b800203d40c38185067a380402d81610c6218a406380c503ae075436e86910cfa3e94368847a816f02dc050856d172902de00e8142816310cc11b4089804a07d40c8806f019a092473c84470112050c0a58e010c621b747494089849239e4223820b23960c4452d84e31b9e377c01b8375090a033403781f50682022470081610c52072c351852f0bd23d4c6ea86f2811302dc05883a308323e140448628832300940218191230e32ca0c8c1f516c1010e1a08d2b004b00a40c880430a6a0c6c1ad83c10b860092037c48503d1010e014823f181a01bc5f9833d0086028411c406f847e30340c883c100520c3c0508b3b007238fc2e1825300de2f92129c49f1a7a3fe2122c5c308dd08fe0c8802901420adc597406f80d639443238a3508e601ba0c8c029032214d418d9073240a2f8c0508c0516720d0413b419183222f4211ccb3b032a40ca0c8c029068202840c8823f04722fc4837869b0c7e460211cc02908662acc12284210471091654a8236847f02840c8830f047e0914128d07b1aca1bd2122cc0704874764110c359044108fe219830f240a08fc0d491cf0842249a11fc085061e296c01a8e5108be3fd406984210ef1064659c8a7d14f210cc11b8b3103221e4459a4191886629e459e8a7d061e48142108599047e2ccc0d4844f0322250c8d6893c847f0c3c01a8e5100d6117c7fa878b01a508f626b823b8b86379a11ccbcb0c922f1211bc0751eee426427080d28463134456242218842396a01ec195004e00f20f8c1d103e1087e59780a1005b00b402c87ea83e307c433186610cca196c69786231a6628da061c0c306da0e64125421b9b8e3cea10bc0f109b606fc153850284130d84104420d87fe10141c54201868e1b147c541ff83fe080409e82ac84133fb4180837284070eb4216806102123b7c6df41c9839203e20e6cb390ada2e4a0b4c19503a2471a0b2c56d16b5042621683ad070a40d207dc00116cd03ae2d680ea819700045eb409b8002048a033c30f1fea019c177408b9ce23942004cff31d150006004809f00020024412820300020024045810d01e60732045ce7d0c6e196c888819680570e9c08640018012027c004809b0116065c07d902b000239f431b863d1a82196c33486c30942)))) (q (q (ReplayFast.packedGroup 6 0x13ec88781cb024a024c00a81670006026400b8ed7004200c40e281c700be04f433b405f8132005c01a8ed70056017c156802900f6055a02fc0990266095449d919d1b9e13041e28054806300c4099825505620b7a018c96f0556065a010c5730bb9000e04c8017004200e47f68003027a04e47ff80f88007024c04c8015004213ec00b85dd0afe154c2a580391fda16fc0b3809700d2000c20b807880070264001896b0389000e001813101f1008604c8093002a00ac8878021027a04cc5e4851f03dd008604c8093002a00ac27d8167002e443c0e58073004200c428f897d038a071c01a846b012a0ab409a805f02a601ec0aa4095806a057c0ad809505e5008604c8093002a00ac00b8021038e040c42a402189f600540b38021055e04d4131897b0c222672010d10f1336149408e8fb10132024c00a802b09f6059c00b81df0396049403981c5006a3794010846b0996062c0af82ad026a2c84213900d02a9008604c8097023a01cc085813502620a8c010825d039e0c8404d40219a36193c8cf812d0155005627d8099002e443c0ef811d024a024c0398205077242dc05290bd002a00840548f0f01be034407280ad08d202dc0e282911d8639c40b8825902da00c4830899a816f024c04c8125023a443c0ef84fb040a0ee485b80a5217a037c06880ad01ca3c3c0548021012e005c08682b30bba3fb42a78573042602dc01881a9036223e205bc11d024a13ec1dc90b70dee02e4207813b016d043676b824f0422083c12685651c4a0dcc39981b10f9623ec1cd88f281bf04cc16d826b08d103461dc90bd040a443c08e812509f642dc0528f0f0132024c00b807301a204d48308f4681a30ee485b80a90042005405280d107e211a413580df038a0a447618e7102e209640b6810b806244d445240df84e6213c41882b902161944338810d0bba15fc7f685731096214442b80df0c221e8c09d8852821b213c15988591dae183442b402b805200ac02a40798052009c03c862f0d7204341e88054815f055476780ae8107026406640078106001c0fe418589be13740d5417d85a21b2a0b4c093029d059e8268271059602420b2ce3122a9058602b8f1e80e301c40398146829f027c047414d8e0a03320a5d07b20aa3c220a0c581144d032685d80c8820f01cc7c3407b80f618c432e8f2702821b7469d900d088e041a000c00107ed051e0008bae82170004085414380023092090c0011831044e0008c588223000462640fb800230e207ac001186903ce0008c1e81db000460d40eb8002309a071c0011855036e0008c4a81af000462a40cd80022d0a065c001187903060008acc8013000400440b7816e1f644c7839b130902de05b87d7072a262a05bc38f071a1f7a047c001011d02c600080170011026e50e819f20ca28bc400839d1452100c04d857d01ad026e832842f1e4502260008c28810726ec0f0406d8002308a033c32f0c96016c206405d8ab60edc02d864d0819016e1db91fc808f157c2728a9a8087136c078804323bd010629b831b1fdd0026004808e805703a408640258246028c06a81f302ed002602a8041008e002400e8069024600940a7802704e600ac068815709a638046f386310b92170436e865d0346074c79382970df237640a382b51b86114c34686848057055c700862900b6035401590fa80b7009402d91ff039637648b7817680b7003c0974025804a048a023c04102460024023801d00d206ec01384d903a601e43b486310c4219740d98007028237c40c591a0808f007403480259c0218c432e903b0145002600480550082048c0cb801d00d2380431886dd040d00260128093005201540918197003a01a42388eb106da009c0768e01001218c4316865d0c461be46a1825f000e01740de812f031604441dc809501c5009609180250083024c0144025814601dc0568eb4801f009c19f83a30d4e01e40078d368003010402d8025000238440e881608083010404f804680b7016c050804080b7009407d4047804a032a020c09b004b009400b809f004a010400b80471f12043a023c01701e2136c90d8043a0da3d0c00980668083009400b80f109b6020c02380b703263e2418780890082010c009814d037e0bcc120801301e2005c0c98f89029a0bcc0df84db061e022402d8e9d053e36aa02dc32b0fde005c0c9830f01e24284847836f0212016c05a83891c3a16a46c8405b865605f420740439df6136c00b819301423e1c036804309b63e1c19780f10412064c00b80a100da06fc26d8f8715360cbc77d830f1f1203c4758805b018221e4907820d0272044a02dc017014206a477d80f1053e016c8918fdb06d224bc0f191cd239e09a45b184d5102d01b600b830f01e2136c51e82e700ae2bda020c02509b603c400b8047016e3e240c9830f01120804020806d037e04c412080b0811315642d5920e80db009405b80410262005c0c9830f01e2136c19780eb0199010601280f1016e011c26d8083008202246d54041804a011c00b80f1016e064c1878f8909b608040df806d01420cbc0f682f901d60824179838b00820054095849501b6297a075c025002e02dc7c48193061e03c426d832f008e08040df85db07b23ac40e040cd85f208241c540b7808e00940788067002603ac0a682ee80cf005c218843301e2136c19785ad019a) (q (ReplayFast.packedGroup 6 0xebc1d88013063a03ac00082e702c1000601884db2132053c0a380f10a06043c2ed83dd07b2000475881a901b1004e26d832f032601fc1ea82ea8023023c1878031002203c490240118022004c03840118022023c1878e5108be00d47fa80030062094452d803701a6012c04284c32396067a009c08f002200d47fa830f1ca2117c0018a5b00320c1c18491cb1d4a0524117843300ea0dbc018808f06b6146c00983e50bb2363c000872080270cb4195807507d616f407f8d728023023c18780030062004484d80328023004418480370916004c34040118022014c1778ea51d12122c182403794b60c1c18491cb0916034a019c08f0062000c187825105d60bb41608011060e0c2468f848b0af6023c2199115039100c6071803101e600dc0198499011e000c0ee80ec806700dc018808f0066032c83980d68067023c001803303ba322a01bc1f5029900c6071803108f2126417a8003011e01f40a18379013a012401540318006050c071807d011e0de4018802b003603ac0c78033a0e603b2018c0a1011d003e018802b01c6053c00781468063000c0a1400789b2074c23c80068057020c03440158b5a3562004c19f20ca2872001c02b0006007c01580a10106002476080030056005402080ea801300ac00a8003008203ac01580a1010600c40018009078e044a004c02b08620054187835b010a010412880310d0e0dec52d80a1152206a4041819500120f0439e892712563c041758fed0c1624b2018c02b002a10c40c9830f0142020c001804101d600b676080f2802b00c4004802b002a00f405080870062031c0044027861e06546f88037061211dc2cc84a4802b00c400180e3002a002426980270475007e04f8146802b00ac00180a101990026001806d000600240a3809f00550026004802b085e0eb400a801f025604c42079047061e02d200fc02b06ae0024217801f0f0e1c641c98784803f00ac1ab8009003e01dc01680b301fe071c3a9402d80560d5c004801f00ee10bc01680ff024e0f940e390350e9e1c340ed80c2805b002400f802b085e411c2be835f061e080c70e81090be204642ef881d0ea50056015801f075a10bc6fa807706b6021401681c7038a03fc0db91330ba600cc01c835f002900e61d680611c66052c3fe4033885e0d6c04283ad1bea04ac207835f011500b63a68008802b174c03b808b03890026015842f075a0cbc00a84e100120d6c0428517206a1034093802c80130054015842f0006028418780091cba049c72785a705ca015a004c42f002a00ac8ef814b061e0eb419784e1003e37d403b8033038e002470e8fdb007208ac71b403995ba03e2019c42f01fe06dc016822b1b7d005600f802b085e00cc01c830f002900e629c835a806700ac21783ad065e007c019835b010a00fc01c84e5087e10ec184801105dd00e621783ad00ce00e4197403f885e00ac00f80148073156402d81b9005900561d6801500cd00ce1d68067062a005602e8047002900b61d68df5005900c60018088805b393c1af85b6803f00ac850803302e6000c018803f003e1d1c3e3811101f617dc13082c70071007e018802b214200cc0b9842f0006004c0168111003e477c584804f01b5007e217819301e2007c00990a1005601dc0998dab02963b5c40884bd1b3a1d4a016c02b085e000c850803302e600c4026801305ae00b439391df161203d4027c0010b321cc2016c42f032603c400f8013214200ac03b81331b561d2c0a584bd005a0702026c0fb05ae1c9c13081330ecd00fe018802b214200cc0b98003206a047c01f804f009a0442027c0f10435013607d82d70e4e09840948766807f00c401590a1006605cc21783ad00061d1c08880fb04c2039c01c8133228e21ca019c0ef007e0b2c81a4031a14200ac001850d03ce00c43e3804d006603bc0318115206901361d68031065e4284217800303a601344b0895d09e214dc0598965029604cc305860f1371013606083ad1bea13cc27b84f91ed642c2019c17300560eb4001850d03ce00c4197803304c2039c01c8133226613e44264039875a10bc01c897312e2183c4ba84f112ed00e601587c7085e0eb41978df509e613dc27c90b10166049c81a85f7044e3daa019c003024100c685083ad000600c40e982d700661d743a487591b1e04dc0598761053209f43aa403383a60b5c3ab86ed0eb100c60e9875d0a6e052c0bd80da8057000c04740159c3a042411785f6801312dc032400381320024001809700e600541d6842f1bae0cbc2d985f7045e427400880511c3a36fc17682f307ce06dc1908463096d00260018163001100860b281e480370bdc0ba40158012000e049800280173db48b84003802a000c00d8097013201a4010800b00560ee409a81008043025c00a809900d2005c855802102a1002e08e910b0132025c00a806900060134028801b001600cc2f885f300f200ae00b80550043055c014802b004e00c2005c05f0be60474001801b0be201e46d0910b002a01340278051006e025c00b8069038a02bc015842710a6040c16d800b007200847f68e1d132e261c1c6898c8017002c1314079877242da02fc11d000601340288e1f1e8d00c626b8de2802b375c21780730e8e0eb4001804d00a2047470e8dbf0aa206dc70783e680070474039910f00060eb483086fc8007) (ReplayFast.packedGroup 5 0x647a184630b1e131c28591131d35006e0248f6a802b003400d803b0029006e00685cf07c60f7c2ea8169032e3ac410c81c10036488c0ce401b853a065a00cc00300360064231802f05dd006600d801908c6133a00cc16900363b4c23182eb0a1613241ef817f00f6088c12b80188037012c0068003005605a400b84630622132c0c58029025e035409183790035012e006801700de12d41888497009608b42fb80690bf5012e0cb8169002e164c6928497045215d44cd80f70b9e17541f1856504d202040da80a9009502060cb82d7031a000c149814480df137403784ab0b26157c2b085031dce0034097816900760f7c4b481c080ff471403a405980b20c8203ec059019d01ee02c81a480f301640d4402b863e00aa017c02f005500b6016802a803b02f4040400b803a002a039c04d00e50126024819880ef007c5104075803e0c32039c0bb02f101c600e81eb005500060648000800b00140be406f820e0002036c005028101a600287c680cf0854000406583f20002031d01f00010186002818880bf0014069405d800a269a02dc0a70001015e002922a80a72abc0004051800a4462027cfdd0001013685d8000809744140004049a1820002023ce09000101160028e748087401c0004041800a379201fc005030100f67578000807300140ac403781220002019c08d000100c6002832e805b01140004023800a008a013c11b0001007e028800080333a943fe4015800604ba005c0350015004e00285fd0b661fe2007c005002a266a006c0990001001603980018006000403680050026003c015808f029e010c075814701e23b04079830f15220032009c00f0056050c04483a3002603cc170833920de3cac3494013801e00ac047806f01d6053c0a3808f1c0218c431686170c46009a007c08f00021874844831d0b02111c1b9835f06c20c5c0a180f307460b8419c83790eee0cbc26d869d011100160a1808f001e12b430e9065005e0c74000800501c603cc04483791dde10e477680ea800b038c20c83a3011e003c30e8001211216041b9836306c212b404f8147000a039407480f30242173406e86bf020a07da002c08f013e051c269833f001e18741b68e8b064e1aec0028ea2800300c404780010866477a000c001002307d40154001802200040388003028603140754011802203ca000c08f01d60004844802b0022023c016801e8003023c2198001011e0d5c00191ad0442050a000c03100261384000808f06b60b8c19483e70af63dd409882e700222c24047835b05ce0b8c001838b017e057407c40138062004400181ae8003004404780310006136c0788a3d065e))) (q (q (ReplayFast.packedGroup 4 0x3400180010a76004c2cd8066802f05a40068011000600a400b812e80330034008805d00b2016a003c00d0006001c0b48011005204bc0518e01031e358c31886290396185c348906f01aa007c00a804f00ea0c4423b873b02ed00560018037008600f400e4007800200340ab4001802205a40038001010a000c00a8537025e01cc00bc29b01a90056006801102ee003400080f102d2001c1e38122800f00340144001801a000400380ff0bb6005409b915b07620ebc281846d08b606aa00ac017000600042ed801507a60dbc1b881850a060b8c17480630049005600085db00320dbc1b881851e85001e0038019002a00042ed899b06de0dc47a1858f233a08747744019800203fc2ed915b1e85001e00a800101fe176c003915b0a0635944cd40158006005c03040078002176c83d899a800300340b4801500023b4c285846302ee05a400a80011da6142c22d846d08c6065c00b800700323594516803b0aae01b200cced302d200542858463000e01e4016802f00820bb47b581c10a0d001e1128235034e0afa000c169002e0064015801b01fa05bc0038000805700ac0b48019032e005c00a82e308da116c01d859301fa05bc534800080770b5c0c181770dd2166409b8a12805705a400c858f1aca006e00a85030a16006c4b44019802a) (ReplayFast.packedGroup 3 0x43fc7b7800e802b001c01a80170082003408b8e6500320bcc22f8014803300641ed8030803300641ea803080330dbc00b8011001a001408b8013000e00d47248f2500fa4264055803f00ae009c09f40178066004a002c00d000e001400f8183002d00160038035001a01040028017822e0062002c007006a01040b4800d002639940018011000201348b7806500b601ac00280171afe0bf402880230a4e017c26882f3007205744ce89a111f206b42ff819500e205aa00bc04d00ea01dc29080158dd200c2009c0071cca00d400b801f009a014c01e80150086004c03b805f14b9004e00b8047004e001c8b7801f1cca)) (q (ReplayFast.packedGroup 2 0x5a42e1802909ae01c2000c00700060044000800d0026001400a800b06de3924792838300fa003c004846b0a7a3924827919d00420b14070899a8013000400880590a7643a4004400fa2de01fa005c015000e00d400b8041001a001408b80130006000400582f31eda117c6b3853b00ea35fc8278d65008a) (ReplayFast.packedGroup 0 0xd000202c4000805502ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23957 : (runProg 6 (evenMask 217) (s23957,get4 s23957 0) p23957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h24 h36 h38 h44 h56 h64 h72 h74 h80 h85 h98 h102 h103 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s23957 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5017 u36 36) u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5691,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2412,Z7013,Z2412,Z2412⟩,(R u64 Z3267 64)⟩,⟨⟨(R Z298 u102 102),(R (R Z5153 u36 36) u56 56),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1512,(R (R Z5961 u10 10) u74 74),Z1512,Z1512⟩,⟨Z2621,(R (R Z7204 u10 10) u74 74),Z2621,Z2621⟩,Z3579⟩,⟨⟨Z717,Z5329,Z717,Z717⟩,⟨Z1801,Z6394,Z1801,Z1801⟩,⟨Z2797,Z7791,Z2797,Z2797⟩,Z3881⟩,⟨⟨(R u91 Z973 91),(R Z5463 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z2217 u108 108),Z6800,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2980 121),Z4610⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5044,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1380 91),(R Z5761 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u64 (R u44 Z2441 44) 64),(R (R Z7045 u10 10) u74 74),(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,Z3352⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z5185,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1542,Z6007,Z1542,Z1542⟩,⟨Z2662,(R (R Z7262 u10 10) u74 74),Z2662,Z2662⟩,Z3665⟩,⟨⟨Z764,Z5360,Z764,Z764⟩,⟨(R Z1869 u108 108),Z6682,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2845,(R Z4130 u22 22)⟩,⟨⟨Z1031,(R (R Z5505 u22 22) u56 56),Z1031,Z1031⟩,⟨Z2276,Z6860,Z2276,Z2276⟩,(R Z3102 u108 108),Z4905⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5083,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z1398 27),(R Z5813 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u121 Z2529 121),Z7089,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3432⟩,⟨⟨Z560,Z5240,Z560,Z560⟩,⟨(R u27 Z1572 27),Z6086,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2690,Z7347,Z2690,Z2690⟩,Z3754⟩,⟨⟨Z830,(R Z5399 u56 56),Z830,Z830⟩,⟨(R u37 Z1973 37),Z6729,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R (R Z2911 u88 88) u128 128),Z4282⟩,⟨⟨(R (R Z1142 u85 85) u88 88),(R (R Z5547 u36 36) u56 56),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2329,Z6898,Z2329,Z2329⟩,Z3166,Z4930⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5112,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 Z1455 21),Z5854,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2578,Z7150,Z2578,Z2578⟩,Z3545⟩,⟨⟨Z669,Z5296,Z669,Z669⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6202 u10 10) u74 74),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2738 101),Z7552,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3818⟩,⟨⟨Z921,(R (R Z5427 u22 22) u56 56),Z921,Z921⟩,⟨(R u121 Z2096 121),(R (R Z6759 u10 10) u74 74),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2943 121),Z4414⟩,⟨⟨Z1194,(R Z5604 u56 56),Z1194,Z1194⟩,⟨Z2368,Z6951,Z2368,Z2368⟩,(R Z3207 u128 128),Z4967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5026,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1329,Z5729,Z1329,Z1329⟩,⟨Z2424,Z7024,Z2424,Z2424⟩,(R u64 Z3274 64)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z5167,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1524 u22 22),Z5973,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2630,(R (R Z7210 u10 10) u74 74),Z2630,Z2630⟩,Z3596⟩,⟨⟨(R Z747 u16 16),Z5335,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6590,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R Z2804 u102 102),Z7806,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z4054⟩,⟨⟨Z985,(R (R Z5477 u22 22) u56 56),Z985,Z985⟩,⟨Z2222,Z6830,Z2222,Z2222⟩,(R u57 (R u27 Z3012 27) 57),(R Z4659 u56 56)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5051 u56 56),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1384 91),(R (R Z5770 u36 36) u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u64 Z2449 64),(R (R Z7050 u10 10) u74 74),(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3372⟩,⟨⟨(R u65 Z450 65),Z5190,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1547,Z6022,Z1547,Z1547⟩,⟨Z2674,(R (R Z7268 u10 10) u74 74),Z2674,Z2674⟩,Z3689⟩,⟨⟨(R u80 Z806 80),(R (R Z5378 u36 36) u56 56),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u101 Z1901 101),Z6702,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2855 u103 103),Z4154⟩,⟨⟨(R Z1038 u88 88),Z5516,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z2287 37),Z6872,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u57 Z3112 57),(R Z4911 u36 36)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5087,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z1404 27),(R Z5833 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2542,Z7119,Z2542,Z2542⟩,Z3443⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z5249,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R u91 Z1590 91),(R (R Z6104 u10 10) u74 74),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2694,Z7372,Z2694,Z2694⟩,Z3778⟩,⟨⟨(R u65 Z859 65),(R Z5404 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6737,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u57 Z2929 57),(R Z4314 u22 22)⟩,⟨⟨(R Z1147 u88 88),(R Z5568 u56 56),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2345,(R (R Z6906 u10 10) u74 74),Z2345,Z2345⟩,Z3175,Z4935⟩⟩,⟨⟨⟨(R u72 Z184 72),Z5120,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1494 u85 85),(R Z5863 u56 56),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2582,Z7165,Z2582,Z2582⟩,Z3550⟩,⟨⟨Z680,(R Z5307 u56 56),Z680,Z680⟩,⟨(R u98 Z1758 98),(R (R Z6218 u10 10) u74 74),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7559,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3824⟩,⟨⟨Z927,(R Z5431 u22 22),Z927,Z927⟩,⟨(R u121 Z2109 121),Z6765,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2950 57),Z4486⟩,⟨⟨(R (R Z1198 u85 85) u88 88),(R Z5647 u56 56),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R Z2377 u102 102),Z6957,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3211,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5033,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1346,Z5737,Z1346,Z1346⟩,⟨(R Z2432 u103 103),Z7029,(R Z2432 u103 103),(R Z2432 u103 103)⟩,(R u64 Z3283 64)⟩,⟨⟨(R Z352 u103 103),Z5175,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1531,Z5986,Z1531,Z1531⟩,⟨Z2641,(R (R Z7239 u10 10) u74 74),Z2641,Z2641⟩,Z3642⟩,⟨⟨(R u80 Z752 80),Z5345,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u98 Z1847 98),Z6609,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2829 u56 56),Z7813,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z4074⟩,⟨⟨(R u24 Z1002 24),(R Z5488 u22 22),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u44 Z2229 44),Z6848,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 (R u91 Z3038 91) 121),Z4702⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5058 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1389 91),(R (R Z5784 u36 36) u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u80 Z2470 80),Z7060,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3378⟩,⟨⟨(R u27 Z522 27),Z5201,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1551,(R (R Z6035 u10 10) u74 74),Z1551,Z1551⟩,⟨Z2679,(R (R Z7280 u10 10) u74 74),Z2679,Z2679⟩,Z3694⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z5383,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u37 Z1959 37),Z6715,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2886,Z4178⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5527,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z2310 101),Z6885,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3138 121),Z4916⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5093 u22 22),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1424 91),Z5844,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2559,Z7139,Z2559,Z2559⟩,Z3463⟩,⟨⟨Z618,Z5255,Z618,Z618⟩,⟨(R u91 Z1597 91),Z6138,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2700,Z7533,Z2700,Z2700⟩,Z3789⟩,⟨⟨Z898,Z5409,Z898,Z898⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6743,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2933 121),(R Z4342 u22 22)⟩,⟨⟨(R u24 (R u21 Z1151 21) 24),Z5579,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R Z2353 u38 38),(R (R Z6912 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3193,Z4945⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z5127,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1499 u85 85),(R Z5870 u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u98 Z2586 98),(R (R Z7174 u10 10) u74 74),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3566⟩,⟨⟨(R (R Z697 u10 10) u16 16),(R (R Z5317 u22 22) u36 36),(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6251,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2781,Z7770,Z2781,Z2781⟩,Z3841⟩,⟨⟨Z933,(R Z5443 u22 22),Z933,Z933⟩,⟨(R u98 Z2160 98),Z6773,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u57 Z2956 57),Z4542⟩,⟨⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),Z5656,(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨Z2382,Z7003,Z2382,Z2382⟩,Z3251,Z4994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5038 u56 56),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1358 u74 74),Z5750,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 Z2436 44),(R (R Z7037 u10 10) u74 74),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3337⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z5179 u56 56),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1538,Z5996,Z1538,Z1538⟩,⟨Z2647,(R (R Z7245 u10 10) u74 74),Z2647,Z2647⟩,Z3649⟩,⟨⟨(R u80 Z757 80),Z5349,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1854,Z6616,Z1854,Z1854⟩,⟨Z2836,Z7849,Z2836,Z2836⟩,(R Z4106 u56 56)⟩,⟨⟨Z1019,(R Z5492 u22 22),Z1019,Z1019⟩,⟨(R u44 Z2236 44),Z6854,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u64 (R u44 Z3069 44) 64),Z4722⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5075,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1393 91),(R Z5792 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2516 121),Z7066,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3385⟩,⟨⟨(R u91 Z554 91),Z5227,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1559 27),Z6068,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2685,(R (R Z7288 u10 10) u74 74),Z2685,Z2685⟩,Z3746⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z5391,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u37 Z1969 37),Z6725,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R (R Z2907 u88 88) u128 128),Z4242⟩,⟨⟨Z1138,Z5539,Z1138,Z1138⟩,⟨(R u101 Z2317 101),Z6893,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3149 121),Z4921⟩⟩,⟨⟨⟨Z141,(R Z5100 u22 22),Z141,Z141⟩,⟨(R u91 Z1429 91),Z5850,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2571,Z7143,Z2571,Z2571⟩,Z3517⟩,⟨⟨(R Z644 u5 5),Z5292,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u64 (R u24 Z1624 24) 64),(R (R Z6171 u10 10) u74 74),(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7540,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3810⟩,⟨⟨Z913,Z5416,Z913,Z913⟩,⟨(R u72 Z2057 72),(R (R Z6753 u10 10) u74 74),(R u72 Z2057 72),(R u72 Z2057 72)⟩,(R u121 Z2939 121),Z4378⟩,⟨⟨(R u24 Z1158 24),Z5589,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2361,Z6923,Z2361,Z2361⟩,Z3203,(R Z4958 u22 22)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z5137,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1504,Z5954,Z1504,Z1504⟩,⟨Z2600,(R (R Z7182 u10 10) u74 74),Z2600,Z2600⟩,Z3574⟩,⟨⟨Z706,(R (R Z5323 u22 22) u56 56),Z706,Z706⟩,⟨(R Z1787 u36 36),Z6372,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2788,Z7783,Z2788,Z2788⟩,Z3868⟩,⟨⟨(R u27 Z945 27),(R Z5457 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u44 Z2175 44),Z6777,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2976 121),(R Z4562 u36 36)⟩,⟨⟨Z1254,Z5675,Z1254,Z1254⟩,⟨Z2406,Z7007,Z2406,Z2406⟩,(R Z3260 u128 128),Z4999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5018 u36 36),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5695,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2414,Z7014,Z2414,Z2414⟩,(R u64 Z3268 64)⟩,⟨⟨Z300,(R Z5161 u56 56),Z300,Z300⟩,⟨Z1513,(R (R Z5962 u10 10) u74 74),Z1513,Z1513⟩,⟨Z2623,(R (R Z7206 u10 10) u74 74),Z2623,Z2623⟩,Z3589⟩,⟨⟨(R Z722 u74 74),(R Z5330 u36 36),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1811,Z6526,Z1811,Z1811⟩,⟨(R Z2800 u102 102),Z7803,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3890⟩,⟨⟨(R u91 Z977 91),(R (R (R Z5469 u22 22) u36 36) u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z2219 u108 108),Z6801,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2981 121),Z4614⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z5045,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u91 Z1381 91),(R Z5763 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u64 Z2443 64),(R (R Z7047 u10 10) u74 74),(R u64 Z2443 64),(R u64 Z2443 64)⟩,Z3353⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z5187 u56 56),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1543,Z6014,Z1543,Z1543⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7263 u10 10) u74 74),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3666⟩,⟨⟨Z765,Z5366,Z765,Z765⟩,⟨(R u37 Z1880 37),Z6690,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2847,Z4134⟩,⟨⟨Z1035,(R Z5506 u22 22),Z1035,Z1035⟩,⟨(R u37 Z2278 37),Z6869,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R (R Z3103 u108 108) u128 128),(R Z4906 u22 22)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5084 u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1399 27),(R Z5819 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u121 Z2532 121),Z7090,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3433⟩,⟨⟨Z565,Z5241,Z565,Z565⟩,⟨(R u91 Z1580 91),Z6090,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2691,Z7349,Z2691,Z2691⟩,Z3756⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5400,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 Z1974 37),(R (R Z6731 u10 10) u74 74),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2915 57),Z4286⟩,⟨⟨(R (R Z1143 u85 85) u88 88),(R Z5548 u36 36),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2339,Z6899,Z2339,Z2339⟩,(R u64 Z3172 64),Z4931⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5115,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u21 Z1461 21),(R Z5857 u56 56),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u98 Z2579 98),Z7158,(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3546⟩,⟨⟨Z670,Z5300,Z670,Z670⟩,⟨(R u98 Z1752 98),(R (R Z6204 u10 10) u74 74),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u101 Z2740 101),Z7554,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3820⟩,⟨⟨Z922,(R Z5428 u22 22),Z922,Z922⟩,⟨(R u121 Z2100 121),(R (R Z6760 u10 10) u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2944 121),Z4418⟩,⟨⟨(R (R Z1195 u85 85) u88 88),(R Z5634 u56 56),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2371,Z6953,Z2371,Z2371⟩,(R Z3208 u128 128),Z4977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5027,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1330 u10 10),(R Z5734 u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2427,Z7025,Z2427,Z2427⟩,(R u64 Z3276 64)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z5172,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1527,Z5974,Z1527,Z1527⟩,⟨Z2632,(R (R Z7211 u10 10) u74 74),Z2632,Z2632⟩,Z3598⟩,⟨⟨(R Z748 u16 16),(R Z5336 u56 56),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1815 u97 97),Z6596,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2805 u102 102),Z7808,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z4058⟩,⟨⟨Z989,(R Z5478 u22 22),Z989,Z989⟩,⟨(R u44 Z2224 44),Z6833,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 (R u27 Z3014 27) 57),Z4662⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5052 u56 56),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1385 91),(R Z5771 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u64 (R u44 Z2452 44) 64),(R (R Z7051 u10 10) u74 74),(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,Z3373⟩,⟨⟨(R Z455 u74 74),Z5191,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1548,Z6030,Z1548,Z1548⟩,⟨Z2676,(R (R Z7269 u10 10) u74 74),Z2676,Z2676⟩,Z3690⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z5379 u36 36),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u101 Z1902 101),Z6704,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R Z2856 u103 103),Z4158⟩,⟨⟨(R Z1040 u88 88),Z5523,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u37 Z2291 37),Z6874,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3132 121),Z4913⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5089 u22 22),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1421 91),(R Z5834 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2548,Z7124,Z2548,Z2548⟩,Z3451⟩,⟨⟨(R u80 Z596 80),Z5251,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1591 91),Z6114,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2695,Z7374,Z2695,Z2695⟩,Z3784⟩,⟨⟨(R u65 Z866 65),Z5405,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6739,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2930 121),(R Z4326 u22 22)⟩,⟨⟨Z1148,Z5569,Z1148,Z1148⟩,⟨Z2348,(R (R Z6908 u10 10) u74 74),Z2348,Z2348⟩,Z3178,(R Z4937 u22 22)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5122,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1495 u85 85),(R Z5864 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u98 Z2583 98),Z7167,(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3551⟩,⟨⟨Z681,(R Z5308 u56 56),Z681,Z681⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R Z6222 u10 10) u74 74),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z7564,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3825⟩,⟨⟨Z930,(R Z5432 u22 22),Z930,Z930⟩,⟨(R Z2112 u97 97),Z6768,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u57 Z2951 57),Z4502⟩,⟨⟨(R Z1199 u88 88),(R Z5648 u56 56),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2379 u102 102),Z6983,(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u64 Z3214 64),Z4986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5034,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1351,(R Z5747 u56 56),Z1351,Z1351⟩,⟨(R Z2433 u103 103),Z7031,(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R u64 (R Z3286 u56 56) 64)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5176,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1533,Z5993,Z1533,Z1533⟩,⟨Z2642,(R (R Z7240 u10 10) u74 74),Z2642,Z2642⟩,Z3644⟩,⟨⟨(R u80 Z753 80),Z5346,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u98 Z1848 98),Z6610,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2830 u56 56),Z7835,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z4078⟩,⟨⟨Z1005,(R Z5489 u22 22),Z1005,Z1005⟩,⟨(R u44 Z2230 44),Z6850,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4710 u56 56)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5065,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u91 Z1390 91),(R (R Z5785 u36 36) u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u80 Z2476 80),Z7062,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3380⟩,⟨⟨(R u27 Z531 27),Z5205,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1552,(R (R Z6036 u10 10) u74 74),Z1552,Z1552⟩,⟨Z2680,(R (R Z7283 u10 10) u74 74),Z2680,Z2680⟩,Z3696⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5386 u56 56),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u37 Z1960 37),Z6717,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2888,Z4182⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z5529,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u101 Z2311 101),Z6887,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3142 121),(R Z4917 u56 56)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5095 u22 22),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1425 91),(R Z5847 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2565 u34 34),Z7140,(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3465⟩,⟨⟨Z621,Z5278,Z621,Z621⟩,⟨(R u91 Z1598 91),Z6154,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2703 37),Z7534,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3792⟩,⟨⟨(R Z904 u22 22),(R Z5412 u56 56),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z2054,Z6744,Z2054,Z2054⟩,(R u121 Z2934 121),(R (R Z4354 u22 22) u56 56)⟩,⟨⟨(R u24 (R u21 Z1152 21) 24),(R Z5581 u56 56),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R Z2354 u38 38),(R (R Z6913 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3194,Z4947⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z5131,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1500,(R Z5871 u56 56),Z1500,Z1500⟩,⟨(R u98 Z2587 98),(R (R Z7177 u10 10) u74 74),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3569⟩,⟨⟨(R u80 Z699 80),(R Z5318 u22 22),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6262,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2783,Z7771,Z2783,Z2783⟩,Z3854⟩,⟨⟨Z934,(R Z5447 u22 22),Z934,Z934⟩,⟨(R (R Z2166 u74 74) u108 108),Z6774,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2973 121),Z4546⟩,⟨⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R Z5659 u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨Z2401,Z7004,Z2401,Z2401⟩,Z3257,Z4995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5039,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z1377 27),Z5752,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2437,(R (R Z7039 u10 10) u74 74),Z2437,Z2437⟩,Z3339⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5180,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1539,Z5998,Z1539,Z1539⟩,⟨Z2649,(R (R Z7257 u10 10) u74 74),Z2649,Z2649⟩,Z3651⟩,⟨⟨(R u80 Z758 80),Z5356,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u98 Z1856 98),Z6618,(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z2837,Z4110⟩,⟨⟨Z1025,(R Z5493 u22 22),Z1025,Z1025⟩,⟨(R u44 Z2239 44),Z6857,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R (R Z3099 u108 108) u128 128),Z4726⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5076,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1394,Z5793,Z1394,Z1394⟩,⟨(R u121 Z2519 121),Z7084,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3386⟩,⟨⟨(R u91 Z555 91),Z5228,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1564 27),Z6070,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2686,Z7311,Z2686,Z2686⟩,Z3749⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z5394,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u37 Z1970 37),Z6726,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2908 u88 88),Z4246⟩,⟨⟨Z1139,(R Z5544 u36 36),Z1139,Z1139⟩,⟨(R u101 Z2320 101),Z6895,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3150 121),Z4923⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5107,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1430 91),Z5851,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u98 Z2573 98),Z7146,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3519⟩,⟨⟨Z665,Z5293,Z665,Z665⟩,⟨(R u80 Z1635 80),(R (R Z6177 u10 10) u74 74),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u101 Z2729 101),Z7541,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3811⟩,⟨⟨Z914,(R (R Z5421 u22 22) u36 36),Z914,Z914⟩,⟨(R (R Z2058 u102 102) u103 103),(R (R Z6755 u10 10) u74 74),(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,(R u121 Z2940 121),Z4394⟩,⟨⟨(R u21 Z1160 21),Z5591,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2362,Z6924,Z2362,Z2362⟩,Z3204,(R Z4959 u22 22)⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z5141,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1506,Z5955,Z1506,Z1506⟩,⟨Z2616,(R (R Z7184 u10 10) u74 74),Z2616,Z2616⟩,Z3575⟩,⟨⟨(R u80 Z711 80),(R Z5324 u22 22),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R Z1788 u36 36),Z6377,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2790,Z7785,Z2790,Z2790⟩,Z3873⟩,⟨⟨(R u27 Z954 27),(R (R Z5460 u22 22) u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2207,Z6795,Z2207,Z2207⟩,(R u121 Z2977 121),(R (R Z4574 u36 36) u56 56)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z5687,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2407,Z7010,Z2407,Z2407⟩,(R Z3262 u128 128),Z5000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5021,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5699,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2420,Z7022,Z2420,Z2420⟩,(R u64 Z3270 64)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z5162,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1516,(R (R Z5963 u10 10) u74 74),Z1516,Z1516⟩,⟨Z2626,(R (R Z7207 u10 10) u74 74),Z2626,Z2626⟩,Z3593⟩,⟨⟨Z724,Z5333,Z724,Z724⟩,⟨(R (R Z1812 u97 97) u103 103),Z6570,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R Z2802 u102 102),Z7804,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3892⟩,⟨⟨(R u91 Z979 91),(R Z5473 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z2220 u108 108),Z6803,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2982 121),(R Z4634 u56 56)⟩⟩,⟨⟨⟨Z35,Z5048,Z35,Z35⟩,⟨(R u91 Z1382 91),(R (R Z5764 u36 36) u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2446 44),(R (R Z7048 u10 10) u74 74),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3357⟩,⟨⟨(R u65 Z443 65),(R Z5188 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1544,Z6016,Z1544,Z1544⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z7266 u10 10) u74 74),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3668⟩,⟨⟨Z770,(R Z5369 u56 56),Z770,Z770⟩,⟨(R u37 Z1885 37),Z6693,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2850,Z4138⟩,⟨⟨(R Z1036 u88 88),(R Z5507 u22 22),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z2281 37),Z6870,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3105,Z4907⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5085,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z1400 27),Z5820,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2537 u97 97),Z7092,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3437⟩,⟨⟨(R u44 Z574 44),Z5244,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1584 91),Z6094,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2692,Z7362,Z2692,Z2692⟩,Z3763⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5401,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z2011,Z6732,Z2011,Z2011⟩,(R u57 Z2916 57),(R Z4299 u56 56)⟩,⟨⟨(R (R Z1144 u85 85) u88 88),(R Z5550 u36 36),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2341,(R (R Z6901 u10 10) u74 74),Z2341,Z2341⟩,(R u64 Z3173 64),Z4932⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5116,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1470,(R Z5858 u56 56),Z1470,Z1470⟩,⟨Z2580,Z7159,Z2580,Z2580⟩,Z3547⟩,⟨⟨Z671,Z5304,Z671,Z671⟩,⟨(R u98 Z1753 98),(R (R Z6211 u10 10) u74 74),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R Z2748 u85 85),Z7555,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3822⟩,⟨⟨Z925,(R Z5429 u22 22),Z925,Z925⟩,⟨(R u121 Z2102 121),(R (R Z6761 u10 10) u74 74),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2945 121),Z4458⟩,⟨⟨(R (R Z1196 u85 85) u88 88),Z5636,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2374,Z6954,Z2374,Z2374⟩,Z3209,Z4979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5029,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1331 u10 10),Z5735,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2429 u103 103),Z7027,(R Z2429 u103 103),(R Z2429 u103 103)⟩,(R u64 Z3277 64)⟩,⟨⟨(R u72 Z332 72),Z5173,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1528,Z5975,Z1528,Z1528⟩,⟨Z2636,(R (R Z7212 u10 10) u74 74),Z2636,Z2636⟩,Z3613⟩,⟨⟨(R Z749 u16 16),Z5337,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6606,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2806,Z7810,Z2806,Z2806⟩,(R Z4062 u22 22)⟩,⟨⟨(R u24 Z995 24),(R Z5481 u22 22),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u44 Z2226 44),Z6835,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 (R u27 Z3015 27) 57),Z4666⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5053 u56 56),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1387 91),(R (R Z5779 u36 36) u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2463,Z7054,Z2463,Z2463⟩,Z3375⟩,⟨⟨Z512,Z5192,Z512,Z512⟩,⟨Z1549,(R (R Z6033 u10 10) u74 74),Z1549,Z1549⟩,⟨Z2677,(R (R Z7270 u10 10) u74 74),Z2677,Z2677⟩,Z3691⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5380 u36 36),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u101 Z1903 101),Z6713,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R Z2857 u103 103),Z4162⟩,⟨⟨(R Z1041 u88 88),Z5525,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z2304 101),Z6879,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3136 121),Z4914⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5090 u22 22),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1422 91),(R Z5839 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2552,Z7126,Z2552,Z2552⟩,Z3456⟩,⟨⟨(R u80 Z608 80),Z5252,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1592 91),Z6126,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2696,Z7513,Z2696,Z2696⟩,Z3786⟩,⟨⟨(R Z878 u85 85),Z5406,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6740,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2931 121),(R (R Z4330 u22 22) u36 36)⟩,⟨⟨(R u24 (R u21 Z1149 21) 24),Z5572,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R Z2350 u38 38),(R (R Z6909 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3183,Z4939⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5124,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1496,Z5866,Z1496,Z1496⟩,⟨(R u98 Z2584 98),Z7168,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3563⟩,⟨⟨Z691,Z5310,Z691,Z691⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R Z6224 u10 10) u74 74),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z7701,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3830⟩,⟨⟨Z931,(R (R Z5439 u22 22) u56 56),Z931,Z931⟩,⟨Z2117,Z6770,Z2117,Z2117⟩,(R u57 Z2953 57),Z4526⟩,⟨⟨(R u24 Z1206 24),(R Z5649 u56 56),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2380 u102 102),Z6986,(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u64 Z3219 64),Z4989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5036,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1356 u74 74),(R Z5748 u56 56),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2434 u103 103),Z7032,(R Z2434 u103 103),(R Z2434 u103 103)⟩,(R u64 (R Z3288 u56 56) 64)⟩,⟨⟨(R u72 Z383 72),Z5177,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1535,Z5994,Z1535,Z1535⟩,⟨Z2644,(R (R Z7242 u10 10) u74 74),Z2644,Z2644⟩,Z3645⟩,⟨⟨(R u80 Z754 80),Z5347,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1850,Z6611,Z1850,Z1850⟩,⟨(R Z2831 u56 56),Z7837,(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z4086⟩,⟨⟨(R u24 Z1008 24),(R (R Z5490 u22 22) u56 56),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u44 Z2233 44),Z6851,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4714 u56 56)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5066,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u91 Z1391 91),(R Z5786 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2482 u108 108) u128 128),Z7064,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3382⟩,⟨⟨(R u91 Z548 91),Z5206,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1554 27),Z6046,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2683,(R (R Z7284 u10 10) u74 74),Z2683,Z2683⟩,Z3727⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5387,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u37 Z1961 37),Z6722,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2891,Z4198⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z5532 u36 36),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z2313 101),Z6890,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3143 121),Z4918⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5098 u22 22) u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1427 91),(R Z5848 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2568,Z7141,Z2568,Z2568⟩,Z3489⟩,⟨⟨Z628,Z5285,Z628,Z628⟩,⟨Z1606,Z6158,Z1606,Z1606⟩,⟨(R u37 Z2706 37),Z7536,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3794⟩,⟨⟨(R Z906 u22 22),(R Z5413 u56 56),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u72 Z2055 72),(R (R Z6748 u10 10) u74 74),(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R u121 Z2935 121),Z4370⟩,⟨⟨(R u24 Z1154 24),(R Z5582 u56 56),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2356,(R (R Z6914 u10 10) u74 74),Z2356,Z2356⟩,Z3201,Z4949⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z5135,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1501,Z5879,Z1501,Z1501⟩,⟨Z2589,(R (R Z7179 u10 10) u74 74),Z2589,Z2589⟩,Z3570⟩,⟨⟨(R u80 Z700 80),(R Z5320 u22 22),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1765,Z6366,Z1765,Z1765⟩,⟨Z2784,Z7772,Z2784,Z2784⟩,Z3861⟩,⟨⟨Z935,(R (R Z5450 u22 22) u56 56),Z935,Z935⟩,⟨Z2170,Z6775,Z2170,Z2170⟩,(R u121 Z2974 121),Z4550⟩,⟨⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R Z5665 u36 36),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z2403,Z7005,Z2403,Z2403⟩,(R Z3258 u128 128),Z4996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5040,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z1378 91),(R (R Z5757 u36 36) u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u64 Z2438 64),(R (R Z7042 u10 10) u74 74),(R u64 Z2438 64),(R u64 Z2438 64)⟩,Z3341⟩,⟨⟨(R u72 Z392 72),Z5181,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1540,Z6005,Z1540,Z1540⟩,⟨Z2651,(R (R Z7259 u10 10) u74 74),Z2651,Z2651⟩,Z3661⟩,⟨⟨(R u80 Z759 80),Z5357,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u98 Z1857 98),Z6624,(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z2839,Z4114⟩,⟨⟨Z1029,(R (R Z5503 u22 22) u56 56),Z1029,Z1029⟩,⟨(R u44 Z2242 44),Z6858,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R Z3100 u128 128),Z4730⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5081,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 Z1396 27),Z5799,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u121 Z2523 121),Z7086,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3388⟩,⟨⟨(R u91 Z557 91),Z5235,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1565 27),Z6072,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2687,Z7312,Z2687,Z2687⟩,Z3750⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5397,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u37 Z1971 37),Z6727,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R (R Z2909 u88 88) u128 128),(R Z4274 u36 36)⟩,⟨⟨Z1140,(R Z5545 u36 36),Z1140,Z1140⟩,⟨(R u101 Z2322 101),Z6896,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3155,Z4924⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5108,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1446,Z5852,Z1446,Z1446⟩,⟨Z2574,Z7147,Z2574,Z2574⟩,Z3524⟩,⟨⟨Z666,(R Z5294 u56 56),Z666,Z666⟩,⟨(R u80 Z1644 80),(R (R Z6178 u10 10) u74 74),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u101 Z2732 101),Z7543,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3816⟩,⟨⟨Z916,(R Z5424 u22 22),Z916,Z916⟩,⟨(R u57 Z2076 57),(R (R Z6756 u10 10) u74 74),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2941 121),(R Z4406 u56 56)⟩,⟨⟨(R u21 Z1164 21),Z5595,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2365,Z6928,Z2365,Z2365⟩,(R Z3205 u128 128),(R (R Z4962 u22 22) u56 56)⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R Z5144 u56 56),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1507,Z5956,Z1507,Z1507⟩,⟨Z2618,(R (R Z7185 u10 10) u74 74),Z2618,Z2618⟩,Z3577⟩,⟨⟨(R u80 Z712 80),Z5327,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1799,Z6379,Z1799,Z1799⟩,⟨Z2792,Z7787,Z2792,Z2792⟩,Z3875⟩,⟨⟨(R u91 Z967 91),(R Z5461 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2209,Z6797,Z2209,Z2209⟩,(R u121 Z2978 121),(R Z4578 u36 36)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z5688,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2409,Z7011,Z2409,Z2409⟩,Z3263,(R Z5013 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5022,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1328 u10 10),Z5705,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2421,Z7023,Z2421,Z2421⟩,(R u64 Z3271 64)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z5166,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1519,(R (R Z5964 u10 10) u74 74),Z1519,Z1519⟩,⟨Z2627,(R (R Z7209 u10 10) u74 74),Z2627,Z2627⟩,Z3595⟩,⟨⟨Z739,Z5334,Z739,Z739⟩,⟨(R (R Z1813 u97 97) u103 103),Z6572,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R Z2803 u102 102),Z7805,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z4050⟩,⟨⟨(R u91 Z980 91),(R Z5474 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z2221 u108 108),Z6804,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4658 u56 56)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5049,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z1383 91),(R Z5765 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u64 (R u44 Z2447 44) 64),(R (R Z7049 u10 10) u74 74),(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,Z3359⟩,⟨⟨(R u65 Z447 65),(R Z5189 u56 56),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1546,Z6018,Z1546,Z1546⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z7267 u10 10) u74 74),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3670⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5375 u36 36),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6694,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R Z2853 u103 103),Z4142⟩,⟨⟨(R Z1037 u88 88),(R Z5508 u22 22),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z2285 37),Z6871,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3111 57),Z4908⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5086,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1402 27),(R Z5832 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2541,Z7093,Z2541,Z2541⟩,Z3441⟩,⟨⟨(R u44 Z585 44),Z5245,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1586 91),(R (R Z6102 u10 10) u74 74),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2693,Z7366,Z2693,Z2693⟩,Z3776⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5402,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6734,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u57 Z2923 57),Z4302⟩,⟨⟨(R (R Z1145 u85 85) u88 88),Z5567,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2342,(R (R Z6903 u10 10) u74 74),Z2342,Z2342⟩,(R u64 Z3174 64),Z4934⟩⟩,⟨⟨⟨(R u72 Z180 72),Z5119,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1489,Z5860,Z1489,Z1489⟩,⟨(R u98 Z2581 98),Z7161,(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3548⟩,⟨⟨Z679,Z5305,Z679,Z679⟩,⟨(R u98 Z1754 98),(R (R Z6214 u10 10) u74 74),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2753,Z7558,Z2753,Z2753⟩,Z3823⟩,⟨⟨Z926,(R Z5430 u22 22),Z926,Z926⟩,⟨(R u121 Z2106 121),(R (R Z6762 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2946,Z4470⟩,⟨⟨(R (R Z1197 u85 85) u88 88),Z5644,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R Z2376 u102 102),Z6956,(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R Z3210 u128 128),Z4983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5032 u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1344,Z5736,Z1344,Z1344⟩,⟨(R Z2430 u103 103),Z7028,(R Z2430 u103 103),(R Z2430 u103 103)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u72 Z334 72),(R Z5174 u56 56),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1530,Z5976,Z1530,Z1530⟩,⟨Z2639,(R (R Z7213 u10 10) u74 74),Z2639,Z2639⟩,Z3620⟩,⟨⟨(R u80 Z751 80),Z5339,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u98 Z1845 98),Z6608,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2827 u56 56),Z7812,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z4070⟩,⟨⟨(R u24 Z1001 24),(R Z5485 u22 22),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u44 Z2227 44),Z6837,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 (R u91 Z3029 91) 121),Z4670⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5054,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u91 Z1388 91),(R (R Z5783 u36 36) u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u80 Z2465 80),Z7059,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3376⟩,⟨⟨(R u27 Z518 27),Z5196,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1550,(R (R Z6034 u10 10) u74 74),Z1550,Z1550⟩,⟨Z2678,(R (R Z7279 u10 10) u74 74),Z2678,Z2678⟩,Z3692⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5382,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R Z6714 u10 10) u74 74),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103)⟩,(R Z2858 u103 103),Z4170⟩,⟨⟨(R u21 Z1057 21),Z5526,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z2307 101),(R (R Z6884 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3137 121),Z4915⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5091 u22 22),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1423 91),(R Z5843 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2554,Z7137,Z2554,Z2554⟩,Z3460⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5253,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1596 91),Z6134,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2699,Z7531,Z2699,Z2699⟩,Z3787⟩,⟨⟨Z883,(R Z5408 u56 56),Z883,Z883⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6742,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,(R u121 Z2932 121),(R Z4334 u22 22)⟩,⟨⟨(R u24 (R u21 Z1150 21) 24),Z5578,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R Z2351 u38 38),(R (R Z6911 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3192,Z4940⟩⟩,⟨⟨⟨Z191,Z5125,Z191,Z191⟩,⟨(R Z1498 u85 85),(R Z5869 u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2585,Z7170,Z2585,Z2585⟩,Z3564⟩,⟨⟨(R (R Z694 u10 10) u16 16),(R Z5315 u22 22),(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R Z6225 u10 10) u74 74),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z7703,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3835⟩,⟨⟨Z932,(R Z5441 u22 22),Z932,Z932⟩,⟨(R u98 Z2148 98),Z6771,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u57 Z2955 57),(R Z4538 u56 56)⟩,⟨⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),Z5650,(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R Z2381 u102 102),Z7001,(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u64 Z3221 64),(R Z4992 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5037,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1357 u74 74),(R Z5749 u56 56),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2435,Z7034,Z2435,Z2435⟩,Z3326⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5178,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1537,Z5995,Z1537,Z1537⟩,⟨Z2646,(R (R Z7243 u10 10) u74 74),Z2646,Z2646⟩,Z3647⟩,⟨⟨(R u80 Z755 80),(R Z5348 u56 56),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1851,Z6614,Z1851,Z1851⟩,⟨Z2834,Z7846,Z2834,Z2834⟩,Z4094⟩,⟨⟨Z1018,(R Z5491 u22 22),Z1018,Z1018⟩,⟨(R u44 Z2235 44),Z6853,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3052,(R Z4718 u56 56)⟩⟩,⟨⟨⟨Z88,Z5070,Z88,Z88⟩,⟨(R u91 Z1392 91),Z5789,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u57 Z2490 57),Z7065,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3384⟩,⟨⟨(R u91 Z550 91),(R Z5215 u22 22),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1558 27),Z6066,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2684,(R (R Z7287 u10 10) u74 74),Z2684,Z2684⟩,Z3743⟩,⟨⟨(R u80 Z819 80),Z5390,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u37 Z1962 37),Z6723,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2897,Z4226⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z5538 u56 56),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u101 Z2316 101),Z6892,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3144 121),Z4919⟩⟩,⟨⟨⟨Z139,(R Z5099 u22 22),Z139,Z139⟩,⟨(R u91 Z1428 91),(R Z5849 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u98 Z2570 98),Z7142,(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3496⟩,⟨⟨(R Z643 u5 5),Z5290,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u64 (R u24 Z1621 24) 64),Z6162,(R u64 (R u24 Z1621 24) 64),(R u64 (R u24 Z1621 24) 64)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7537,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3799⟩,⟨⟨Z910,(R Z5414 u56 56),Z910,Z910⟩,⟨(R u72 Z2056 72),(R (R Z6750 u10 10) u74 74),(R u72 Z2056 72),(R u72 Z2056 72)⟩,(R u121 Z2938 121),Z4374⟩,⟨⟨(R u24 Z1156 24),(R Z5583 u56 56),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2358,(R (R Z6915 u10 10) u74 74),Z2358,Z2358⟩,Z3202,(R Z4957 u22 22)⟩⟩,⟨⟨⟨Z247,Z5136,Z247,Z247⟩,⟨Z1503,Z5953,Z1503,Z1503⟩,⟨Z2594,(R (R Z7180 u10 10) u74 74),Z2594,Z2594⟩,Z3572⟩,⟨⟨(R u80 Z701 80),(R Z5321 u22 22),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R Z1786 u36 36),Z6370,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2786,Z7773,Z2786,Z2786⟩,Z3866⟩,⟨⟨(R u27 Z941 27),(R Z5452 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u44 Z2171 44),Z6776,(R u44 Z2171 44),(R u44 Z2171 44)⟩,(R u121 Z2975 121),(R Z4558 u36 36)⟩,⟨⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R Z5669 u36 36),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨Z2404,Z7006,Z2404,Z2404⟩,(R Z3259 u128 128),Z4997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5042,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z1379 91),(R Z5758 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2440 44),(R (R Z7044 u10 10) u74 74),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3351⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z5184,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1541,Z6006,Z1541,Z1541⟩,⟨Z2656,(R (R Z7261 u10 10) u74 74),Z2656,Z2656⟩,Z3663⟩,⟨⟨(R u80 Z760 80),Z5358,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u98 Z1860 98),Z6666,(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z2841,Z4122⟩,⟨⟨Z1030,(R (R Z5504 u22 22) u56 56),Z1030,Z1030⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6859,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R (R Z3101 u108 108) u128 128),Z4904⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5082,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1397 27),(R Z5811 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u121 Z2525 121),Z7087,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3390⟩,⟨⟨(R u91 Z558 91),Z5239,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1570 27),Z6080,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2688,Z7317,Z2688,Z2688⟩,Z3752⟩,⟨⟨(R u80 Z826 80),Z5398,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u37 Z1972 37),Z6728,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R (R Z2910 u88 88) u128 128),Z4278⟩,⟨⟨Z1141,(R Z5546 u36 36),Z1141,Z1141⟩,⟨Z2325,Z6897,Z2325,Z2325⟩,Z3158,Z4925⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z5111 u56 56),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1447,(R Z5853 u56 56),Z1447,Z1447⟩,⟨(R u98 Z2577 98),Z7148,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3525⟩,⟨⟨Z668,Z5295,Z668,Z668⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z6179 u10 10) u74 74),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u101 Z2734 101),Z7544,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3817⟩,⟨⟨Z920,(R Z5426 u22 22),Z920,Z920⟩,⟨(R u121 Z2093 121),(R (R Z6758 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2942 121),Z4410⟩,⟨⟨Z1193,Z5601,Z1193,Z1193⟩,⟨Z2367,Z6950,Z2367,Z2367⟩,(R Z3206 u128 128),(R Z4963 u22 22)⟩⟩,⟨⟨⟨(R u72 Z287 72),Z5146,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1510,Z5958,Z1510,Z1510⟩,⟨Z2619,(R (R Z7186 u10 10) u74 74),Z2619,Z2619⟩,Z3578⟩,⟨⟨(R u80 Z713 80),Z5328,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1800,Z6390,Z1800,Z1800⟩,⟨Z2794,Z7788,Z2794,Z2794⟩,Z3879⟩,⟨⟨(R u91 Z971 91),(R Z5462 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2214,Z6798,Z2214,Z2214⟩,(R u121 Z2979 121),Z4594⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z5689 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2411,Z7012,Z2411,Z2411⟩,(R u64 Z3265 64),(R Z5014 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23957 ok23957)
