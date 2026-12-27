import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s37044 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 57349) (lf 57349)) (node (lf 8265006124671624773784) (lf 9297996775047603634216) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139100905906333) (lf 135799619026964) (lf 139100905906333) (lf 139100905906333)) (node (lf 110016824881924623630630956) (lf 936830093601931284) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1294470) (lf 3260781) (lf 1294470) (lf 1294470)) (node (lf 97318121808009) (lf 8855392013067104190508) (lf 97318121808009) (lf 97318121808009)) (node (lf 2670694) (lf 1071955129416925232) (lf 2670694) (lf 2670694)) (node (lf 2023635) (lf 8781587015776552484896) (lf 2023635) (lf 2023635))) (node (node (lf 10671546515) (lf 900818891721572376) (lf 10671546515) (lf 10671546515)) (node (lf 62126769446953) (lf 123159665246304) (lf 62126769446953) (lf 62126769446953)) (node (lf 745499) (lf 693629116653715464) (lf 745499) (lf 745499)) (lf 68727329366109)) (node (node (lf 51131384569877) (lf 6641602571436743295004) (lf 51131384569877) (lf 51131384569877)) (node (lf 3825639449) (lf 806221308240166920) (lf 3825639449) (lf 3825639449)) (node (lf 141302345474257) (lf 9445453618654073847820) (lf 141302345474257) (lf 141302345474257)) (lf 141303956250849))) (node (node (node (lf 1409359877) (lf 3506497) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414891845003001860) (lf 9150539916047970631720) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575599) (lf 1153019921233346586) (lf 12953575599) (lf 12953575599)) (node (lf 140203907735783) (lf 6493992588950267789338) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1225023082331373576) (lf 3375485) (lf 1225023082331373576) (lf 1225023082331373576)) (node (lf 3288703013) (lf 9150620983040286703660) (lf 3288703013) (lf 3288703013)) (node (lf 6241755149) (lf 990906279244038224) (lf 6241755149) (lf 6241755149)) (node (lf 16712114389) (lf 8781496945983028166692) (lf 16712114389) (lf 16712114389))) (node (node (lf 88520954912905) (lf 8265006119719660945432) (lf 88520954912905) (lf 88520954912905)) (node (lf 1080969475564880040) (lf 1117010369560117332) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 105181121531399715726983244) (lf 8781388844198808289288) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 1153060609204125884)) (node (node (lf 121506840682637) (lf 8265006121918684200988) (lf 121506840682637) (lf 121506840682637)) (node (lf 4094124059) (lf 846751504722788360) (lf 4094124059) (lf 4094124059)) (node (lf 15772475619) (lf 846753703007846412) (lf 15772475619) (lf 15772475619)) (lf 3514795))) (node (node (node (lf 73735) (lf 3244369) (lf 73735) (lf 73735)) (node (lf 125906229436549) (lf 8855473075661373751336) (lf 125906229436549) (lf 125906229436549)) (node (lf 96718788228421268288241696) (lf 1112510064977739808) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584211025) (lf 8781496940485470027802) (lf 7584211025) (lf 7584211025))) (node (node (lf 29139004497941) (lf 9150287705672744402968) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538124849165) (lf 9150666023434607001652) (lf 33538124849165) (lf 33538124849165)) (node (lf 1744981) (lf 135805658841196) (lf 1744981) (lf 1744981)) (node (lf 2023639) (lf 936845486764720176) (lf 2023639) (lf 2023639))) (node (node (lf 10404369013426366930962) (lf 9150539907251877609496) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 103916265447589) (lf 1117024663345496176) (lf 103916265447589) (lf 103916265447589)) (node (lf 1135030266232520916) (lf 9445669789237164769288) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 70927023841401)) (node (node (lf 88521357615255) (lf 9371954881531346681884) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064504365) (lf 806232303625043980) (lf 33539064504365) (lf 33539064504365)) (node (lf 1108016365720846502) (lf 6936669407425293664276) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3195157))) (node (node (node (lf 110512261243017) (lf 3342685) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745419399) (lf 8264979109117012951084) (lf 11745419399) (lf 11745419399)) (node (lf 141300197695665) (lf 1112519960850972708) (lf 141300197695665) (lf 141300197695665)) (node (lf 132507191877809) (lf 738678307067035680) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108525703317) (lf 8486258962213521129496) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449600047) (lf 1008923977160851520) (lf 7449600047) (lf 7449600047)) (node (lf 135254360342678) (lf 5682263782215928414216) (lf 135254360342678) (lf 135254360342678)) (node (lf 17114833147) (lf 1071960072790048828) (lf 17114833147) (lf 17114833147))) (node (node (lf 33537319477275) (lf 9150611964845915668504) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564857) (lf 9372081019704308629600) (lf 1564857) (lf 1564857)) (node (lf 794705) (lf 9445399575458545303564) (lf 794705) (lf 794705)) (lf 70926621089889)) (node (node (lf 4362346521) (lf 6862963506918730334248) (lf 4362346521) (lf 4362346521)) (node (lf 95507501207548606221221916) (lf 135799082156044) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1925227) (lf 7674584206371291693076) (lf 1925227) (lf 1925227)) (lf 3195173)))) (node (node (node (node (lf 286727) (lf 3391803) (lf 286727) (lf 286727)) (node (lf 1335331) (lf 8412580081105698816040) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401632412) (lf 1112477079225761818) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 110016824881924623227781164) (lf 9445723839029763080212) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 2214699017) (lf 3244399) (lf 2214699017) (lf 2214699017)) (node (lf 828759099802173604) (lf 1080981569856733228) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14027399305) (lf 936852081955274803) (lf 14027399305) (lf 14027399305)) (node (lf 2056371) (lf 9445723845626832846880) (lf 2056371) (lf 2056371))) (node (node (lf 14429642887) (lf 8486313005409049673752) (lf 14429642887) (lf 14429642887)) (node (lf 106114751783085) (lf 139652339662974) (lf 106114751783085) (lf 106114751783085)) (node (lf 16846135515) (lf 6493974564656153624584) (lf 16846135515) (lf 16846135515)) (lf 141304224768221)) (node (node (lf 103914654638235) (lf 8264916049926136627228) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526453) (lf 1112470480947937288) (lf 12953526453) (lf 12953526453)) (node (lf 140752589652176) (lf 8117306059743079727116) (lf 140752589652176) (lf 140752589652176)) (lf 9482770506747171700928))) (node (node (node (lf 2483200005) (lf 3227975) (lf 2483200005) (lf 2483200005)) (node (lf 99517145063587) (lf 1080981569588297768) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819325087) (lf 792721498770374688) (lf 12819325087) (lf 12819325087)) (node (lf 140203773485231) (lf 738675008532152346) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5570207763) (lf 3277185) (lf 5570207763) (lf 5570207763)) (node (lf 4094009381) (lf 9298276000423524368428) (lf 4094009381) (lf 4094009381)) (node (lf 132506252353737) (lf 114361222660176) (lf 132506252353737) (lf 132506252353737)) (node (lf 16980549813) (lf 8781587017975575740452) (lf 16980549813) (lf 16980549813))) (node (node (lf 6789122479188201341064) (lf 9150449835259330035736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 417827) (lf 9298185950421209350228) (lf 417827) (lf 417827)) (node (lf 105181121517887267174711324) (lf 8117360100739585015816) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 8658083903)) (node (node (lf 121508719730837) (lf 8486457122796149047324) (lf 121508719730837) (lf 121508719730837)) (node (lf 138001528627387) (lf 1112510063367127048) (lf 138001528627387) (lf 138001528627387)) (node (lf 1876069) (lf 936825695555420172) (lf 1876069) (lf 1876069)) (lf 3227913))) (node (node (node (lf 10134560903) (lf 3277139) (lf 10134560903) (lf 10134560903)) (node (lf 8412526037914533249156) (lf 9372026945722454507560) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691421873) (lf 1112519960582537248) (lf 106115691421873) (lf 106115691421873)) (node (lf 8657969261) (lf 8781587012478017601562) (lf 8657969261) (lf 8657969261))) (node (node (lf 83417800140907063963435012) (lf 963857191876673560) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915728511141) (lf 8265006138411358617658) (lf 103915728511141) (lf 103915728511141)) (node (lf 6241820693) (lf 1153057310265835630) (lf 6241820693) (lf 6241820693)) (node (lf 8658034745) (lf 8781641067768174051376) (lf 8658034745) (lf 8658034745))) (node (node (lf 120409073885339) (lf 1080981568514555928) (lf 120409073885339) (lf 120409073885339)) (node (lf 103915996881045) (lf 8486529217773582450784) (lf 103915996881045) (lf 103915996881045)) (node (lf 1135030266232471708) (lf 1071931485487726600) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70927023808625)) (node (node (lf 12819112095) (lf 9150666010240467468316) (lf 12819112095) (lf 12819112095)) (node (lf 68723570860077) (lf 806241099718197260) (lf 68723570860077) (lf 68723570860077)) (node (lf 8121016421) (lf 8781343814799604269076) (lf 8121016421) (lf 8121016421)) (lf 3326229))) (node (node (node (lf 900812294652502150) (lf 3277151) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1384489) (lf 8265006130714777223212) (lf 1384489) (lf 1384489)) (node (lf 9445602264933595545776) (lf 1112492473865175088) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132507124760752) (lf 7674638256163890004000) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 117110136348821) (lf 6641602569237720039448) (lf 117110136348821) (lf 117110136348821)) (node (lf 131404458762415) (lf 9150593972437638709312) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120868889) (lf 6936642379230459625480) (lf 8120868889) (lf 8120868889)) (node (lf 17114816747) (lf 8781641085360360095824) (lf 17114816747) (lf 17114816747))) (node (node (lf 51129237069845) (lf 9298194924635115274264) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564851) (lf 9298240002412830916708) (lf 1564851) (lf 1564851)) (node (lf 6510223393) (lf 7674539165976971395084) (lf 6510223393) (lf 6510223393)) (lf 116061638501487749844697152)) (node (node (lf 88521357631641) (lf 8412490009113151242280) (lf 88521357631641) (lf 88521357631641)) (node (lf 103916399665325) (lf 1112519959240359948) (lf 103916399665325) (lf 103916399665325)) (node (lf 893035) (lf 6936768486617095995412) (lf 893035) (lf 893035)) (lf 3326245)))) (node (node (node (node (lf 1204357) (lf 3195197) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 9371810772940340330536) (lf 11208532131) (lf 11208532131)) (node (lf 4362592303) (lf 846775146571595802) (lf 4362592303) (lf 4362592303)) (node (lf 62129856897071) (lf 6051252716781923729434) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5436088333) (lf 3359091) (lf 5436088333) (lf 5436088333)) (node (lf 828759099802157192) (lf 8855446056262632734764) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 876635) (lf 990895284127760444) (lf 876635) (lf 876635)) (node (lf 9224480056518695862450) (lf 6936768495413189017636) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143619751945) (lf 963872585039691800) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607919) (lf 1080990367828803686) (lf 132504104607919) (lf 132504104607919)) (node (lf 1126020867820241050) (lf 720650714417987592) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 141304224719037)) (node (node (lf 121506572230805) (lf 9297933718055750565916) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953526441) (lf 806232303356608520) (lf 12953526441) (lf 12953526441)) (node (lf 140752589553824) (lf 6936768482219049484300) (lf 140752589553824) (lf 140752589553824)) (lf 9482761497348356702400))) (node (node (node (lf 1122437) (lf 3162443) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 8855446054063609479208) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325151) (lf 846775146974248992) (lf 17114325151) (lf 17114325151)) (node (lf 1144046262788341934) (lf 7674638252865355120666) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10403094675) (lf 6862891440528599253016) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 8264979113515059462196) (lf 7315365933) (lf 7315365933)) (node (lf 1522266157712302098) (lf 1112519963803762768) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 9298276040562678857908) (lf 1071946878650515492) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 828750302635278472) (lf 1008916277895102488) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466531) (lf 1117015867252473952) (lf 1466531) (lf 1466531)) (node (lf 123709890977949) (lf 7674692286165279014920) (lf 123709890977949) (lf 123709890977949)) (lf 141304358985967)) (node (node (lf 8117414157133615939732) (lf 1080981568782991388) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9224227824150620029082) (lf 1071955126732570632) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15369789605) (lf 8781641047976964751372) (lf 15369789605) (lf 15369789605)) (lf 3195149))) (node (node (node (lf 1122313) (lf 3227993) (lf 1122313) (lf 1122313)) (node (lf 6912548903) (lf 8855220876281263800364) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744801) (lf 846775147242684452) (lf 141300197744801) (lf 141300197744801)) (node (lf 70926084186161) (lf 9445723842328297963546) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 83418980840616371656237060) (lf 6346436649659320827928) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 846773498580074636) (lf 1035945574522470458) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121510330785941) (lf 6051162634893771505672) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153058410315284664) (lf 9445804919216218685488) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 837756402579759250) (lf 8412724187497681911832) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9002857885867424759956) (lf 8855473106447699329120) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 192420978049054) (lf 5903624713299868942348) (lf 192420978049054) (lf 192420978049054)) (lf 70927023743041)) (node (node (lf 1318945) (lf 963864888860835870) (lf 1318945) (lf 1318945)) (node (lf 68723839311925) (lf 1112492471449255948) (lf 68723839311925) (lf 68723839311925)) (node (lf 8121016361) (lf 6936696429023057936404) (lf 8121016361) (lf 8121016361)) (lf 3195163))) (node (node (node (lf 9887797121271134789636) (lf 3195235) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 31338833158153) (lf 9371810775139363586092) (lf 31338833158153) (lf 31338833158153)) (node (lf 9445602263833815416992) (lf 1112503468981616688) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 111830139851395718072385586) (lf 9445525687243228184608) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822230218758660702340) (lf 8264916047727113371672) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1071961176731410598) (lf 8855473088855513284672) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 189124053827608) (lf 8781316786604770230280) (lf 189124053827608) (lf 189124053827608)) (node (lf 16846119099) (lf 9445804936808404729936) (lf 16846119099) (lf 16846119099))) (node (node (lf 18143888187405) (lf 9372080980121890029592) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564823) (lf 9150666050922397696102) (lf 1564823) (lf 1564823)) (node (lf 6510321697) (lf 9445426597056309575692) (lf 6510321697) (lf 6510321697)) (lf 141304358904001)) (node (node (lf 123705863954585) (lf 9371720700947792756776) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557138605) (lf 806232304161914900) (lf 106115557138605) (lf 106115557138605)) (node (lf 137454927306978) (lf 8781442893991406600212) (lf 137454927306978) (lf 137454927306978)) (lf 3260715)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 1080973873006903336) (lf 55528894275619) (lf 55528894275619)) (node (lf 8523341883) (lf 1112503467505221658) (lf 8523341883) (lf 8523341883)) (node (lf 13503584177088541573166) (lf 8117288053041151606810) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 5436219401) (lf 3252619) (lf 5436219401) (lf 5436219401)) (node (lf 1342130966965370924) (lf 8486529189186280128556) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6241787981) (lf 1071960077420576828) (lf 6241787981) (lf 6241787981)) (node (lf 7852564533) (lf 9445525689442251440164) (lf 7852564533) (lf 7852564533))) (node (node (lf 84626873552489231146975240) (lf 9297996766251510611992) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 132504104607913) (lf 1008923978503028820) (lf 132504104607913) (lf 132504104607913)) (node (lf 68725987057749) (lf 6936714436824497684488) (lf 68725987057749) (lf 68725987057749)) (lf 1153060609606975676)) (node (node (lf 88521223348365) (lf 7084387479601361141788) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622825) (lf 806241099449761800) (lf 16711622825) (lf 16711622825)) (node (lf 13060772241828668530722) (lf 8781442889593360089100) (lf 13060772241828668530722) (lf 13060772241828668530722)) (lf 3260675))) (node (node (node (lf 11074183301) (lf 3293515) (lf 11074183301) (lf 11074183301)) (node (lf 125906229469349) (lf 8486529186987256873000) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862567473) (lf 936836691409895456) (lf 70922862567473) (lf 70922862567473)) (node (lf 70926084202605) (lf 9445525683944693301274) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14161240211) (lf 8264843990133075312664) (lf 14161240211) (lf 14161240211)) (node (lf 59926672416805) (lf 8265006135112823734324) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698602707) (lf 1071977669606621276) (lf 14698602707) (lf 14698602707)) (node (lf 974951) (lf 846773494217146416) (lf 974951) (lf 974951))) (node (node (lf 50029859659795) (lf 1117002668952191000) (lf 50029859659795) (lf 50029859659795)) (node (lf 31339638464533) (lf 1117018066275729508) (lf 31339638464533) (lf 31339638464533)) (node (lf 139103322218709) (lf 9445579717244617195528) (lf 139103322218709) (lf 139103322218709)) (lf 1153061709118619838)) (node (node (lf 1302559) (lf 8412724189696705167388) (lf 1302559) (lf 1302559)) (node (lf 35738222026805) (lf 1153057303420731400) (lf 35738222026805) (lf 35738222026805)) (node (lf 909415) (lf 9445804899425009385484) (lf 909415) (lf 909415)) (lf 3326221))) (node (node (node (lf 92919001325703) (lf 3195229) (lf 92919001325703) (lf 92919001325703)) (node (lf 11342766215) (lf 8264952087519248678956) (lf 11342766215) (lf 11342766215)) (node (lf 106115557105825) (lf 1112503468176310308) (lf 106115557105825) (lf 106115557105825)) (node (lf 7583965233) (lf 6493992592248802672672) (lf 7583965233) (lf 7583965233))) (node (node (lf 99516339626131) (lf 7822176175558769311768) (lf 99516339626131) (lf 99516339626131)) (node (lf 103365704188044) (lf 9298194943326812946490) (lf 103365704188044) (lf 103365704188044)) (node (lf 16443416725) (lf 8117197971152999383048) (lf 16443416725) (lf 16443416725)) (node (lf 8523849851) (lf 9445669817824467091516) (lf 8523849851) (lf 8523849851))) (node (node (lf 981886983952621714) (lf 9298167903037351002136) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 466967) (lf 9298240000213807661152) (lf 466967) (lf 466967)) (node (lf 794717) (lf 7674512144379207122956) (lf 794717) (lf 794717)) (lf 70926889590849)) (node (node (lf 4362346527) (lf 8855446048566051340318) (lf 4362346527) (lf 4362346527)) (node (lf 33538661785629) (lf 1112503466565697548) (lf 33538661785629) (lf 33538661785629)) (node (lf 8121098281) (lf 8781370836397368541204) (lf 8121098281) (lf 8121098281)) (lf 3326235))) (node (node (node (lf 11544002701) (lf 3309929) (lf 11544002701) (lf 11544002701)) (node (lf 97318121824421) (lf 1117002670294368300) (lf 97318121824421) (lf 97318121824421)) (node (lf 15302557896) (lf 1112510066051481648) (lf 15302557896) (lf 15302557896)) (node (lf 2007251) (lf 8781496943784004911136) (lf 2007251) (lf 2007251))) (node (node (lf 10268893331) (lf 9297933715856727310360) (lf 10268893331) (lf 10268893331)) (node (lf 4362477615) (lf 9372026958916594040896) (lf 4362477615) (lf 4362477615)) (node (lf 6241869907) (lf 6493947543058389352456) (lf 6241869907) (lf 6241869907)) (node (lf 68727731888189) (lf 1153052355081388140) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 51129505521677) (lf 7822176177757792567324) (lf 51129505521677) (lf 51129505521677)) (node (lf 2023575) (lf 9372081028500401651824) (lf 2023575) (lf 2023575)) (node (lf 8657838161) (lf 7674566187574735667212) (lf 8657838161) (lf 8657838161)) (lf 141304224751809)) (node (node (lf 123708011454621) (lf 8855247895680004816936) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472877) (lf 936847138716516372) (lf 139101174472877) (lf 139101174472877)) (node (lf 62129722662957) (lf 846758101054357524) (lf 62129722662957) (lf 62129722662957)) (lf 3391797))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 155653) (lf 155653)) (node (lf 1008911880453079196) (lf 7822284270745919422504) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7084401006900703232156) (lf 1071955127537877012) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 110016382146554406048989228) (lf 8781587009179482718228) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1425542) (lf 3309933) (lf 1425542) (lf 1425542)) (node (lf 101716168319113) (lf 9150539918246993887276) (lf 101716168319113) (lf 101716168319113)) (node (lf 2670598) (lf 1112519961656279088) (lf 2670598) (lf 2670598)) (node (lf 2023603) (lf 9445669802431304302624) (lf 2023603) (lf 2023603))) (node (node (lf 14429642899) (lf 963869286504759320) (lf 14429642899) (lf 14429642899)) (node (lf 7583703081) (lf 126458200129638) (lf 7583703081) (lf 7583703081)) (node (lf 6107586587) (lf 8781343808202534502408) (lf 6107586587) (lf 6107586587)) (lf 68727329366077)) (node (node (lf 51131384569869) (lf 6862963500321660567580) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362543145) (lf 630578722608611336) (lf 4362543145) (lf 4362543145)) (node (lf 123709890896033) (lf 6493992581253686394892) (lf 123709890896033) (lf 123709890896033)) (lf 141303956250817))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 1008923975550238760) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575583) (lf 1153057304628690970) (lf 12953575583) (lf 12953575583)) (node (lf 132507192058031) (lf 6936714446720102334490) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 9150666019036560490540) (lf 4094042157) (lf 4094042157)) (node (lf 7315496973) (lf 990906275217506384) (lf 7315496973) (lf 7315496973)) (node (lf 16712114357) (lf 9445579732637779984420) (lf 16712114357) (lf 16712114357))) (node (node (lf 101715631349909) (lf 8412580072309605793816) (lf 101715631349909) (lf 101715631349909)) (node (lf 1080969475564863656) (lf 8412724220483030745172) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 105180088500219139439820828) (lf 9445471630853560107016) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 2089087)) (node (node (lf 121508719763613) (lf 8855301932278463594524) (lf 121508719763613) (lf 121508719763613)) (node (lf 8254890043) (lf 936847137911209992) (lf 8254890043) (lf 8254890043)) (node (lf 15504007331) (lf 8781496932788888633356) (lf 15504007331) (lf 15504007331)) (lf 3383707))) (node (node (node (lf 188423) (lf 3260753) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 9150620980841263448104) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 96718788228421268288176160) (lf 98417028988960) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7584210993) (lf 9445579727140221845530) (lf 7584210993) (lf 7584210993))) (node (node (lf 46731190542357) (lf 9297861658262689251352) (lf 46731190542357) (lf 46731190542357)) (node (lf 59927477723173) (lf 9298239976024551850036) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241820755) (lf 140749501890668) (lf 6241820755) (lf 6241820755)) (node (lf 2039929) (lf 8781587024572645507120) (lf 2039929) (lf 2039929))) (node (node (lf 87421711769747) (lf 1008923974476496920) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447573) (lf 1135039061855010928) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008927827197329564) (lf 990866692060708872) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 70927023841393)) (node (node (lf 10805829787) (lf 9298185919634883772444) (lf 10805829787) (lf 10805829787)) (node (lf 33539064504349) (lf 1112477078286237708) (lf 33539064504349) (lf 33539064504349)) (node (lf 135255434215590) (lf 7674539170375017906196) (lf 135255434215590) (lf 135255434215590)) (lf 3227925))) (node (node (node (lf 756688309476966532) (lf 3162463) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15503581351) (lf 8855274919476792344620) (lf 15503581351) (lf 15503581351)) (node (lf 141300197695649) (lf 1153019921904435236) (lf 141300197695649) (lf 141300197695649)) (node (lf 141303419117745) (lf 8781388857392947822624) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 99516071190661) (lf 8855193843688383250456) (lf 99516071190661) (lf 99516071190661)) (node (lf 11142328850567662002214) (lf 1035945574925123648) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16510541974) (lf 5903624711100845686792) (lf 16510541974) (lf 16510541974)) (node (lf 16980599019) (lf 1153024867290677308) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129505521691) (lf 9298185917435860516888) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515687) (lf 8855473108646722584676) (lf 1515687) (lf 1515687)) (node (lf 1056865) (lf 5903651734897633214476) (lf 1056865) (lf 1056865)) (lf 70926621089857)) (node (node (lf 6509830169) (lf 7084324435803647606824) (lf 6509830169) (lf 6509830169)) (node (lf 95509714830349899919622172) (lf 1071933684510515212) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7449976939) (lf 8117306064141126238228) (lf 7449976939) (lf 7449976939)) (lf 3227941)))) (node (node (node (node (lf 286739) (lf 3440955) (lf 286739) (lf 286739)) (node (lf 303139) (lf 8855301938875533361192) (lf 303139) (lf 303139)) (node (lf 9298010295745849426076) (lf 806234503587856410) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1957999) (lf 1071938082557493268) (lf 1957999) (lf 1957999))) (node (node (lf 3288440841) (lf 3285391) (lf 3288440841) (lf 3288440841)) (node (lf 792726454291169416) (lf 1117010366875762732) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13960290440) (lf 936852088599216188) (lf 13960290440) (lf 13960290440)) (node (lf 1859795) (lf 1071944679627259936) (lf 1859795) (lf 1859795))) (node (node (lf 7895918115861830975622) (lf 8855247886883911794712) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849709) (lf 1035953272043389028) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832853147) (lf 6936696422425988169736) (lf 14832853147) (lf 14832853147)) (lf 141304224768189)) (node (node (lf 121506840682651) (lf 8412490002516081475612) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416622761) (lf 806229004821676040) (lf 12416622761) (lf 12416622761)) (node (lf 123709823778976) (lf 738667311950757900) (lf 123709823778976) (lf 123709823778976)) (lf 9482770506747171569856))) (node (node (node (lf 9463472261) (lf 3260743) (lf 9463472261) (lf 9463472261)) (node (lf 125905424130211) (lf 1117010366607327272) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325179) (lf 806241101060374560) (lf 17114325179) (lf 17114325179)) (node (lf 1144046262788374758) (lf 8781388854094412939290) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1812127763) (lf 6198808653873847435288) (lf 1812127763) (lf 1812127763)) (node (lf 3020201997) (lf 9372062976718496792620) (lf 3020201997) (lf 3020201997)) (node (lf 15034097864) (lf 114357196128336) (lf 15034097864) (lf 15034097864)) (node (lf 16443547861) (lf 9445669804630327558180) (lf 16443547861) (lf 16443547861))) (node (node (lf 720660063086346376) (lf 9298023787849274884120) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 417811) (lf 9150666041026793046100) (lf 417811) (lf 417811)) (node (lf 105181121531399715324264476) (lf 792708308456046600) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 8523833455)) (node (node (lf 121508719730829) (lf 9150539909450900865052) (lf 121508719730829) (lf 121508719730829)) (node (lf 138001394393243) (lf 98415418376200) (lf 138001394393243) (lf 138001394393243)) (node (lf 59930162520101) (lf 8781587004781436207116) (lf 59930162520101) (lf 59930162520101)) (lf 3293449))) (node (node (node (lf 11208302727) (lf 3375445) (lf 11208302727) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 9298275998224501112872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691421857) (lf 1153019921635999776) (lf 106115691421857) (lf 106115691421857)) (node (lf 7584194641) (lf 9445669799132769419290) (lf 7584194641) (lf 7584194641))) (node (node (lf 83418980732527781374738436) (lf 8486213926217247342616) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318390243469) (lf 8855301948771138011194) (lf 97318390243469) (lf 97318390243469)) (node (lf 7852433429) (lf 5460866824533992112136) (lf 7852433429) (lf 7852433429)) (node (lf 991289) (lf 9445723854422925869104) (lf 991289) (lf 991289))) (node (node (lf 102815008776339) (lf 1117010365533585432) (lf 102815008776339) (lf 102815008776339)) (node (lf 134702859460773) (lf 8855464099248444571744) (lf 134702859460773) (lf 134702859460773)) (node (lf 8523620443) (lf 1152996279988355080) (lf 8523620443) (lf 8523620443)) (lf 70927023808609)) (node (node (lf 10671579287) (lf 9372026939125384740892) (lf 10671579287) (lf 10671579287)) (node (lf 68723570860061) (lf 792710508217499660) (lf 68723570860061) (lf 68723570860061)) (node (lf 6913040425) (lf 9445426601454356086804) (lf 6913040425) (lf 6913040425)) (lf 3408153))) (node (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 22542605918217) (lf 8486367059599694495788) (lf 22542605918217) (lf 22542605918217)) (node (lf 9445602264933595545760) (lf 936845484885434416) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1153054011731607728) (lf 8117360113933724549152) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 6641530511650192507012) (lf 7084324427007554584600) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 9298167925027583557696) (lf 16040468655) (lf 16040468655)) (node (lf 8120967193) (lf 7674512142180183867400) (lf 8120967193) (lf 8120967193)) (node (lf 17114816731) (lf 9445723872015111913552) (lf 17114816731) (lf 17114816731))) (node (node (lf 33537051025421) (lf 9150666008041444212760) (lf 33537051025421) (lf 33537051025421)) (node (lf 1466535) (lf 9298276031209849946212) (lf 1466535) (lf 1466535)) (node (lf 8657838113) (lf 8117261023746805940236) (lf 8657838113) (lf 8657838113)) (lf 141304359002353)) (node (node (lf 106113677910173) (lf 8855211866882985787432) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100906021045) (lf 1153019920293822476) (lf 139100906021045) (lf 139100906021045)) (node (lf 909419) (lf 7674638249566820237332) (lf 909419) (lf 909419)) (lf 3162411)))) (node (node (node (node (lf 1335429) (lf 3277117) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 117661167321128) (lf 15235063971) (lf 15235063971)) (node (lf 4362592287) (lf 936833390257528858) (lf 4362592287) (lf 4362592287)) (node (lf 69826438291503) (lf 6493974574551758274586) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5436219405) (lf 3391859) (lf 5436219405) (lf 5436219405)) (node (lf 3959791651) (lf 9150593961442522431532) (lf 3959791651) (lf 3959791651)) (node (lf 181426532859980) (lf 1112510066856788028) (lf 181426532859980) (lf 181426532859980)) (node (lf 8121131093) (lf 7674638258362913259556) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214797333) (lf 8264979098121896673304) (lf 2214797333) (lf 2214797333)) (node (lf 106114751766697) (lf 1117019164847833190) (lf 106114751766697) (lf 106114751766697)) (node (lf 1810525) (lf 8781370829800298774536) (lf 1810525) (lf 1810525)) (lf 141304224522429)) (node (node (lf 103914386186381) (lf 6862999529118679597084) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526425) (lf 720650715156185096) (lf 12953526425) (lf 12953526425)) (node (lf 1153045214430625952) (lf 7674638245168773726220) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3162371))) (node (node (node (lf 10000375941) (lf 3195211) (lf 10000375941) (lf 10000375941)) (node (lf 99517413531813) (lf 9150593959243499175976) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 1112492472791433248) (lf 1581121) (lf 1581121)) (node (lf 1144045712696983726) (lf 8117360110635189665818) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161191059) (lf 7084252369413516525592) (lf 14161191059) (lf 14161191059)) (node (lf 7315234829) (lf 8855274923874838855732) (lf 7315234829) (lf 7315234829)) (node (lf 14430150867) (lf 1153057308252569680) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 1153011673151143972) (lf 2023543) (lf 2023543))) (node (node (lf 828750302635262088) (lf 1026930676404617240) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1466515) (lf 1135030265761988704) (lf 1466515) (lf 1466515)) (node (lf 139103053766869) (lf 8117414143935113560072) (lf 139103053766869) (lf 139103053766869)) (lf 141304358887615)) (node (node (lf 8117414157133615939724) (lf 1117010365802020892) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1126003273486450842) (lf 1071931486091722760) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16443547813) (lf 9445723834631716569100) (lf 16443547813) (lf 16443547813)) (lf 3244301))) (node (node (node (lf 22541666164743) (lf 3277145) (lf 22541666164743) (lf 22541666164743)) (node (lf 6912598055) (lf 6862999537914772619308) (lf 6912598055) (lf 6912598055)) (node (lf 106115557171377) (lf 936838887815667748) (lf 106115557171377) (lf 106115557171377)) (node (lf 62129722499121) (lf 1071941381092376602) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 86321931657363) (lf 6862945483724127797272) (lf 86321931657363) (lf 86321931657363)) (node (lf 103365905588388) (lf 1080981570796257338) (lf 103365905588388) (lf 103365905588388)) (node (lf 14295916693) (lf 6493884492663606050824) (lf 14295916693) (lf 14295916693)) (node (lf 1153058410315284664) (lf 8117504244514963456060) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 981871590655615122) (lf 8486511163792654336024) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9002839869819446395028) (lf 9150621011627589025888) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1576329145255411742) (lf 6051198665889813790732) (lf 1576329145255411742) (lf 1576329145255411742)) (lf 70927023611969)) (node (node (lf 2214846493) (lf 8486276979910565527582) (lf 2214846493) (lf 2214846493)) (node (lf 35738221912093) (lf 936825693676134412) (lf 35738221912093) (lf 35738221912093)) (node (lf 8121098341) (lf 7674566191972782178324) (lf 8121098341) (lf 8121098341)) (lf 3244315))) (node (node (node (lf 94568470126724) (lf 3309923) (lf 94568470126724) (lf 94568470126724)) (node (lf 3825541157) (lf 117661167353900) (lf 3825541157) (lf 3825541157)) (node (lf 15369674953) (lf 990888681219186736) (lf 15369674953) (lf 15369674953)) (node (lf 2023669) (lf 7674692299359418548256) (lf 2023669) (lf 2023669))) (node (node (lf 7822230220957683957892) (lf 8412490000317058220056) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450033) (lf 9150620994035402981440) (lf 1450033) (lf 1450033)) (node (lf 1549304248956256280) (lf 9445399573259522048008) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2072701) (lf 1071977664976093276) (lf 2072701) (lf 2072701))) (node (node (lf 33537319477269) (lf 963857192145109020) (lf 33537319477269) (lf 33537319477269)) (node (lf 2023615) (lf 9372026979807314968678) (lf 2023615) (lf 2023615)) (node (lf 70925010313297) (lf 6051252709085342334988) (lf 70925010313297) (lf 70925010313297)) (lf 141304358772929)) (node (node (lf 123708011454623) (lf 7084333443002902364200) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557138589) (lf 806241100255068180) (lf 106115557138589) (lf 106115557138589)) (node (lf 62129722712109) (lf 9445525680646158417940) (lf 62129722712109) (lf 62129722712109)) (lf 3309867)))) (node (node (node (node (lf 89070240841860) (lf 3375425) (lf 89070240841860) (lf 89070240841860)) (node (lf 55528894308389) (lf 1117002670025932840) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341855) (lf 990890334647713818) (lf 8523341855) (lf 8523341855)) (node (lf 13503584176538450182190) (lf 720660610022637594) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 5436219425) (lf 3449251) (lf 5436219425) (lf 5436219425)) (node (lf 1342130966965354530) (lf 9150611975841031946284) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 7315529805) (lf 1153024870713393212) (lf 7315529805) (lf 7315529805)) (node (lf 7852433461) (lf 7674692301558441803812) (lf 7852433461) (lf 7852433461))) (node (node (lf 88520954929301) (lf 9371783742546483036184) (lf 88520954929301) (lf 88520954929301)) (node (lf 864788446912544936) (lf 1026938377012543572) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 53332555767837) (lf 7674584199774221926408) (lf 53332555767837) (lf 53332555767837)) (lf 9445872513900345000124)) (node (node (lf 103914654638229) (lf 9297996768450533867548) (lf 103914654638229) (lf 103914654638229)) (node (lf 16711622809) (lf 1112485874110955528) (lf 16711622809) (lf 16711622809)) (node (lf 15504023779) (lf 9445525676248111906828) (lf 15504023779) (lf 15504023779)) (lf 3293443))) (node (node (node (lf 1220741) (lf 3342667) (lf 1220741) (lf 1220741)) (node (lf 125905424130181) (lf 8855464068462118993960) (lf 125905424130181) (lf 125905424130181)) (node (lf 70922862567457) (lf 1112503467907874848) (lf 70922862567457) (lf 70922862567457)) (node (lf 62129856946257) (lf 7674692296060883664922) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7748434236364146507923) (lf 8412417942723020161048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538393350157) (lf 9298023803242437673012) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134419) (lf 1153042462899437660) (lf 14430134419) (lf 14430134419)) (node (lf 2040055) (lf 8781496952580097933360) (lf 2040055) (lf 2040055))) (node (node (lf 10404224882845128286226) (lf 963886878691065880) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661720085) (lf 1080990368768327782) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709890928797) (lf 8117504215927661133832) (lf 123709890928797) (lf 123709890928797)) (lf 1153061708850118846)) (node (node (lf 18144022454295) (lf 8855446047466539712540) (lf 18144022454295) (lf 18144022454295)) (node (lf 35738222026797) (lf 806225706555179020) (lf 35738222026797) (lf 35738222026797)) (node (lf 843815) (lf 5903651739295679725588) (lf 843815) (lf 843815)) (lf 3440913))) (node (node (node (lf 110511187370119) (lf 3244381) (lf 110511187370119) (lf 110511187370119)) (node (lf 15503532199) (lf 9297969755648862617644) (lf 15503532199) (lf 15503532199)) (node (lf 141300197728433) (lf 990890335318802468) (lf 141300197728433) (lf 141300197728433)) (node (lf 70926083956785) (lf 6936714450018637217824) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 117108525670547) (lf 963862689434894360) (lf 117108525670547) (lf 117108525670547)) (node (lf 846773498580074636) (lf 9298239979323086733370) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1098999269653364884) (lf 630578721870413832) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389615707) (lf 990895279363031100) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286173) (lf 9371954879332323426328) (lf 1286173) (lf 1286173)) (node (lf 516119) (lf 9372026976508780085344) (lf 516119) (lf 516119)) (node (lf 6510321745) (lf 8117234002149041668108) (lf 6510321745) (lf 6510321745)) (lf 70926889525345)) (node (node (lf 2214830105) (lf 9298185920734395400222) (lf 2214830105) (lf 2214830105)) (node (lf 68723570810925) (lf 990890333708189708) (lf 68723570810925) (lf 68723570810925)) (node (lf 1621361844068073572) (lf 9445453623052120358932) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3178785))) (node (node (node (lf 94568470126724) (lf 3178861) (lf 94568470126724) (lf 94568470126724)) (node (lf 92919941079177) (lf 1135017068803883052) (lf 92919941079177) (lf 92919941079177)) (node (lf 14228717700) (lf 96764271419440) (lf 14228717700) (lf 14228717700)) (node (lf 2007219) (lf 9445579730438756728864) (lf 2007219) (lf 2007219))) (node (node (lf 10671562903) (lf 9371720692151699734552) (lf 10671562903) (lf 10671562903)) (node (lf 7583703087) (lf 9298276011418640646208) (lf 7583703087) (lf 7583703087)) (node (lf 6241869851) (lf 6936669400828223897608) (lf 6241869851) (lf 6241869851)) (lf 70926889492573)) (node (node (lf 51131384602653) (lf 8486258964412544385052) (lf 51131384602653) (lf 51131384602653)) (node (lf 9076653869361316282518) (lf 9372081032898448162936) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510223393) (lf 8117288045344570212364) (lf 6510223393) (lf 6510223393)) (lf 141304224686305)) (node (node (lf 123708011454617) (lf 9297969753449839362088) (lf 123708011454617) (lf 123708011454617)) (node (lf 103915996946589) (lf 1112503467102568468) (lf 103915996946589) (lf 103915996946589)) (node (lf 68726792429645) (lf 8781496937186935144468) (lf 68726792429645) (lf 68726792429645)) (lf 3424565))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 286725) (lf 286725)) (node (lf 1008911880453079192) (lf 963875884648366120) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9298023808194401697964) (lf 1112519959777230868) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 110016824881924623630434348) (lf 9445669795834234535956) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1425566) (lf 3342701) (lf 1425566) (lf 1425566)) (node (lf 101716705222793) (lf 1008923975818674220) (lf 101716705222793) (lf 101716705222793)) (node (lf 21878325254) (lf 1153019922709741616) (lf 21878325254) (lf 21878325254)) (node (lf 2056419) (lf 990879886200242208) (lf 2056419) (lf 2056419))) (node (node (lf 10671546503) (lf 8264952076524132401176) (lf 10671546503) (lf 10671546503)) (node (lf 7583834161) (lf 131955758268528) (lf 7583834161) (lf 7583834161)) (node (lf 8255135771) (lf 9445426594857286320136) (lf 8255135771) (lf 8255135771)) (lf 68726792364093)) (node (node (lf 88521223397525) (lf 7084324429206577840156) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362543129) (lf 1112466082901360648) (lf 4362543129) (lf 4362543129)) (node (lf 141302345474209) (lf 6936714439023520940044) (lf 141302345474209) (lf 141302345474209)) (lf 141303956119745))) (node (node (node (lf 1409392645) (lf 3162439) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414894044227608580) (lf 1026938374059753512) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114341567) (lf 806234503990509600) (lf 17114341567) (lf 17114341567)) (node (lf 140203907735727) (lf 7674584209669826576410) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (node (lf 3288702989) (lf 9298239971626505338924) (lf 3288702989) (lf 3288702989)) (node (lf 1712209) (lf 1112510068198965328) (lf 1712209) (lf 1712209)) (node (lf 16980549861) (lf 8117504231320823922724) (lf 16980549861) (lf 16980549861))) (node (node (lf 101715094446217) (lf 8486367048604578218008) (lf 101715094446217) (lf 101715094446217)) (node (lf 434227) (lf 8486511196778003169364) (lf 434227) (lf 434227)) (node (lf 105181121531399715726983196) (lf 6936768480020026228744) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 8658083963)) (node (node (lf 103914386137229) (lf 9298023790048298139676) (lf 103914386137229) (lf 103914386137229)) (node (lf 94905178124558541550665754) (lf 1112503466297262088) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15772442787) (lf 9445579719443640451084) (lf 15772442787) (lf 15772442787)) (lf 3178761))) (node (node (node (lf 319495) (lf 3293521) (lf 319495) (lf 319495)) (node (lf 8412526040113757855906) (lf 9150666016837537234984) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 96718788228421268019740704) (lf 135800424333344) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70926084202545) (lf 8117504225823265783834) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 46732801155093) (lf 9371648634557661675544) (lf 46732801155093) (lf 46732801155093)) (node (lf 59926403915789) (lf 9298276004821570879540) (lf 59926403915789) (lf 59926403915789)) (node (lf 5704933397) (lf 140754065293420) (lf 5704933397) (lf 5704933397)) (node (lf 991349) (lf 9445669811227397324848) (lf 991349) (lf 991349))) (node (node (lf 102815008792731) (lf 1026938372986011672) (lf 102815008792731) (lf 102815008792731)) (node (lf 101716973625493) (lf 1144046261109768304) (lf 101716973625493) (lf 101716973625493)) (node (lf 1135030266232520860) (lf 8781641045777941495816) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 70927023841377)) (node (node (lf 105014166282395) (lf 8855473069064303984668) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570860085) (lf 806234502648332300) (lf 68723570860085) (lf 68723570860085)) (node (lf 135255904018598) (lf 8117261028144852451348) (lf 135255904018598) (lf 135255904018598)) (lf 3277077))) (node (node (node (lf 900803497552822404) (lf 3211615) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15503515783) (lf 9297996777246626889772) (lf 15503515783) (lf 15503515783)) (node (lf 141300197630113) (lf 1153057305299779620) (lf 141300197630113) (lf 141300197630113)) (node (lf 140753663541456) (lf 9445471644047699640352) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 117108257235077) (lf 9150341748868272947224) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702695) (lf 1080981571198910528) (lf 11879702695) (lf 11879702695)) (node (lf 8120967253) (lf 6051198663690790535176) (lf 8120967253) (lf 8120967253)) (node (lf 16980599003) (lf 9445804925813288452156) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944730714125) (lf 8855473066865280729112) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515671) (lf 9150621013826612281444) (lf 1515671) (lf 1515671)) (node (lf 794657) (lf 6493947545257412608012) (lf 794657) (lf 794657)) (lf 70926620958785)) (node (node (lf 6510092321) (lf 963864889531924520) (lf 6510092321) (lf 6510092321)) (node (lf 95509714830349899516968988) (lf 1071955127001006092) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7315742819) (lf 8781388850795878055956) (lf 7315742819) (lf 7315742819)) (lf 3260709)))) (node (node (node (node (lf 1161947396767268868) (lf 3522875) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 319523) (lf 9150449844055423057960) (lf 319523) (lf 319523)) (node (lf 9298023808193998979228) (lf 806241100657721370) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 69826572574827) (lf 1153002877058121748) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5435924489) (lf 3309935) (lf 5435924489) (lf 5435924489)) (node (lf 828755251310133384) (lf 1144031964640034860) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 745549) (lf 936852084572684348) (lf 745549) (lf 745549)) (node (lf 1859763) (lf 1153009474127888416) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 9297969744653746339864) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 1080989268317175908) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698569883) (lf 7674566185375712411656) (lf 14698569883) (lf 14698569883)) (lf 139105067049149)) (node (node (lf 86322065875085) (lf 8855211860285916020764) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416622745) (lf 1112473779482869768) (lf 12416622745) (lf 12416622745)) (node (lf 140752589652128) (lf 8781388846397831544844) (lf 140752589652128) (lf 140752589652128)) (lf 9482770506746634698944))) (node (node (node (lf 10000343173) (lf 3293511) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499043) (lf 8412724196293774934056) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819226783) (lf 792721503333777440) (lf 12819226783) (lf 12819226783)) (node (lf 1080995317913796782) (lf 9445471640749164757018) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5570256915) (lf 6346382606463792283672) (lf 5570256915) (lf 5570256915)) (node (lf 7315234853) (lf 9372080991117006307372) (lf 7315234853) (lf 7315234853)) (node (lf 16107839688) (lf 135803645558864) (lf 16107839688) (lf 16107839688)) (node (lf 16443547829) (lf 990882085223497764) (lf 16443547829) (lf 16443547829))) (node (node (lf 828750302635278484) (lf 9371810764144247308312) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1482931) (lf 1035951073959657568) (lf 1482931) (lf 1482931)) (node (lf 123709890978005) (lf 8781442887394336833544) (lf 123709890978005) (lf 123709890978005)) (lf 8523735103)) (node (node (lf 6936696433977169445004) (lf 1008923974744932380) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 855787295844221082) (lf 135798813720584) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7315693605) (lf 9445669791436188024844) (lf 7315693605) (lf 7315693605)) (lf 3326217))) (node (node (node (lf 1237127) (lf 3178841) (lf 1237127) (lf 1237127)) (node (lf 8412526040113757855876) (lf 9372062974519473537064) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115691323553) (lf 806241101328810020) (lf 106115691323553) (lf 106115691323553)) (node (lf 7584194609) (lf 990876587665358874) (lf 7584194609) (lf 7584194609))) (node (node (lf 83418980840616371656237074) (lf 8855148807692109463576) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 103915728511117) (lf 9150449853951027707962) (lf 103915728511117) (lf 103915728511117)) (node (lf 12544308438262509879316) (lf 5682227753418909384712) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303956283577) (lf 1071953475720282160) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 120407194820755) (lf 1135024764043100184) (lf 120407194820755) (lf 120407194820755)) (node (lf 6936804533563976614036) (lf 9150612004428334268512) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8523620383) (lf 9445804897225986129928) (lf 8523620383) (lf 8523620383)) (lf 70927023808577)) (node (node (lf 12819095707) (lf 9372062967922403770396) (lf 12819095707) (lf 12819095707)) (node (lf 35738221977645) (lf 1112485874379390988) (lf 35738221977645) (lf 35738221977645)) (node (lf 8121098343) (lf 6051252713483388846100) (lf 8121098343) (lf 8121098343)) (lf 3490073))) (node (node (node (lf 3020136461) (lf 3342687) (lf 3020136461) (lf 3020136461)) (node (lf 26940786647049) (lf 9150449846254446313516) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933595480224) (lf 936847140595564592) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1153054011731607728) (lf 792721502595579936) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7822122132367603810436) (lf 7822194189957278826520) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 9371954901322555981888) (lf 16040452263) (lf 16040452263)) (node (lf 189124053827668) (lf 8117233999950018412552) (lf 189124053827668) (lf 189124053827668)) (node (lf 17114816699) (lf 1071971067906326608) (lf 17114816699) (lf 17114816699))) (node (node (lf 51129237069837) (lf 9298239960631389061144) (lf 51129237069837) (lf 51129237069837)) (node (lf 1466519) (lf 9372063007504822370404) (lf 1466519) (lf 1466519)) (node (lf 6510321745) (lf 693631315676971020) (lf 6510321745) (lf 6510321745)) (lf 141304358969585)) (node (node (lf 123705863954589) (lf 9150359772062875484200) (lf 123705863954589) (lf 123705863954589)) (node (lf 103916399599773) (lf 1153057303689166860) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040943843) (lf 8117360107336654782484) (lf 16040943843) (lf 16040943843)) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3326269) (lf 1204359) (lf 1204359)) (node (lf 1017911383462019235) (lf 1026930677478359080) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523358271) (lf 936847139119169562) (lf 8523358271) (lf 8523358271)) (node (lf 13503584177088541573222) (lf 6936696432321592819738) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 3288604681) (lf 3424627) (lf 3288604681) (lf 3288604681)) (node (lf 1342104577880981538) (lf 9298167914032467279916) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1925339) (lf 103366106382396) (lf 1925339) (lf 1925339)) (node (lf 8121131061) (lf 792723701618835492) (lf 8121131061) (lf 8121131061))) (node (node (lf 1677893641) (lf 8412553050711841521688) (lf 1677893641) (lf 1677893641)) (node (lf 132503030833321) (lf 1117024662405972080) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332555816989) (lf 9445453616455050592264) (lf 53332555816989) (lf 53332555816989)) (lf 139104664395965)) (node (node (lf 121506572230797) (lf 7084360458003596869660) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711688377) (lf 1112477078017802248) (lf 16711688377) (lf 16711688377)) (node (lf 1859683) (lf 8117360102938608271372) (lf 1859683) (lf 1859683)) (lf 3195139))) (node (node (node (lf 11074117765) (lf 3244363) (lf 11074117765) (lf 11074117765)) (node (lf 95119098552453) (lf 9298167911833444024360) (lf 95119098552453) (lf 95119098552453)) (node (lf 70922862583841) (lf 936836688792412192) (lf 70922862583841) (lf 70922862583841)) (node (lf 1974385) (lf 792718204060696602) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 7822122132363240767512) (lf 10403111059) (lf 10403111059)) (node (lf 33538393350181) (lf 9297996781644673400884) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698586323) (lf 120958292426844) (lf 14698586323) (lf 14698586323)) (node (lf 991351) (lf 7674692308155511570480) (lf 991351) (lf 991351))) (node (node (lf 1269787) (lf 1035937875659374616) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 1144037465016746080) (lf 1482805) (lf 1482805)) (node (lf 121510733455517) (lf 846751503984590856) (lf 121510733455517) (lf 121510733455517)) (lf 1153061709118619886)) (node (node (lf 8117414155484147122316) (lf 1135024764311535644) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1126004372998078618) (lf 1112519958971924488) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 134155788370084) (lf 1071933684510982156) (lf 134155788370084) (lf 134155788370084)) (lf 3260685))) (node (node (node (lf 2751668233) (lf 3293529) (lf 2751668233) (lf 2751668233)) (node (lf 11342766243) (lf 7084360466799689891884) (lf 11342766243) (lf 11342766243)) (node (lf 106115557171361) (lf 936847139790258212) (lf 106115557171361) (lf 106115557171361)) (node (lf 8657969233) (lf 1153006175593005082) (lf 8657969233) (lf 8657969233))) (node (node (lf 99516071190675) (lf 7084306412609045069848) (lf 99516071190675) (lf 99516071190675)) (node (lf 96768634421388) (lf 9298167921729048674362) (lf 96768634421388) (lf 96768634421388)) (node (lf 16443482325) (lf 6936606350433440595976) (lf 16443482325) (lf 16443482325)) (node (lf 136905708437688) (lf 936852083834486844) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 981886983952629915) (lf 8855446045267516456984) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9002857884217955877012) (lf 9298194964217533874272) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 192422991364126) (lf 6493920523659648335884) (lf 192422991364126) (lf 192422991364126)) (lf 70926889590897)) (node (node (lf 2214846489) (lf 9297996769550045495326) (lf 2214846489) (lf 2214846489)) (node (lf 68723839311917) (lf 936847138179645452) (lf 68723839311917) (lf 68723839311917)) (node (lf 7584129065) (lf 8117288049742616723476) (lf 7584129065) (lf 7584129065)) (lf 3277083))) (node (node (node (lf 10470137988) (lf 3178857) (lf 10470137988) (lf 10470137988)) (node (lf 2751766537) (lf 1035937877001551916) (lf 2751766537) (lf 2751766537)) (node (lf 14295834757) (lf 990890336124108848) (lf 14295834757) (lf 14295834757)) (node (lf 2056437) (lf 8117414157129253093408) (lf 2056437) (lf 2056437))) (node (node (lf 7822230220957885309060) (lf 8855211858086892765208) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737416622121) (lf 9150666030031676768320) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794139) (lf 5903651732698609958920) (lf 1794139) (lf 1794139)) (node (lf 68727732019293) (lf 1153042459476721756) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51129505521685) (lf 6346436651858344083484) (lf 51129505521685) (lf 51129505521685)) (node (lf 1368215) (lf 9298276037806919712880) (lf 1368215) (lf 1368215)) (node (lf 53332555735073) (lf 6493974566855176880140) (lf 53332555735073) (lf 53332555735073)) (lf 141304224751857)) (node (node (lf 106113677893785) (lf 8855220874082240544808) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472885) (lf 1112485874916261908) (lf 139101174472885) (lf 139101174472885)) (node (lf 68726792478821) (lf 7674692292762348781588) (lf 68726792478821) (lf 68726792478821)) (lf 3326251)))) (node (node (node (node (lf 1089541) (lf 3408193) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 1135017068535447592) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 96114251527134608856825886) (lf 98416626335770) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 140203907735787) (lf 8781370839695903424538) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1225005489071423496) (lf 3187075) (lf 1225005489071423496) (lf 1225005489071423496)) (node (lf 1342130966965370914) (lf 9371972904725949218860) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 5436448781) (lf 1153057306910392380) (lf 5436448781) (lf 5436448781)) (node (lf 16980582645) (lf 8117414159328276348964) (lf 16980582645) (lf 16980582645))) (node (node (lf 84122774184073) (lf 7822284261949826400280) (lf 84122774184073) (lf 84122774184073)) (node (lf 1080961229026328744) (lf 1035945576267300948) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 68725987057693) (lf 8117306057544056471560) (lf 68725987057693) (lf 68725987057693)) (lf 1153060609606779068)) (node (node (lf 121506840682645) (lf 7822284264148849655836) (lf 121506840682645) (lf 121506840682645)) (node (lf 9150449853405299277976) (lf 846751500763291656) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15772459235) (lf 7674692288364302270476) (lf 15772459235) (lf 15772459235)) (lf 3318163))) (node (node (node (lf 1351813) (lf 3178833) (lf 1351813) (lf 1351813)) (node (lf 99517413499013) (lf 9150611973642008690728) (lf 99517413499013) (lf 99517413499013)) (node (lf 70922862469153) (lf 990879885126164512) (lf 70922862469153) (lf 70922862469153)) (node (lf 62129856946225) (lf 8117414153830718210074) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1220629) (lf 8486204919017992585240) (lf 1220629) (lf 1220629)) (node (lf 59927477755949) (lf 1080981570393604148) (lf 59927477755949) (lf 59927477755949)) (node (lf 14698569875) (lf 1153057309057876060) (lf 14698569875) (lf 14698569875)) (node (lf 2089207) (lf 9445579739234849751088) (lf 2089207) (lf 2089207))) (node (node (lf 10404368998033204142098) (lf 8486457120597125791768) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 64325524299813) (lf 1117019165787357286) (lf 64325524299813) (lf 64325524299813)) (node (lf 139103322218653) (lf 936823496532164616) (lf 139103322218653) (lf 139103322218653)) (lf 1148555360443678910)) (node (node (lf 34636831121435) (lf 9150593952646429409308) (lf 34636831121435) (lf 34636831121435)) (node (lf 35738222026781) (lf 806229005090111500) (lf 35738222026781) (lf 35738222026781)) (node (lf 7449927779) (lf 6051225691885624573972) (lf 7449927779) (lf 7449927779)) (lf 3490065))) (node (node (node (lf 92919001325701) (lf 3277149) (lf 92919001325701) (lf 92919001325701)) (node (lf 11745419427) (lf 7084387488397454164012) (lf 11745419427) (lf 11745419427)) (node (lf 141300197728417) (lf 98417297424420) (lf 141300197728417) (lf 141300197728417)) (node (lf 141303419363537) (lf 7674584212968361459744) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 117110136283283) (lf 8264898033328603856920) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 9298276008120105762874) (lf 1433647) (lf 1433647)) (node (lf 16510542034) (lf 8781280757807751200776) (lf 16510542034) (lf 16510542034)) (node (lf 8389615675) (lf 8781641074365243818044) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143888236565) (lf 8486529178191163850776) (lf 18143888236565) (lf 18143888236565)) (node (lf 93696104730989123072213014) (lf 9298276029010826690656) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8657838173) (lf 666609717912698892) (lf 8657838173) (lf 8657838173)) (lf 70926889525313)) (node (node (lf 35736342732825) (lf 8855473070163815612446) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723570810909) (lf 1112510063635562508) (lf 68723570810909) (lf 68723570810909)) (node (lf 1621357445350457384) (lf 6493992585651732906004) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3326241))) (node (node (node (lf 11745353863) (lf 3195245) (lf 11745353863) (lf 11745353863)) (node (lf 97318121824393) (lf 963886880033243180) (lf 97318121824393) (lf 97318121824393)) (node (lf 15302459524) (lf 98418102730800) (lf 15302459524) (lf 15302459524)) (node (lf 2056439) (lf 8117504229121800667168) (lf 2056439) (lf 2056439))) (node (node (lf 10268893319) (lf 6862999526919656341528) (lf 10268893319) (lf 10268893319)) (node (lf 7583703085) (lf 9372062987713613070400) (lf 7583703085) (lf 7583703085)) (node (lf 745555) (lf 7674539163777948139528) (lf 745555) (lf 745555)) (lf 70926889492541)) (node (node (lf 33537050976269) (lf 8855193845887406506012) (lf 33537050976269) (lf 33537050976269)) (node (lf 1515577) (lf 135805658841139) (lf 1515577) (lf 1515577)) (node (lf 8657838113) (lf 720652913441243148) (lf 8657838113) (lf 8657838113)) (lf 141304224686273)) (node (node (lf 864779649745649816) (lf 8412553059507934543912) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139100905971885) (lf 990890334245060628) (lf 139100905971885) (lf 139100905971885)) (node (lf 68726792429613) (lf 9445579723841686962196) (lf 68726792429613) (lf 68726792429613)) (lf 3506485))))) (node (node (node (node (node (lf 155655) (lf 3359035) (lf 155655) (lf 155655)) (node (lf 1008911880453062808) (lf 8265006128515753967656) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9298023808194401697948) (lf 806232304564568090) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 110016824868412175078228012) (lf 990873289130475540) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 11678236806) (lf 3211631) (lf 11678236806) (lf 11678236806)) (node (lf 6789194545579406164104) (lf 1035945573582946348) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 21878325254) (lf 1153057306105086000) (lf 21878325254) (lf 21878325254)) (node (lf 2056403) (lf 8781641058972081029152) (lf 2056403) (lf 2056403))) (node (node (lf 14429708439) (lf 8412526029114077249560) (lf 14429708439) (lf 14429708439)) (node (lf 97318524526761) (lf 136353804779640) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832853203) (lf 6051252706886319079432) (lf 14832853203) (lf 14832853203)) (lf 114852675792889672658288700)) (node (node (lf 88521223397517) (lf 963864888726618140) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120705081) (lf 806225706286743560) (lf 8120705081) (lf 8120705081)) (node (lf 141302345375905) (lf 7674584201973245181964) (lf 141302345375905) (lf 141302345375905)) (lf 141303419248833))) (node (node (node (lf 2483134469) (lf 3211591) (lf 2483134469) (lf 2483134469)) (node (lf 95119098552483) (lf 1035945573314510888) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819325103) (lf 1112479278651703328) (lf 12819325103) (lf 12819325103)) (node (lf 131407411994799) (lf 8117306067439661121562) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1812111379) (lf 3441023) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 9372026947921477763116) (lf 7315267629) (lf 7315267629)) (node (lf 1513271053890756684) (lf 114356457701427) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 16980549845) (lf 936838889694953508) (lf 16980549845) (lf 16980549845))) (node (node (lf 101715631349897) (lf 8855301930079440338968) (lf 101715631349897) (lf 101715631349897)) (node (lf 483379) (lf 8855446078252865290324) (lf 483379) (lf 483379)) (node (lf 105181121531399715726917660) (lf 7674638242969750470664) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 8658083951)) (node (node (lf 121506572181645) (lf 8412670146501176623132) (lf 121506572181645) (lf 121506572181645)) (node (lf 105016045559963) (lf 990890333439754248) (lf 105016045559963) (lf 105016045559963)) (node (lf 1053968771944571042) (lf 8117504218126684389388) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3211529))) (node (node (node (lf 1122439) (lf 3342673) (lf 1122439) (lf 1122439)) (node (lf 8412490009117514285188) (lf 9298239969427482083368) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 96718788228420168508112928) (lf 1071955128343183392) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 62129856716849) (lf 936833392136814618) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801187861) (lf 6198817661073102192664) (lf 46732801187861) (lf 46732801187861)) (node (lf 59927477723149) (lf 900825491073138746) (lf 59927477723149) (lf 59927477723149)) (node (lf 7852499029) (lf 1153052358504087662) (lf 7852499029) (lf 7852499029)) (node (lf 1056889) (lf 990888682293264432) (lf 1056889) (lf 1056889))) (node (node (lf 120407194837147) (lf 1035945572240769048) (lf 120407194837147) (lf 120407194837147)) (node (lf 134702591025317) (lf 1144050659156279416) (lf 134702591025317) (lf 134702591025317)) (node (lf 1135028616763703452) (lf 9445723832432693313544) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70927023841345)) (node (node (lf 10805829783) (lf 9150620974244193681436) (lf 10805829783) (lf 10805829783)) (node (lf 33539064438813) (lf 792710503654096908) (lf 33539064438813) (lf 33539064438813)) (node (lf 7584145509) (lf 693635713723482132) (lf 7584145509) (lf 7584145509)) (lf 3293461))) (node (node (node (lf 900812293645844612) (lf 3244383) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8486285992611741450374) (lf 963875884916801580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7121298999747529801888) (lf 846775148047990832) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140753663541424) (lf 6936768493214165762080) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 117110136316053) (lf 9371702677753190219800) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819243183) (lf 8855446067257749012544) (lf 12819243183) (lf 12819243183)) (node (lf 6510256153) (lf 6493920521460625080328) (lf 6510256153) (lf 6510256153)) (node (lf 16980598971) (lf 990906274479308880) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537051025429) (lf 9150620972045170425880) (lf 33537051025429) (lf 33537051025429)) (node (lf 2023609) (lf 9150666049822886068324) (lf 2023609) (lf 2023609)) (node (lf 8657838161) (lf 6936669403027247153164) (lf 8657838161) (lf 8657838161)) (lf 70926084087873)) (node (node (lf 87046201075363972919820312) (lf 8264916056523206393896) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 106115557187757) (lf 1071933685114978316) (lf 106115557187757) (lf 106115557187757)) (node (lf 8255283307) (lf 9445471637450629873684) (lf 8255283307) (lf 8255283307)) (lf 3309861)))) (node (node (node (node (lf 1106053) (lf 3178813) (lf 1106053) (lf 1106053)) (node (lf 811043) (lf 9298023796645367906344) (lf 811043) (lf 811043)) (node (lf 4362592315) (lf 1112485875318915098) (lf 4362592315) (lf 4362592315)) (node (lf 69826572574823) (lf 9445804903823055896596) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3288604685) (lf 3342703) (lf 3288604685) (lf 3288604685)) (node (lf 828759099802173576) (lf 8412724198492798189612) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 876621) (lf 1112503469786923068) (lf 876621) (lf 876621)) (node (lf 1728691) (lf 9445804910420125663264) (lf 1728691) (lf 1728691))) (node (node (lf 1677910025) (lf 9371756720948718764056) (lf 1677910025) (lf 1677910025)) (node (lf 132503030849705) (lf 1117018065336205412) (lf 132503030849705) (lf 132503030849705)) (node (lf 16846119067) (lf 8117288043145546956808) (lf 16846119067) (lf 16846119067)) (lf 141304224719069)) (node (node (lf 103914386186389) (lf 9150359765465805717532) (lf 103914386186389) (lf 103914386186389)) (node (lf 16711622837) (lf 720650710592782344) (lf 16711622837) (lf 16711622837)) (node (lf 1153045214430625952) (lf 9445471633052583362572) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 9482770504547611443392))) (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565667) (lf 8486511172588747358248) (lf 125905692565667) (lf 125905692565667)) (node (lf 17114325167) (lf 1112485875721568288) (lf 17114325167) (lf 17114325167)) (node (lf 1144046262788374702) (lf 6936768489915630878746) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10134659219) (lf 6641530511643681980440) (lf 10134659219) (lf 10134659219)) (node (lf 4094009357) (lf 7084387492795500675124) (lf 4094009357) (lf 4094009357)) (node (lf 16107962577) (lf 1071971072536854608) (lf 16107962577) (lf 16107962577)) (node (lf 16443416757) (lf 8781641061171104284708) (lf 16443416757) (lf 16443416757))) (node (node (lf 828746454143238280) (lf 117661167190040) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1532083) (lf 1080987070233444448) (lf 1532083) (lf 1532083)) (node (lf 139103322218715) (lf 9445525674049088651272) (lf 139103322218715) (lf 139103322218715)) (lf 115457138711704186634747966)) (node (node (lf 8117288054694580748428) (lf 1026938373254447132) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1126004373065261234) (lf 1071931485487259656) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 64328745918501) (lf 990868891083964428) (lf 64328745918501) (lf 64328745918501)) (lf 3178765))) (node (node (node (lf 1368199) (lf 3211609) (lf 1368199) (lf 1368199)) (node (lf 3154452519) (lf 9372080988917983051816) (lf 3154452519) (lf 3154452519)) (node (lf 141300197744817) (lf 1112485875990003748) (lf 141300197744817) (lf 141300197744817)) (node (lf 70926084186193) (lf 8781641055673546145818) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 83418980840616371454885892) (lf 9297870665461944008728) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103915460010125) (lf 9298023806540972556346) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832804051) (lf 5903588682303826657288) (lf 14832804051) (lf 14832804051)) (node (lf 140754200477940) (lf 1153018270220910640) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 120409073901723) (lf 1144031963297857560) (lf 120409073901723) (lf 120409073901723)) (node (lf 9002857885867424759972) (lf 9298185957018279116896) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 192422991364186) (lf 5682263784414951669772) (lf 192422991364186) (lf 192422991364186)) (lf 70927023743073)) (node (node (lf 855771900802187414) (lf 6862945487022662680606) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 35738221977629) (lf 846775145632071692) (lf 35738221977629) (lf 35738221977629)) (node (lf 7584145449) (lf 6493974571253223391252) (lf 7584145449) (lf 7584145449)) (lf 3162395))) (node (node (node (lf 5167620109) (lf 3514795) (lf 5167620109) (lf 5167620109)) (node (lf 3288670245) (lf 9298023798844391161900) (lf 3288670245) (lf 3288670245)) (node (lf 9445602264933327044768) (lf 936845487502917680) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140753663295664) (lf 8781442900588476366880) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 7822230220957885309074) (lf 963864888458182680) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16040583343) (lf 9298185939426093072448) (lf 16040583343) (lf 16040583343)) (node (lf 189122443116568) (lf 666607518889443336) (lf 189122443116568) (lf 189122443116568)) (node (lf 16846250171) (lf 1153035862406955088) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569883) (lf 9372026936926361485336) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564839) (lf 9372081021903331885156) (lf 1564839) (lf 1564839)) (node (lf 8657838173) (lf 8781343810401557757964) (lf 8657838173) (lf 8657838173)) (lf 141304358969569)) (node (node (lf 106113677910169) (lf 9297933724652820332584) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100906021037) (lf 806229005626982420) (lf 139100906021037) (lf 139100906021037)) (node (lf 16846282987) (lf 792714905525813268) (lf 16846282987) (lf 16846282987)) (lf 3244331)))) (node (node (node (node (lf 1335431) (lf 3277119) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 1035937876733116456) (lf 1351717) (lf 1351717)) (node (lf 4228341807) (lf 936833392875012122) (lf 4228341807) (lf 4228341807)) (node (lf 13503521126143666995246) (lf 7674566195271317061658) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5436088329) (lf 3539315) (lf 5436088329) (lf 5436088329)) (node (lf 1342130966160048162) (lf 9371954890327439704108) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1917146) (lf 135802303381564) (lf 1917146) (lf 1917146)) (node (lf 8389566517) (lf 8781442902787499622436) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214797321) (lf 8855274908481676066840) (lf 2214797321) (lf 2214797321)) (node (lf 132504104607917) (lf 1144050658216755320) (lf 132504104607917) (lf 132504104607917)) (node (lf 68725718605853) (lf 6493992579054663139336) (lf 68725718605853) (lf 68725718605853)) (lf 1153060609606975708)) (node (node (lf 121508719730843) (lf 9297969746852769595420) (lf 121508719730843) (lf 121508719730843)) (node (lf 12416524441) (lf 806234502379896840) (lf 12416524441) (lf 12416524441)) (node (lf 6913040483) (lf 792710507479302156) (lf 6913040483) (lf 6913040483)) (lf 3227907))) (node (node (node (lf 1155205) (lf 3260747) (lf 1155205) (lf 1155205)) (node (lf 125905692598437) (lf 9371954888128416448552) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738221944865) (lf 936847139521822752) (lf 35738221944865) (lf 35738221944865)) (node (lf 7584211053) (lf 8781442897289941483546) (lf 7584211053) (lf 7584211053))) (node (node (lf 14161207443) (lf 963856092365029400) (lf 14161207443) (lf 14161207443)) (node (lf 26941055082509) (lf 7822284277342989189172) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 135804450865244) (lf 14295916691) (lf 14295916691)) (node (lf 1040503) (lf 8117414165925346115632) (lf 1040503) (lf 1040503))) (node (node (lf 32437539397651) (lf 1080973871933161496) (lf 32437539397651) (lf 32437539397651)) (node (lf 33538930286613) (lf 1080989269256700004) (lf 33538930286613) (lf 33538930286613)) (node (lf 139103053766813) (lf 8781496930589865377800) (lf 139103053766813) (lf 139103053766813)) (lf 9445881521099734106302)) (node (node (lf 8117414157133615890572) (lf 1144031963566293020) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1548349) (lf 1153019920025387016) (lf 1548349) (lf 1548349)) (node (lf 843875) (lf 1152998479011610636) (lf 843875) (lf 843875)) (lf 3293453))) (node (node (node (lf 9740061028098481635332) (lf 3178845) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11745435815) (lf 963869287846936620) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728441) (lf 936838890433151012) (lf 141300197728441) (lf 141300197728441)) (node (lf 8657969201) (lf 9445804907121590779930) (lf 8657969201) (lf 8657969201))) (node (node (lf 117108257235091) (lf 900812294651707416) (lf 117108257235091) (lf 117108257235091)) (node (lf 103365905588364) (lf 9298185936127558189114) (lf 103365905588364) (lf 103365905588364)) (node (lf 14832803989) (lf 7674476113383164837896) (lf 14832803989) (lf 14832803989)) (node (lf 140754200477880) (lf 8781587031169715273788) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 981886983818403986) (lf 9150593950447406153752) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 516153) (lf 9150666047623862812768) (lf 516153) (lf 516153)) (node (lf 1843297) (lf 6936642381429482881036) (lf 1843297) (lf 1843297)) (lf 70926889590881)) (node (node (lf 35736342749209) (lf 9298023791147809767454) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311901) (lf 936825696293617676) (lf 68723839311901) (lf 68723839311901)) (node (lf 8120999977) (lf 720657311487754260) (lf 8120999977) (lf 8120999977)) (lf 3293467))) (node (node (node (lf 11543879812) (lf 3211625) (lf 11543879812) (lf 11543879812)) (node (lf 3288670217) (lf 1080973873275338796) (lf 3288670217) (lf 3288670217)) (node (lf 15369576581) (lf 990888683031461936) (lf 15369576581) (lf 15369576581)) (node (lf 2007267) (lf 846764698124124192) (lf 2007267) (lf 2007267))) (node (node (lf 1677910035) (lf 9150359763266782461976) (lf 1677910035) (lf 1677910035)) (node (lf 3288719401) (lf 9298239982621621616704) (lf 3288719401) (lf 3288719401)) (node (lf 761947) (lf 6051225685288554807304) (lf 761947) (lf 761947)) (node (lf 68727732019261) (lf 9445804943405474496604) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 33537319477261) (lf 7084306414808068325404) (lf 33537319477261) (lf 33537319477261)) (node (lf 2023591) (lf 9372063014101892137072) (lf 2023591) (lf 2023591)) (node (lf 70925010313249) (lf 6936696424625011425292) (lf 70925010313249) (lf 70925010313249)) (lf 141304224751841)) (node (node (lf 123705863938201) (lf 8412526037910170271784) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557073053) (lf 846775146168942612) (lf 106115557073053) (lf 106115557073053)) (node (lf 68727060930661) (lf 8117414150532183326740) (lf 68727060930661) (lf 68727060930661)) (lf 3440943)))) (node (node (node (node (lf 872488965) (lf 3440961) (lf 872488965) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 963886879764807720) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575611) (lf 1071955127940530202) (lf 12953575611) (lf 12953575611)) (node (lf 132507192090799) (lf 9445453626350655242266) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1225023082331373580) (lf 3219847) (lf 1225023082331373580) (lf 1225023082331373580)) (node (lf 1417261) (lf 8855473077860397006892) (lf 1417261) (lf 1417261)) (node (lf 7315628109) (lf 990906273405468723) (lf 7315628109) (lf 7315628109)) (node (lf 16712114405) (lf 846766897147379748) (lf 16712114405) (lf 16712114405))) (node (node (lf 88520954929289) (lf 963875883574624280) (lf 88520954929289) (lf 88520954929289)) (node (lf 1080969475564880044) (lf 1080981572541087828) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 68725718556701) (lf 738665112927502344) (lf 68725718556701) (lf 68725718556701)) (lf 1139548161054572732)) (node (node (lf 103914654638221) (lf 963875883843059740) (lf 103914654638221) (lf 103914654638221)) (node (lf 1531963) (lf 846775145363636232) (lf 1531963) (lf 1531963)) (node (lf 15369789603) (lf 8117414146134136815628) (lf 15369789603) (lf 15369789603)) (lf 3326211))) (node (node (node (lf 1105927) (lf 3211601) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 9298185926231953539112) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268288241712) (lf 990890335050367008) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8657969263) (lf 846761399589240858) (lf 8657969263) (lf 8657969263))) (node (node (lf 46732801122323) (lf 8855139800492854706200) (lf 46732801122323) (lf 46732801122323)) (node (lf 59926672416781) (lf 9298167918430513791028) (lf 59926672416781) (lf 59926672416781)) (node (lf 981902380739747986) (lf 130853897093228) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2023655) (lf 8117504237917893689392) (lf 2023655) (lf 2023655))) (node (node (lf 10404369013426501156891) (lf 8855392002071987912728) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 93091568025198314593337364) (lf 1144040763551629414) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 139103053717661) (lf 8781587002582412951560) (lf 139103053717661) (lf 139103053717661)) (lf 2105473)) (node (node (lf 2214846491) (lf 9298167905236374257692) (lf 2214846491) (lf 2214846491)) (node (lf 68723839311931) (lf 1112473779751305228) (lf 68723839311931) (lf 68723839311931)) (node (lf 135255904018658) (lf 6493947549655459119124) (lf 135255904018658) (lf 135255904018658)) (lf 3178773))) (node (node (node (lf 110511187370117) (lf 3293533) (lf 110511187370117) (lf 110511187370117)) (node (lf 15503515811) (lf 963872586381869100) (lf 15503515811) (lf 15503515811)) (node (lf 106115288670369) (lf 1071955128611618852) (lf 106115288670369) (lf 106115288670369)) (node (lf 141303419363505) (lf 8117306070738196004896) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 86321931657349) (lf 8412471985918548705304) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449485359) (lf 8855392024062220468288) (lf 7449485359) (lf 7449485359)) (node (lf 135254360342678) (lf 9445363544462503018504) (lf 135254360342678) (lf 135254360342678)) (node (lf 8523833403) (lf 9445723861019995635772) (lf 8523833403) (lf 8523833403))) (node (node (lf 18143888236557) (lf 8855464059666025971736) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515699) (lf 9372063005305799114848) (lf 1515699) (lf 1515699)) (node (lf 6510321697) (lf 8781316788803793485836) (lf 6510321697) (lf 6510321697)) (lf 70926889394241)) (node (node (lf 4362346525) (lf 9150620975343705309214) (lf 4362346525) (lf 4362346525)) (node (lf 68723570745373) (lf 98415686811660) (lf 68723570745373) (lf 68723570745373)) (node (lf 1621361844068057128) (lf 6936714443421567451156) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3178789))) (node (node (node (lf 11678236806) (lf 3244397) (lf 11678236806) (lf 11678236806)) (node (lf 101716705222821) (lf 8265096202707324796972) (lf 101716705222821) (lf 101716705222821)) (node (lf 15302557828) (lf 135801498075184) (lf 15302557828) (lf 15302557828)) (node (lf 2023651) (lf 936836690671697952) (lf 2023651) (lf 2023651))) (node (node (lf 14429659287) (lf 7084360455804573614104) (lf 14429659287) (lf 14429659287)) (node (lf 4362477609) (lf 9372081002112122585152) (lf 4362477609) (lf 4362477609)) (node (lf 1007707) (lf 8117261021547782684680) (lf 1007707) (lf 1007707)) (lf 70926889361469)) (node (node (lf 51129237020685) (lf 9150341751067296202780) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362543157) (lf 630578718045208584) (lf 4362543157) (lf 4362543157)) (node (lf 70925010214945) (lf 8781370831999322030092) (lf 70925010214945) (lf 70925010214945)) (lf 141304224555201)) (node (node (lf 1008894837821505688) (lf 8855274917277769089064) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 139100905971869) (lf 98416223682580) (lf 139100905971869) (lf 139100905971869)) (node (lf 110016824881924623630630988) (lf 8117504222524730900500) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p37044 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x176e2dc85daa10b0684841c02b00e91eb640c87aca10317a47dc507f8a7e404283ec025004e377a83dc6a50e3141e62c084ae9e431c14293424d86ba19c47908800848b09340098244a0ef013c1768082a0eb1a9438f5073896a1442838c1cb06f541be2838690a0db06e47ee506b9f9a181a834c08b1a19419e3f987d6900b0d7441188048fa3227c3e85065a0ca05bc0bd8e16a0cb39f40b08e44a0c70e44233506185ae09323d8c89f0f6101a6023806899233244649837aa0bf08dc145505d81c204aa82dc0951a69416601e847c9fbf070c7ef50578dd61ce282ac7050c09292e5258a350e96293a829c047005a018a828c73305de18ba827c393203204a279fc6bb1e7d41360f1892d0e9624a2825c5770a4d3fce7f9808487630cbc1d843af865e0eba824c48908f5411e19a80f08f9f1f3c065889d0f7d41167ee9043811634c2820c43907c540fe0ad807489c31b04270503d811636a281dc283024a018a449c8930ce140e6019818d016203ca81bc3a119f940d61d08e4aa0670e847225031802e091a817c015010140b6816814093af275c0ea892aa05b002c14d47db8f9e1f6c0f3502b9e16203a314c629092d40a60b081731b85409e2d48602a04b03ec7df50238a46408642c883e90fb21f444f883ea03f029c02b80cb203b1e9c3e0c89f0f81406e3d38056a0330dc42335011a022150280bc4d5099e401a80ac25705e1404e01d847ea0231354807c4cf2011403644c87c290f322fc43c89a28fb722743ed500b808e00ac03347dd90321f72804d007092d3de63608f78a00f17bc2f68690a00b09241a2837aa0070b5c4c25001822200847ffc0a701913ff62c184aa9ff719dc342871e9ff31b9c1d74ff7827a002c14b4ff5830e01d2408c89f10213fce30f84969fe30e4c2334fef8aba149a7f6c04701053fae3f5887a9fd3161c7d94fe78b0e12ba7f2c48902420192409c88b10251ee640c87b890b3227c42c4fe38d4e1c627f0c17b0a4d3f7e05887209fbb011c0404fdb834201d27ecc36b0d1a17027ebc1a3040d3f5617580828fab222c3ea4fd38e161c443484fd185920c6a7e7c6051f9b220c42f445188a2118c1bd4fcb86660cc400d4fc99e1218127e3c12700c93f163c886250f153f0e2b085630ab23baa7e0c03b09ae11ea7dfc06700ca0e5c0964fbd838e07241bd4fbb806211f27dcc4a3004a01c47848602910721ac4414fb7872e04c226fc10309bd1ce635e87389f6b0e6414743ad865e0eb27d9c65d095d3ec62698690907720ec2494faf8f72206442343ad88520eb23d4c8990f513d3635d8f4c8daf1aec36b4fad913e21f27c5cf8b06491b4e1cd86d2874b0c9c1d24fab814e04f27d4cf1f10f53e9e09e8fa59e161eba7d1c48909553e86431889d10791fee44d87fa914b03141924807914a201a7cfc16d19e93e7612d85c28da31aec36846458cb619443228eec9f371aec3694f99885e18b219fc1811ad50c96192833e9f2f1af437087349f2b0cbc37683b486ab0cb41aa4f93865a0e241a84f9182d2358a6e0cdc102da37da7c7c2b31bad224635d86a3071e1b423d1c7a3112219c27c6c59b0b853e2e40e87f991461fe27c4c2630c4617126ddc1791b753e1e344837a8f9b05b40af8dd48f431e843e6434f865a0d3a1a9c32d06a53e1615582ad1b2d3e0e74a82b31b053e0625182b30bd218127bfc0f9025d3df647b84e511d9099e10882668f8b222c3e247218a16054a1a6c32d06991c7639086750e393dee36080ff1ef312cc26f4f778d761a7c7a04f758d4a1c7c7b9c6850b693dc619783ac9edb1aec7b64a0d8d4e1c7a501ca0d14061394503441188221ffe222835d0ffe206a79ec6bb1e7911c635f825f0b461702099c6750d0e136a095c13306ca04aa236c47106c211b27b7ca11140e1d2c5064f13800213dc2508183092601c478988309edb0e6435086d49ed72bb45ad876316bd3da61cb813106ea0a327b3c36106de0a327b2caf516ea1d1c5bb4f63833a135c2a14f618162054a7afc1a11ebb00dc03a4f5b872e0a3a7acc131025e3d5e0cc8f529eab03847a9c03300e921e61c981ef0261113e230844f06f51e763ce88789ea300d403b4f4f8066069c03a4f4d872a1b5a3fbc03708f90b8e171835d0fee226c4014f498d763d227a5c03700ed3d261cc86d69e8f0e441cb82048c3b1b0430e849709721bac26f83710e713d1616580769e8703fc098429184b61712145c28b06c60a427a0c3990da93ce679c894a9e7f0e6c36b4f3d87361b5279dca2b1446139450f4f3992863cde272893a9e6b098c2cd85c09e671a7c36747eb913a1faa798c38908d53cbe2938f2d8f6a2176445885c9e571a9434847f38f3a1fca794c12101d51f9e43587e68fdb227c3f64f278bd60b7c14b46d38d3a1b4a792c06700ca3c8e1cb82889e43228c4494f1f913a209278ec7e1113e1e9a78dc63d0c053c662f486028fff22943ff4f178502019a78ac7eb1e2722743d74f1185ba020a787c5b914e93c3608f837a9e1722743e74f09910621ac3db4f078f661f8e44c87e286b716b4301435986b20d6c22040df81a6037c00d4f058d7e096c1bd423b845608ec00d4f03872607d40964a439e062dc42ea8a429e07171c2e58a449e03171c58a4eff81fe137a77ec6b916793bee1bf83b9087d08d611382350035) (ReplayFast.packedGroup 6 0x38ec6fa84fb014e430a30cc4f91b3a3c0427c8d9d1eba1f0c27c8d9d1daa429c769849f1dae178c0c381991c7637d427d80a710761f6409e85e3093e200443d86030b52215c40b8887006e11fc260852321863ad416f854d0c31430e01b8f451d3600a410590c190761fd43cf8297007e42da853c4f9214d42fe4068296a17b200485dc8570a453cde84380629e03056c7ae480d8fea20ea3e1c4f91b3a165e14f8f4a89f31f0c7698ed50946322c6478f0109f20acc2cb90b11bea07240e18e3b02da01c400f802720ee34c474d8fbd1df60a0c82945979e0220343d744f99e0213e43e18ed31daa128c76b863d1d6a3cdc3d782b3038642c471d8df502da165c0384f379e0220360e1880d1c753c067808f36a17306147b04f379daa1f0c76984f90566128c6458c8f1dae18e42f1863d1db23ad42328f37216237d42cb807102b607f40408085009e0b9c77d4f378f6e1ebc3f9808501020b7400a8299073e200427a84fb02b238ea528c6110909222e04182dd052d2026404881c89f33b5415987c31da6128c0358c8b191e13e40e18e3b02da20343d7889500e237d400e801f004e165c6988e9b1d6a011c090806314a20a0c7de480d8f863b4c76a84a30bd2411227cced50f863b4c44584a311523b5c15984f9216237d42cb807102b605b471d80b11ec20544380c6f1010a1bd617383ae8b2f007400f80271a623a6c0238f3689f3178c6448c8d0f6e1ee4441888d0fe6181430186f50e02021416e86190c2e165c14c8419107613e433884fb101a0e9285bc2dd010d42d627d813ea167119432f8320a16305fc0128070a15f124429350ad8b6216cc34850ab823e2272854c5572099429601c90a4a09b1324291504589f62002821c4fb1ff3029c0a04fdf8b7212127ecc4851f4f185c7cec88d1059226e017889a9e6f048444dc28100c5225e01d84d708fd222e7ee88968f873b543e1888b0b0a192476c488b91161f0c44d8ed51916323c79b8eb50ca218f40458ed91dae34c40e390771f7a114409382069e6f222c3e1889b1daa128c6458c8f0392070c71d86371dae0acc83b88951f7a37d422f8efb040d3c067ee8d311152022c75a4efb8236048c1bd488b8f863b5444585851db218e43288ed711523ad2445d0450f86226c76a8eb5111622a6175808491173ad476b86391db2119410147c391363b54251806b1916323c44587c305e63bec0e18e3b112a37d40458d310242414c5288fbd05060e441cc82db040e161476c866f11512946179907704ae09ec76b82db0cd20b7c5284efba08a1f0a454c6c71545228e05880ec913f141c28485b10d21227613e828506f5226e0ad8ed5094606746fa8025056601c43dc818b1c7617a4280883a9133002414b4897a0863ad244ac1b911271404438488b85663b52439c1e5209921c60128fa690df0a847c247cd82ca1f32397c4eb1e6d1ade35b872e90d717247804863881e3bea41ac1851fbd208e1978ff8901b208c4064819913620d21aec89b06b91e7e40c879e902b206440a47f590321fd23f4c8190fd11f6640c87d88f9320643e44833913e20ca40bc89f102d1e5644f87948fc3227c3f047bd90de1ef2429c8a31125202645188088b3321ac2cc44b1911612c220ec88b0839214644588a89093222c429479791321e5a41cc89910a120a644c8828900322744004793913a1e4a41bc89d10c519c644b8670906b2254338459990e61662419c8710b3112c642484b0892720dc2494831906a124a40bc8330925200e41c8492900320c4249441d902e10721aec80306b91e66400835c801b1e6400647958f2a00323cfc79f00191e6e3cd800c8f2f1e5c00647938f260032369c6bb0da51e0e3c18f4c89bf1afc7ce44bb8976137a7c4c6bf1f113e3635f8f8c9e671aec7994f418d763d0279ac6bf1e690a4635f82908e6b1af439a43b5865e0ed21d9c32f07651cf635e873c8e6f1af439b46d58d761b52367c6bb0d9d1cee35e873a81770ccc05d4351865a0d422e1c6bf0b8516fe35f85be8b831afc2e045c58d7e171210ac33104293bfe3608efe89bb1b0426e44e38d82138a341c6831fb13bf635a8efca14f3d7c6ce4869911621a27d3c165014e3e9c03850a586f6048c1a280eaa14700f426a909f8b6611fa837c72716ed2096284906e8f873ad46478c8b1ebe367441280470f86056c8468df502ca38ec0e1872100fe004405a82e705ca0dec093828500c51f0e6478c8b213e42346fa87c32143070c7ee508d8242414c142827d1f7a42340fe47c39daa3d7c3e18d9ca13f3b547af8d9d031606746fa87c38f863a6c2d690928f8700c471d80a7004a011c251828121260acc03185a900e2043423f87b3098222643e180caa13b124c2418833113e209a84bc2e504cd11360e187210406005405a844d08be01fc847c2e506f52236435888c904b3b547af8d9d104a11942c2908f02b6080c0e18e3b02ca4272847cf5f1b3a423c84c9097213b37d484dc48b1f814266245847ca12f16a4849c5e905663ee2412ced91a6201042418825113a21348495095838640be8178720a12734c424586c71f8237d408a9088a1230bac316508f807637d4007803d1d360b142d68fb90bc63f5476b508d9f7a1134186837b009a01fa840c29f2101422e16e8616a10f012484350898ac613c2843c04b06f5)) (q (ReplayFast.packedGroup 6 0x401a875c0a721d540e645482eb1f7a117c13f831a834f0244006c00d02b6069a769c037207139ce141827b046a38ee057837a9917322c18380fb20a5222e8768140834f3d74445400d911600347ae41a185be3fda006c88b001a063471d81a11ce606fc0d38ed30abe13ec8b65105902e44127fbc5e910761f643fa8ff6a33b105c171519b8bd20a9c8ccc603232f220c401519584ba0852862c5e9100120c64148830a07302c481c90c500e5464e2f48816a32306347ae518f9fba10b47f650bd8bd20a9c14b4ed58bd20a5a75ac1b100e93a6e0158df5832a01d2698c6fb0aee14aa462c83710ad213639388c4817f10a40ab400d9bea0684739800d1da602fc26484f70abe0684739811309de3f7442681b9106e1542646c8491055322624b801b0b4a085205fcd31008206847398df5022200840068ed3111600dc6448c8d012a01dc75a829f05963b5474d849f041617a427b855f017e200c40088310f3e1fcc3d28829014a0a5c14d8057090a094c20b827105c502fe2f4820b093e222c01b90bd10061e7c26087e7017e11fc2d48222a17b3b5424f85e32179462642e8492801b222c8c4800d1bea068473980a71fba06e4280914f231b15948c5c7d1220940968128064801b06847398d31001a025475a400d911646246988041034239cc6fa8021111600dc0538f451d36082c00687d5229d462671d9187832a3d728c2c8290fa545663ea800ca29700dc7a24d9d8d3e16d2645c047210222748a5488ba2b236740d08e73191605c46fa815f1c7602c40bc8ed302b6222c10b9179805a135c44b80ed01e61ab4092834e991736748bc8d9d0342322c739518389ba2a128c0c7b900e145fe0e581cd113a45f61bd914b824a414a78ac10709c5322e78a8c8a9e37178c78d4f159116082c6ce888b004e45640238083055601c478a914aa2f7323c3f750bb89f6453c2af8f0b217545e62518ed4a2ef032c3df8f0b229d458635285b4991f20a488f4c8b811e3ad2445d1591d36011c6ce81a11ce6322c647808f1d6a458c8b0888aa2eb02c400d821106f60734173807ea2e7057c8b8c50122df06fc8b6c55122d7219443387d1105204f4847c00709054206040908f0105222e6ce81a11ce6023c75a9081111545a625f8690a103420476a5141871a0d42840d1591b3a0684739808f1d6a37d40b88025005e011c25190810036082415980710f6e1fcc8a58082a10345646ce81a11ce6023c75a8df502e2458c140802f003202d4096838d0726092412185a9210218d431b91410641222e6fa8e3b014e36740d08e7302e200948ac9163021a222c76984a109f613242b8852301963b5e3e48860911736740d08e731bea05c40128ed509463b5c4458070a2cf109c1d7516585da0bbc1bd5163808e226a8b0c0810106049408e908f885a423a78bc02f008e3c5a8afc1b90101439e2af90e69daf0acc6ce488ba2b2428c01780471b3a322c64787b711061fcc8af88970b623b5441284970bc23b5c059801b04120acc445515f8f5e3c2c71d81a11ce637d48aec0a7229d456e0c880b102ad45666ce81a11ce602246985157892e055c37783ae9daf178476a84a30b52322c64790071dae18dc8aac2b30c05454e118801aa2a30d840e7514f837e4536280813ca2970b741758ed7229317ac14b5147809a013c1bd5145807a143c2869143a15a11fa838c1cd20e145061758ed6a27f02c47b088238a8e055c0e688228ddb10ac37683aea27b005c124513b898203ca451c191114544e605380caa26f178c3088602a26b157429051338fe61e6a898cfbd040544be2dc8b02a25b00c4032512b87220a22894d0cd222e447a892d0772249449e13d8283224b3ef47ee512387160d3a890c5b9153d447e2dc8480a23b1b1c837511b8d5e0d3a88cc6ad06a9445e414885aa22b205c4325113904e44462f58816a21f02cc25f40f58032091a077c0f5002203ba886c50d0d2142e60e190b8a217109c41151098bd620027d5c1651f55441e3f987c6a20b21942a850b7837242da881c4eb1515440630b888711121fb44148f270012121287fc04703d207240e390fd913a018a87dc11500ad43e6370873ca1ef10ac376873ca1eb166c2e050f38b72122c53a50f1810201341bd50ef805601da876c7d5092543ae280883b0fb204f2372c6e5092d43a627d8140a1cf13dc2914f0d824e3c32866c4f7219943963cb87d302750ec621383b0a1c71544870c8691055437e07483508e371a9c38d50dd9e3e1e9286dc4b70175434e3f982968c33220c3cd44f9814e05a409e41a189f236747ae8619038638ec28084f91b3a06e476a81a121a63b4c24f90d98faa17a424950d786f6435608081050035434e0ad8187033238ec7d58df4a1a3068403c50a9893e1bec3288608a14f082c14b46199daa429c24f861909f236746458c8f006e22a483b80811fba3ad47ab80751e9601346988df502b6061c14f80211c7617a427d80a7107620043e4887b10ae431c8548ed908a2081408684c90195433e3758690a19b156429150cb8d5616d2864c029044a033c2d484c108fd431e24f86fb0ca21812853d0a71da51e7e2f4820b0f3e20ea862c0ed0d5a08fc1c6834e8c3313e46ce86191eb9430e27787c39072216a30cc7c31dae3b5430c863d1d6a13e46ce90a71da6127c2f181870332) (q (ReplayFast.packedGroup 6 0x178c31b8602a41b198490652fb993632740159083008e3f747f6806503d2041292dc1ef24b5442e1f7910a91170e842f5888aa4ef156c90e885724ed4be60588150a5ef05fc0be8d32a5eb1a6419252f382ca05a46d752f18d5e039c8a04f079e0e46827cdc7e70f351de63bc83951f354bbe1d08cf4a5db0ab46be46198bd2082c30c86028d3b1a7436752eb8dba0e92974c42f0e754b9e29d847ea5cb101c971c42707694b86213862ea5bf05b47fb51a9805246a296ec7eb1e160a6414a84910016050296dc7130a894b661fd82d6a5a71a8c969446b884611aa96bc0a7019d4b56074853f02662832969c38f0da94b461c786a3069d4b3e33091daa59b1abc0748f92a597109c7b852c9856640962518070820b10b40328067020a4094092825706f54b1e3508f3ca58b13ec1d0928f20ce477a961c37505e14b061cb837aa57f0fdc236407b835601ea95ec20b1e4d490e22e92428e2b1c5434852bb82a202141d382f0a5733cf410352b780fa006a03dc03500f54ad601a82cf00ed4ace27d83a1251e002c93a407b859e01ea958c39108dd4a5621c9294a3bf17ac8ef52af83720212956c77d040d4aae1c6834ca55317ac10582ab0c2e223c14b52178932485a953c5eb2089204605387c10fa2204406481d78276075c1f052a5899213ba951d0210a4d46ae8d584a6a543003c0395031801e40c27d3cfa724dd4a7e579875316a54a7630b888f8fea223a94dc59b0b7d407602b901d0191437686e8056a533020c0078076a52f011c142827d1f7a01fa94ac6ff07c53f5e22c8fd6a5271fcc14d5291833e0b34039528f874205bc0a041c1816a07040a9528d87160d32945c19f00e54a261a48242a50f066c22e840ca50b02bc08e80f0a4c317ac93052838e0a178c7e45281871a039c097527f87f21c721a5c247048a084c1a58690a4fb17a415883a10926200c3ea87f30282002c8f5527b8082438c241527982f6157c93bc4f7093e3c8293acf0b0fd604fc14a81b9236d49ce43e8602a4e3011c8128fdca4df0104242526d88420bc2935c10709c149a61058ed4a4cf02e425f526588a609fc191519da33a0a6a931c0911bb149863938614a4bf0e8452e525d8746093255bc03708fd26764ce925d0186030455b525da4ba22ca457c33b115d497647f80c71239496e1c9846aa4b30dc41b08130a27b003c89e52578032092292ad13d00c5494e2f88496a4a300c423f499d91662654062899ca49f06a4077524d8a721a9c38b524b88621cea924c1ab00f5039607280d7003549162708f38a47342b4914c03d08fd46c61e983d9078e2aba529ca53078626041dc8984a0fb41f48d88cd48787294c1de83c314a93e969148a1b0b9a285a532c0a7004a05047d2807087970cb4532923914b60f2c4c04a539306294c1e78a5ca47329941e283c313212996197832d14ca294c1ee8982a46f0cbc19692388823491491b8410a48b4914923c2b305623642922cd851b2d490e0d18408a48349045378a5b07722992920d24114ba0f1452a5241877e0f44529523381ce48ca304c45d040503e607e80f900351806300848f0c1148fe0ce84d7007603ca91ec1a324771c4c2a45239834611743898406a46f0afc6c249ef93d217dc4f7422584de0cec11241038206006a1a8c2490cee0d4291ac6bf0d7a18ca919c6af06a548c616382c51d2136166c28eb905823a526c2c2bb056e3a7a208cd851b420ad46c542f585ea093c208522f894621c2916c35f0da9262e4c6898b0bee2642915c27704de347a6c2c2bf05720af46c248f991f223d42fb88f2938b17444e252298bb2173c5895227892a489635f86bd0c55488e01c80eaa44302bc0754f399e721cbc90fcb2109ce2cc2397c4e90e5e2c6271dc03901de03b41968e3aa43b178c400521b857e18f4302521982da13ec09e521789ee205a082c10501f6019290ac06500ce095c791521390ae149a908c1ab241f0b3403c520d891212b2905c39705193f262518fc900e148260c58720a40f0acc4495205808e0192901c11f2403049c84044f989f613e28ffc4c9219947f67a981a505a547ee40a8860a3f3117410351f78f5e01c28fac12308be081a8f9c1c3010147c61b1812ea3df04948f6c34301d547ae2f4829aa3d3010424151e7808e3f52372c01b1f9609741bd46e38dc61b928f2c00f002e092a8f1c2ef23c3072404251df85be0a628eec78f0f1a1a747a051db8b0612ba36fc68b06ea170236cc6df07491ade36c86b688831d1c20ac415088128568ed8a1b142e172450a51dba3b6175c2e88b0aa3b72c4c2e58b0e8dc31b8439c4fef89ee3fba8ecc55b094d475e2dc91d58bba1e7441651d388621cf27b0c1c31ec1474601a8fdaa39f150c2a484f50de64736400887b0c0902fe05f8f609047208c0a9444d831611328e5c18b0a16150a8e4c04d089d471e280879ea38b13647d851c38a16055a8e0c4f71a6546fe42e8520a37b43348ddc4f7231146e62b084a6a36f0b7404251b584161e528d9c1151aad46c600f80211aad46be08a80caa35b119419151ab900220f28d4c0a709f61e7a8d3c2ad0936192c2f485ad234b180c8d091a38fd22212823cfdf0bc620c2110c7e10f2a08840519046843f1edc3d787e71e3e12142e785c7043d4686105821ea33f20a442050399faa013c81c516da21e) (ReplayFast.packedGroup 6 0x42e08e80af0215052e080814aa70f17a415690a6a70b13ec0b7927ca70713ec9ad538183c22b9a9bfd2c5039d4df62b484a6a6f7109c178503b805e011c81d9070a6ab17ac9aa53798032090a9bbc42f08421e2a9bac2bd20a94dce25d801aa6e30a9c78c536789f64d9a9b7c5e923424db68d18606a6d7178c31e91cc902b20544425369869210129b3c1630a4502d607d80b50e4143b628090eca6cb4bfc42b9278a6c706542858546a6c34d8469e47cf822245740ae80a70f9d4d8604a8e7ea6bf06fc2808550a6bb1404876915c9f9f49e43828fcea6b7058493e53598162063c911510589ee157c8825357813635fa9aac2df0c2d052e214814b039d456e285915aa6a705dc0be8dd2a6a3011c0178fca9b770b9c0428423063d1f363e68dbb02e205fc70c4dbb8f9a36ec6e251538482454a07ac01101e94d3e196833104954d360bb81831cf94d2e7968070a6932e8c0448c36a68f021c00a8158a68b0d240cd934388b210329a0c04f21014cfe0e18154a67b4cf40c1817f1ba14cf673a817d1ba94cee0b5817d19c14ce615582af1d414cde17381c900fd4cd60909052a293082c8a4533382f2439a998c641094d4cbe675915d19f94cb62808800a65709148f2830f0105442627b9108a63709fc98d53298a0206fc09f532786660cbc0ab53258102072c840509583164252991c28300c54c86058818f00720d24079510d8a1e4432279c6c709e54c7e3fa8846a63b16e47d3531b8682091298cc6ad069d43c67de90f0a6131b04083837aa5f710140a2840ca5ab066c77d81fca59b0c7418f839105192dce2dc863f0e4e2dca909c4f725fe484a962c11d20a54a5e07d812ca5070b1c94142258052089217ac38305e9486e15192c4a363128c90d43c3a3620f0a532c16514c94a3e24d921c9da73b4c55b50bb82c642ea944c4fb251d0ffe1ff92d4a4630afc918472f821a1cba8f7c02d23dd4a163319078a4e3169476c525b8846496a91ec02d25091b662c2923c8833106436c50b1894242c2821c169208548ce1f992cca40700dc23d5121871a48ca25dc6c109750c9e1938329215717ac14d4fa38a16125a7ccc50b03161512772c87b0c0d3b8e27b85509db31bbc2f84ebd85160e72751cf990c5539ee01c92888f931f244234e43806e01ca6fec4891f75369632686029a73142c0cb8546838b06241d381c502a1326e64d80652156019a64dc04b00923c3444e8068833337f46d281991a72326c76c858d1f4537f664d8ed90332469469c4da599363b640cc8d3909123ff464d8ed9033234e42448fc1006249c264ec5650aa1226e090889a9937066469c8dfd1b4a024c75e91e71dca390c73d8c9d193619047718281252e3a8c183830f05220aac8904ee3833234e40238031193a326c90180629c8737f40488da49bfb066469c92fb091200346fe849b1dc537f6721931d25f6066469c8489001a37f476fc83f094d390e97d81991a721224006856d0af64c2476f4dfda63a3d2c14f8f5d02b64bec0cc8d390912003498d8e43263237f40538fad0fa24c7c04d8ebd26420b2c09e8ee31d4612441ad531da5f6066469c8489263a003298cd31b1c863d3c76f84fb25f6066469c84891eae003473d84990ada026c75e80471faa4c647725321833241b469c531f90b239ec9848edf263e4c6c72184fb1eba3d5c0ad904d1bf94c7e984856d1dbd4c763258ee2820b3fb40828fdca5f7066497d8d38a6373d740cc8d391fba00ac7fa8047193632747f6810505ba056c0ca818d0286051c76f8dfd1e96122400d8497053e003410485e1093247fc869885ea6333b8c31d9317a43a20f42535315830e3d72989c7e30fdd035606a801a8a5f14bc24b48a189ee149a383c7a311421c1a986c1950a1601d40088721039a455a8aec15d22b944e60ae9138a6133d7c73d530780464c1a7b0c6a10d9d3d1624f88591f5a148c24886028deb133c29690088a2f19842564199a6123b8c0cc8edf0dea3694044808b1cf63af48ed86610a2d1bd60cc8edf008200dc7af8f4f1eba39ec6fe815b032a02540108e431d7a45740538f450fa63a8c105879683333b8c2f4849f25fe3b8c24f87af03323d746d2801f0112022c15992c91cf63af4858816d1bfa390c7b081c30a1e021437a92f88333215c3d78ee302b60664721930d1b4a007c964530d82b63b8c24f818d23fe37f20ccc85702b613ec984930d1dca41dc09a8ee3093e144c0cc8ebd0cc20bac25780850aae07b4987852303663e34988c4c1156d4c3e3168631086217bc39c41998f4a01040458277012a369473d81991bfa008487d530d9dc6127c985c041208d4c26771800d011a025c04c8da51cf63af401b8f571e8a37f47518021260f09d48d3530580764262980c4b309b949a6020848309ee444a8d2c0471fba00c424484ab1fcb07c403245179dca128c8d28ea30a2e3af433382bf011e022c73d8d392142476c0238fdd005e390c76f81b909ee21c47f28dfc8a2f18dc2f184a324d234e400f80891cf60acc980887b0f5e181403886f302b6010482384f50a2e3b7c981c5830a894c063f58f1f26020a5c16e8083007e3f7a980cf1f00123f7a97fc4f7100149a62448f16a34b3b9431b85e309460b142d6860310f646943f582751a723fb416e9268a34b16b416280270946178c31b91a4a5fb)))) (q (q (ReplayFast.packedGroup 6 0x35e46ac8fed17ae2f4c16e949d076e082c08985eb0b72159488f8827105a20ac3e887ed111a21248ae829d0c2e186c27884ef0832174c39586c5098a202c2cc8818a9275344a4994d1297a3a9aa68c2ab1131533628094c89133011c44c8641299a020aa67d17b091a5322a66c5b905ba17aca60d4c10c2d438e88f856121c5524e8f38641093a0244a49517b8c8227769e6911e9133226402389dd1b0d2266023808322f639746f08171004a0b7444c807114d7123453548998bd61edc3d787f31e3e22628bdc04713bb2774041515f800e3f7a54fc2910b8a018c1b1929694d7011c8af94c893bb0b742f5917b214d274e4ee830b0622274c0ec8a6a93bb2a7c4ee830903b22bc294ec5eb253a4522a65c5d50439532664e90e1223d52f602385e3298e531415694c9093618ec1598d730b7215ec9988845111a52f2a64c2b31b0d51de422937c8637018ca3b831aa98f00c42448104a98b011ca628082a927524c9e6c8292799531616e86370bc616e4a61d3e32983221c44487ed1052226644c8fdea97f18dc2f185b9297b3c4430b54bb8b5a2a62a5cc6870e3152d6014817329692a3e52c89e704362a3aa5bd31f094d52d619d80c881ff03fc27154b3841642aaa58c33b044501ce1668072a95f0ab48d04c8b9fda3f7487782e7191545ae0df935f0a0205848b554ad86f243c2a55c4a9165952a6158944e980330045ff837aa94f3a6c72354a5977e2ef41bd54a38e4e2d12a50ca271676176459e549f805e5152a4ec2a90019526e27b8d7a8fcb1f143f254999e3e447aa4bc42306412a6654c89e90ba22a6a71ec1651c7952562b29172a927447c7315491997e33041bd54478386511aa11d1091079017e02f94229b8b11942c282069b8337040b581831b8945f6962917ca91f0aac62e548d988631141bd548b911a1852a44c0fb039d521e0488c26a90b05640a98189075d520e38994128e2b1c3438a5481832e02d2a3fc1791bfd3e1e33e8f86a8fb1c64a3dc6770be151e61e88990a8ef03eca3ac39302593e960cd834908051bde37b817902be33fa58acfa5162a2c442e88a18a6774cec67d816519d151ce09d813f0016124414d49ab88760f8a4d4c3fb01e113ce2bc84f292f325e44d485d1135551c613f827906f551be27d8528a8db1b94130837a80a708740038053019151ae157800c8ef313a42738a928da71b4c3bc8206a8d30e7c85554678336116410354658dfe3fbaa31c5630e4e2cd2a30c4950a8d0fae1f580f2a8bf0aac7304f9f82da391a37bcf9f1a1d0e8e37b83a307c5517616e8feca6a74d4c006545b82e201c2a2cc45b0645515e1bc83670259515619683310485514e229831aa8a309d48d0500580724e6c00b804d20094fbe19693eea89f0e848f5800b0275513637e843b07c9512e07d8128a75319cc33e86bd275151260e18158a88f06240fe5445811a2ec2a21c511092d42960c290a4a88314040b5927ca87f1bf49d54fd188b23f42a1ec567094d50ee37d93aaa2831ab48a0543990ba14a2a1bc6870e2d50d62f186390bfd50ce35e8630a86313dc290542f8952199200cc1b90275004e00c801301e5429605890a4a85b18e42f1942b8dfa05f47e44faf9f5e129a9d5c639275550a60be8070a84f20fc7d6941ca82f1164a0b54258d761af43c754239f963c32a0fd423040d1526a0f8548a84703ec10154218a92081ca0fd2c70f214d161649344a83b178c31d8604a837178c31d8602a83344340ac541785920c8a941c1832505505617487330c614b761d0816b25ba47da825c6fb2095504e28581970a894d661a493588b33083c2cc4105808e0412a08c1910a1644fa259c08d1a59042e085834f89ba19e4259938f247a066c1a7540f82ca4cb48fb540d965e07ec572540b8aca4d7a450c55f1141502641f91b8a80f011c9e49124a47706a491d54058112349a9d9c0af2765500e0ce8548a67f062c285933ea0d3023c8345401811634f29ffc21300354ff60478e7ea7f7098c2e253f985ba4f8a9fbc34107394fd60468d2aa7e702340488d08a7e3068c2a453ef87120dea9f6c0911cd94fae0dc8870a51700d494553e9868603ba9f3c11502d2032a9f2c2d714ed477e1d091dea7c7178c30b53e19f9a18029efc081002a03ac1c481fca7bb0d1407753db90fa129a9ecc5b91d914a2e167928aa7af13ec9b553d5a0ee478c196838921e14f4e15e87050c014f4616f85eb041642fa9e7d193107d48260e19208a79b21048dc53cb94620bfc57353c9805e049c99153c7894e21f430053c589f649f27ffc16102220cec7ff53c38bc64bfa9e0c4391d054efe0b980caa77b178c40b50ed99fa43b499753bb884a1cea9dcc04d039d4ace0b792b2a76f1bbc1d9532982c20e8499453b582ce3fe29d9c0b1039d154e0dc85529e8712ec07980ed071a3d0a9d8c2130b4d4ebe2f482a70c0907760ee897ca75b1c149d5c5e30c094ea638f8788a74f140493e53a589ee32729d1c501222a4d7a9d0c3fb04914e7e27d928ea5870dc4961539d83260b4a9cdc32d066209229ccc333065a03c45f9492383ca078c491539784660e2c1fd834ca72b3c7c241539383560b4a9c8c5b926a901ce0d28072a71f00b408e80af01d94e360928343249d09ee141827b06f54dfe0c78156a07740ec9bf538b8012120a9c4c0fb06f5) (ReplayFast.packedGroup 6 0x13bc27884c10d8e0c9c88882b309ee391c7778ee728d613363898d3886370c6c03f4327821615948b1810d223e20ac42484f10d6a13bc34988270fda1ec42dc80ff0502479c14b85eb064e444427b84fd09fe133442587a30b2a083c41985bf0bae289a14bc02528b50a1630982968217479c08582851016219c6588be90ac21274630908b19810a1608580511016219c14286cb11320a14085805110164a5c365c1d10d7a1aec35f86c105e616e459e8b3f01421b2c363872d0f7a32cc4108465088a2b8a142c86702160a144218899a2f6126c5f048678062011c08586810cfe19cc1bb83791eba16d410a8ab70036036c26d8e9b0175210e142810b290e0a1432085b928ba4aa2142c80b0062011c085867f0ce60ddc62c828517b23d742da8cad042a2adc00d80db11310a16085880b187629ac142480b821619fc33985b51bf90a160188047021619fc1bb837318b230ec0138215003617ac10582ab014642345fd93b3016243042808c188217011c645810a84fb126c845410ba3ce09f401888891016042c54f90b7050a123424d84991086394c4338d7f1e9e3a1a433c1bf23ce00c444490b70ad245ac64e886510ce1f444148483000e453c0ad8f5d1b622b446d14843a3ce46446da4285a3ce09f401888891016042c54f90b7050a210c6bf8e631e961584745829f21fd210e2b491e703b645fc71541db8ad24d7c432886710d21f4441488391086120c24091b9000e453c0ed85cd09e145fe8f3908b1ca542de6d58e8100e63d742b2800d031a45ac7244a9f911209f48f38a9f093a128c7764a9f953e2224405810b04fa479c14290b71cc638ac2b49172a16f2a7c8f388891016042c13e85610122422c7454a9f9112202c085827d23ce3a0414294951c910a164448285101522268d294c6901700c40238889153e09f48f3880b1bca357c7018dd91e96382c14f889d893642da405ca9f04fa479c405889d1d52126c758489d891a479c8bf92630936394c9398f4b113a3a2a939cd7f22ba06fc8c65263a3ce36ac7408e491e96227614f8565113945fe8f3917f093612649318e9b1de5498e8f38db4a2ff36ac74d8eed093e3ba285bc57b21fd422e15690fe8f9315ec08984a70f9252d2405ca9f04fa479c85b880b1b1a398c7a58eb1053e0b3432585e91d423f3c9ae8eaf1d3638aa405d0b7153e09f440591e70ac2422c14f82ad1e96394c2628d7ea117158487f8e531d162276014908b10ce4d7a262c4c522b9202e85b8a9f04fa479c405829f055a3d2c6da480b808e02042b091e704fa011c01881cd03962274031880b21fe36d285bca9f04fa479c7548dab1d0200a47ae8f4b1dda056c14f85e921164d7442d8e4923fe3a6c7744a9f953e09f48f390b71d52024473150b784fa479c85b92631c0542de155827d216e479c740849d0ac243fc7454f2d82fe42c479691fea1ff17a42d6864b21c749cc25350b7804e4234246848f0556011c84587ef10ce429c85b8c9ca1171f8c414908aa11b0aac0b8802700e21edc3d787b30fce3c7c845c8390226159424084f10ba217248d0427d808e09f4645c0311f950a7639385630aa909f614e8c8b04f921d627d849f26b517767ae802d00ca0384901427d853a042c13e42859fda3f74172917e821700b40239337266a423444e828521fe042a13ed4c7264a011c13e85b9298a19042ee8d630a0245ec88f90e3091e422a2eed325298e09f4a6285dd299e45ec0df84991ad5177614e932504fa531ca6286410b72225ca6085a904d21774a4c8874a98b35a46bc938d837e5332568c4d7271a531213ed4c704fa2b44a5ed2971cfa447c962c5eb094213dc4184ad184fa4c942dc94c7008e0a748f384d7112e530494d8285298a4c6491e889d09c60b9c03f8429252e385c00683a115a109f699294c7008e0a7413e84d7112e530414294c5263248f4840427d853a00b402391e70b164b1413e829129a602bc00d82150d161374a5e54d3a58a011c8f3889d09c60b9ca6a807ea58b0a7402391e720a64b1407f94d329ab162c0e794bd06de1712a60c0472981534e03f94d185ca0b9c8be54c5808e135c0d4938f21014c96023829d264a530682992c5024a4202a5ec5b9293b15945965493a65a20f2992c285008e4c9294ed0671ff12a7e0238a9ea52f12748bd508b905a06e4446908b00fd48063de8820a1fb0aac44a429d808e0a7454fc031111302040239337038e480487e429da98e2a7c14e92971d4e398432085b911114a5e14e8f4b053e5312647c5e30b723fb416e94c0953f531c54f4bd386760e845594a9f853a22642dc8f4b059a0a7c0238a9f111239fc8bd929d223e158424682dd105601fc43481b90aa12a7e3208e01001a00a488f833b0416209c3f0821d0baa088a4e9c59d0be219d42da48998c6e16e47a5829f0056011c8f3929d05ba01fc54f880b1e2a018c18a8b3a91133d2c015804723ce222403f8a9f1016018c189831515e207844b248899e960a7c015804723ce0b9418385c500c6202c4e9486d814e52d2405cf5d00564a5c07d836306c2073c74d81430036085434586770b3e136c23f46c586762af214ed4c7008e524c14e8d87010616e432082dd0d891cae5af8f3f12b50a767f6889929260b7414e86410b721b162f585998c2e323c44444c5a6be10663ec886c853b)) (q (ReplayFast.packedGroup 6 0x3d747a58195053e1acc0888021008205cc62b8c531c4a1b6c1d088270fa23fe4281850503750bd6106804300be374c6868c351872397402080210bd6082c7ae80371e96056c14f82cd1cfe003419d85af1c2e37d473e84f7093e1c1490e90bf0f3e21ec3ef880f014a1e8c10e82f507c916be1058ad0866f346c54f8f5c82173a9424f810a841f113c191420da296010e2d7805f11ae335c6ac8d79022216e4021860b0256122c49a929b0fb906ee1d080a70f821f444088795277e04ec34d8337041a083c0de81bb0499235e2d7804300be235c686805f19d605c43ee8d3d0b5218dc8494937891611ea499c5e312634bfc3d748d78b5e010c02f8089108f1b6c4138fad1cfe178c25186370fba16a48aa47dd891641622d7c60b00be4a5c2d78097199616e4320812b091615ec0898931126a24dc148929b0cca1e0446b89330bae24e22d7d2970086182c02f8ccf1aa200f42dc812b0916045423e929b1269086602a821c8087017c02182191cba346c0448d868433017c10c8d070122334210cc08d012e35ca021c0430432025c011808d0b5e35423e4d3cd23d11b6e0208fde8d27128479642198432010c0118dd30b5f045435945ab82e60cec16186fd0d2510d63798d388673128477342198086045c0f3c0230d6501161cc828c808710d402f8043008a333c6658cdb19b215d40ba849b0c7600a408984c9094e20fc41e87c11e3e457c065404580be316424e863b058a02446718d0f0ada3ebc858404380be27746678ccb19b61f2402f82ad093618ec2bd84a7108220e441f8fad022633545c18b7f0a2650743798043199a34e426084ee8087126c31d857b094e20fc7d6941b0b5e16aca0e88470fba1f0441e811300520574053928f01921b6c281833904321c1c4298793008a010c0f387988f93126c31d857b0f92129c00393951079277602f8c590c7612744ee4c598122344221ac05f086a34f25f3c88d24c110d602f8d0d19ae33ac0b885e3094631640958d5f17cd079e21a81bd03cd357e25182c5052e1ecc80687af1e3e044c84794b498b3017c6758cd71a1a128c16282970f5e178c97f8d3a980b082c9c391eb05ba0e7c9a34be7801a33ac08990ed032e22dc78a84bb0e412f8e8f4872716fb20ac434854e95a3029c1d087970fde52ca433c2a910cd2a7e0ad9211032a003467e82a903af0cec05383a129661fbc3f8900d0faa204c0eb94b4950f13ec1d0883b0fea52ca53ad29b14e929ae9c18e2482171c1408548a181624dfa44dc20b0bc6220c3f387f30c0e088c1e294b2913334cc67f8867874252ca425c87b0c05210e8c08884906713dc40ac83123d1202e190804f089d1e8e24f943a8d9716e431b82750b5a475493746b5859a064c03c46b3808209d486e8fde8d27513440a86008b7f3f7c7d486028b3322b4955898089ff0b7485f42e1893e46a2054c33b041600a43e387bf0fce1fcc3c98223043a4e1c85580a9014a16ac2d7826b04e20b8492e44fd83021c14295411d8b3a17c2085d10910ae228205ac4f724f5017e8f3804702163c5c8b1810d016a017c3598b7d091232c408e889b180a15842658cc0823b017c05a91e702163c5c2448cb122962fa40488c4880bf017c05a810b23ce04748a58db509fa017c08e80b523ce024474544fd80be047405a804723ce322c4448eec83b71b1c598411d816a042c8f385990936452c2df8d7f09fa357c08e81db1add13f62cc80b523ce042c8a585bf1afe15ec5f18be722c60434265c49b0c96129c4208839107a3c7c41f91931f5a17a490b84ff09fa120427784f10b6e132c2e486c70c0617fc15887068b7f0acc2f4810b0b32458c086849b0c9615848dc883f107a21047d68f1f1072180c24085c909e1166605a804723ce322c4448e81016a479c0238c8b1112042c8a58dab0566128c8b1810d0aca45cc724811d1c0605c414b83518f5e1ecc78f8839090213c42e685c9212502d608580b50b320d448a5917b093a2f822ccc32706a3042c1a880b51e2e014424486ca86a3042c05a8f17229612241a88cad188a02445f04351816a042c78b914b0912011c2cc849b0c760d445e1857b0b72129c4228fed111a4fe21a8c04702163c5c05a84892296166431d85b906a116665ec85b90c6e0d461598f110637178ca6140b5816a017e0859163008e226c9e49337050200bc78b91e700be425c1728211253616fc7e88350816b042c05a914b063635f43498327893645ea18dc04719161a4c18d832700fe06e4a67431b8216011c3498281005e1e8c18d86930c820b742dc86b5091e166235ac6930c8216e42f586b50c2d1e8e02380830c8216e48f382e506160c242e28af103b2533a35ac88d28ed1a4e05a810b008e1a4c6458889229636a2349c5b90c6e178c88f882d111a517430b40b5a52e02d2309c5a9112d0c9e085828129a102d60859163021a0a0402391e7016a123424784a31916222407f8e7f223e20ac424882d111a16e40238565299213bc27881b909821b0c03f925105ba4a6c30b8635294102d60859163008e479c645888901fe16e419394bd223e209c3d891110a02385c08e8dd3004a02d42cac2b31cfd02d6038815b26a602d4164812d150e4a6c98d411d8216458c092811d008e322c0179174864f042c0238c8b1112458c086911f0aca209c41591731092) (q (ReplayFast.packedGroup 6 0x30762e08c1c986b070c0c281509133170444c8c1d811a2eaa5c1cbc901322e0227fc4ff010922662e0861117562f7c04c802111323d7c7ae8f4b18fa00fc65a819f030e0b2c64a8c1d18ba029c10587970fa64a225bfc20b074200a4053915920852b460168f288b7b062c2de4ab38512018a54fc32f065a1164164840294a30cbc19682cd14a12a1e0c3908294a3116420140538012014a02ec2a517bd016602e80590035201e1978807030605ac5f88c3f22b6301a308ca510c22026c0498bc094a3184404d8a5094d70f441df8ab294a3184452880471131294604c8b90922b0f148f546118c22017c528891514d6025c6214a6b8c22017c5288915175529465288b9101222e02528c097011a2f0248ac61100be24548a58c25012e2e5a48ac61100be24545c885e9093622647a58037059a2e7c5289365174d294602f803f055a082c6fa8f4f17162e1c1d08029134b029c499d13323d5245630882ad041617a424d8097004622647a58f5d006e00fc166815b18622454603927d074213ec8f58c3f0fde3d3c3cb80a717e1245624d8df5187e226e2ad87052425226601b8fca90c7082c01494b0908f0b340d8481b826203aa140c281293d201e0ad817f02ca30fc2de8c06900b16d423f47a3832a16f2381c3b91f16218a37cc9a5078a266236ecbf300664e62338c35f06da04c21d2c6970dba207c40d87fb100e0c941d280bd026a06ba308cc2b012e2e642e0c047191516f628593268a0b3c2c944450381da0e340794471893e4a9a20ec55f27450e8e05883ab26fd0cf693c8705058641aa148c7130019086e16493688273128c163943e815b16842e040738abe3baa021c05f008602b409c8f4f006601cc10d8d0d1a1e342c688849b05621e8a10dc139008600cc0398f4f015a452c7a59191053e0a4473f8e771d0a398470d849904350a4609c8f4b053e3d740ad80432322452c01980731e9e02b402f85e3052218ec24d833d0746227430143a3893618ec441884523b10cf67a5829f23223d3c73a8e5f1c320e84a5982f58fde20a48f442919cfa003470b81bb893e4f1209cc0ad00be06ec6868ccf0272341c688849d058a16b4a0d8271a93221ea09cc1bb015a017c68881bb00be02b402182710c1600ec1648139199e0acc8794271815a017c0dd8ccf0086342c68686410b72426c6878d11093a0b1c9418705000250747d48484837706ec04680ad00be39fc36588471cb906ee056804300be35e46be849b2136526c98540ad8086017c05681bb1e9e00cc039914b1eba3d2c8c8815b053e0a4417a8d43093209c217ac33d0aea126c31d82f5094e33ec9cf883c867b126c31d8d1d113215eca5b42919a76003469e887519f909c6019805f0bd63d3c6a180731a6a4644680826b89f60e8441d888b0fea002c85541bb815a010c135809100be06ec66c8575037b12640de426b815a010c02f8cd7037634ec69e82b3094224cc0bc8071000213dc823424d800201c20ded423266104e6148929b08e2091a056c611008600cc039914b012e00347a5829f1eba056c8c88f4f008204e412680230746329c6558e471dce082c08b83a129661fbc3f887a910521e5c3ea881300ae121405680ab216a09ac13885bd03b206f41f083e3100a0cf437c86708747008c2468041093e391464f8ca30742082c08b94b30fde1fc43d488290f2e1f544098057090a02b4055813f04d609c42de81d9037a0f841d18805067a19c2126cea7093e3a9209cc00d1e960a7c8c88f4f14d604e47238ee7043717ac5434139801a3d2c14f8f5d02b604e43828023008215c410d852b09822adc2d4889b105a47a210dc5e310be215c44187f31e3e181452891488273178c011800d1e960a7c8c88f4f0082391464f8ca326b6140c28283a10416045c27a94b30fde1fc43f584970f521f8c414879710f64edc02b8485015604e413582710b7a086c2d486030c0e44dc111860f0e060f4420e824c84373d7455b8f5501d2245410d88fc94d73a9c5358ea48c23025c30849dd85ba452249ac72711af522c41646118086022402f8da92136369c2d7c49f041b13dc98541d7872604c20ddc05f2135042e01980728087017c0dd81d71a22075c0dd8dd70086042c10681bb03ae39847a5802300820a7c1668e770bd6082c2d78e1b1eba065474284990ab613dc90b90bf104e20fc9378611094d075e0dd820d0216010c02f88d71a0e082c15686b31a0e338c0148d0b067616b40eb48d78086042c24d805f0db6209c7a58fad053e506c44ec5a91023122c3fb47a38e0a5074884887a83af126ca0d91a3044506ee106810b0086017c0dd80970f4633bc02f8f5d006e3d2c0ad829f059a19042f581d71a0237d46a187dd8932485c41f91d883af075c69a47a380be347a0ddc043021608340dd82ad113906ee04b849b0c76178c02f8ce5037616e47ae8f4b242206540ad829f1a3233dc18d80a707420b740418085007e06e47ef918502751ace1668f4a85eb126c31d85750e0a509c25341bb80be34747a5829f059a3f3c68c410b80be08340858ceb1bc21b2c700410b85ea010c02f81bb021634ec2f58f4b053e0b3469e800d07cb18dc19bc49f1f9d042e0dd82f5041a010c01081111eba3d2c0ad82cd001a1acc0858ea683770bd4106804300be0cdc0219211001a0bd410680210222) (ReplayFast.packedGroup 6 0x9a413a8e99007a090c12484731e6616cc2d88f8d228a50644bc84970dde0fb48b342938992010401080a727ce1efc3e28f0b0f261ed482182932161141601083df006e3d7c7ae8ff51d96067c71c84c90332029c9f385050f7d45ae0488e7087bf0f7c6cd88899ce23214643809101123b144448d2e87bf3d7401b8e71017a044c1ef8d2f025645ac9068e39032606647388ecb0ae23b3c38e87050b1a2562906ce71006e0f7c697916b1d961324020802102263d7405e8135014e44e40d887bf256a1e4c1058e98a2d737d471c90f98aca3e2e0df89418a0249ea46cc93f11b217644a04f85896a494a1efc3df1f073214643888887bf3b147ae8e71017a025c697857b1fba06e47c18ecb09320f7c0a384970bc244121efcecb1c7206c41ef92b51d313e0e7ae80371ce237d40d58e3922d606627b2c0a702ce032a52dc08d1b351ffe08991388fb30bbc043444782d205d40bf8e391ce22a1c6cd43df89f612641ef8e71012e02442ba8d2f1b36420c7a5829f1d9e111c6f98029014e17a4105883b21821f640dc84f8888f144c25281a50b26066438e866f0c961c145ac43df89f6085c24c8ecf07ae366c013816d07bb0b1403883d9a18a1eba1ebcf5d1e96067c16943cf879e0f5c1ef83d915750f5e1e78a6f07ba29521e7c3d307ae0f3c52d444385da41c2128c6b9070609443ff4415865a0e2c1bd43db885e43e21abc44706ae110a1bfc37f1f1610521e4c3c907820f6c1ec899a87930f244c983df15690f261e483c7132d2abe1ed83c9155d2a363a68751148927467c28f82879b2a144e8854d15190eee1dd83d5079a2ad25bcd02d1eca2de457c51f186c60dd409851d984ee09bc68c4df782f205c46fb5179855e45e2816c72320593f3e3a68fcea393126ca0d5069812641a287ac09327e5416e24c91d88f9f00843e7501f8592499280ec4a126653b8630893488e5f1cbc90f4ed3831a3b4a76dc2a1257929460cf8a50817f02c405f480782ee201a75cc5c111113a7e0078df4986f184461b4ca9913232a273bc49924ed38fe010901c86974e6c1a548318bd620c436d4df98db616e45f3cbe71059368637484969a6b492c97480848f571e743d549dd819609b664a87be827b3a7c6d0803713ba34d409e8eb9008209dc1368edb1dc239dc03a8f5702b6061c6fc8e3f0042132480f4ee1827a3ae44ee905a9d3f36844ee8d35022e045474f8e7684db472400689dd04da34d26d0c9dd1a6a04f475c808b1b413a7e7ab8df8827b04f473b89dd1a6a045c02080891b42452c74f82751937008c64bc0570f4a325678f91e893bb47240068c97192a222209ec9dd1a6a04f46d091c9001a09b48f48edb104e12842ac84f724f606e445491111dc127768e4800d192e325401884891bfa483464d8ee106e20dbc87a84e3225d04f68e4800d1eae37e47ae81871c7e029c7af8edb09f6452c74f802909923d2c14f815b234a34d49f387c70f7e1fcc785813d037222a404289dd1dc147268e48d35012e02640468e771d7236847af931522963d7476d8e3f1d3e3d5c0ad84fb004637e405391e78992413476b93e6a09b12642b6904ca39347247ae815b00be3ae404d8e771ebe3d5c5438edb1bf238fc24c91d5a3fe13ec05388571e1641b409e51c99b42024c02f8eb884db09b46fc8c97192a3d3c6d0808b0112472475c426d8082120c41787ad0042045402b91e7001a475475c8095011609b473b8da123a23a7a8f3c097011a39dc7af8da0a3ab0104241882f0f5a008408a8057192e325413a8e9f2296368404491c99cee4a142c192cf089a06647708e3f2363158c2808be2a35315649525197a0ee478c878518180be38ba8bfc6c7131d45e615982a51d713f1e0238fc7224945d61698f4aa2c73f5483b91c8a2bf178c8cb8f1aa2b31a2c2da51558b720b7c7d3514f8c563a8c82b5149887a066289bc5e3236144ce25586630b1943ce0118041022e3c7602b8f1d28a143b6345867709b543767998f6120253cd67ae84ab0a76480a311c6231e69436e0ff8203072604ba7f2cfdd008e3f9285bc6e7076942ce090819b03f93cbe0bf8f2f216142be0019218a15719345974f9d9f3a425e31b85b927c5423e9d082469b0b48c46c2508d93ea0bc2835cb791eca2dee5bc8b7aa05b41ac7b28b79205941ae3a487510e862bea5bdc75d16f52de63b1874d16f140b63a4874115ed2de63ac8b789f9f1d043a58aea9f5f0db434784e09f53189c13180ac8747143c1d14f538906438464e4f2d806202c40c884d722f20fae1f58d389e53141442b4f178b522ada6b3c2eb2165357e2ce85b4995706947a94ca7809e4dec0424ca38bc6127c31e9374993f1a8436a4c8b808e021a62cc80f07c1168e12f85a30b85315e857860687d706a405883eb22b5294e15093d0869f0d3c27149998112022c73343c394a60f0c4cc8993077626524ccc3cd078226623b3cc570ece2ba43a88b5e8ecf1d3c3b38afc98af1d8c3b0874915d9314e01c8349049503ee07d80fd0101310e6cf8d5702d2359a61cc37523e10406080814301b6436a4fac083085a02024f9c6a10da10bee4fa830505f627ca4fac9f505f2282a60ec28d292e0dea5ffc7d90fea40b254fc6110d1219ec197832d08b22a7c16481a30e2e101244cc611113230745ef8f5717fd30d619783331869))))) (q (q (q (ReplayFast.packedGroup 6 0x56c27d857122dd166e7b393b8883b452c74e849f0bd2107209fc033021604f4055807502b646447a7914b0b5217d42fd85ad1d3a388c55b84fb098215c42cd85228157452c08580ab027e00cc09e85a900ea056c8c88f4f0b5a3a747118ab7093e13ec2f484c10a52166e9968856827f166c09f80ab2322042c8a58f570e0638e42d683a11c211c0e01980770e0602ac2d489d5010a0c244ed88ce93ab017c4ea80ab0b5200cc03a91911e9e452c7ab8ab701b62b5c027804d00fa073c1b9836906c2307256bc08300360b946cd49db9eaa2ada4eac59b027e02ac2d48703006601d48c880771e9e042c8a58f570cc6198418b83150fee37f455b84a91eaa03a44ea8a3f13b64bbc0f281e31255276e1d089db1c4e38442bb8e2c93b716b413a8e1b1caa10ec50749d5827a16b474e8e231d42346424f896389f64c2a2cdd191021608861d986f1276e125a09fc0ab0b521c0c55b80fd1eaa246409f87f715b612a43318ad521ba13ac56e413f8ba6175456e8f41140103f626c8ab681571c0c019919100ee042c8a580ab01fa04fc20983b304420c5c1898adb1402166c2da869f0bb22b722cdc59b0b9e2b62110d1910216452c38180ab01fa04fc20983b304422b3a209c6751ee50886019914b0216464438180ab01fa04fc03a8f5703b207840f28221075a246456a8f5501a611ec24484a91ed247c41908aef256d0886019810b23221c0c05580fd1eae27544678f711eaa412492c413f95ae3dc41d6841f13b503f60558703006601dc7a7810b22963d5c09f80fd08263a74105896308f61224699811704ea008c02082212035104e07e803301561c0c03b8f4f1eae258c0858033232201dc14f807502b602ac09e849f229611ec2448b5509f62da442f888308252da624f85272096155c642819896ab33ec2428e22882700cc085813d00ee0a7c20940fd8066042c09e80ab0e0601d40ad8077053e46447a7914b1eae04347aa80d3156e11ec2448f6923e23e34577801b01fa04c41c9839b16d218d43318661095218040cc887b1e3e3a642bb8a3516aa17445ae4e999a661b6c76e4b69864212bc16e82eb0aae2da46998e9d03ce3b725b4c49f0bd2181c43d88810fd621749c3852709f6388a09fc3a1027d2bbe2cf8214947f2afc1dc8aea867b1a2c3428510827f04fc0558703006601dc8c88f4f1eae0cf47aa896389b2258c23991330959258e4b181e115de0c5c1898b69147e17645b58c57872a1b5219ec077053e11ec244833c987b21647d68c56867b452c19e8e29093e17a43038813a5fe21ea19ec4851a02127c2f4833c827f02ac0198077053e46447a7914b0742389c09f847b091233fc242c27521e504fe38180ab027e452c8c88f4f09a613642da86850b3a510a09fd1911e9e37f455b8cff1eaa045c4b140aba3223d3c019810b1eae02ac09f8e19074239d209fcf570066042c8c88f4f015638e403b829f090a13dc09f4485893e217c44184138bd2181a09fce39093e01d40ad85590a4d02ae03a815b00ee0a7c8a580ab1cc2386c74284fb027e1f7c42b85590a4a130423d84891a2209460119450827f3c2c3f590b5296606e44548e8a815701d40ad8077053e452c17980ab027e17a4303887b1e161fac14d800b041643a4708413f9cbe17a410586071fd60a6a055c48d091e127c61e8e5f1c3239d41058bff0536221441787ef0fe218043f187d51026192409f814107c6000c00380ab082652bc12884849ce350e44404e39827a0e8470d49db95de07644ed4df38bd220ca4ebc7850b19233e46789d69b37085434586850b4a510a467c1d903c2233a697c58d095d321e2e785c714112d8e13280829483173c51e4a3994722d8c51d85c914812d8e2eb85d116c528e62ec85cd0ba628e2642c663095d1c0e7a7810b0d2b1a5435286a7156d1a56371871e870f0e1c34a870294b7042427148898bd622224bccbff1109222632191548f8b52bc8d193708f2b2ffc43045059e164aca1efc62f0c56098c2e14261a4b252220d2cbff107506361308df307be366c7ab8e71031a21947a791911d9638e42af935e831b0f7c6cd85051ce209846f987d11eba06940c68199265238e2282c2611eae37ca1efc88907be34bc28291e9104e3b3c25191928a0b09846f984f50a0242e471c44478c1a2cea1efc3df1f063b121efc49d0ac245ac0468d2f0f8a12746428c87280e3a648458ece84c3321464383df04c214146cd84471d961e542448ec5093a25e47689407212a3f7474c90fd1c7125e62828d9b04c21e5424492971d891e561ef82610f2a098401883df190a321c7e385051b3612743e2d17b1da11e568d28ec4888f111c71c826121420f7a223c5051b361284130844723a9141613083df0a0a3b145438e39014e421476584fb1eba067c0cc815b1e524132282c261234a0f7a130c7951d960f7c28282611ff914166978ec50a0a296a3cacd2f0a0a366c0bf84a123d2445c8ff45058a0a34ba149c4f908323b8a130c2611a5d09b605384fb0042479a130c02107be045402085051b36098476590951c72029c0b291e9104e20bc3d887c10f2a1eb4064820900ae0cd413482751d3200f4121829f204a3b3a130c041022a00841ef817f094213241498e39038602140408015002e098413680d1066a1f1402b87a710b247fa3e2cc85190e) (ReplayFast.packedGroup 6 0x3b1675b86350cc20bac6548bd5010a128c2f48ee10372070c60a8893265a2fe443d902726093aee5d1866117313ade31a868d0d120dac1b484a50c22226424d866f1d6e22a417587390386170c31985e11d8a2edc75d8b8a9d8b226424d808d17d62ef475dd49328793ade33d84a50cde1a348a585b506d60d7c14686d10b86122c50a4b8397062f246368ea1811a2e625c1cea101262e0a750cbd501162e8a74cc19f1eb937a640986049b2337a46c88d949a6334a4669817f19cd012e025806697a334c45e84b23964639aa748c36f051138f674882b31c793a460bc817f1f1d39d601e847a9a9f109439c47cd8f9a353c6b58d5b02ba35ea698cd31185e024c61d4e678d02136a2bbc6fb0aee2a526a7cd4f1f2235426a7c17502c6353a4e8c2a713a11e1e3c3866e9c7b381c0b88e849c53108c2108c8a84ab09541444de980d6364473580891a51370670392f31c9936ce03590f516d641a4a024d9b8d7e28e26c8cd91012a023c66c4d919af6022c687451b80be365228cc51b0a3134c6047809118e134969768d729927142c28380ba98d30a944e84c43871a039c0964bd197862f3404d8bd897430bc40424b6f86ee4d025b6d47f1ba5270e66982751b0526e64dc816d02d235824dccdb302ca38224d3c6e50105096612b8259010514664e189a70a3226e25b5cb6b20d243d47344b6b9aea333c04c8d78969f1dfc2364a9d93e2175c54e4b29827a0a8c6cb4b238abe156c7344a438a161502435c86b1485146e591851b0a3a2ca2591cb230a3e2d3a5b3c00d030205bc6e14b4d99fe33640b58d3296270abc96e49c78846073a4e2c211048d0cfe19f89c51b8205fc71e49c5867e310a4bfc0431afd25ee4bf89c512f617344be49c58bb227124bfc97f1392173c4e34b0f8e961d5c5b74b0d83f604c2435c86b1626174c588433f961a0cfc6a7816f1ab50cfe0b3833e961b05f46e04b0b8e8228da521cb0f161617345864a4196da2dac3a28b4c947328e45218b6714822d92592c51f0a3a2c924dbc9b717862f740bd8bd0936f26dc6498177188126de0bc81831865107e20f83ae92e725cc4d6854d136d2e76027808096e3013c172807e81c7454c98c40d581c6035212ac25904a9277624d93168527008426493e6834f069c73382931a4a297c7af8f5d1eae3adc0ad81871bd238bc01080a7022a13244ee4a5f834e399c52f8eb7052634946c891e9104e04f484a84a31c5e14048c94b698d8e286a52fcd9109420a4c6928df302790e1e01a807485270e1c0238a5f09120a4a52fc03100cd0a4e1c3800d052600c452bc04700c50a4e1498d91093a069c7338c6918ce049c8bd91251d750e1e0d38e6718d2319c89382931b222da4006849d1d22069c7338c6918ce45ec75d91e3224a3f74850839107320e2c15582d11ee206e478a8e2f1516295c5338a5f11261b1c1c34b6996d2095c7f64b698912011c0d38e670512049c8964b55841626667cd91a08beb4e7c43d91c88527069c73390851d6e2a1c7178f571bd24694006855b20da0a4a0d3c5f51b22069c2fa89991b2117d62fa8eb71e9e3d746f481951c5e2b760df8501231a45724edc49f1a6117d64ed800d18d23ae42fa8d2495b318fc3638b7695af18941784a5b8bde125a4ccc1d118d23ae44cc8d2493b702446c88f5d02b6276c8c885fb1c5d276e0488d911eba056c2ba84991bd2044c26490c321cd275637d8fee8beb13dc2af811723d217d493d882b1b2206fc4248e2f235246446f448cf9e2a13fa30cc6c716e117d60e889988b3f011c83b806500ce27d407d92c0883b4024332425584aa006a171c59f0035035e06b8f7e84e73c5425d84dd09720562127c56309d9029609e80a50bd2003424d88cf09ea00dc8a5848b08fa11ec355824f008634dc24b85ed0b69093e7af91c0814b3d740ad8037014a123424f8d331fb606549428d0b19f6066409fc57d22dd029620e914b1a3204fc674802904163d2c14f85e905e62e745d085ad0c0621ec43f87eb1e3e1f8c2fa829b295e0b7420b824f04e6020c01f8fdf0c320294171441d8c6a18dc3248d37033222a47f490790372342c69991c10839233e400887b119e452c68c48cf827a0034156848b0fee1c0e2d4864b0c0517d67a5914b053e429c68c44ff94b60202242c7d10fda513a055c48501550a561d093290416419c8f540ab827e02ac27f87051eae00cc0858f4f232201dc14f807502b60a548a58e2700be33fc08b805f19fe008c8f48041105e1eb413a805689ff3d5c019810b1e9e464403b829f00ea056c055813f052a121472686ff1caa198c257855709ee452c714805f1a02045c93d81e7037222a47294485827e00cc7a7919100ea056c0558f57021601dc14f829505eb06fc994850123190a568a584851cc2386c71c8e850dfe3a3433184fb041612bc2ab8295231642d214ac1b900be021468882dd05ea0a52242d14b0e0a397c70c85e904160e8414d87ef1052017c8f48d0e827f02ac0198077053e46447a7810b22963d5c09e813f1cb639d470a85e90416127c27d86fb0332198c24284ad095e155c244927b1a1512160dc84fe883b127c64e919310c904fe09f8033021601dc14f919122960bcc20e8e23090a460467d441d827e00cc0858f4f027a107403b829f0bea121402f8d328bf715948b845f580ea)) (q (ReplayFast.packedGroup 6 0x37e466147378d1219ec3318718890b1a2433d832f065a101420181a30e2d06ee4fe8485034206ec34686890cf61a3c8a580ab1eba16d42f88ab7092e14d426d448583421cdc18589fd010600fc1af867b0cc61b4418a831703761a0c0f785e300be18d434685b9090a16d450a84a91fbe20b444686150b72201c2d686cb16ca1b1c5db480798c61b1c94f448583de16e40d089fd0cc6178c02f81bb0c6a1a3434484850be216a424b84f5100e212c36d8827105a3eb4446879d0c0218543a085da93fb06ec34181ef13fa16e4347836d09c22c0a39bc1bb0d0607bc787873713fb068402f848a8e6f3d2c0dd81ef0342017c31a868d0d1219ec39b85a90b6a00f4a2a82690be2125c27a89fd1097178c5c084a3243a212a4fed1d70db5201e5db8beb094620c239bc35f0cf6068433186d103761a0c02f836b065a4cac14688070e6e52ec6314807953627b42e58aa08e6f068402f836b06be0cb4995828d06d21a240dd86630e6e2a7439381ee890b00f449c8315269d07be0dd81ef0b822ec20f7c1bb03de32bc24287a9811a2f92242c1bb03de32bc44c81a122964c1c62f41ef8342017c0dd81a10cc6331c1af867b0da20da4344836d06d6524434186350d1a0cc41968bb103de50bc2428a150b6a452c01e8be5048611ec00f82c9193217c42f486fd092e3f242968183197112160dd81a10cc607bca17868906d60d7c197832d06320c541468e75249a10149208c9883df06ec5d881a10cc60d7c33d86d106d20db41b594910c6a0cc4347832d03de09a418a828d229617a45f284a3003e00f41258fcb0b5200fc301887f0f5212ac239805709c21cba0f7c1bb0342198c663836906da0dac1af94910c6a0cc4196833303de09d462f914b17ca007c01e8243059232642f4942b0dfa3f246018183100e48fc65c41ef837606843318cc706be19ec36883690d121cdc0f7831713ce27c43a589ec83df331c1b486890e6e0db41b5835f292219ec7b781ef0de61c6438b921117ca128c00f84850592317c2d6936e890b279c3b289ec8797136c23d41ef9ede292c3a387590ebe2d7a0d0c48513fa06845ef85c101162eaa0d0c36903760dac1788fed13fa121404281b903de28241e58afb0342022c5d341a189f605b41b481bb06d60bc47f68485170606845d84b838116121257dca0906d206ec1b582f11fda2e045f28bdb09f620c2504c4a3093e2f6a1e5c1bb090a27f41b4836b05e23fb404283cb14122e0404a8bc09413022c0478b9087970dac1b4835f06da070c50441ef86d206ec1b582f11fda27f42428635079607ba504cb8b011652921e5c5e909462e048aa8be483df27f41b481bb06d60bc404286890d1a17c424b8afb0a160db40e78083001e3fb4242863506be0cc41968333170607bc0758667051e1df491b82d704860f2c5048c5120fa1f162d687c497072e0c91b866697070cbc19682d707862e7c0458bce961f4cb43d74afb86d2142c1b681cf03720cbc19681a30a6e06740f582d724822f3c6088bf70946224a4fec1bb0d1a1a241b5836906da0bc42f88083010a125c0078075028e27f47ed81ce93fb0da40dd836b05e20214041800f00ea051c344868f0a2112160dd836b06d22bec5cc81bb161e27f45e48485189a31f43658c80890b31f4640868d0d120dac1b48035256a0bc42f8807518ce021424b815b0372051c6068485104e1b6a587c5eb190129065878a4093fb06ec1b5836913fa2bee1788fec93fb2e644fe81bb0c6a320463e84a30c0621ec78f86da93fb31f44fe85a906d60d7c2d68c4d1bfa0a3c49c4ad1865a0ccc56849fd837619a24fbc73d0f1524e601e939a8377170449c865f0cba2e0c65481bb18da184424d9315181a3d747af815b033e31d49e28c66837727dc6548b830132025461b9315182a3d747af815b033e32840dd800c93ef32a45c18ba30c22126c98a8b8b1eba3d7c0ad819f174e4f145cf49398cf60dac1af868f06da1b4449c82f3051e27dc5c189fd176e13843638563147b2cc42548b0693fb0d7c33d86d10d1e0db40458beb04ee13843638a2a93ef0d7c1b5893905e60a3c4fe89f7147a2eac04a8afb05e60d7c1b484690d1219ec197832d0e3230c409e4afb86be0dac1b4836d1d32523251ec93906be0dac179828f13fa27dc504867b0da22bec5db8b970b5a28f257dc9f705e61a2433d836906be0cbc196809515f61c642348c2518630b4c9204c2598a216b416989e895f70d7c33d86d115f63a646254afb93ee28f42d68e99184928f63638a3c941309dc1378b9693fb0d7c179867b0da21a3434483690b6a4ad438c846913fa2eac5cf8bb70dfa10e43638afa93fb025413b82f306be0da41b5828f0cf61a342da92b508d21a2438c836d13fa52346258c310dfa10e450749fd85e63d5c1af836b051e19ec368868f06da19bc01b8f5f09b611ec25484e11e7527de01a939a92733adc75d835f0cf61b44346836b065e0cb476289390cc2452c654828d0b6a31542e185ad297609d4166831713ee27f400683b9141124e675d835f0cf61b440c68c6d18fa17a47658c2b06be0db47ac86c70afa045c49c84a912ad3b2e0c6868f06da3d7c63a84e1093e15bc3638eca9d8b3adc75d835f0cf61b44347836d1d8a06345c18bc9011231f461584a30bd21b1c27085631d9720cc63a85831661) (q (ReplayFast.packedGroup 6 0x4da0ddc1c3115104de0d0805d0d1a1a241b5836906be04dc0dd82eb0c5a3f5400785c30c621ce47f484651ace0c7c1468237213118b6175868d06d6170c338812900ba18b42f08089187e12844194671974e2e440418085007e06e4223c4f71ea506ee09b81a10252017433d835f0d1e0db434181bb0dba12bc25686710daa13843cf8fcb007e111c5d38b91176216e47ef882710b22cf480e84e9128d111e2238089187d111e25085570d0601740448c470b723f7c415886909ee20cc223854e8dbb18440218cae8c334b1436d41bb83421b7434181370252017433d835f037612bc3cf85570b0e1b547e5803f0f4632d465c8cbb0b7218dc30c47a386d60da41af836d094213dc3d18bab29222f8c66147a386da1a3c270867b06be1b5402e9047198e0a063638649168106ee65484a3050222643d194450bc6192c25181ba8f4713d427d87a3109522660468ba6909702345c547a3865e0ccca244281994213dc14046dd8d0604a402e84ad19521b7465785b90c6e2c4236ec68300ba192c588808d0b722ec2140cba3261632ba09bc1a11f5e04a409b82811f9600fc241882910821b745d188990936192c8dc46dd8cf60d7c36a805d06da0cbc8ed9285095e2e440988bb70aae45cc3638b8b1296456c0898b8685031a341b585c30cf60d7c36a805d007a0a341408b14826f3ebc346836b0b8619ec1af86d500ba04dc2458b03160a173458341378252022402084831056212433d835f0daa01741b6832d0666476c94284ad02621e7c62586c71296093c08a84c101e22fc2094c05d0cf60d7c347836d026e04a45ea86dd09121b545c084e10f46476c9428bc102622fac08b88078d8e252a3d1c13702522f5402e84af0aae1b742448b8100822f6c27b848324f620b40dc888d010a0b741758be5212e2f7a3cfc48905030dac1af803d08ee0a3414046dd826e04a402e84ad17a904a633d868f006e04a4055914b00ea1b743cf853b09b51e7e02e84ae8dbb1a3433d8804825300dc344867b065e0cb40948a511ebe452c7ab807519520034650871f18aa2fe40c38705067630541d08ab4825300dc61b805f1e96010c5d1914b00ea0a7c1668caf18aa32a40ad800d1152082c01181b9025230541d091eb0fde1fc480687d51ffe42d45fc8f4f194104a60068ca9174630dc344867b06be0db419687a32322328438f8bf902521c14088833b121904de09b8031006e2e04007889909363f5446c8be4826f226430886dd1f9600fc4038bc510962f6c09b8bbd038622a42ad84f717ca148e31d89dc826f017c5c080230c22226424d832d066613ec15685e904160b843cf883b10022eec3fa885723d60e8409b8bcf0ab6066c89d852290971b744038bc51f9600fc308836b06d20d7c1b6832d066648fc2de8bbb294a029c42548d98c761f22425c05f1702008c44c849b238d201e7e5803f0c22017c44c849b06d60da41af836d1e964c547ed8f5714a201d414f815b100e27f44b18269109632449d38c1a9097056c3088a51262a212c01188d91132126c6088bef067617a410592ff0fbe08724fec6890cf6226438f805d065a27f442588d918222fbc19d8705158527f602e836b06d20d7c1b6832f065a316c6488bfd17a6306a4b1c8990c2218ec327896311b232ec6b38cb891b323644254963983e359c61048d989f6226424d82e124fa2fda425c899093631449e28c0a900f2e1c5c58ba705c22e5a36ec6112296017c5c0889906d6126c1b4835f06da1b745ed85bd294a1ea62808737a326209c8f446dd89ee22642f4864b093606ee2ad91aa834306ec62681a118da184444c849b007a1b745e493151fb63d5c6068c7525162fcc27d816924fa319a36ec1a118da170475044858b7252820d0c48518fa1b745e484a3173217a402e81a123b620cc63a46dd8376313401e835f06d61214147939b1732017433d836d00ea056c25684af08e6155c36a8f590dba045446c84c918ea1e8c7af8c0d22e230aa242c1bb26a2313218cd02d20d62bfa150c04123d220bc5118a2b0f5a13ac02b428180ba1a3433d836b06be1b540f7c5c3147106ee346836b0b8619ec1af821706d60a2434685b500ba1b5451c41a1985602245cc405d83de06ec0d0805d056631f202ec1ef00d6068415f805c83df07bc15081bb03420a7c1b5835f054e2f241408c4c854306ec0d0829f06d60d7c62e8bdf0503258c877828e83df06ec0d081ef054231f20f7c2ad034106ee0d08485037607bc1568bde83df06840dd8217058a523a0ddc48503760d7c331836903420a7c1b5836d063231745ef828117560abc09e81ef0112523218cc1bb0cc61a2433d87a90e2e1ea424281a1053e212c4b1831903761cdc0d0829f065e0cb4201853703761984344868d24a51ea624281a1053e0cbc196880712c60c6420282b30f51258e198832d007a090a403c485109606820ddc1a10b2e06ec65481a1100e212e1598bc4900f06841568ca8890b165c0d041ef88b212120ddcca9100e06ec0f7865f153e06848a5808d0f530ac45e741ef8cca201c0dd81ef22961ea2403cca903420a7c140914b05662e020f7cca903761844232849b03420a7c1b5836906be0db4197832d229602341588bcf246e100c5ed818912c652920ddcca90342452c1598bd4834306840dd805f175607bc31a89fd0cc6) (ReplayFast.packedGroup 6 0x12740b881650a2e024c03681371c6a1584607917b1c6e501c87f8e20978305fc5b181651c8a01bc67f809300be38ca5b1c17f16c605940b8851700de469467f4b6382e2059428b858300de02f40ad8b632676476c5e08cf9259e4a147eb8d031a0a235c07f8563179f16e45964bc18b06476c05e82f31782199c389845d2606080c103941f0a12474c097839b0f152f06179858323b62e345c5865d23c641dc68290f10ac6115436382071eb63cfc51982ff15d12d8e0b88165234a145a5b0cf9d223d29d6363824e91af17147c48b62854316e446b86da80df022c046816500de38c40be800d022a014424582a11c9216e40f38e25059201b453a9058854301bc028848b0082022c04681651c6205f40068115004a22a478a91e900da20bc53987ad0592015c13a8e2480df022c08a8b6102e2059428b802502fa02f40ad91db054238bc8f4806f105621245e08e371fd206345e4c6c721112f063058bc5260613d49858e348543160c9679285054206643168e408543014422c8fd70406507c09780ff1e7e07241c6839717820b245e48e2b04ea0a825e4c1e70c5a38b25e2c7130ccd2f0620193430e1a0ed25b0c16502fe2d840458e3296c305fc04681651c8a01ac05e8b610c6a19843318dc11c9e178c7288bbd808224d624185b912692d860b881650a2e05fc03580bd067e009408a8041090620bc3d6805704d2505c13a8e2695db2d7c5b0875915d92eee412900e864b031c1924bb186c20d940f68145039d297e202924114bd2ab65568a6f0e8229b2556c74d0e8e2aa2538caad14e21d6455549a9935203b21f5c03b09ae0faa5cfc389072209225ccc5e9055a180a5cbc4f70df644d25c3c6e31fc52e0e1b78361051d2d9690481c3002a01fa588c3b5080d04fe02f8d19162200347ae8b6502b6017c68c8b11001a04fc74e8f57030e377c1368e2296cb025c72d4b118156377c09f8e9d09922c4472d8175027a127c02f8a031a312c46588805f1a312c4609e813f1d3a02ac6ef849f006e3d747fa815b1c462a86149900d10b647fa149c0a7052504fe09f8f5f1cb504fe09f8aa100192bfe7ed91db21a22bee007830b010504fe9868e230a024a140cc8f5f1eba396c0ad813e956b127c37d93e113a92a8602f809701492a7ea388320953b207490142878722095c1434a9b96d636cc6c9809719a51f2e3e58d2487530d2401d801301e6314c73d80b3015e42b4a3884490752100a53cc133156d273635790de93830a942cb8d7c89a302cc01c81a906921344079461d8c3a27343a989bc8c3b1d343b289c08a2f187428b8e13054e386a504c65d20f1258e4fa81ce8ffb158c0ed461d8a2e384c30e8d630ffa385c6048eb912c5187628b8e130ffa385c504848919ea18744448e1c8c3b386c3fe8e17006e01d40ad8a09091233d428b8e131812301c326861d156e130440e8e19149b127c5014a1b8dc64932501d1e9222e433230ec7fd1c2e00dc03b85171c2628242448cf504ee417c30e84af0aae280c83c8e1909ee49ec0dc84ff1451280e70f8f330d8e291230ec5170ffa385c01b80771412122482f847300ea384c67a82770952197470f92bf1e661b1c5018f3b146618743a98a4c941300dc3fe8e170fee480c2d484c1143618d453c8cf5008201d4255815b0aae14ec70c8e1b1e8a209c7ef8e1d0cba282253cc0371812301c0824a1b806e145c7098c09180e286c13b810519e9286e01b8c09180e04143fb85171c2622643268e1a941333d428b8e1304ee387c7b086c71436417c53c489994ee417c50c47fd91321ff428b8f4b1eba28242b693931c31282670d849b0ffa422c70849fd8932408c25348999132358a3fec5171c261ff44fe8a0919ea00d428b8e130cb230246038e1b256a0e1c03b804715362adc18d8e1d1fba3fb483b881d02020bbc0d8823522f90c6e2dc82df06352a6e28b8e130cb216a49b88a51910621148dc4a098a2e026470949fd8936386a447c88f1e4d15462b0855093e713dc24f90a90df615744eed1bf110125f643d87eb1db5258e0458cf49133145c0498e128a2f145c44c45bf81f204b228bc5bf1ac6452c28b48d98bd20ac482a45179c22386c28b93071c2d207629d853520fd16fe28b808d1c2d145e6048c071c36207470885170b5a23644b18d6309460b1424485bf1c3a19844bbc2eb20ee3f54042804d22a230724b1c8d912c6209c2414963903a384470d85ad0a2e1f847a58489053e094467a48d980822262423cf4b108e3d7228bc5171133017c67a45bf8bc618dc2df46f589aa1bd228bc81d1c22386c36585171c39207640e8e1d0cc20bac83b884b9faa021402681cf08621686318862f0b42170a40ece1b0c6e178c6048c070b72207402f8cf50db63e9c41682dd111a1e8c30a86630e4e387a40ed14b1ac60a7c1648e151c3618dc251805f19ea007c36d9283104e38647d69285287e387a3fec0931ac51f2e159945e8f47020c026831d1b7651c23d0c7a106060bfc4d147a192fa0c144bb479f92ea01544564395872a1b4236ec3950f0a27ca212c42520ad07760ee88e2870b10b49c44119870a1f2c08c4359870a1ff43fc87a1023320741ac81188d4705141d641098d460e3c1a941038212040a347c4c11e2d1a267a593931eb91a0e2b18be28ce317ac41d462d8c7e37e209bc1a100be)))) (q (q (ReplayFast.packedGroup 6 0xdcc2334c63a6720aa46c64c5f9cd6025c6944c5d8d761af43c44c3186ca0dd4147443fa11a020a1c1c383081e0efc21f4aaf858e30c2082caaf02092b5e2178ad698b70a8c8ef494b8346252a5cbc49f172d0c9634d832491b3127c46c48a5870222925bdc6bb1b35029602f80a493ab127c4ea4b0d87262c32557cfe509550f561ea8aae8ea31d445bd426d82d209b260fc025183d1476244851c98ab12e493540a9855a02a2265c5610995314699a903a874b0f141d240538002014a602c2ad1809313609193de98970094a074c4789ee39da618c025285530ae027900496f718d45bd4c2589423cba610c1d10085307e163942c983b1aec9d44c1b893e412a60ac49f26e916f60118ffe844b0ad4112444d8b7a1132608c3ed0dd910ae2158f94981b12849a58526981702546c04c09874251ca603c6af06a9300e005821c97fb139c2748a3297ef022c0c6423d855a4dba116c22d047a006a28dcd7b0136146a5f9cc8d09dd266e6b48d5902d2369a37cc6f907720f444cd4599875206641e7898528f216625f7c67929712fae27d816920992f7e6a28fd51a512aae32a818c88472f7c211817702f605cc6ad476194a23e34315474f97d61d3c54b874915251d3e3a7876115552fae5518aa70e962a425f2d2d31eda03c238dc4010e35095e1cb82568e3714fc38d4be381c23c0a5efd33d084635440c08d7a95073df427384eb150528b61538d748847108c6fb8a2d1b3d108e99e8d768843108c2108084850f0c34143443f8eba0c0421f4bd38d421a7c23c4bc18a7e28325b1c39701f20164097423384664a32599c1f51fe12c96371871896330e441898466955b17a48d54a71a28e021a131c6bf04c60dea528c62b04c618ba516c17502f6355a4c0c5a3003521be02090fa8a932744634886f1b15147e1e289808a3b00c423d43a9955a29c20b2c15b00de33840b28cfd0a9229441d4851d1fce341228ecd0119fe0e1625086fb0c9217a44098f8084af095c1c243a98c6a01bc670816519fa00ec0ad854914a233fc0c18cfb09422e345c58d010566147467b8349075211ec80980f3095216a42d985b1163202cc25d86010d2221ec3718b2516650ea61d48cf91a020acc31a8a5119fe130426c851f0636340c32e8d0521ba1bec2b786c716ba27ce37187168753294433183a88a3f3404159803b14a233fc2c384a91a0a0ea423e8cf90b5227ca28ec15b00de33842a4816519fa294467f8d01056618d401d84a10a3e130428e85870952341423e86fb172e16a49f0451d8a3e085c680816519fa056c0378ce10a92294467f8bc10a3a1bec682866319f20a2c2d6826f16c628b25e0c06f19c2147c260815b0a92059467e8a5119fe34041598635094216b4300887b11022c9442e943096c711cc255451f842e056c0378ce10a92059467e8a51007611ec80984a90a3d2c962b785151a0a487432e8d0296331bec682865d1a064a6c2dc8b248a3f33fc2ac8b630b6a458433c84dd1632147c5994b63867a167424b4a518b06294467b91db0c6a135c68084a3058a17a48e74a5197162e342c1889f912e3d8c851889e8eb3135ca01454982ca33f4037815b0dee338428b84d71f8200ec6808f430aca023c67c92851a0a2f6c32486c7166213462548b40883b225c26890ac84031424371854682cb0594048851682cb056c0378ce102ca33fc0c18cfb1a020acc10085490eb233dc20e83a9971a2e2c22c82c9268a3e941d486e709b21c5a3acc64b093a16b4300887b0aa717a497f45498c960acc24e854919ee009c2d6860110f6024c67c91a704d2359c9e18d028a931524164841c8a9310741a4928708ba3e943738b8d17160ea42698fd3215a084c629420182ca33fc0c18cfb00de33840ad86f30df63414100829f058a4a1c1a48cf684031bec68286f3040216b467b934508390806100887b10fe1fac3f1841d08ba4d1467b80270bd2082c14d8223073e0cd420342018c96127478c4165893a12940378ce102b6340432588970b520594682943d107e3eb42a486010dfa08022a4cd0102b60b1c100c20119f5059644b85a909ae192c24e85850db2500c67d86f3058e294430040c396ae2d643ac8ae680df01bc0b28b63018602f499d8bc102e2145c0ad820199fa080420ec09319f1080667e8d010c96127422c8bd309aa107427a85090a6614b48dc883d108220dc41c82011a0a37142a48f3d0cbe13ce3c591d3040508062b084c10e7e1b1c2798f6115d204345ae87470aa6080220eccfd17a61354267894b083a34124a5c58525b5107667e8d010c9615845c68b8b0e7e1b1c7b0894b19ee0b24159841d1545252e24e894a97a73404325849d0db234142bc8bd30a8e1bcc8dc883f1f5a3e025e9c49d171a2e2c2838509247233dc4a5c2c521fd030e5b18bd302ca017c0be800d178205c428b815b0186392c22e8585183230544a58207024e4492590c6a12571252e22e87130b0a19a4a10466d85fe2b92061c73f17a605945b181710a2e05f4006805f00622f6c3638e310cae306460a80c308aa449439f8e490cda4eec83740c397821cfc5e9816516c6056c0b8851700be00c45ed86c71c62195c60c8c1517be07f41038f1512962d04061866d0dea2c825efc12701fe44943368b40849f1b1c12780c317912f4e02f8bd297b73ccc7b0847e97a7) (ReplayFast.packedGroup 6 0x3a7e32586411d9915d62ba813a980700a40c082b50676300c15a833b21911ab63568ab69d3b00a48da4e91a51204f273dc05f19c91e5e0b380a704160e843cb87d31ff139de1d092749ceb38a48314e3ba7ba38ea72dc705033109ae0b7826a9c5f017c3444e2b9d3e3f52711c863031a10ec0d34e218f4e1f040664e1f9c522c6270ec13f034d358e02f9083273a43ba194c3291ac5386e0c98f5c9c230bac6fc4c518e0a3f8205fc0b1017e455a07ecab701fa3ec261ec2df21791c0e381880e98530cec2648c28985b0cec0664c29822603323ffc0290ffd25fe9c7837b024a4fa2431c437229108760bd816319f504ee252821d0276218c308805f1faa2e54688800f12fe122c613856104fa341a4bfc13b043a017c688864b134a343a28ac5e90a290d6e162835a8a2b0acc24e802704fa0d6c43d888510021ee428a902488930b24a2c431d82ce145a174c2e9063a0c8422482d890c704ec10e84a5187904ee09d897f093a087430888631a1230bc6148c2d0062011c83b8083010227d40dc8e111cda192c1598e1b18a2373c2658893021a145c031828308853146023889718a24ecc11d4e1b8bd21f747354e198dc61442708c04701060b7472c82ab1c2a39b2431c09312fd04ee4bf813b1c22218c02380931cde020c709c2dd16c138464bf80931cd925fe4bf813b1aea3844329849b043a333c0188bc30c2217a43ee8d7b1c26502270ac5e9270e3fac1ad4e139f5a464c9b893af09ea16a4379847f0dea40424bfce11027635fc4bf8d749c2304ec6be4d5b886233d243ed05b10fa2362647c55b1d11226e15182df0bd64402431c4a516d50d6e24d864b06b5208ea6588628d6717a4154889a8beb065405c882289f31204276c5c909d90b8616f8005217904ee10e84a50276017c61e8fd5001e00fc68882e11a1e3d3c9088df5229601dc6718d0b0a2e341c14f83a1014e082c014893285c3087409d805f094a30f47ea800f1a220b843598d0a85c317a424d870509ee156c97f8857207e149a09dc6110bea3d2c7ae829f05c23f747f681b905ba13e47a78e9b0d1204ec24d851705ba06e40ad829f1fee140428b413ba146145c0d5815b188a38e46eb881d014e2adc09d85b10fae20943f984970bc20a6227cc2e11fda0b747ee81b91eba056c7a5829f191e32ac95a81931ab6145c27c8e111cd513e627d8ff71bae13e4785885717d5384672f8e851baa00a413791a6991f17d417080471fda3f747a58f5d006e323c0a3814305a6125c00d82351f52187c117806308fe4b1c51c4c8f8bea0b848c78f4b1eba41dc30885170362356c1698a9d188231149c28c32953b011c739917c85c33d742fa821d0c2212945ca8a9d043a3d2c14f8f5d1a1e126464792b51956064c6888d0719c6145c2f4820b05c213ec01f8f11217d323e10e8d0f093234246858d110ca617a440988d88c8f13dc2ad85268beb191c7088f5d02b63d2c14f8037093617d46fa81ab0a2e192c64793a71cf117d67ae815b1e96384c7378e6b0bea145c0c98c47034d17d614f849b270a17d40d382cf0b5a3962709c97f0ca626947434e118c8e08746848d1312ff194c153831a8c8f00dc7ae8e6d0c8e3a2c7088df5035625fc28b4e119d0a17ac3ee497f827a316c3f685b9110e4d52381c7eb05350876046821d0e0625fc9838d7292ff1294028870316d602344bf8fd5001e2f0c10e86110c9626946bd8d258916309e851847d08f616c45dd49a58bd21f7244dd36d10c51c0e381930704391c0e708821d1a4a269445481b91faa003c24d861111363d3c9088df5229601dc03a8dcd027e145c613829f02b6029c1d085e902761f5c441881d0e062ada44dce11043a126c8a58f4b1eba397c166815b0bd2226c09f49a58082452c7318023055a082c01b8f4b1eba0b340ad8e791c263a1c7a78df5134a3762709c5e90936226a708c21d013201040288f4b1eba384472c86891c2938467088099043a12947ae8f4b053e30bc0288611256a069c3258a9d1c25385e24592029c2717a42528e1318bd385662f82d31956064c6e782e10a2d384e59189149c23087404c8e6f1bbf18ec3f4c49b0f9108760468d7d01320104708821d1e9e39b48a58dd71cc200846ef421d9c22129470988a91d0a356c8a58e610046082c13a8f4b1eba0a7c166813d1c2a46440a38dd7092e13dc19d85e1043a1fa441d4e1580a2145c0d88505260a1f7c2d482509c233844709c0991cd938466928e8a84d717ac1354a9d89162a726fcc6bf286537de1669248934b145c1d089a49bbf22a47a79211261a06e46eb813d0a2e38e41058167014e43926e0d32d0a2d36ee28384cf24cd358e10582ad0bd246749c34d5b8932126c74246478ca6191c7454d5783063c8248ac70509364f6c30242238c0e24541114d25894a010a61ec05f0086344a59ac0b10076006a3c9c18525f10ca6194832b0f250d4e357838b06a5096e12d8f8c84cb127c61e40d196621d3459a40cd81a2000c066425f84be099400d4cf5a0ae368439c4cc7804a01bc0384cc389ee427265dc1cf14e132e625192fc996b11743c84caf8e621e22650c5b91de5326664c8ec70c863bca64cc64d0c6e3b22648c365203132066e3813d02de381a63ed065001931d61c88b19046e3a42636c4010e39270615e89c098d30ddc1784c6786ce)) (q (ReplayFast.packedGroup 6 0x12a4c9c40313253f3e29d8f5c9f2b13dc24f85591f293ea68f485e9074214045ff882e9f2b1c1429048af82e622ba721c29f057a3e547214f7b9ef603aa5adc4f7093e464a0e2c1c3038a31345ad4f978b0a068c22e8713283e081c3c8839b025d2996280903714c91b1672e86c51ba53dae2c58eca9eb30b545334f379dd21a4c7014f058b0a2cba767c7af21613b2e73e8565165d0ae615c82bf1b0d226644c87f6819f033c76b85289d8b38a44ca4ebb8e26428c01e845d12961b642c285090a0e20943c890ad04263abe9698f6d049139ce7ee90ef231e3a6c11381ce9c2b00f43718d578e3e283484f4c8f82423cba368c7270ac61b4263acfa914711d9e7318eaf02f23632259c4b301261d9a259c4b31b312d6e5ce90f0954b2a943a08aa28da31cfc5ad93bb1f2e1b42029c02300a5292e39f8a4b27763d341204a4b8e7e292c368c6d101852bf657e93391b452b2e5658091011a017c6894acb959635fa604c2af18112be62c8846d1c462b9a565c0971dc12a3602393c90ec92a0e27b85011c891e5e39d92e91d891d9e04c8cdc8ecb38a4234405386760aa428087970742059c7fc87d700a61f4a3a5ca0b151a29222aeca830ab90f4e3b383c107a61d943a98b7687a70f043b38af90e962bd21e3c3d3078e2b2a631cc391eb5272e7e185890781268e4e489cb1345314681184968da31cec39a83610cea1b42376d3b70dd9038e15e80e2969b01ac5a64b79a5ee3d6212fc03104bd2dbe321939096bb127c6284b23893e355a585c49f270917d628385f495fb0edc6314313862631d218dc2a706352bb62508eba95d30ab470a4ac386d62b0a56dd351280d2b2632f9414914b1274767469b8d362292312c65d0c4a356c0424599881a166218dc63d063521be010886e9483155c5204ac386ea2dba14ac2ad05292aee782863095630d9c1bb828e952f0a0c8438e7281bb3c3c06e8eca8d633c3c3588a95a7fe45a240cc02f050608ac40c827a844f011c04089f5005e0d941bc80fb21aa089c79b4779952e29a43a38a948ec70d04202455d91e21de453f407380e6159c2ae424196ae1d8c5ac4231868208c412090d680e7323c0398e828abb15ac2ae8e7c937326e45584ab98386054a558cd7100de372a535c57b1645292e5ad8b590e8e2b9a4cbc3c3034d265601784671fe24c8a4c9c3c3001925d60089378860325d44c6830113091d8e3a08b5a8ebb11a40fe475b805e0a0c1c6806287ab0f540064755992251d2376c6ed25c23dc2061c0c30eaa2d743b18aea8eab1d743ad875515d11be637c8993132e0efc4ca4a3394962c2c5194a61952a29641e28a608fb307343ec4a3f95da3f3c5ae874715d11d46058910d02ad1d363a68a3f15a91d363a683d1078a2b223a6cab1077e2ae228fca6b15860ee456d442d886210b431743d587aa369c0c08d5887ab060c0be8dfe87930f244c8851f13050f063b38f6b16ae1d3457343bb877649041ea8abb07822b3a18cd02d06322de43a8875515f90eee21983bb248140ee2b48d0e991f15a464750238de20eba51ac6c7031915e62bc818c80a71f9c8068052940f28d450346478932191a51bcefb01dd28d651a8747146d406e27d816f0ca940662c48b56a023024409d500f812e04ea7ffc04700be41dc7ff896392c60202802c6c71b5913be08984ee955719645554acd8d8e2b327ffc04713ea0d9407d82891e6d046e01c83490336046c9104ff59ffe3fd45cd4fff8132024c5c24ff5811a2f327d0c5511f42416a7f5d31113f91f9605387e49fcb300c5f5c83f20b5208e87084829033421c05b801a898f082c154833b0052208a261c4c7098620623f2cf2917d50896014833b044a1f94067465589321bfc95186549b674c0426e85070a8d19562b98655094d2dae6d98b6b1536025404d8cd694bb0c1452e4fe39fc602640498cca9fc7339c0468d5493971d344e54fe18d26374a7e3c09b02753ec66ff88931c891e6e014820b07420aa43cb80a70f353ebe01380251bc13e9ea3291fb2529206e199832d06da0d7c40d4f9d8206138a5fccbfb17f21a427cdc1c30f253e560cf800c9f23471423f4f739ee609bc6684f8f8e6216327c4c33d092d300e3e087e118053e0e011879685db43bc7f6918f19560bb454e82d29d2b09d474a4e3ba3b2069a06cc00d1c464f0473440d5842600e461593ff0492035406c80dd1c753df67be8d2704de346a7bec27704ea3a4a7b9c27713853dbe8768ab69d470dbc7c68ea29a4b00f46924f6985d62d927accce9030633b27aac0b105e604dc01e82c906920e8c9ff85b123c92d360b2816d16993d160b6816484af080c1038257063d3d0ea368a709e5f0d240cd922281cf039c12449a1a2a603ca071c6fd208102be05780e287470e8c8e293208c3b18744d04f2182424d6278cc4d7104a45b424b441d89ae080420e4f178d8e2d02788cbcd280e334a1d5ccdb17c2501a0aac18907560552787c01124ad092e1258c310829306e0b184fb1835214e26384c310a53c0e25c84dc9dc3017c66e4edd80be3482768c4310fb13b3e24d84991b5d1c1e02f8d1c8d2f0f1434b87069d971abc26d4ec58392322a68bd3871a2d3aee0c1946484bf097c2e14eb785ba322a750c1ab2105226e2dc889a99433bcc650889a8f371e6c24892929d2313ec3e891931d21) (q (ReplayFast.packedGroup 6 0x46402482711eba3d5c543908502b6067c7008e471dce003405382631d4e00dc1378c03104e213c2ac84c9090213b411242639eae38045438e47014e3d740cf800d210a3b9c1319185251109c608c83d7009204647a5928b001a0a7c69e8eef195232b44448eed232e4c542318e470dda0ecc1d0830509162b1a08cc0491b524ff402482711dde0e0469e81191dce36a475382b7195232b40fa83d105b62a24182864314ce3bb4231912487a316140d1845d0bba2c8436c4381809240f208ccda928023a9c15b86931c0204640908da91d4e0adc6548cad0702190c1828eed224a118c7ac43819b522a2416d845d0336511c7cf89b084e301246d493fd009236a4656808b1a7a098c416888d15b62dbc7764263995a447c56d8eec81a7444c88f40498c9a034c1388f5f01a609c4131928b00920f4469d83810bd2127c40943d181a609c40248e43076709dc24588988703003446c8d3a86b327e44ff83b914150d3e91b845d0b0a509475d427184e2098c02480d3069e003415e835917aa36b45ec8cd704ee161444f8d59022a0b5c4f58c6311e90d66069804904c609c41a7800d057a128c0458d41174a2e8c2c2889f19d600340be82d7131a062c5328cfc869f0d3c0458d41174a2e8c75d434f97aa36b45ec8eba8573217c44188d8852312ec7bd80f284e301241318271001a0af424593e484e300f4245827104ee286461884e3160909c61388349160a4c0425d80ff01e109c61168cd71a7633ac15f90b10aa61eba131c64d00920a2c7be80d304c6390c4f58e9905a5098e0248f7d05160ae416a89ea84673a9419d8dfe8093193402441f5a602137403492508233138c1b2834e809300c406980491eba3d5c5439085033e3d2c0068119020607d455b81331aae0ecc5a18ad30e0a40ca0fac5b3046e2c14514847305fe2b940fc81f518ae3ce2081d30109c62adc11781028233016c1198ab70266283408c42339eea04660068b430e0a3a946ff826f067628a41198abc80b74c0426e804b80d22ada024c0d300960124138869b00b6046459b8a890bfa0afc15e8b43052236b208cc0d300960124138869b00b62cdc13182d70b823aec56d831b1de1016e138805b054e2a2202dc0d300960124138869b00b62cdc08c8061258e2a0208cc0d300960124138869b00b60b5c59b826302320c6c56d8daa84c71afc35d839282330edc4a48b37053e01440e88263017a134c0cd8f2f06922b4406e8abd152e0e0497a844b0ff20464572426386362b6c79b405b80620d64093811f00b601847e58b371452020c4fa85cb04c62cea1acc05103a20c4c4a48b1f25a6139c55e8b2f0b121e143bb835915ca0f445a1469b8d3611cc36285b314622c7c5148f3d16820bfc272940c94630c4c4a48b1f1e66139c782469b845a16a48cd90a115050d664a48b1f157a2b9434d80c506b11b160308f77062509c678a8fdc8093012413845dd8b0a1c4c65a43939682172459d40498062138c07f836506ea0124559431392922d042748b1e84e30ae418940698cf24562025cfbb04e20e4c03485b31e7a00c40258b1487273eec11b82a714ed09c6018827086270b545444271808e4854041422d8946127c6d340d381a608b4245920326021934582422d8c9a034c7ae85c1045a4c041388c3b072620742c58e7d0ab22cba138c2712602011c7a58f5d006e177429d81ab001a10dc1898b3300c50c4e030831303c639d449345dd808e162c2b2831300c628c417f8ae717c60fdc648431380c225549c0839107ee38a42334271808e3d2c01b87f70bba402c0328fbf046e0dd4791422d808e17047a5829f1eba00dc55b9203045a09c47a781ab001a0c4c03180ff228239cc3624313846e38ba138c58b1cfa15645978271164d08b6023822d0356003421b831300c603fc599c66d15c90c4e7bb806106262b7c57a84e9124d08b6023858b0aca08b40318a3105fe2b9c1fb866d9c522cca116c06112aa4e041fb831281a72dac11680d32602135c3368d791ab219340898b05129211cc9638061166e2a065a085d7145119b63269301099e135c26a80310b82011c5e8808f1ba62c142398b370b5a39741c9881d200e26c45dd8081092e01bc0a693fe87270c6c740427189ba19e43458f6b0b69034e11680310b82011c1388dad17b219341c9866d054e428c018847f0b6220945408f6b1512443c11782372472006c031870901a6151a336cbd9006211fc2d48d871e5a09bc7ff8a9d1b550e4e6bc85650c9a35642628d6907260af4266800c872735e46ac811308fe3c6c8518a811ed62a244a4822f046e16fc51483930cd93c6e04082d51e2a2a2254ed1d7223d09c6326822d006211fc2d482bf0946011c2e08bd1011e3a0c1388e8120ee27d40408f1523362a2427a82d5153a374c849815b26a61c4c2a34271857e128c1388f1a9ed703fc271836502061b541178aa309d223d2540ca81163e08bc9b9422d845a4c047b585590b1642aa7b5c64d1ed508b62c580311fc208b42ac864d164e2cbc07f84dd09c6255433c836509d21b545ab4ecb846a414a4d4d3bd104e447a116c0470b16369c73e864d1d960afc2b28a9101fe138c25d89a9247a08b416d4fe18b163fc42ac902d057e023c7f0502d9ab219342648b269fe3162c73e8dff0c9a3b2c2b2811301fe2552025cf8d04b6) (ReplayFast.packedGroup 6 0x3b1c7ab8a871d3237bc71a87e5034d03fe024809d1d82365c9f6809d009206344108ec10ac2365c24e8c7f27ea0f440d390a11c6a05ac07f4821813a0124112cec702073b042ad8d97093a31fc9fa90a11c6a05b407fc0ff22f63b3207fcadb0a920b547ee8f15150a07b44c3409d809204dc04e8103044a03fc7ae81ab034e00dc6fa813b012e1ef417a8cf88f7b39cc71740ff844a040c0248a6b0b1603fa2f9ccf90326069a07fc13b0c9603fa112c09d006e040c0248e69044a37d47a78e3115ba37aa112c10300923afc73484f70aa2349c5ad8fdd10ca08922a8d1e916b6209a081c09d0092040c2a8849b1ebe3a6498a81a71eba38cc0ad93a68aa3012404e810309df13dc74c81a70e0a3d740ad855b0936299429341d58ac209f2081c10303aa349a20cc49f106507567af8f5d1eae3afc0ad81871bd6127c8ff8e3110b640341494103a10a3afc74c8a87034e02865858e30813b01240c681030142027420c8d750ad2126c32591b901fe20f4420858b106e20e4389940b1aca0fac69c8d55098213ba07fcb2f01fe3c544aa81d513b1106604e90110141027604e80a10936012420c8cd30a47192c3e444b38076313220cc09d0142040c024818d133e063422e849b026e3fd40468d290ac213dc29184b320ee478c8cb84191a623f8c8ff84c90d26215c4fe85f325fd106627b819b00763bec6268343288e03ac0dc8cf90146154420c9218813b01240c681030142226404e83d11b2902760508049031a040c44c805108ba07441db809d0f7a20841ab89a11aaa13243258ae526022b7a4d0d0b31e2a192c572489987a204dc44c89a1135f37b42b0849b0c96129c41f90a10f620acc66349a189ee011c24d89a10c964f2482d883f10b226c489289af277a37c24d8cbf5135f05fc82649a1808e0acc041869305ba2ba46ee489988ba126c09b90b3266a071c0e4889918f209ec8bd80ed1d91226627b845d216606e43258fa081db117485981c3266a011c0cd907705aa0a240418343250e100c38592e28143040c024818d01422dac7348d93008e00c407687130aca22646f581710226131471881971a7236cc4d889b5116e17dca4089af08e63efa076c0311cd2364c2518ebf02f2157c2c585fb1c6203b46f587c3822647fc3e191a891330fac8b98e3081db063c05889ad01fe4c0407640a18092040c0c680a111323afc4cfc6d909ae3e5a44ccd271b26128c6f940a18092364c081818d01420f4475f435185661a4a050c051031a11740e884a318e20edc05087bd10420d5c1a88deb02fe1a4c2649129058a3b0c56d8e9286a304840cd90b3288e3c54718816d133d040e024818d11320d440818b6b034e011c09d809105ea359441a8d5502262f1c5e584ca8bfb069c0b58501093649f2081c8990b0a0d440d385610562192c0814351913217f45b581a71b2639a40bb82b3008e159425185fb1c6220d46f5829702260d4241ac031112e3cb426b8191016226822fecd930bfa07fc5408e3083ff161441a818b038607fc9044a81894651040d341ff83fe080c2318f7e8bfb364c2fe81a694630094a1445fd894642842fe4899913228c48088d75034e365493c8a6590ae13dc24d90c49463069c75f822d1cd2263627b898d24f1226644c8a3110fb192c6ca887d034d28c60d3808d143234a402dc64b00b5286624d864b00b64284a208e32931b431442b48999b260acc0d38ebf045a1b7e0c184f70ab22c8c126c85710c23c7c3dc824d0905196631b92828bfb5104718405b8e0a060c02d442b85aa10ac20442258372327208ccb5d1f9a4f4a024c049023232a411285fd0bba3f1c36f81f5012636dc2c285610cb22cba36fc051012636dc1d586590b0a15846da8b2f0b72137427186df16a117f60248fc70092046411285fd07ae213e04d92b5027604f42b08659109e32dc56d8ca0909f13dc7ae815b256a3d2c0188feb046e011c031866d03ee4f2a2fec225023201241d9c0931b5e196427b905b107a20dc8368550844b046402483b30bba08921d9c5fd0232012432c83b3109e48ac32c8037013604ec74c813d0132350c6778fe51a3d0ece1d9884f9eae3f1a1d9c09b02764a2c98a83b3093202646778d01014e3a445f543b39e960a7c1d98d428ff333bc0898d108d8b04546eb45fd80920464112c0930132336a08cc049023208942fe90851f8d17f60248fc70232012411283d71f8e126c32985610d8a16a42fe8ede8d8b3d5c55b869b15b62a1c7ae815b0ac2194c24d84a7108a223441f8859107a2adc26090cd0bd24e449968e4e8d3719cc73345fd9f5a126c32993708bbb3d7c7e3448183322c2c682434f99fe4e9c699411980923f1c1128049023200c432982d50a922a2426e8f151f3a1a2c8ca8c8a8233012411284810126158424d8653237220f478f883f0fda0e042808483001213b461e8db91b6216141a7811889db2b6c8508bbe890313dc1c0c49b0ca609c69e791b884c7156c81d42258092194c24588cf16090466153810385ae2a4202dd05b2042191a024c0490232089473f810304c6016c01b8f5d1bea056c2fd8e4680b7162c73f8565006e32a4656805b165e190c776908321de4e747ff4263809208949b041039cfe4d84081807b001a0bd4a5341039cfe159401b858b008e43bc95a8103001a10dc7628ae0844b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c11289a5135d1d5e1d58e9900da03b4337442b88ba10aa3a5c093067110ae0d187130b0a3e643ac842a86731d2c1d58e9906722f646c9806d0cde36a40238adb054e020c0768d870bd20b746ac874f84de16b401490a7262652ba19cc06d067219a4638806d0cde0eac74c90a115b63b041598fdd1c6203b425181b9112637aa19cc06d067219a23a5c66900d90ce602383ab00da19bc22e833903461c4c36c85850106081c9638fc48dc343143d792c8885710ac16a878b0212103219ccfdd0372011c04182dd054a428419c8a830dc22b6c6568ca525be3062370d0a115063f740dc806b054a0ce4036866f075618d40768fb10dc21a4c70046e187b2466c85885ad1bc10eae03683ab0cd11b7e0b386de8c2f3adc30b46df98b614044cf4695a9321eba1d5c06d075619bc34a9085008e00c402e80512142020c7ee861f0372071c24b84f51926006c36f8adb0dc21d2c0d38f1118fe2fd4607849d058e21c23a5c3ab210a42847ee81b900da011c041861f092e13d456d86e101260e0656d838117c11b860068bd9195a31c45fd8c19057648ba36fcfdd038e41dc8f18585042a2bbc33f92511e1a114440e82068d2b1614090819d01421d621d5c06d0cd201b433786950756069c11286df143201b43378695075608940d3887d0dbf3afc6c9822d05621b7a1d5c06d0cde1a5416b8fdd1e2a42840fa83ab067e06d44c343ab80da19bc34a86350756003409e8093134a367a34acfdd008e020c7ae869522ea07ac0f68adb0da71aec7e243ab9fba3c5402391e321423dc483b806d0cde00c402e805102423d5c99a82d70dc2024c3698adb09da0eac5858bdc8da70b5c36946e19fba3c548f190a11ee241dc036866f008e00c43698adb195a32945858c188da70a24895839907160eec1e18ffb0ef6085479c865b8202006a2b6c7050ada245219cc4a3067115e6017827b00c515ce3d88bea8a8b44842848b10884b006c3458214878f123494e43c18e0a277460a41f5854e45e4594410388a21e2a050c77b255901b603680a118fe3b0404e8103210a365c24e81f522f62b6c76641f580621cfc5ed81f515563c5a081c09d00da02847608ec70ae6040c5438e991c6a406c09e40a1878200c404e873f078e2f6c84280a10cb601b4654805101261e5c36383ab16ee1c9c6da43c7813a028432d8a888783028403683c7109e0f021e3c3d70783028403683b28143027432b806d195a00c404e873f15022f6c363879715b62ddc3938eec80db00c404e873f152e01b48428a8725162af438e83c1034e1bf4050864f146a2dd2050c0a11d7d0f0654b806d210a027439f928b0e3a00c455e86510782159c36943c18ca2003437e86c716e901b621285790062027439f8a9717b6428c2a2864f008e1e5c2b393c9078201b437983190dc20902036c64f034629940d185670c9e126c018873f17b60144253883f1f5a1b1c0d089c916ae14e423f85a90c0250d40368f111b310f06327849b00621cfc0d387650dfa0c641e087190a7a14e437389a308fe0f1c2d493c68a8b1094018809d0e7e2a5c5ed8c710c921b1c3cb8adb16ee1c9c76144258e961bcc2a2809d0ca215e4018873f152e2f6c023879727920c643b2856103461b84212474b8a8a126c4e5809c8a8b0274328857900621cfc54b8bdb0a8a1bcc37e800d03461d5c21280470f2e0c64370c1f3010115162a2809d0ca215e4018873f152e2f6c3a787970dc22f648028adb16ee1c9c6d546e18e7e1e5c0188bdb151a194415f86e10a7211fc2d48601110221443638aa30ed20fe411b82ff0e951b863708a908e9f027454b857900621cfc5ed8545151a155c3cb83d307f20a9c3a74a8d83461944532cdb316851e5e35e8adb0f2d151654b8031013a1cfc5ed86510a8a2fbc5324545813a003421c873f1519109639f85450186109412047578de61cfc2ab87570ebe1d142a28af5084a2dda369c6c7203115e604e86d30e7e2a5c559864f00622af42bc8589146a2d5a559c09d0e7e2a5c36980311b263afc37d86490d8e2acc55e8b7513921c7420082b315452ace0b6817f030638c46f58f2100191b4e54b8031013a1cfc3698ab30de62af404e873f0ca2159c2c48a4b04821af456d4ab3813a1b4c24d89cb8ca250f441f8fad275d1b4e04e8a970da61bec652831b15b63ba2369cab3013a194439f8ac70d3a0a9c0238fc30b122a4493f840113961b4c7688796958f194439f8fc30b122d6255ecf3f11223d247999254956702743288a970e7e1c7400686fd08722a365468af6922b126c48a84912546129a54bc09d0c922a060188a8101392a260188a818e7e2f6c0fa8f1694d70b545514a6589ba3c5a4fec26f0f891b861fc83d28da71cfc369927f0dc20f4a4ecd0c510f64eba4d8c56d099213ec0b489fc88971154225837a93430624101499f87424a7244dc64311352556053921a913315840de4841a23e20b44468b6e904305fc3c6c4c922510ade01382b700e103fe2dc8b3a813b0274024818d1d8203fc4108e6d0f1a00dc2b48df51e9e38d42628dee8f1b3b044108e6d0f1a025c695478d904239b476380371d82126403a8f4b02b6011c2c585fb22f638d476681931fba3fb434a87d905a6051c31489950f1920867af8ec11d8e208401b8d2b00ea09b67ab81871bde09b471a48219d82) (ReplayFast.packedGroup 6 0x1f762528d450fba3d2c7ae82cd02b6350c24d80430fc74c541a747dd9a8a4a5c66c47499216249c1dc8916827f0ab4158813e844b0b1c5184097800e08943f187dd0e92381c020809722963d2c09d8ead059a4c5409e879b1c991f8e3a487e28fcb207433f90ca8fc71f8c04b931502751f8e8a58f4b059a3d740ad87e3260e389a3f1c49b260e4e9c09f47dd9eae403a356c5bd220e219a10cc35509aa1ab2064c33b0416029c1d091eb0fde40343f1821901911d267af900e893309d424c4743804600846f24225811a0892377caa50e861d245544523822a3832112c225000e04dc37784a511523f54007848b1e2a148c23d8be10ac21bd458045238936148a3e4d1e305d64244319865f19e91e5619d88e88ed3135c285819107d644fa377cdaf114a148a32acf0b0fd652a2112c007011a0892323cbd30d9d08961128db50c961fa46da4225844a19543234659a65a21ea32ac03d094a122c82c847b25364c048974647894a122c7e08ddf1b16357431dc11503cd13be5f991e8844b02346d884ef114a36bc11285e30542152c418457386320662277c6411b6112660538167067638fa136c0052049001e003826d1a5617a402287dc84db001c24c8097027613bc1368f5c893302346cb84990a2b01143e4433982c613ec1588338809700dc03a9077256a120400d80bb0202012a1a5d0ad0695124e8fe8f4a890308545778f6e87671a948094381822e39b21adc17b02de145a15dc117022a373a12dc01f0cb1087e5c1901482a70c640c6405b897613842868152808b129431a864f0139001e24c84a5026e0ecc0038f4b059a029402280430276016c10f8fd5009a3d2c166803700ea22a4351857502b6452c28984a509ee096c0e789c70c6a197c38e83611fd6163c98c874c843f1264252804300b622a401b8075028e125c2f08fd5007e1264661405b9e960b34052898d1a91011601b807502b63d2c16680a52296144c7ab931500b622a47ea81eb03da00fc27b84ed008a213c2ad86550901016e98a8f4b059a029414f914b09320e0431d8794800f04dc003805b0276024466d85e909324bfc41e80910ed24df202dc2eb010a070c02d835b08b20bac04281c309ee06e47ea803f043e0b2415d831f0bc218d43ee421f893214540b6821f218a17a43d7849325921f54857421f8932347c013820b055601c410f857286b733342ad880c80b70bac04281c320ee0f7402d855b0a260bac04281c3169a13dc24c884309ee478c7ea804d175a191ca388d6680b70f7402d8513169a13dc24c82d9259a156c32f8647161617a41ad8d188c8f04f432a8d4a80b733ec02d8d0087bb33546668b0b19b5001e25280070437010c56540078dde001c42888991a92340c0b684fb08b212641ee8edd218a17a415987af10ae20ec5ff8cc70c8e0e7c67886f304350f760b684fb0932009c1ee451599ee145468041bd804e0b1481240078932070c42881bd09ee352415985e9198600240008007218106f60e184590312080c2ab81bc8ddf21f44d1888b09321e543f282b30c7718ec377905a8f2b1e546a4488b8932337466a8ccd02de13ec4459111000e209c7ef487d8a26214443e82b30e022de44cf8d37238233a49478ece8e03070c85c87011f35268e44c8d36933f1c146238cf109ee156c612487d91323522428c89919b906960b684fb0349213e6808d1f027a2dfc67748438c962ab2406c4fb19b612643b48aac870312641c08d488fcb340427d851319b604f46808b4d034b17ac15783a103491ace2d686b28f2f1f9467747959616340a3b4c64b19b51bbe41f8fad107a4eb49538d00870304f468083811a3d0d6e01382c510860d6a1d9c8990765048637781208d8b045c362476588060e341034759875e1bbc62847579dae4d9a369c1330be119b637d8e5a885b17ac8db90a684b70bac6fc88a91faa211c02681cf138e10c421683210c6217bc2f6825b01f90ece80783b30cda13dc24c87368cdb0234336914b1b6919b6336808d00821b4a3a5cc950fbd1b4e7298eb11b6a3a647ab813d0f36382a336c08d262a36d21d9c137011a0ecc32589a4808b41dc32f8d67008a1e421d9c8a903863f5402691e30766452c6b68be1207251c42ad82c91ace04f480d8db6876722a40e181b9076635b427d855b24f50ece45485131e963a647ab8f5d027a1a8c27688a903d607b40ad81c31faa00fc2ad84f70caa1d341d993971acd13b63718bc11eea2ada1d9ceb31c1a3e0c72a40138026314a19cc33916b90eae9b38ed722710e0627d85eb101a219a19cc3a10f290aee81c82eb2469089636d919f266107561d38efa82431bc424b40ed808e387c336806281430aec15e8da880db0284036866f07563a6433486d308550286050812106720eac74c806d0c6a03b46ca8d55136242846b240ed87563a64090833900da19a40768adb09da0e0427d8bdc81db0eac74c812106720ecc07681d51b1103b619c83ab1d3222940368635076613dc9e7905a814301b4334866f0756028403686690cde0eac74c80ec824301b4334806d075619bc11286d30e960ce431a812121422b6c63c8bf51362303a090c06d075619bc11280a1991e005479083490336048422e8adb0106028433e92e48da711743898585008e2b6c3698082844b0ce4036866f07563a6431a842b0e96)) (q (ReplayFast.packedGroup 6 0x2c060038fae81b3001c06c4af9800e401257bc007206d2ba60038bf895bf001c8144add800e31f22cac0070b29266e003899a95b7001c5b64ad3800e2d9a568c00726a52b2e003934c958f001c9974abd800e40d2559c007182d2ab60038c129557001c5d14aa9800e3bb2552c00717492a5e0038c18951b001c6564a89800e3292006c00700192a1e0038bd49507001c6d54a81800e2f5a532c0071b5128d60038e809463001c66b4a19800e35e24eec0071ad1272e0038dac9393001c65949c7800e32c24d8c0071875027e003809e935f001c69e49a5800e3a9a4d1c0071ddd267e0038e7e931b001c7004975800e3b0248bc0071d8524560038ebe918b001c63748a7800e31aa452c00718e122660038da69117001c773487d800e3baa433c0071c0521460038dfe909f001c6754845800e3562421c0071c0920fe0038bfa907b001c6e94831800e37aa40cc0071a7d20460038ee8901b001c77847e9800e39a23f2c0071d051f8e0038e7c8fbb001c6e147c9800e391a3dec0071c911eae0038e248f2f001c7224653800e392a327c00719f9192e0038e308c83001c69d4617800e3502308c0071a1917760038d268aff001c749457b800e3aaa2bcc0071a3515d60038e5c8adb001c752451b800e378227ec0071b0d132e0038ea88987001c6c944a7800e2f62252c63f2239126e69a8b5e8903198c7f3441d800e3d5c6d3435d8d8e0d7201ad0851fb600d468f435d84ea16b402b87ab0bbd032601080c884fb001c0368e6884af11948d6942504ad094e0128b12827727540cc40cf84a60d7204dd1ef04a9024626484fc808b0cec27d80a7019d001e13e857f083a0114252800704fa01b430880910276026c63f8d9705da420c7ee84f71bde056c0dc93a5118a413220ec045094a001c13e806d0c22107404d8d970f7a3b1a025c04b03611076252800704fa01b409d434f8986229a022c27d0afe011204cc1a908390116252800704fa01b409d809b013209f4022409981321294003827d00da18440488f4b1eba0a7c0ad834f256a069c2408047044e463c2b68c7918ee31cc17685791bda0434265448184fa0d3c00384a500da1844739434f9e9609f4003809100620d3c0238fdd20ee124c1698d6309024354025434f9c5e001a04cc4a5000e09f4036813b0af6126c0488bcd008e129c41f883d20ee27d40408837013206e46c185e9232613d41a793a50a350d3e252800704fa01b409d857b0c22024401890a3092e17bc2f69007177649442d488191e2a0d3c54a829f248e08c44ba451b8a36001a2b0d1a317310d3e24d90e2812309f42bf834f094a001c13e806d0ac202442ba807b26ae36621a7c4a504fa001c334806d0276026c74f834e8aff1294003806d202115d6252800704fa01b4048813b0ac2026c3448d988ac3001c252827d00da04ec32085b90bd6447ca67882d0372223430b434f894a001c036834e8ab744641aa84d524a114560d58f5c869f027439f857f15f109f602f80068123001c252805f00da04ec048827d01363b2213ec091094a001c02f806d0276026c763849b0af64cc4422888d28ba425a048c899094a001c02f806d0276026c766864b1132001c02f84a500da04ec04d8ecd04fa069c38280911b323d740ad8f4b053e15d448a427d9132001c02f84a500da04ec04d80911b323b342ba92b504fa3a5a04cc27d1b2d024e39f809c800f001c0498099000e026c09d834f0ab6336484a8ccd0a02158428a455b89ee156c28ac515000e194c24d8aac869f158428a8007013604ec74c8f5d030e056c2ee809909360d3c0038f5d0a2a194c0ad849b09ee3fac2d4919a8bfb0e840b38bfe8ad30e845ff456782663e1426d43f987f20b5a28ac099000e026c09d809319b64c546808e99027a17746a18f570f2d127617983d688574b0c4b1435b85e6152416a8277051627aa19cc117022a3762193c15f02c9026604c800683ab07543c9421d843a34cc687816119fd08761ad821d1a1509c60b5816484c74cec66681671995086e2f490c51dc9025e17391e0811b17a419c4007894a04dc0038097011a34a45cd82711a4a023404b80071a52098c138807b1ebe00dc252821a84e3025c003808d1a521a24131c097011a001c6948b9b094a04dc1318d25012e02340038d29094a2dac695909519f2334c2fe842b031a159c2808045093a2ab2131c097011a34b404b808d252e334a046c08d006e098c0468097000e3b1c24d827118be3d7495a931502b6069c9d38e3284e3025c003808d07ae317a131cfdb201d086e334809d0e7e2f6c69a859108da0f4a046c097011a365c24d8514812f025c00384a5026e098c10d82711022452c7ae87e51c2d09c67af813b006e37dc25280a51bea010c17a8d028437001c04b8263094a04dc10d8271027602445c28cdb0ad209f46928cd0853314047a94271894a22a47ea8f690372003c027909b091611f423d8f8d09aa133c3e49007170a2eb45c48b8d093a481a10dc4a50436025c00382711a92001c04b8271252e336a138c263094a126c1938cdd0bd20acc14c8271213633c214cc5e909364cfc5b281ff073e0b746a682990c9e4c7ca1e42719a062c3c66342638fba350c24d827122963d2c7ae8d1d059a056c3f1826304f909c66a1849b19b2024468788a9038633fc325850104e1) (q (ReplayFast.packedGroup 6 0x3415e852b812a206215ec095135e0af4295400794ca2a0c003852b8bc618f419b4471801a286451a899f1382127c382919127ae145a160c2c10f8d0b8651a8ca3133d046e250800d0236245c2f582af1e26330a08dc00d011e226c51a4045808a046c1708e991131046e022811b056e11c40368e99146111c674c85af15050ade74c8a6482370114036811b056e26bc2ee884f057e1a4a15bc4a1011614ac48b411b80da00ec15b811b0e862a94555878f00da1d0c2ee819b1e8a11c23a1cd19056e046c01d808b034222943a1878f83864d640588793074e048c7a14743811625d4159801f0e86192a238c0490cd2027439f856f0b1226ea15bc4a100da1e3c2bc85dd103211c42508f45056d1e3e68c801f0942022c2bf8975058a178c3a1864b217213d440a4743894213ec0b68cb3204914ae410883088e342e427a8a52856f0adc3db82c18fe63b6a022c06d008a0b04408891511121902170c91500da32d2160c00d05820b845418aa9262a0f0658587bc85c30034160806d05c20f04261883112ea4c5426485e30c9613ec3c743c1801a0f0424f87051946220442e84711462213c98a84c9030214aa238c00d1946220442e887f201a21ec3f582bd08e24c54639884488e311c43ee84c91796002c7934471826a0a4c58843c1931a299498a89550f910b860068f5714ca2a1c25384c30bc618f417089dd217213d48a284c10ab20f02170cf5709860034651847110f50b060368d1b001a0b046288975003e4a0c31a863901390b06006806d011626bc651863d10f64a0c3f582e0808b0034036897d05822ccc580881909962a0c55488670e864c5424f8705030201143de4b3387ae2262580c00d1602130c2bf8c51106225d498a80230302127c38280450c952c0603683d7001a299427e8a31108a328c08a84c910fe403459942c180da335c58084cb0582219a580c06b07aa2c046c2800d094201c43db88831a4e328c2bf82c11061349e4c682c1134925f60068d271eae299427e8a831132130c4be8ca29a4f00340368d851a3601b466b806d1a4e26bc2bc85dd0c7a009c9414d278942060c00f80710f6e220c0458975250604e431a809c9a37206468cc08b122d3436260912899fb0b7c250921b00062c4a675cbff105e47a266bc915196b022c3204cb3a43a1eba498c93100e132c62d68d22995b16b46c74c6f98de193a10dc2ad043532962f491988a3717a48e6423d8a3608f44274145828a496c3a6409b816200b404d4ca18c92027204dc18f26b2026a4e1cf7313850c760b9831c993b37d428b4c8d991a29d264ac4a3198d324e3b08ea319e9039e7ad80e6991f0cec55f4b7f9ec23ccc55b475d9d322dfc00644b998aa12e42708eff06ca0dc43ae4c6f98de1eaa63ed14b122931de014804589920112639c4c91f2931c631a8651013931ae24f8c6a98df1e5c635c7050479318e37e870510f9317e33c943698af1c1416388af1f921ed4248885d1645314e8518dbb0d21314603685dc989b217c44193ae956b192455a4c478bd2330a61ec5ad04ea0ab478e4c3ba02e3e8a616c6c70cae177a614c19b23d9309e25a90ce984b022c7354c198cba3602132c265104d305e68a81151bb5305637d8d808bff1bec32485fe914700ec26b88a2982719245574c0f9c32125a604d0ed0acd300e326902697f7193432b8d4a83eb0bcc0fa900297b315f42b88d46969f0bcc21b870502f626144c88b4f13110e8e2558bd909590166058803b07460d249ac85b1042601641244bf9805a04941cc8062883f19344d143e787ce107a3a7c2a70e9d17d628584970bda2ddc2fa9006852b2aa4265800d052a1ef2128c5ad055a09425fac113022e332a5f9cbdb0afa1b1c4ab435d8c920d725f7c5e916d92fae04687bc97c717bc2f68f9097c3008c0108d5297bb274c55b4bd98cba1632369d0ed0da513c6241882b109213c25ebc15f02e236fa5eac16302f227725e9c513094208b45324bc79e1232e256dc17115b51b9e88c83550d5e2ada15cc2b901211a960cf920e80271b9c38b86a70d4a004a368c60b0da119162648bc6809318d43228048979706045dd4bc7893e328c3828e70819b3a6400640a98152033211ec5ad004609d411e46b1a7361ac2076c3f701d90f0624f83c08ecb11543b24bbf807a355a5ddc021235d2e960c08c288123127c04841a5894206923fcc6c50ff12e8e0b58c0891233cfc448404985e601220fac2f303e92e6624a914e96cf19ec5b34ac386c62b0a5c4c50d24cd0ca63f58328952b3f2c54a4231865a08c25bbc4d51775035633f80d496eb00f46134b6d893e4d9206ec4b701b9089e1b6822696cf19cc33c867509b248e25aecf611e6648a2309c613109d2d6e1a8884e84af161c331825682ab143c0aa478f893e1c140c091890a510f6e3c783db0f212d4690e8856969b388402b4b43905621248d4452ba8de193a160c00d05821a4a292c52b091a1492599c3d5185a0032448c8911ec203ba112c4a3044922be1639024832b065400688af06aa1aa43579362965f045c089884e8f2b044c3ca40f981f204c2593d07b16430c641dd8198963f1604a41435d80460d7258acfcf2405028605091e89623316c3ee40a1905e1eb44374007800e0282116c0070459264e00389928467001c11943d5800e0f52582c0071ef9) (ReplayFast.packedGroup 6 0x48e471782db0ab606b44c946578e7e017c21642e3943217ec4ee40d9a31e00c402f865701b21cfc3378bdb00be01b439f846d05c61c2667a83d285c7017c036873f0b21036632b805f00da03647ee84e3039e2e241718047106a142c74d805f001a494404e87870ef61d6416b85470776050c8a9855a85c7011c41a850b1d3600c492885a90b82017c52185430e121c3c0ad8143013a0b8c31a869115d22a3484984a681b33f7402f818d0cde01b432b80d908da268c3268f1515c9195e7ee86571d42017c03689bb1396063404787e493771c4c69c81ce8caf017c4be86c700623a8439f8bdb0cae017c3379251165627040188bdb00be19bc75085a90b8201b44d8827d054a2a8c4cf89bb11fe08fc2f4883d1582031c7dc49c180be1cfc337806d0afa16445ab465780be1cfc3378af90986195c78a8b4093771524535497d8cae19244ba415f82be2864037883c82bf057c4ee815d1089057e037815f0fb925b602f84c30c9609f40af805f0c9617ec13e48ff81320b5244dc64d13f90eae26483aa911f0efc1e288fe906f182c00342238bd2082c11146958d2a08923e2c0430f791ade02188668c83109c0424553802a003c075419f833e26ba20dc5790bba2c143e2419f883619040cf8b5b1461067e24f884f09ee3d742a9800d033e064c30890d9158d154e639849f0a4f154c42b441b8c82001c2ac89af093e13dc8c988651dc606e4862887b1152177463893710b524c121a7c49f00e2127c2ac84f70f5e1ed441b92ff10ba3b8c2a785e50bce43344ea852708360d3c35b4887989a1492136c7d70faa1fcc3da826d23d51e4e4b6874112d51d763c9875d110e245463c8eb8910f017c3aec7931a5219043ae8d431586182c2e285b9190a351c363887f16a62d747998d1d0b5a2d2243fc5631a8d1d763c98d290c82233c6a18ac30c1617142dc86370eba44ba07cc00f002e00fc026844f15c6078427889470d8603e41cb94a0841f2b0c8f990710396163413f820e8f271e4c18d8d4290432df424147938c161e4c00347ff89522c223c9c04713ea3fb43058eb905e631a23c7c5651e2a2cb43aec4a916751d5e152888f16dd1d0e15392468ce3178c31b82a08c7b02ac423452b9cda02ac6eb44878de61c143c8845b19a911c639883de885b19a404e43c18bc618dc5de434b89460acc652415580da2062054c027058a16b45e38070800f001c179805f0152204432081550086010498a8c7d0f2e15b47ab88510f3603320aac05f0c822a2440882f3026e226400f80430782070c0ea88511116128c2f182b323d22054413882f09ea1ec43f687ad044a4b24216886f001a056c2b6826902aa2ae4164803d01720d2a0eac1c316e21c040c2845903aa07f21e0c79700be190444c888b0946178c0d243a78a0233aa0d2c501102902a600381a501524c5410686b5001a2fbc135c043155102a600381a5074e02a40e888468153001c0d283a700be083474c914b1e960034569829f0782127c382826b0c9e1ef45568ab30fba1eac08a84c900820cec054426b89f609ac26480a71e5214a2135c26b10cd0f064d787c9131a2694020875c874f4644085800d1eae08342b880430c7906960d2800686a3017c6108818834b0694160c20d05820224170c04315050b0602f8043103108360218a34834b017c0d28bd305820b84106882106a22aa2170cb5b135d0836433820d131905b60bf816d0fb90a1608a8b4323d1094e42782530c9d0696179813700be2f4c0d28459050a070c3c983a716e24b544e38a8d041a2a92142cbd300be0a14160ca6515060834518428580be0a1440c8df315510a1627b9269135e3d142f182b30ab2444433886e1104e21943fa80050002121c142854e834b1c040068bd3034a299458589dc834b003402f82c11032069432742c1a4d20f045544091855e0aa427e4007800e204448a831b111501263f18915011e2262022c5b9145d001e022804912ea001c04888308237029c85d40918fd205d4264849f122e178c8de400792ea245c00380910c96464424f87e90bc622940d084c3153605e402c857f25fe0b1401391f6812332ac27d849f122e2a6c02393bd110e52fa024c045000e0b0402480910326420a048c045012211c402282e10122046c5e985e3011e211426481752379012600382c1012215c429590831e96100433480490b16292c04e452b812211c4170809102362f4c2b8808f108a277426484fb16a24d9a160c00716d6386c170852b0e86127c2b882c11032219c3ab87bc8583001c170852b0e860a9c0958b2f16d615c43c782cf012a213c327857909920b043ff475789921d5c149478f8b1623c2295c00716d614ac70d85168a570b8451a899f107a127c0b4878c85c3001c0488cab05c211c60478a8285c3001c0488cab0636046a15ec08f09f9046e0478a64812328d418d899e800f001c4ba800d0fd215c408d88310122215c48b85e3093e4bfa08dc11b000e130c3f48571001a25d43f4808d2322192a003c11b001a001c15e8571086e0b84238802b0f1d11c6006852b0e8615c4651888110ba024404a884e85c32994541884519463f3404842bd933e0b8441e8881099221747ca40078236003401d84710ae210dc00382bd0f1f420c7a5866901da162c0248ae68e8702544d7463d97d62aa215ec11b08e2)))) (q (q (ReplayFast.packedGroup 6 0x18601680ed01b600340e88061016e211427e8a6500be130c023808305ba030e2f4874e816f00c42e08049210638bc0c9869b1ffd018606d800d256a03b42e0802d009221142538a650aca018426784d5200e3e8c26289dc80c317a442281d1113208b405b8059a37647fa016c0ed0092011c06d800d03a200b47e580611956135c2538899020e0164061410780c203b406d800d03a232ac02484d7113215c4269810700be0b542c59182820f017c655812481370a94159897480c301ac0768047005a3f2c02f80db001a07445e8808f020e167c83b89f522fa018404d896c820f03b402484d7000d03b60cf81d1135e03b406d800d242228c4159856522e6193c0cb83eb109e2cbc0958171116e22b413983ef1b6503b60e88b6b01b6003428a819e81b7036c5528aab033e041c2bc8d2506a2036c40c89af0636177206dc1070092036c111935101da05dc851808f099e135c0e88845094e05cc0ca90071f460b8a0caca6506362a0a0bbc0ed00be130c0bb88a526a201242608975058e135c4188025022608943db87b30fe6403406591390146002c32585e923d6304c1cf91c3103a10b2076c1d126a239ca06dc10701da036c02f857f032a0af206dc0ed008e012412090831e96036c0708eca8483012426082310482095444c8a6517a61c143268571110d0956047824184620124260805f122a25d438285710a4a217c44188d90c6a3282076c107044609541db81d101da08c40db805f076e0b5c023805f076e27d44ca8e150eb226144c883bf130503b60179351008e017c02483b703a2420c0d88f4b01da001c099869b0b163fb43ec8a0d075e089c8b2875b0481095602f829f1e960abc15184c28447017c2bf83b7011e45d427e4107876e074410b8107033e012402f8047044604cc6038a0d05a627d47a583af046206dc1e44223842e001c0e885c100be0edc0ca82db0062011c83b808113ea4ecc00d82150cfe1a147fd917d075e0954895838b0775065602f8492820f07440ca804900be041c7a78e9b210600ac29d853f00ee03b41db82170092301c11182418aca1d32111c3ad2596322a083c04909ae017c08383b7042e012460382d104be088c1db81d1131a09044ba422382ee088a12fc107076e074442284c304830cec3ca84370eaa2952111c027115e1edc44187e70fe616b42518027044506564d782c3041617a40ca864f15ee058414d87ef0fe640343db81bd14623d3c597886d109d065684d850b135e0b0c10b83b703a22cbc095884f032a05cc19d802914620b6496488e90f6e4b441aa8c070fe60f4c33c926b180908c60bb817b1131041e15582b50985037e0448a64815f45740df856b0fb5024e0448844810f51a48e140638cbe0bac7ea808522c601340e68a9e809717a446c84fb12f1012602f806d008e00c4057804b0092420c55b8f4b1fba4ad411782370036018c0a180df0361012601880490b5211fa024c0af00be01b4024805f020e024c4ba82b3010e25b2049c10700be01b4049808f133d024e08380930c6a2f4c02f806d054e021c047851709f63292083c05f00da2864092808701872f5417140878096041c04982cf00be19bc04380af0b8200c403680470fb2451413d858b09c62e2411880c30eda18843b587311532146496c86b0818745145c4823104f6030c78780f525a60b5c1fe83f10f1508c62d9900881872e2413d91450062006c9ff825f04220dec06186cd2011030e52d93ff215a2a5454c834705ae3f4c35840938186017c049412589860a9c53240c3820e012c057805f00da164c04e807312fa2d2c2d98f3313e6324c06182410bde353a083c0af000d02de56d81751089012e05780071fba021c023804b0fb2041a025c05f015e01b40438fdd000e012c2a482d50b8200c4023907713ea02dc1188289059e0dec09283d391de2a2c2748a7c859f017c0368bd085131aec5fc837a8463057c0d789868097011c02f90830926358c0254107800e182c02f806d0b16138c0e78d6305aa1524083822d00be01b41188575057a15fa118c5e900be08c444d8915114e09f446284c302f20d3a118c001004e330c44c4107933e159454240d9804e226a05bc4bb084a1382043c047010e017c1b28375051200c407d8062810f02bc003837906ea0dc41b280af0b8200c402f806d08fe3e342d9858b0daa021c24a91451e0602dc39f809d01b232443be87710c66041c11883f7045e0b3c4bf90d507a508c602f806d192200c423f80af0b1617048778231035e0fcc91e423186f20dd41b8805f00da102c4bf823107a7057c4b941078de24b8a06cc03108fe17042d980af00be01b42c583650daa021c24a80b701b23f147f640d98b820de48a28495006211fc1b880470dc6385460783b5097a006c8a9822f247a100c87781ae816f017c3378c92810f0de41b8836500be01b40238497200e02dc25f8107010e187c314809d0e7e11bc1e940af81b202bc02f803117b619bc1b2805f00da0dc4237809d0b221c22057c6570e7e03641bc803124a2170402f806d008e02bc3898d39013a3ffc1bc837506e20d9485185b1104a125c30f85ef200e021c05b9309152902be06c836524a2011c2ad80af2479156e06c83710cae1d6439f805f1fda156c30f809c8ab7017c06c836500da0dc423383790b82125c7d185090a0e) (ReplayFast.packedGroup 6 0x16e45b0911f05ba209c416882b010a020c40b888d10d206e40278615053a17142a58d150b022cb204cc0031a26344430888cf0c6e16e45b0911f05ba20ac7a58f5d010a020c43481b9009e0a742e28d15167612a43318b2d1a12156417b82f91a1e289c57181ab17062c62001c1db0c2209b47d985571412343c001919119c6344404c8d090c9a0ae470d8d0a83b734541368003006e37d45bf88cf1a1e16342b781da84db333c001826d1f4617b42f78d11094602646848b9517221da467180251136341c4678c5284db343c13682dd1a22128c138803f081509c627b80991a12344425182a7000617a485f83d9041242c41f5426da0ee02646848d110c9a128c15380030bd2020c007801709ee4bfc4ec8ca50f5e1c142d485ad2162342c6838ce32642039c9ac40999a2217a41758083007e0264687849f198502661758611010a2b0c330800314123e8c987804b8bda170a001c6110006012c04c8d090cc20bac0418085009a073c7b382e8813334440258ccf0946000c06c8d068097000c02586890096000c68386110066338c0148517014e082c68882ad24223f54685803f074224ca025c611000600cc687804b108e3422025cd11093e000c68386110066338c014889a806732ac01980ab05a601da00cd163010602142cd83948007145c68885e90c2202646858221084a333c25182710006345400c864d1a120bac0419285007e330c68740198c22197468583a11a220ac40258a631a1e4a1416b400387420ac413685e90dfa19247e483f300060062212c611007a342c1d08d110562452c1c38d0902b619340258d0f141234542368bdb08722b3204cd2b5199e026437b92b5199e10946878d110566182c5c78b93069d109668884a30002102e6878c471a21026628b80991a224ad466784a30bd24cb204ccd11256a333c1598b9517221ebc64a809919c50fce15985e91f023f2443d80050fd646dc76a43eb966a338a004c75700123f621e4c3c91a21034e25080d2879313dc25189a8875f44542a743ad85ae40c2036c05f00d90e7e044800a872b1984190435184ee06321a3c3a100950b8e010811516990b6e2b18a3e82533fa45ae803d119e478c67a907702524e6c8cb86bf17da158c51c82cf8d8e12a45984129851e04a4175866115750abe239804d002e00f402880bd055e4a04097839704910abe05e8473007a3fa48f1907700a20abc2548661059e12d416d8207040a14d40a381330a210b6e00b8b9f08d20a3c81883f122790abe05e8473002e3fa45ae803d23c633d483b8051095e476c87681330d36170c31882eb249a0abc18c8b9f27aa0a3c12442af9fd20abc0c642cf88e6130400b803d1fd212bc02e86611fe606e40e182cf05b6056c1038b9f232e2fb42b1894085b7029c5dd87bf1e164532167cd65055f00fc08a802104ee325a0e4cbf30319032e15783b703923d7c06541c9a12a04dc86881c8855f42548ed8583026e0a7c8688549059e365c5e682af0e850b3e14f90d10a9242548ed8583026e0acc8bc8c7f055f068c151919723c611543b28341076a1c3420641c98b0607247d991e319ea06348ed82cf179a0abc63f42cfa3c6068c8cb84550eca0b1c85b83a8855f476c31a81a30b06469415742a38346160c3338bc51296117428482c709e507260d1858323b60b3c0e482a30a120ed43338bc524850a8e8ed894b0ccd032e09b90950546032c0d342cf973a0214936820281970b5414f80ca858f068c3c182071e7e4b1c36c40cb8346160c8ed90a301963cf43c182068197160c8d281a323b618d40658cd3179a47a444f882b1aaa212408a8bc9031a1c4c4a58fe908ba1e2c28482108197233c06582af894617a48e784d7055e0ad62518cf919ce1404012806f0dc10abe25191e9034a209c6df87b11929032e63f8e351a56227c00f91e91bde209c03780a7022a1f0406589ad09ca26ca151c58323b618d484a805f250a4b3c561830b062e34d40418085001e00fc0e48bdb05460abc1648fd7021a0ad415e8483105621245e48d4b1d66079c77c42bd8de63e049ca887a856b068c2c193030a8a4fc2157c2d90332428c2b18b25147d0a8e02f82ab05460b240cc8cd50782368a151c05f05560b641518fd6855735b466d8db7236236d2151c10d0392017c09b82a317d23b846c68efb17c230f2151c2a319be079c6c742a38b722f9c7ef429b97da0f045c2428982260cec3a489070b8e2422139cdcf1cde342431d8e5884bf173c2ec8af284ab2bd42e88af08483464426d4225885e33d2111c42b010508468e9873d085e02120cac19500aa1e4c4b74195949229143a08a4682ef28cc1ca8a0682bf10fc02681cf1741041e3ae8d4481db2e0c83140db91ce238430788e2816f28443a28a0e814702ac35a8846810f1b8c3c586eb1b41018604a800a805b084421f400b81da00b4030800b011e01ac4b6805f106205c40128975114e229446285c10c16012461d891501360d3a005c061011e03b400380b701b6017c030802d122e20c4089817100be25d401280490982026c81287b70f661fcc80680cb0146002c04340db81da017c030806b005a012426081d102be036c3258831014e044c012917681b7023c03040b780c203b406d800d000e065c047806b12d9018607680db001a01840038ea100c203b402f81950985)) (q (ReplayFast.packedGroup 6 0xcec0d580030902352c5bf86c70dfe2b120d5c33b03a215c40898ba5025624143e3890109521f9c263890a827700d409d819f1e960a7c0d58107093e08748a580ab059a029438282890006151417a85e307c90bd63598d20851304ec0d58107006a067c7a5821d059a029438280ab2296127c14f803700ea056c98a84f7051234846818c7719e10a262f186370c0a487443d421d827606ac083849f006e01d40ad80351a5a08740018f570f1a339a10ec035035634b42f1813b020e3d2c14f803700ea087467c819307ca029210ec13b0356041c01a855f1a5a178c24f8135208a215c93c80a519560fca0d5c13b033e3d2c14f8035035618d4330865d1a52063424f85e90df637a20d5c13b033e41dc7a5803700ea00d409b84ad095e06ac239821d229602ac16688a91faa1b9c876869b014a06e435181ed007e01342c685c3000604ac22785450512111c68e421d8356130409d803700ea056c01a8d29093e17a48de41ab8276067c2578f4b006e01d401a813708fe06ac5cd905f0bd2087400191971fd20f5c0fc81f716fe08fc1ce421d806a04ec694803700ea056c5b685fb0be506ae09d819f20ee00dc23f8f8d095e3d2c03a8035229602ac16682eb11521b9c27680a50c624c3c3518f1503da1dcc001812b0a8a044c4a68705111e1c1c19d88fc827700d409b80371ebe000c005813b250a2b0c0d5866105d622a42578df904334c3c37a8f8d08fd06ae7af8003001604ec8a5803700ea06ac25782178a7614c45ee849683573d7c001800b0a1204ec9428b7f006e01d40d58f4f229608646fa8221006a02940958f4b09520c5c69a88cf1e7214fc239874d124621cc658413b9ebe000c01b8075035637d401a83c6823714bc371947c814b02940d34035823600d47af819e806b046c10b8f57043a3fa409d8cef1a3e00d46a5931525160e1c7a88d430ab2340409e815b053e132428286ff10ae149209dc11b043a3fa417a91d1070e4ad40c382210e3a04ec67f8d4710fe34cc1d086fd08722b540fc8ace82770bd47a8829f023608747f492b5070e061c0ad8f5709ee127c3368bfb275e220442e8529027613241a38ce085eb127408d421d82360bcc1eb811b262a3d5c94591d1070e041c0ad84f7043a127c17a8d3719d22d448ff42f589ee2c2c67086451a050876677813d1a0225546a4411b8006146408d8cab23221454054821d05ea04f210ec0030152087443a83ea8a2b000c05482f51a65046e28c8003001604ac2a7811b0a2a3d442aa810719da34cc32e8113086e233c48f89490606108458c88da8aab000c08d85190a8a146408d84c90006044c28a83871ea204ac2aa813d086e04f4467893b123e04cc5e0923307ce253448183c5122115560018515070e056c24f87c28a2b145408dc5190006085c95a8d1f1a3a339424f84c91eba064c08d80a88a9f146400182170a9e4ad468f8d1d19ca348c24f81750992194437d8c4d13b5153e28c800305e6218c236800302562f642a281130b1a24822a2ccef19da2fbc6744519800600dc7ae8df502b602a42fd80028a133d7c58a80030956002a10bcf5d02b63d2c2848003042e0bcc16981930bf602a228ac2f322e9142610b849c89e7059c1d08e7718b1131613a82771cb112fe37d851a8767026c85682d50765033e35c80ce897b336c6c581e71b6912ee3828493940227ec1dc8a0e883f09dc74a43b38cde2c14145849313d6107c0c64287872210541dd424b850e448c1dd416d941a0ecc38f4125933601bc0b688508137026c09242478496091a249c73f12fa19bc4f5446980d61284116888a885f014408b8c168857128455040a3a422028a212c06f25910f2656191e30cc20bac2f785ed0e72170c318426f892a47cc0e18015010a0564213948482cb185c005806d0fc902de05b875f0ea6293a054c0a919f2233c0b28cff07923d3c2124165808a341467c857d087a0744289808f0b1a33345708f4b257e3d72054c00b008a34142be80a90cc2026468140a9808a34143638d010c922b0c467816516820bac7a68f49064101160058045015233e48a58ac30cc64a146668cff0942233c68081651faa00fc62341659a06171408cc63701fd02a60058045011e33347a592b51a020a7c67d80a919fe282418d8d02815317a43268336808b02a467c80451a0102a62158cf700162e345c581d10c7a02a400cc2eb003102a667f8ccd0942059468180a91a01011667b85ad085633fc179808f0c9a09bc1458ccd008a155c27b8425023232ac67d4045801612bc7d98d030ae2235c022442b99ee002c0e892850b0233e4145808f04de33347a784af1412235c670812b1a0616e408988e0884b3404670840b084a33e467d843700163384089856503a204ac7ae81b1119e250c48f858108d910967ae81ab19fe17a424f805888173c040aec327199a057466543f399f2131467343eb8bf633ea1e4c08f19990f1e67c82f5034d098e131933b19a90dd6099907282fb0e840be802505be316c1e38b1285f31c8c3b040998e4e026217bcf45094246f2174c7270ac60262138c581054612ba136c375009a10fa0edc08f000502662dc911f105a20ac44688690a9e155424881b9236e186a001c611013212b40018d13119e026446b912e8133000c6898d110bc6184404c8ccf0792128c68788cf0c6e) (q (ReplayFast.packedGroup 6 0x60c00180b1007607140d342e5803200d46698d2b094646f2167c0191a56178c01a8cd309463d148de42538032177402d8d2d1a5600d466984d719ce094c00191db05461a540d342538032135c67385dd00b634b401a8cd303a2044c0b8812b04a6160429d8d35109a0632129c4d703a204ac01a801919a6339c0b881130aca34ac02d8d2d0bc6128c45c853f26ba02a4a0981bd04370b5c478405b8982006402d821b0006094c5cd81a10aca0b3c26b8c3b103a1bd40958bd719ce044c45c42cf803234ac25180031a52149c80e42c582e222e214ec7af0f663c7c41c84f884a7086c001808f00b5086e00c821b03422e6c8cb83651ef217746958fe91ec206342b186490d8e28f45a0421b80b606f410d819f154a2aac4d79095232e128c32783650dea135c40e8501109e4fac86d421b9fd2016c0de821b1a962edc5dc84a3232e19341b28253212a160c26b881d1a0a33cc44a90da84a72edc5dc919706ca478c83b805b037a13046a3869319e613dc5dc8bb71a9617a41a582f7214a32c210dcbfb26023d8478b856326023d8416786c7160d074e19e847120e506f600c82b3054a34aa08cc29f0ec61522078c08f1a55034e214814f039d016e01a8a3100b6337c0698cd919b6127c2608fe9000617a48de81d32209016e01a8cdb01a6336424f801919a613045cb865100b5034e01a8b81170a1bd45bb881d1876135c2f684970a66023466f8f610ac61b1c4de840b04c6000c8f1919719ea115451f408d806a3ecc518405b8df63132013c67528f5006600c89af004e350c0228d49250a0ba46a540458cc20862013c019004e352400c89af05d602140dc8fd5007e1984257855710463b8a013c4f7006a00640698cda8033016c0cf8ac305e600d408c8019174e33645d4810717be0a24251866105d60054007803f009a000c04281b9095e155c2c682b30906458c7a98827072a45cc27a87b11f6e33fc24b829720e217b42f78ced07164714078401982320114046821b00322ecc5d78edd058a009c1a7401984360464022808d00b6067c56182f3006a19841758fd51bf24b34042829f026e12bc144858d0032458c838839504d2482c1c581bd03821a4c73d421b8232011404684f7093e016c0cf8ac3006a2e145c08cdd19a2198417585ad259a0a7c55a8cdf22c60e54146839904a6000c2c384870435094e175808503723f5401f84468383154c0c782d8811b016c0cf8ac3006a056c0468b85170233741758fd5010a01340e0800302f605d40b18cd519963334838845306860e547db85528383016c0cf8fd5001e0054175808515861984966803517022e140e18fbd05b2333422f8169072a332c9058c28811b016c0cf82f3026e05e47a2817f00060a245da81d519e1011608c805b033e0234022817903063d140bf800305122ed469b8f5519e1023608c805b033e00d45c28b8119ba198417587a3010a0b242f48cd507ba2db40e18002808b016c0cf804500060a24046404580b6067c0e8808d0cc20114697408d856617a424f811917662ebc19d404580b6067c33182f3026e157c1758df900c61e8c1648045011a0faa0dec2b3004e16b478381bc8233016c3ae84f7093e26a202dc1c11c26070402d831106160bac08c92e9006a206466e8d4d0566158c36382530b06000c14e8a6d0752077c29e898e853b016c0e082eb02324ba418583111a9a00d466e82b30ac61b1c129942f0c8d094e549869d0ef1070608c805b0382000c00586610106003c02682531a9a15ac27186c717b62cc4a178b0684a70704001800b0106013402d866111ae138c04286350b721e3c58141c18232016c31a803516ca0704041800f007e013412985e3053a24d466f429d8382094c02d8661023234d42c18bdb053a1c9c2b186c716bd0a7617a85011a09094e2c1805b0cc204646a68bdb09c61ff20e0c05b0c6a00d4518864f094614040e08819056622a40dc834b10e2184a0e0c501006a28c4251811902ca178c393921d277a21ec4328139001a068c22c829d0372080c2ab83ae8233016c01a92850cbe28c400588190946000c0ff864f0a0226a202dc035023228c4552800b1556128c001805b03fe1614232864f038220642f183c705ba0b9417383db07920e6c1e88dc5001a067412943c98016000c5558aa521e10f1e01a8a31063e0a7c625909b109d0706232919705d6359c1e8831f04fe0b6202dc05b11520bac83b8d5b0b41016e08c8165103218e439385e30016000c01a8a3109462a9402d844d0c9e1404401888d0b72185202dc11902ca206431c87270bc6002c00180351462128c2ab83af09ea1404327818b03862d940e0805b25d22d1208ccac323b64a1401a88cf0432171408c8f491e9a1a7436b8f6116ba2f6c1918365001e258c69c82d8823304641408d4c843312bc179813715864a141758fd51bf202140078218876b1594001433b998600041a742f58946411c6a642df82420ed2144c2eb010a19847f48d5b079218ba10ec5eb00130b7c2dc800883571b8c795413b8eb2073432040a5864e17ea01ac035027606ac0528d2a835704ec4d740a5a29602ac0d5813b006a350c68f8cef24224a148c38aff041602946a58d01063a000c19d82a908760e8427983e109221c0a0d5c13b006a144c0cf80ab22963d2c7ae8d1f19de0b3405286e709da) (ReplayFast.packedGroup 6 0x6a45d68bab0166160c8ed91970a860b1c259812318aa3ce2059c0bd003234ac02d8059011e000c8ed8635016502f605e85e900b2128c04681bd001200640628ce720261da42d48cf90cb232e2062c31b017b0064696864d011a33c42f48059094606f400490130b52180c43d8769265a340a059c059003234ac10e8d48811b031402d80590032023405e800323b6031c0598d011a920a8c0be813c816701640378025037a128c81287b7110602cc1ec40c780b206f400c8d2b0bd2060c67c40bd80b206f400c80a9037e023c44984a31a55023602c8019212a000c078805900b642540018171017a04ac0628025037a002400c8035094640943db8883018e34b42b28113011a063409c93ab086a069a046c5810119031e1268058818b016c0638003119e03148f18cf500b2425403791db0b0606f40048019006a05040ae8059037a352c2518c950bd22c3a0aec563150a0b5c16381a327e20fe430e414180b6476c31a8583212a01640de80091a0234142f484a3155e473c0d18cfa818f031c0478058818f031405e8059037a0064695818d0946031c001829702261ecc41c8bc8818f00646958059212a0ad2062ca0900b5023658f821a80b3016c01a8cdb05d2332c06280c719be016466c8581163e02340cf4059806a0ba46658059000605d466d849f018e337c062801919a60a9c02d8009025613245fa91ff11da22d442b93c307ee337448e865d060a24fa02cc03519b6127c0638cdf018a0ba466585e900b6161c22e80e3199a05a402c40e383862682063c03519b617a400c8cd3054e031c66c849f1026431a063c0c5006a0ba46658cdb0032334c153800901c6056c0a0800302ba10f469c812b17ea05cc47588ed07ea031c474417387f20ff44ce41418012016c071815b0402160c2a185070ac600d402d858319b6006466982a717022e140049239119e0b5454240e380b6031401a8cdb0032334c1538b81170a00240718583034608042a185070ac6262491c82d481c7031401a82e9199600646698003087a038c6668bf5015d038e001803519b6006466982a7001234e40cb812b17ea22b41fc88b2818b00d41748ccb19b6006466982a705ae33540628cdf0dfa10e40d680e3212a000c236856b02e607d4537853d14d1038e01a8cd5199600646698cdb199a098c28080a70742050481580e2835b00d466a8cdb19be1bf400c8cd30ca20a9c66c849f09ee146a062c2f5006a06b46668cd500320b5c1748ccb19b6334c153805b0012160484a8a4300061c3c21b85650012006453f8a69209e3e4c47880c514b10bd601a8cd500320b5c1748cdb19a60a9c66c849f09ee1c1417a8003036e157c5a742f5806a336c00c8cd3054e016c9b58fe919b906b601a8cd500320b5c1748ccb19b6334c153805b026a140405383a102ce05043eb87f318b6337432e86ed130606d48ed81ac85d3002480982e9006a336c00c8cd3054e0b5414589c300d213744f242e9806a0bd466c82e919ba00248098b81170a428c2d888cf1e310bd601a8cdb0bd2006466982a70012127c97f887b1806404a174c0350032210466942e58c9a28a214ec5812475094e00c808f19cd093684a81da833f067c3e98829006a447c66e419f806a337466680a7017a016c00c915d0006476c1518b6104c60b74957914c8167016c004801909ea14046818cf9015244dc00186f30b06150202dc0351462016c4278025003217744d784a318e200240599229083502ce004819f0032002c001824d0b0a059401a8a31135e016c42785dd18e217a4557800d0346080415f8aab154a16a41d98fb900de02e4904405b833e002c001824d0b0a016c40c801915562a940048035202600ec0ce8201076602cc2819196849b26bc2f48009033e006400580032396193c01a8a310bba26bc15f84a318e24cb48e787af033a3254427405b833e006401a8a310bba26bc15f84a30016000c00485e300b6472c327824d1896213a126c05b135e178c0cf8019006a28c42ee82bf0946002c0018c71001206748e7405b803200d451885dd135e0afc251800900b6193c280824d109e404c2d4915e849b016c3278019135e178c01a8a310bba0afc0c1c4a31895016e0cf800b000616140b287270032182c3358035146217744d782bf18e2002484d850b267e062c42790f70a8e307c55383ef00190026129818300b6093424784a300123522126c05b053a09342f58d48859f17149fd804f0105093614e85e10922093498084d704a6144c0c1805b09820afc2f185e70bca2ecc5d78cf1092e00941678fa30a5a14d429987af0f661ed40378d03135a26d4785900d014e4b5c7fc856309621a5a14ec24d09ae094c0c1805b09820b946a48cf1057e193416787b70f5e220c99686031a060a7484a83b485cb094c0c180098c860022167c253049a331c14b90950005094e01a805b19ba21040c1424d806a016c126810709ee336c24f803519ba26a466d424d80b6041c12681791e8a000c12980190389094e083817900063d140ad801916f247cc0e18015009e4aea126c24d00b6041c2508d0c849b016c08384a1030613046a482bf011e000c129824d2199094e01a8cdd020e00640bf8f4519e207167cd91f30386329a0c1c05b098200646958d2d0bc6094c08382cf0032068401a8cd317360b940ad81791a62))))) (q (q (q (ReplayFast.packedGroup 6 0x5447cd818903f21c7401c81bd228a446416c8b26818f047404084af002a052c7d1858d262a017c24b8f330aae00fc56185c509fe06b4000902308b2511c086812f0cee16c44f9920b018d04be08e8081002a052c24b81ad204612bc7d1858d025e075400986730b6904be08e8081095e00540a58fa30b1a125c0d6902308b2511c08693150a1a3ccc2ab804d007e005c0078ac30b8a13fc02f8001025e2d8c1b3901f0356031e01c80c7003e47a4278882f29421eb42e88056829712542ce8ed902b104760d681cb0386052c0ed821b1f4612bc08e853d2452064402f812b0b3a3ccc2578557158602b439d80010be219f4a38824b085e0806100896b11c617444b24201840223842e688e48403173c2ec8966823b3e8c100811d2451086e0e18d2e83b7076c0e187691a5d076e0a581c30396017c09581db1a5e3e8c10d800f13a611fa125c195043a18fc3248e8a843b0874000421b9f46086c01386ce8437461c7d181ad010605cc183830905b20e741fe8d3883b7017c0e1814b03962b0c966807d1a5e017c561812b035a1cec0008fa3230e12bc0568173004e274c2ab86cf03b6065c10085f10d16138410d821d0f960f4a10ec1170389086e02f812b000210bc063821b01121f2a10dc8f311ea174c47b41db9f46009c36789d30276046c1aa8b21072228e20a5c1c3095e163429d814b002a470c09d805f1586070c0e584af0b1a14ec0a580152386048403e803f1f4612b423a807508e6225c29c8f61035a1cec00085f10cfe0dec229901f06320c842178269018e007c64b414b838612bc2c68fa3095a11d40ed814b24e2006a0edc1cb035a017c56181c3095e16347d1817306ce020c26a853b095a11cc44b85390b8a3d8439d81db147251c41c88307049615ca0fac6ef13e2015447d41db9ec2114c80f840706a628e20e2c0410d8e13c20dfc5c70ba6259a0decbed0367332430c8cbc835b0b9c0e680848353007c606419f89461b820c2c4af061e0c5494c41839b9236f43658dc680f301d457d807882fb0bac1ca4179810a0c1c1ce408f893e023a0bad2b5022e045415d86c51baa373424f80231135054e7a59203156e12a482f8b7f02e2054a0b9cac31f0e17c433f868d210105c60b8892705fe238a0b8c305060623520aec2df0809050613b8d748273045c08a8d50825b017c0024113a2f21d0c5944107831a022c6c040f3856628b2078c8a9000d03be0448e8e818f363c0f38db8818b0b3475a40b38aca2502054c58302561474a2b86f506da0d7c09640a58b5a1584128408f8ae20eaa02cc05912be02364ae85cd12c1016658d84e9167100e667a83188027066c22c82c906923e949a2825700250066306882080130254000400581120002001c08b0003016400c80b30002001401a80030012063c0478019016600040028035000603146958bef034d00764fa89a6801302cc00080b10012007428180f3065a023200ec0c500b200640598001000a00d40018179094206f4007801d0072020c03882dd0f6e1fcc0478d171a55023600080090166001402d81cd0396031402c8019006a000c0bc80b1094206f48389077009e020c372801d00e21ebc04791091a59016e0588081010a4be4007804d065e109c2818f42806b071461a81c3030a12cc8cb40058002016406284a1016606f402d80190d8219f435e8bad173617a497f887b218e023c5dc80030b0e070c7cd818504060f9c1e6400180b2031425081bd00b600647a284f700022eb45cd85e925fe1b8441d887b000a1fd486380a51e4e2ee47f48bb4800301640628f45094202340de805b003200d405482d7000234ac5d58d01027a0e8467e8fa71a92352c32e86ed1306298c0d9919708c62972000c5e9018e000402c80c50197128466140c78bd201640628f45094206f449840a9818a01647a280b3001202940cd80a900720d2414880f301de005404081f10ab226b2054c03500320b54059819b00b206f44678986814b000c05480a500b103160468d430bd2016425180191a5202cc0de8009006a404c2d48da510f64cb44008cff09ea42e46c840b3811a016402d8019006a02cc062810719da009406387b710aa4b246c88fe9049e351a063c059011a03146768025016617a400c8d29094606f40048883018e34746019228818f006444d8d28818b016405984a30032031467384f7018e036467240c78032339c00492290b5219341a540c5816617a402c81bd21621ebc25192fe8167023402c81bd1a861a4c677408d811a031402c80b304a6000a05ecd39032e1c546dd80b91e2a1c82059c0bd011a03142f48059094602cc02d81bd0012006401a858323b63fa48f188cf0c6a33cc67a815d02b6473a062c0f10032002402d80c5053a06345cd80c70196000c0d48059037a00d43b490dd11fe0c9c8bf40f180b2031c0ed40cb80120cb41b6835f0262493a063c0c500b60064065800900b6160ca0186f300b202f425191db0c6a4ebc43d85e9018a06a42a184f51001031602d80092822088400c803505ae02cc02c81bd14120314001846d011e388c054925f034d031683b8a090b06476c8f1819d2806017410087190ce61aa451b40bd8166023402d8059001200646958bab175a33bc0478a0920ee000c2c191e3033a02f4a0185431df61a7425c8f38817b002402d808d19de) (ReplayFast.packedGroup 6 0x407c0a883390ff205663658dcc82a3003c00a818f23d901f602c801500be004c33184af0b0e0bcc09b811d035a04ec0ea82dd00fa05440d981590646143428782d9215a30aa0eac321063e51c416c4157988230cc6228bc304b6312206dc059002a004c33180db03aa116c18f807d041e12bc2c3805f023a2b0c2e282091f6e055a107c21121ee1bac0ac41578026116c56185c50cc612bc2c388cf250a23240ab891e83ab004c33184af0b0e017c08e8ac305e604dc2e280db1e9608247db805902760544042831f0866113c3c2867d0cfe17c424b814710f222f42e688c082a3004c33184af0b0e017c08e8fb7001e0054942807d061a05640a8850f036e08440b681d48413017c1918785161a08020eacbe50f11036e56185c50026198c25785870aae233c08e805f01b6050c0ea41df8dd208420eac001037b06244a485cd128d06460118c3c8287017c5868fb70641036e02c8015158617140098663095e161c46782f3026e4a1408e81ad00be01f41838309028605340ac850d0a1e084406d812b02620384055818f06ce48e416c40db80be000406d891f02ae23342e788ca82af076402f8001032225244a3860f129d036e46380db11aa07640c8414d87da04ea0a1c15121ee442c3c48c5d06f60e6c45f88bd0b9e22aa02ccac30b8a004c33184af0b0e0bcc09b9285026a017c000808305ba016409d8143229638540a68309183a055c183812b0366108c0db88b1117e230c45588b3081e0e0c1df880925d5055e14f803d01622cd45b393ff041208d411790130ea24434260815b01c2125c2f080d3022e05cc00f815700e240942508e8482e735f45268d7a82af434c3db414da296020c0408ac30b8a004c33184af0b0e0bcc09b9285023a06b410783670d7630744db8173061a125c0a3897a8287016404182dd158617140098663095e161c1798137250a047402f814305b2053459a82150cfe19dc3428ffb089e08441918f410f11053609581b30299050e0408f5d006e051c0a18c88829b0b6421181b7115a22f42dc8afc80b3020c16e8081158617140098663095e161c2ab88cf250a04740d6805f000201640c78147025606cc24b802702e61b4c80f89d301a63d040c483130ba62512069c1d5037a23842ea895c80b3004c04182dd1586171433184af0b0e017c02c80d30eee053409581b304010536009866300b2034c257877708922b0c2e28b3515de28e2069c01308b6020433184af0b0e0bcc09b811d035a2b0c62e837b06fa034c24b814d114249c459a40d3823a143c0698211080e0e3c3c4414d80be004c33184af0b0e020c16e81b302560164224845b06460edc56185c5250a1cfc24b89d30da611fc008815707d2053445588bf0baa22ea0d9c1df0001053602f812b00020bcc0a681b303bf0ce45b087f8836706cc0eac96511c6172c4af41b383660d5c40f87fb037a2424192893c837b171c2e788de8367321c492414d822e077c4928c87124d0166009845b0d6a020c0408ac30b8a198c2578587119e4a1408e81ad00be3edc183814d0806034c24b817324e2407c59a92fb00021c2c3bb87110be21a2c2ce84db07a61f2c08b88b71c7a12f402c85f903be249a0a6c081023a06b4561805f071605cc1468497007a08a40a6801a825f156427b81a881df30041bd8285196d031e6bd82851aa102b62b280b48027004c17580850386026633080451a5d004e04c80c7035a1cec56180ad0b8a04bc339867d0e2e004c467805f000203bc0d940138386021418886bb061e1a0433f867300ba158c51f84a9037a1c0400985b5142906f68f9800f079504be08e8ac3018e01740d6837b119e02b404c873b00be00042b180ef036647cc0e1845f001e021418781bd095204bc0ea8f3308f9076e37f86fb02790756000892f00aa2da2097c1ad00be000439d80c7013202b446780ef0366070c8f980150ac6117c0de812f0a1e12a4042830b001e0e340fb815120464d0c926847a837b070c07182050e3a3cfc51f41b38296064674585511d0d03be2b1805f043902b604c80c700ba2b0c02f80010b8a233c05680ef0322074408b85650b1a06f405586b5229604ac38e8199027625644898f4b0dce0c5c4474191919e064498a81c31b6e384c04241918b1a3a242ac8bce81df031c02e8099015a017c000808901de3a242d78e8c81df031c02e8099015a017c00081c3010a0b740d981d516c23bd41428e0c815b017c0008ef719920a1470781d5015603ba04cc0c71586017c0009095230e3e8c0568099032203be0778db88323461c84a88cf032206f66c085b9225e12a4a4e4191919e3e8c2f090950c6a017c000812d1d1a128c2dc82a1102a44bc2a594aa8133017c04c414b8e4e1ffca314099a12a000436385630132052c0c4c04109e1052e08688a30671047602681cb0101031e1798137023a020400a800f095e031c0a592e70e41052e063811d010a02042578017001e005456185c5035a1cec2c6847f1ec204bc24a850f0b4e49340a581511f3606240fc81f70ace1a6c35790f1073a0c1c590414b823a020425780c7001e06b456185c50b1a11fc00a8085025e143c9268f61009a017c0a4902308b2511c940840d060e28e2097c15902425212063c11d010200540a58f33095e06b439d805f000212b424b8fa30a1e11cc2c69315018e)) (q (ReplayFast.packedGroup 6 0x4cac19a83492002211207cc05f22960b8425382f3026e349206fca9715122a3403ec2b1068d018e031914b00c601f4009805f006e3f6c948800d00a6037c078c797093e31ba06fc06300fa00dc7ed9291001a014c02f80011eba3d2c7ab815b053e032406dc4f70e0a127c2f483a117fe221443086070d1e14a2064c56d01922142029c01300be00043e489a500a63d5c4c6407da296004c03e820d1e960b340218294817f010c265407d80fa0bcc09b801300be25da05ec0bd041a0b0c02f800104160e848f587ef201a16f402188671e9e001a05ec0130f8902ce1f1880f1e161fac8f594a904161eaa049c7e513462af42bd865302c2082c3cd91eb10861fc47a787d5216a21f2031c06301230b84175805f0002286400989dd010a06e4059406380be00048f48827002627742808a65232608b40318073a1362112031ca650bd2017c00091e9105e1eb4413801313ba140402080a710de3a7413484fd282e003415885fc80970d948a8401380964254009804b038603c2025c0bf00960bcc009813700be01cc84d80910126349425389c900e6017c009806321363e8c2f0800d025a267c609883c812702fc05e4091817e012c009805f0002024450c899f0946036a048c0bf0026017c0008093017e004c02f8001004204440968a6509fa010461e4073802602fc02f800100e6024406f40738096004c03940918026012c03180bf0e3a003463180f90076164c02f80010026012c031800d017e04bc631871d0112272c253889905c210ec32482eb1faa41dc5758b59023a021400b846b072210849f78317048602442bb412f825e1f9450c87e30c92007c62b412f959608c450c40f987aa06dc2c78073137d02fe0098063001a012c02f8001262a3d2c165918723223d74373871d0b1e01cc07c8c63157e08cc24f80db047a044405f8959028a22a207cc9a3134a222c4c686ff191d018e03180f91faa064c16692a081f3004c07c804b13962994324805f000201040a88a19025e13f401180a5187a08b40888769108904be07c8013094e0b2403182f3026e0bac0978159009e02140e6907128e2514a0accfd500c7004c0319211000d054607c804b0026017c00093150386272c454862d150503e607c81bb01f2017c00081510112004c02582f3026e017c00089b1133e128c69280da82a3004c025805f000202243f287e3070a267a06dc7e50c92036a07cc06b00c7012c0098063032e06440e1866501f205442c885630da228d4363815911222d5a0c8c063032e40ba0a8c6490c7e2aa207cc04b00261f94610880c817b004c16040638026001a025c0f9002602f4003865f05d637e40a882f3026e41dc031804a82fb15942ac87e281f30bcc0098137017a001c32f82eb1bf204bc0a8858b00be3f54454907722c60c7c40581cd01f20b348ee839909161cc43c890751ff6170c43540bda30e004c05e815105c2017c0028013017a054410640bd82a20bcc009813700be0bac32f8e2b1bf204bc0be8001213620f408a850b1432165424b85ed025630ec2718d25017a0b64477417d80be0004044801300be426c597815102560bcc09b865f05d637e40978e2b0a16299424b85ed1876138c69280bd09fa0b6415688ee82b3017c000811705c204ac16286b682a3004c0e184651152001c0c58585040504be1b28371039629c2025c04b05d6004c03e82f3026e03e4230812f0642004c02f80010716482c7ea803f0382054406fc0df133d0546009805f0002054400f8089107a1f8c0bf84f7033d0546009805f0002286427e884517c2050e0888c3c825f0bac02f92cc81f341c4538404b86de41440258ac881b702942ba40bfa62a004c02f800122961ad4135800d0086204463584ca80fb010c70889c680b30204042800f061601da009c0130cc64a1402f800105e604dc25785570b0e016417580851bf206e403180db017e01f206dc059023a004c33184af0b0e0bac0a182f3026e37e40318ac3089e0c7c0d6817d082a036c134808503723f5401f8557250a017c0008117025e03e4437412f993602d46f140f9a72a1e9206dcfd50156070205fc0bf1cbe1d2c12840bf8aae02d203ec0b51d0901660098663095e161c1798137250a0474561805f000201640078017007e036c0ad8f5d025e054403e80bf01f2055c74581e71cc1055e0ab81911ae5055e00f84a302ae30f473184f71351055e61e8e5e81f3004c942866300b2005c01f80db02b63d74561811d05e604dc2578587025e054403e800f017e017c0ab85c50aae233c00080f903221d9a07cc6631586017c2dc80f8817f047456182f3026e06b41bd8013250a198c257858702b63d74097901f1c2a108c05f850d0a1e08448a290ad1d5e1e220abc001011212f20a8cac3023a004c9428663095e161c02c803f0b8a155c467805f00020d9c33e867f026217c424b84f502a2045c0de415198823114624849f208d04be22d89b7089d036e0098663095e161c1798137250a0474561805f0002036c08b811502b204bc22d8157089d04be0098663095e161c06d805f0002045c08a8159250a01f462e8c41188a2f0c37982b3025d01f60098663095e161c02f8001022e04540ac805905e604dc08e81ad15860dec0a8807c82b3017c00082f30156452c29581590671054608680130cc612bc2c3805f0002) (q (ReplayFast.packedGroup 6 0x1a0c02088cf1586120467a8cc521e2171489785b9167e018c2548b2d0ab215347d5805280c7476c07f8ef50c1a032a02cc0230026017c00087c91586233c0448517012e0a24240873b1ca6171472a814b16e5014e77a8e0d0b0606748fa404589ee14043cb40438cc20262013c12d0047008c02180271faa003c144804500f9008e021802705d602140dc8fd5007e0a2401180131ada0a646be40278046010c00980270156018c02980970d4a120416f813d0e3a01cc22f807901220e3437c81f703d20164257409180a601cc22f8043004e1204352914b015602440c28b7f0dce0e72048c07300a6009c021845f09021a948a580ab1eba3d2c5bf86e703da05e203cc13d190206040b38e4c80e7010c029809705e604dc03180270156008c561805f000252b4077405380c6010c029802680c7010c01380ab0046004c02f8001250a484457f813d0d8a018c7298e0b1d163be40b0843b015d018e011802700862bfc055914b242204f402f812b00021b14942801300c6383472a8e8d0d5a3aca031c221027a34d42b1872712b6246c08d8e3912e210ec1e2892d121e108479840278046010c009805f004e35f424082aa804f008c02f8001002635b46da86db105621a4a0540238086008c24080270bd2017c1448ac300c6025c39d82f3026e01cc878845f0122160c0008079083236c203cc04300461204013805f00f1024600086c7119e158c049818915c2034408687471e921a7404840938e56126c02a8f490d3a281a013c0430046018c1448ac30b8a233c04b82f3026e074402f800100e636e487886710b720df422f872d15c6009c2224063812e0bcc09b8ac30156452c57f86a5090200dc7ae8f4b16fe1b9c049806306160c1c18484af03ee0e7487886730cfe1a6c402406382b61204352914b0156025c14482f3026e2b0c009805f0002020c042803f03d607b40f484af030a18d41ce90f118ca018c611409389021a9457f871d0156025c17981371586024c0418085009a07ac0f681e9030a0e7487886810d364912049c30b061200e2048c95900aa281a039c29b17d1009e900809e804701cc04c80230126178c01381b9010a0b7405240278086004c011807301320244013928500be00040598d6b015a145a059c023008601cc04c80930bc6004c0488027250a017c00085010165024e6bf8565012502ce02088151ea6127c6bd40a580be0004051c63726390266561801305d6212a049c01300be00046b78f8b1afd01ce03980430cc20246011801300be000403c8d6f21f235fa03cc3c1000101ce02186610cc6008c00980279ae236e49c68d808047010c0098023004e3cd431e4027a29601cc02c80790cc2198c055801300be000417984a9030a3d2c16683170616387411081b10106009c02688d701221d3469a804b2896024c28384e1013202dc37e8055121a24641dc892a813339940f281e3123d024e33086631a6a12a4009805f0002125c2a089d309823d840498e651c5a1f3c6f34093816e1bf452085cb00aa25a2048c04b0699009e37185370e32009c24b4073a2960bcc03980a31c3901ce7ae83b7095e02ac00980910361008e021802300e50246298853b092e452c10c8bdc80fb02ac00980c500ed01ce257914b00a64a1404c82171eb9008e021866100be0004011914b0156004c2f482ad00e6145c12887df0fd6429c16e8083007e050c0c1407380a6484403c815b0cc218d4055805f00023d2c1858083007e018e156820b004616b413a80a504a22d5424687df014e39dc3658dfa80a7004c31e40438026017c031863500e6024402980cd008602fc064810b001a2b7416180bd0cbe22a47ea8c63037200fc04980f100fa0e8405987e2817f18d400987ab0ada01f4006810b108d010e066801324223d3c00680430aea2b7c09f80bf00261eac1d0865f115215ec0dc86fd016710ec0594043a42200347a780cd0c6a004c02f80f90a2e1f7402180f7113a16aa07cc0cd01f2484405e800c81f3484400680cd058618d4009805f0cbe22a47ea81b9001e00fc81f80930dfa2274300865510f50336009805f00021f244cf89a5019a48447a7800d131a09ac0888fd5007e1262066c9a50416267c00987c91116058c27d80c90216003413582a90742197c93a89a3101e076c4d540c98026211a029c09100e6032402982b70019032603980911ebe018c31a801301921eac2b680cd00fb05bc03e40c981223d7c41b80c8819f127c25f40c980c60244156805f000201cc31a80cf01ee3d7474c8f5f1eae056c006807d019103de00987bd0cbe194a067c06303a218d4156820b0bd2017c000804100460bcc2d6827504a22d5461e87df0fc2027c19580f70fd63c7c43b87bb214e47ac93785df082e1b24067409181222a0c03984fd14ca017c36580008123017c000807309fa008c53284a715020bcc09b860b0b5a09d40208091232e0df410582ad04a230f44cc87df01ee3c7c19485bb24dd01ce07c800d0026452c4ee8a6500be00042f48b0b113201cc1d082b102ce0e9a07cd14b094e0bcc09b82c901f240e4031914b1506299425380f90bd218d402f8001025e3f4416e931c825f0bcc09b830f04fe09e47de808481f303e4031914b14ca0b842f4865f13962864164801313ba017c0008899045a058c60d885f10b6220c80685ff0b52) (ReplayFast.packedGroup 6 0x27a42fb89ea80e7004c03288970126163401d847d20ee404c98084a9006a03a46fe809f00e61aec7b687770ede327c5f18361092e0f7c0e98149014a03544e882d5011a297a039cdfd00ca00ec23e84a920ee027c80984d9112e00d405686e30e3e063c03c8073238902b60098dfd00ca00ec23e84a920ee027c44b80930b1a00d480980e901c231743c48f8f0e6647145f18079092e063c08e814705ae0dec04091e51d79027e09b805f0119024e0098065007611f42548035202603a426c8897033607e48f18fe90eb233d486e89f305ae2c82032c013006a37f4000806503f2478c7f481ed19ea0204007847d08fe12a47b08a1b06320634046809181163fa41578d60811b004c00082d50a920a2c13b835b060a278a032c013006a37f4032853b0a7a48a423c82d509520a2c04840658026163432e8dfd02560004032828b24523db487684df013d019601a81b70b1a19746fe806525a61ddc04683ed048a024600985490256000404888f9083e2342048c01300020aec362864d06b5023600981b713ae4b4c2c687770ede0edc6fe812b0002101416a803d2452423c64f85a306fa034c15d86c504ee19344fc8a0b148e29244ff840f03c20e942204065806a06bc2c6865d00ca43b483b81ee80cb00d423f800f010602040a38c75092d00d60098dfd000200d42c3865d0b020194914901308fe233c095800f051641dc041808105aa1524048879f0d7e189c2e187cd0846125c346844308ae053c204877707a5019600980350cba161c6fe808d012600ec40d806517c5024e01a85871bfa04ac04685ed0cba000483b85c301263db404f40ab81520aea04fc09f00fa02a60458138813f004c15d807c812716042c3812b0cba00040498a390026275c3d080998576034a049c0130e7e108c1db8a3901a6275c969876f05761b14326827713f2282c51d81dd14921a64060837e8123004c16a85490f3e28e44eb81090eee0262046c013092e12d427a80350cba414491284c10b02161c2ab8dfd000212b483b84752602074c08e850f011a136440d80b10d220dec05480d505aa152405280910126027c4c540a980260a2c7ad841524450296009800101aa0b542a4841f13c9024e009905120ee489423a881b06f613042ab80010122024c5868f5b1886035404c809f8de6004c6c8849f2186148204cc01305aa0f3c20681a7012f022c04a8d768127004c075834302da0b5c08988f88123004c08680eb07160d0c0b682d7022601544f789ea811b004c9809077096a000409590ed09b6170c350807d05761b143268393166d01f603e896512d617244af407d837e023201ac035095211f423c800f0076020c30f84970a5a04cc2c691f320e500d60098dfd000200d4914901308fe233c007828b20ee27d467a807d01520b542a480910cee1b3c1e9409187be170ca30869d147101f600989f50102233c2c691f303e607c416f82d50a921e7c19f83d30212100a03cc5ed1f11010e34285ef07bd00d601a86850bde125c5cc86eb14a2170a01acdfd006a16340098f6100f21bd4196832f06be0da42378cf506d60a3c49c804280f3004c5588d9a80bf004c02f4035802600d450d8dfd0b0612b48f1907721da1a6c23a8f6119ea0f7c137807900be004c8f182df20ee465c1b2807d05ae0d04225840680fb004c1b282df048e005c04081f3007210240c689b90332044c143830080f3004c000828b05aa152403c879f03ea26e203cc10d03f644842cc4035802637f444b803b09a613642c686cf23c641dc67a80350a220b7c24b8073200e0ccc196833101d6039c0fd804280e7004c032cab116f500d60098035244e42e202fc35f051e4e6a021c013249a0b542038b20804f2fdc0098c0b0319008e00984c48033004c2e08031008e04146fe851d06ce0ddc0328f25045603942df400389460afc44981b91fba000a009c0430026008c03e80188027004c013805f000201148f488270f62004c01380190046017c000801f213610943ee402780e6009c14484811a6a008c00c84a30026017c00080790bc6024c4198090812718e4467872702962d12048c1a51ca101e603980270512006401184a30bd2004c02f8001106606947274073804e160c01180190946017c00080731ec613d439b40738032009c144807300f213d4011807d8946017c39b800080f3120401184a300be000424b85e1008201e403e81a50046004c72b8c131b9101f6009805f000206947204079a3b618d401181a3057a4c0a039c0270b06233c56182890b8a008c00c84a300be000498586710b72018e2a58b2c80b312a458b4027804e004c28b804380460064251805f0f52000200cc0590a02008c02f800105e600640218137151a47a40448827133e1f443f691e3115241dc0dc8fab24f62e8c4c68557001a3beca3340438512010a00cc0590a02008c02f8001003232fc6608aa923d20224561882710563a2c42c8849012e12048788ef908be158c5e4927b021a04540dc81fd1c16066c0ce813d15da3bca00cc0590046004c02f80010032001c8f488270f82122c7e0898d00de029c08a8bbb03ce13044d28053807a24da00cc8cf15860164280802300be000402080890d06014c74692850cc632142e28e850aae03fc25080191985014e04b805f000247a441387d105e6008c09b80590a02)))) (q (q (ReplayFast.packedGroup 6 0xd404386e3178244c201fc01305a63d2c0898027012611fc7bc8dfd05160004041843f04ba0d8c00d911b01ae027c02a89e4803b004c013809308fe3de46fe8017051612bc333801d0102020c21f825d06c6006c64f80d7020201d42a482d523f2021a00ec013004e024c7bc8017095e199c6fe8001009e02ac1b0845705e2021401f801d0112152416a80a50d5e448460482a300e502260098f5d07ae064c0af403f8026013c0138dfd002e024c7bc80ab06c20bc404284af0cce115c01f805d112e134c655834305aa02243ba80a5a5f60572044c01305aa15241a1845706c20a2c000839d021a048c0708d91081a3f4c0528157011202542b88a8f1b0502ae0098093051612bc333805d193e0dec2108035003a32ac2a482d5010e3ef40cd8202810f000409888ef00aa27b427589e6806b1084056401d80262f143538c08802f004c01384af0cce017401e9229006a005c0498087193e00b41a480ab003a013c818837b07e20ff4056d3770f1610c404240ab81ba12dc58f80ba805b004c124913d0059021e0098363068244f421f4017802600d4914803d004e12bc46b805d002e024c043807505ae2714818843e810f021c4fa89cd2279024e009826c810f0dec0278b9d04ce04043724017802600d4914803d004e12bc33388d700ba0d8c21f8017227a40c475780930d5e0b5c7ae83ff0f16077c02bc4972762309a01ac013245200f401384af0cce37f46188b831eda096420a828f072200d402b91e505ae021c0098f5d2452009c2578667178208443c540919cf23a1c1a38e8a80af004c12c8027087d00d60098f6d170612bc333836307220e2c1cb843f002a479401a801302be2c7c9ac90ed0266159c39e86a70f1500d60098271040e30a4200813313ed009e0098dfd000200d402b80270956478c7f484af20ee33d402e80ab05163d246188ab11eb61054147803d24523d1c1c881c3040e040440e82df015a30a40999073092e187c04191e50e360b6c048818c815b004c1c88b8705ae0b6c14381988157004c01a8027095e017402b80ab007a48a40569197015e418497882d7075a0d141c480f523e64ffc1038b77036902b600980ab245213040138fe91bfa00041bc8367015a022c0c68041191a120a057c0ab007a009c7f4803516ba48a4257805d23c6465c1a08455049244f407193f70426020404182df03d22ddc30f840718be303a056c035004e12ac02b8dfd025102ae00980570a92004c0138035119e3fa48f180571bfa000405590dd25a63cfc7a6869d040a070c16f82d50776297c202809f011646ca055c0131bfa00d402b80271fd2233c00080ad01561b1c16a8a92815b00042b180ab8026063413b808b144a32b46db405f86d6017a04fc013048a02c2049c03d173d009e0098057006a37f40008fb3013e02ac80984d921ba27cc059809301f6075c16d8026812702cc80984d913e6130486e90770002024c02a88cf0026045c05682db015e1084237839109d628aa059cd5b044a0212057c01305b605dc21092b0815b004c0834093802602b405788dd17060a3c1c88cf505b6024a056c0af12ae175c4a840ab802600d44678fb300ae37f4000812b015602b45ae82d50163152447740ad9bfa000401a8057015604ac04f88cf20ee3ce487685c3015a02be00985591b2102b64a989570b92254204fc013119e015c6fe8001112e04ac04f922905aa1524039409f9bfa000401a8057112e02ac09588cf1f6613047b080af013e02b2057c013011606342b184ee8157004c05540ad900e360204fc03509563ecc23a8dfd0002025400981c880e7004c05588ee80af00d401b84af156e3d7402e805700e614d46fa881d1fe60de41b981ce80e7004c7ae80351f663d2c02b92bf02b62adc26084af1ec2189431a829f1bfa000463682db00e6024c21781171956464428b8e8d068e0662049c00100e6156427740738026063404a8e8880af004c7ae815b156e130401a8fb3095e3d843128f4b053e37f400083d7030e3d7c74c8f571c2a088453c9073092e3fcc30f81eb01060b6c01f819906a2024c010811505c6015c19a87a70e9a1f042ac8f651ca100d60098dfd000200d43fb8f4b156e3d7483b84a9053e14ec0ad807307ae061c74c81f91eae478c7f481f716ba385403c8cf50632170c0cc807d022a024e7048dcb01b63832039c013006a3d7455b853b0fee12a483b8f4b006e37f42c6807305a6017c70a809301d2464403c809f002e44f47578b8315622c643c48f8f01f9027e0099191156e02044b1804b06f2324464f8caf01f9024e0098dfd006a1fdc7a58ab71eba41dc039853b05a638542548001025643b40d885c3029a019413480d3011b004c13b82ba80cb004c6fe87f702563d7455b853b0b1a12a47a58557000201945c18f6d16321e24391808d022e04546ea804109ee2082046cdfd0fee12a4095807c80cb019406986c5022e045451c864d1ba2275c969835880e7004c29d84a9000232ac95a83f7025643b414585c300ca05d40b840658026026201ac01300ca225c049858d007611f483b84a9202600d4070815b0aae37f4039877f0ee6275c021808d031e115c03c828f03dd0236009842120ee404c01d93010982225c6fe800101da119c63382d702260d7c5f191c5092e029427a88f91b22015408b81730352) (q (ReplayFast.packedGroup 6 0x3d740ad8f4b053e4ad458a85b1009a3de431a85f10d0e136c8c8805f0a2d018e2568027002a013c7c68057095611ec355805900963d740ad8f4b053e4ad458a85b1009a3de402e8635221a145c1d1805fa25e0242025c019000200740254057804e00540278f8d08f61aac25584ad0032000400e80231abe125c29680571af6285c2dc8d7f0cba01646be8d810df6287202bc4ab002a1aac6af84970a5a12d42098511002a1aac6af8497096a0902013c01508f61aac04081b9004e357c24b84f500320004255855724f5009e256847b004e0054041862301021aac25580190002007402b805900972f0c02540598ef614e44f940579e963d74117865a8097017400c8001003a005c6be8a1d142e16e46bf8b750cba30546bd4027802602044fa80150d56017400c8001003a2ac412c828b046e08e4618828f047616c47a58391096e040434881ab081a04841438d768033011c8d2848900620064033401d8116007200fc01304b2417c7bb8f5b07a5007600e801f00263fa40c685630026005483b8f8d119e3fa40598f33031a009c02584ab08e61cbc0e2404b8d8e19242688b06804f004c77e81a118fe31ec2b191e90082465c363882b168e2cc4278837d167a212439487250b06043c2db85bb14ea1e644298ec6803f004c736801f002a16a400984a300d647a44138fad069612440798602803f004c00e8041002a18d425785571cda128c324818d1412309427b88331042178417c401d8026005400e8e6f00261b6c4138fad00d616a473680f31971007600e801f002a16a416788cf004e161c25584af08e618d4016d1e90b7220b45968b1d0f3a13942ed4027803e005479980130166063439385630d8e2b6402c849a803f004c766401d8026007400a88cf003e161c799818d0cce0a0200fc01323d2209c42c87b1003e12bc33380271d92156414280b51be206e401684f71646069a016c19b0c11009e00982a3212a069c71b816b115d0076251801f002a16a42f1801d1ffa160c8ed84730c6a0acc30188850f7201c40ad854309ea4c2a00ec013119e0b3c251801d0b0e009c9ec867100c626a2013c5e3094620ca00ec0130782063200bc013028100560098017004e37f400082cf003a00f482c9229095200b451c8b8304b20a3c1c88f5b00fa005402582bb0b06161c099818d249a00e2025c013002a37f400b801d20b212a401382cf007a48a40168a3904b20a3c1c88b830096161c0c68a1b0071005600980651bfa005c00e90590952009c167803d245200b451c8c31000200547db807d0152012e0098dfd002e007482c84a9004e0b3c01e9229005a28e46188fb704b20a3c1c88ab11706017c44b84d90b1a012c3c486e302be4d645df404b8e7a1ba402b402da5a63db40164015803a48a400b9059095237f401382cf0b06161c5ae8a3904b2004c6188ab1170610547ad821f087e021400a81c303da488c02540659bfa000413b801d2452005c7ae853b256a385401382cf00e601d40d8813b00c901d6009801d245201cc7ae803d004e37f48c880e9044600b40278b8302bd01ce00b8f5d0a76009c7ab931500971b4c1ba8496803b004c00b80870b02161c03a80731bfa0a2c01382cf000228e496987850eee022480992c7193e034c1b2836306c200746559191034e073c042937b00aa0d642498c990e0a0e0200ec013002e021c2c380751bfa0a2c01382cf14724b4c03980890076404c9638c9f06c2024c1b187770f0a2e840098bb10096063c168801d14bd024e2a980eb27660202044c013000204ac04c4087802601d40398dfd0516009c1678017000228e45bf92d31ec23cfc86e8f4d0d9e1a7423f80d30cea003c15d8081010647cc0f692e507620b444cb4075802637f41458027059e005c254847900ea3d8450a4075802612a414582cf0f022852039c0131bfa0a2c01382cf002e01cc2548479142a1e047b04073802601cc6fe800104ee0a2c01382cf002e01d451c808713ea020c1788363193e1b5c80985870b02022c06340878026009c1678a39002e003c027847f193e1b741b082f105f501d655b9301007e01d4321864d1d1501d613b8a2880e737f4004403f80260f5a00bc013004e37f400084af11ae005c558807300ea09dc360803f18c233042d68a2480eb004c6418c4f0d9631fa039c013245237f400b8ab106f21b0401384af11ae00040398c830b7231fc2f180a305ba020c89e9281007e01544a34073802648a46fe80171562009c25788d7000209dc04a808b007e2fa46248f5f1eae1a6a01fc6c10b72289a01ac4e7143d00760098410802f004c2558dfd002e009c2578667003a003c01b803b08ea27d4040843f0a920b5461c83630aba1e0c3ba803525a6029201ac0130eea1e0c16a8549051600043ac834d14be0eec04588cf2366027a00ec013004e024c6fe8017051612bc333805d08fe3de400e82d31e96044c01f804f006a0d843ac82f1010a01d4043807301121df49f781d714c2440c477408980020224603912101d223bc3cf805514ce0ef44f04089873a41741e140878026044c169800125a61e0c3ba8a5f0776025a03ac01302260b4c145805d0002114403a92d30eea297c13b89e480eb004c169828b00e601d40f4839d01d2301a03ac20725020f0a039c01302260b4c1458e3b13c900d664f837b0842) (ReplayFast.packedGroup 6 0x163400a801d074611cc95a8e150b6216cc83b8f8d119e3d741ef80430c6200ec177804a804f001400781d1003a0e8c7a58f5d001212a432e862516fe024c04682da803b233c00e800f0032000408b8015253600147ae815b1e9602440048565031213bc2fd86c30982015424292030b7252aa00ec005119e002400781d1003200048c8812b015e006400080152536003c2b2892f037a12a44a140058012001400780190002005408b856509de1304013929b003a16e40f3802d007a11ec04485e30c6e028c3c791b6804f0014004800f003200040208483105621a4a05804f104e21642b2811709de1304013809300e2074400a865d011241dc4678a091f1a018c0de80b524f204ac0dc8095031e016a004c00f00320022002c00f00320012009c01318e1026e009809a817b004c21640b780260552059c01318a102c6009827c815f004c15d409d80260272056c01312f902ae00982ec8153004c5b540a58026388a04fc0130d1102660098ad6812f004c79140958026069a049c01303190246009905e811b004c95f40898026365a043c01312e901f6009866e80eb004c48b407380262452038c0131799019600988a480c7004c6ca405f802620c202cc0130cd1015e00987e880ab004c71b404f80263592026c0130c9500e600982d2806b004c16a402d8026360a00fc0130afd00760098d98802f004c261400f8026003c00b8f4b1ebe3a647ae8019002a417c467801d08e6007c01a8587095207dc0fc8b7f01661c745028319031a0c14189401f8026007c00780171eba056c7a5829f1ebe4c5474c8019000200542d4802d034e00e47d48e3280731c148f4855904c900b600c82770001007e0098015003a11cc00788cf0032005c7a5905f1ebe3d5c000801f006a09dc0098ec7050a37ba00fc013002a0074239800f002e3d7c74c8f571eba00640008587095207dc0fc8b7f01661c7418c852302a50076009800f002e3d7c98a8f571eba12ac25692030b0e07b41ba8ff30ccd005e009800f002e12ac2c3801f002a41dc46791e30aae3ff400c8001003a00b450989c3007a11ec260805509dd00b6009828b0472417c7ad828f0b6629cc1c889f30226029408c9447010a0484971401f8026003c00b84ab0b0e199c256401780260064000801d002e007c6cb4023806a12a4514401f802a0064000801d002e007c00785a923d220b43ce8c2d1b6e161c7f484af1b6a18d454e401f8026000413b8d96802f004c00a80190002007400b89c30b6609a400780231e6602cc00f8649005a160c25489f3063207ec0ca402d8032000400b8023003e005479988cf08e61cbc013c6c70ac60622011c00f0b0e12bc31a8013002a003c7f4929b0b0e0064000801d119e11cc2d48023005a3662011c019000209dc00b401f80260d4200bc013001e233c00a84730032005c12c828b17063ed47ad801f051e16cc79c83910b06161c25489f30072063417e8312802f004c00788cf002a11cc01a85870952005c172818c802f1924514400f801e0064000801d0046005c013801508e6233c01a804d003d008e0098027095e005401185b3001e11cc00c80011e963d7495a905f119e00d402780571e721b0c36a836306c2057c9869191011a09dc0098e6b0ab2062202bc013003247c409592592322057a027c013002a006482f80350002189432e8b5d257e3ce40958f4f18da0b6c1a84027801e12a401380130032000400e800f002a233c94d8473009a007c02780571cda190c74540578026013c32686371cdd013e0098a2904ee03fc737404d80260a7c7a580f31af9009e009800f119e12a400a84730032000400e80271aea005c6be864d145203cc00f4027801e005483b8f8d119e12a42ab80230b6611cc00c8001256a009c7a791910b1a385428b803b0e4601042808820807718c43b082ef092a443c01d4027802600540118f4b047e006482f92b51eba003c83b8f8d119e12a42d9847308ee04ac01380430c621d84177804b20f214f45ed92bf0072305c0a9404b8b1a2efc0d88b89007700ec62e8789245a401a01dc01318ce119c1af9006804f41dc00c80010d7a02cc3b9876f14121ccc1ce81b1023a0dec61f828517e1008e0098015001e11cc00c800100460a2c0138f4b1eba01a420988cf006a12a401d868900660b4c2c6812b03260fdc1fd84010a2201e462e85b50cf61a7c3c4839d0e6618a465d804d010500ee009800f002a11cc00c800100460a2c01388cf006a12a42ab929b006604ac000803b0ff206f201dc0130516000401182e504e500d679d869f1e7a236c01a8a22804f004c0078019000200746ba8d730516008c6be864d06b60064000801d0d9635fc020801508e612a432e8d811e661b1c1ae8bfd1441003e009801900020074013800f006e00f401d80831ae635d46a882dd018635f2013c013095a017425580190002007400a847b0d56009c027804d1f1a3de40258ab1051608dc02c8f4b1afa017c5ba80571af5017e8978d7e80af004c6ba80f3111229ec6bf86fb1831012e0098027002a013c7c6847b0d5612ac25680190002015c02c804b1e962c5495a823f00be0dcc6178c451882319c619875904ee12ea02fc4ab095a009c00a804f1f1a015c23d86ab00b2012c58a8063092e0e8c2568027002a013c7c68057095611ec35580590096))) (q (ReplayFast.packedGroup 6 0xe40dc81c311261e5a003c69300d6026a001c0050002000c008873f001a001c4458899057e005c0074007800e00ec0068a6500ce1a4a003c6fb002219440068bd30bd2204c9d74003801a000c14f8011002a299427b80228007000400380031eba0072003c00100060034003801d80822262003c007001a056c00a8bd3002229943288c4d1fdd001e0068007000500560208002800f010400a4003801a0004023829f0022006c003907723c6020401a81c30062004c7e5800321e1006e000800b00ca00b434987e2802f00042c440158002226437d8a648003001400a8001001a006200acf5f00220014000808b0013007c01540018062011c7e5801700520014008800108fe1354004807d00b2161402890770102020c04c81c70c3e125c29a85330006040c00e92b88007129c546802100062a5a004c017000211fc26a84cf000a00240238fcb0052027439f8bdb002a42540408083044a06e40e380430176260400d862b0b4a1784803804f094e2a3454b806f094643aa00ac73f008e02dc252924b25d201fa000c001002e001400a800908e60124209806909ba00bc02c8025017900be0348017008e41dc84a808115de071c05d801a804b1cfc05b87352945000600b8005002a00a423d847d007a00042678025005e019c53b402f846e00d2012c01700a60014004804700fa01640289077017608ec04b4017801a019c00280170016019461b89b1005a128c012802f0e7e00dc9648cc70096133404e8c3b00b100de3db88830f5e001400b800b0bd200340328031094626c461b801100ce36942d4847f063628d461d8dc0805f0014005800d00ca00b40128011002e128c44d857500fa05943288b5d00921b1c9808b4080570284019402980563f6a011c651019d0076210846321e1004e017805e801b0014030800d007e00b42ba8029008a004404f87e3093e226a006c03700c200140088013000e3d7c03d802d146a003436f8c9c80270114030800500ce004c7af90a300f626c461b802d0bea00342f48517063a14041d08569276a20bc3eb87f3271647aa009c005008a004c030801d005a1f8c0be82b9256a003200ec045000a3a640068e1500461cfc00e805d0139008e0098fc318c6162403e8b58803b00141c3815b262a01140098e99001a037c8cb83651c2a41dc228801d03d207dc1cd8fc5010900768cb93151d3200341c3815b004601547a5803700b6018c11b801d08f9008e01c8023004d018e0318797003e0e8408a88d280c7004c2ac82b8808b0184002801119522a3401d899f006e3a6498a8f5f007e011400687c911160e8405393b524361f4c554900d232e0a4c02fc05f00b5018600280610021016e02d806280cf165c002809a80cb002c50c4001a40a000201ec03d0001018e52b800080bf049c000405b85060002029c11f000100c60188000805700ac000402f805e0002023c04700010126024805280af156405a405582760882028d0a103fd013e0048ae8809b0024092404b80122b42020c08b002100f602380668027004c008403b8012263201cc00910a100ce0048844805b002441e402780121f72010c009107d007e13b8010802f002c4cf4011800a021c002802700ae004403a80b3078202f2008c005004e015c0328137004201cc008801700990046904818b0a1630ec7d18011017211fc2a385ed0355005e0028087004e015c01080731ebe005c04d80b30162002402f8065026e04d464a87b70fce0944692801e80430014004805f004e015c0598021009a05a4016842b002d00b6002800900be00840268169010e009c02b80371d3201dc006829f01b50086002802700ae13dc043800900be02cc0109315002e05fc0cf4027800a021c005805103a202a42f48f4b053e3d7401380730012017c0888021011e01340c98015066e0032013c005001601440e880a9000a002402f800b006e009c26087cf1bea0132013c0050016480c00ec0510915006602880a8802b18d4056809c801f1cfc03e8fc3015a2a42004c00f0012002c00a8019002e021c00e800d004e01cc0bd849f005a013476984c1140500b6043807300460032013c00f0012002c028909a80470ac406d401d802a006465580168033003c0308008802b003c1cf8008801f01b4000800f003211a400a806d0002022c6f9808680333d5c007806d000210745328bd31be500560458072801f3f04036848a8013002405480570012286415289b1186e011c02484d7000e1f8c007857520ee233c4fa917d04f6089c2c5817d1509003e4cf84a101b2015a004c9b1186e003c0008f4f0011003e7a7899f0aa21f8a004c0ab000d001600a8005003a41dc7c680191e9602447ae800f03a2000408b8009013e00cc01c812b0326100403c80271b3a0802004c00f0032000408b8015000a007483b8f8d119e3d2c0488f5d006e002409b81d1256a08fc04a803b074638540118473004e12bc016858d0d7a1cc43b9876f1822450c5c4820104c200f40ec804109260efc4e740418bb2173c4ef403d84be281201dc00f0032000408b801d000a3d747a5800903a23d3c504812b16fe024c04680a50d8e24a2011c009000a4ad404a80151e9608fc00e90771f1a233c00c80911eba003c0e883a31c2a11cc0118027095e163401687730ede304428f8254805b003c0e88005095e) (q (ReplayFast.packedGroup 2 0x4004800d17a6011c041808100ce0b740dc801b038613dc026800b000e000a005c06700763fdc01340098002222c008800d00ce2264116808b008e002c3f1800f0101000e00180bd001a000c53284a70066027402e8011232e005416e80c309fa002400940158002226404280830372015c023400f8002) (ReplayFast.packedGroup 0 0x2800d0006006400040038002004404580028003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37044 : (runProg 6 (evenMask 217) (s37044,get4 s37044 0) p37044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h35 h44 h47 h52 h71 h85 h98 h99 h102 h103 h108 h111 h116 h118
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u36 := (R u52 (R u44 (R u35 Z1826 35) 44) 52)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u47 (R u37 (R u35 Z1969 35) 37) 47)
  have u43 := (R u47 (R u44 (R u35 Z2175 35) 44) 47)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s37044 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z826,Z5361,Z826,Z826⟩,⟨Z1546,(R Z6224 u118 118),Z1546,Z1546⟩,⟨Z2775,(R Z7269 u118 118),Z2775,Z2775⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z3814,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨Z1027,Z5477,Z1027,Z1027⟩,⟨(R (R (R (R u35 (R Z1786 u33 33) 35) u36 36) u39 39) u43 43),Z6486,(R (R (R (R u35 (R Z1786 u33 33) 35) u36 36) u39 39) u43 43),(R (R (R (R u35 (R Z1786 u33 33) 35) u36 36) u39 39) u43 43)⟩,⟨(R u121 Z2937 121),Z7466,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4981 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1219,(R (R Z5761 u36 36) u43 43),Z1219,Z1219⟩,⟨(R u47 (R u37 Z2291 37) 47),(R Z6776 u118 118),(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,Z3175⟩,⟨⟨Z690,Z5089,Z690,Z690⟩,⟨(R u27 Z1397 27),Z5954,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2475,Z6945,Z2475,Z2475⟩,Z3307⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z907,Z5387,Z907,Z907⟩,⟨(R u91 Z1584 91),Z6290,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2837,Z7308,Z2837,Z2837⟩⟩,⟨⟨(R u8 (R Z378 u7 7) 8),Z3873,(R u8 (R Z378 u7 7) 8),(R u8 (R Z378 u7 7) 8)⟩,⟨(R u21 Z1096 21),Z5500,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1914 37),Z6606,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u121 Z2975 121),Z7520,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z602,Z5005,Z602,Z602⟩,⟨(R Z1252 u72 72),(R Z5793 u43 43),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2350,Z6804,Z2350,Z2350⟩,(R Z3210 u118 118)⟩,⟨⟨Z712,Z5141,Z712,Z712⟩,⟨(R u21 Z1455 21),Z5987,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u121 Z2525 121),(R Z6989 u118 118),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3337⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3691,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨Z929,Z5408,Z929,Z929⟩,⟨Z1629,Z6328,Z1629,Z1629⟩,⟨(R u52 Z2865 52),Z7351,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z471,Z4918,Z471,Z471⟩,⟨Z1112,Z5647,Z1112,Z1112⟩,⟨Z2117,(R Z6704 u118 118),Z2117,Z2117⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7664 u118 118),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z643 u5 5),Z5026,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1344,(R Z5832 u43 43),Z1344,Z1344⟩,⟨(R Z2376 u102 102),Z6862,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3265⟩,⟨⟨Z751,Z5177,Z751,Z751⟩,⟨Z1505,Z6042,Z1505,Z1505⟩,⟨(R Z2642 u116 116),Z7177,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3413⟩⟩,⟨⟨⟨Z187,Z3749,Z187,Z187⟩,⟨(R u91 Z979 91),Z5447,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1650,Z6396,Z1650,Z1650⟩,⟨Z2895,(R Z7408 u118 118),Z2895,Z2895⟩⟩,⟨⟨Z498,Z4947,Z498,Z498⟩,⟨(R u21 Z1163 21),(R Z5725 u43 43),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R Z2220 u99 99) u108 108),Z6748,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z3132 121),(R Z7730 u118 118),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z674,Z5044,Z674,Z674⟩,⟨(R u91 Z1379 91),Z5852,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u47 (R u44 Z2440 44) 47),Z6916,(R u47 (R u44 Z2440 44) 47),(R u47 (R u44 Z2440 44) 47)⟩,Z3281⟩,⟨⟨(R u8 Z794 8),Z5315,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1521,(R Z6092 u118 118),Z1521,Z1521⟩,⟨Z2700,Z7207,Z2700,Z2700⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3591,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z830,Z5367,Z830,Z830⟩,⟨Z1550,Z6236,Z1550,Z1550⟩,⟨Z2779,Z7282,Z2779,Z2779⟩⟩,⟨⟨(R u8 Z364 8),Z3821,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨(R Z1037 u116 116),(R Z5484 u43 43),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u98 Z1857 98),Z6501,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u121 Z2941 121),Z7478,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4986,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1229,(R (R Z5767 u36 36) u43 43),Z1229,Z1229⟩,⟨(R u101 Z2310 101),Z6781,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3187⟩,⟨⟨Z700,Z5095,Z700,Z700⟩,⟨(R u91 Z1421 91),Z5964,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2482 u108 108) u111 111),Z6953,(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩,Z3312⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z911,(R Z5393 u43 43),Z911,Z911⟩,⟨(R u91 Z1591 91),Z6301,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2847,(R Z7317 u118 118),Z2847,Z2847⟩⟩,⟨⟨(R u1 Z415 1),Z3890,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u21 Z1100 21),Z5506,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2054,(R Z6618 u118 118),Z2054,Z2054⟩,⟨(R u121 Z2979 121),Z7544,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z612,Z5009,Z612,Z612⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5805,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2354,Z6823,Z2354,Z2354⟩,(R u47 Z3221 47)⟩,⟨⟨Z716,Z5160,Z716,Z716⟩,⟨Z1477,Z6008,Z1477,Z1477⟩,⟨Z2541,(R Z7013 u118 118),Z2541,Z2541⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3703,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z933,Z5414,Z933,Z933⟩,⟨Z1634,Z6344,Z1634,Z1634⟩,⟨(R u52 Z2870 52),Z7375,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z480,(R Z4929 u43 43),Z480,Z480⟩,⟨Z1132,Z5656,Z1132,Z1132⟩,⟨(R u44 Z2130 44),Z6712,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u52 Z3070 52),Z7676,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨Z654,(R Z5032 u43 43),Z654,Z654⟩,⟨Z1350,Z5838,Z1350,Z1350⟩,⟨(R Z2381 u102 102),(R Z6881 u118 118),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3269⟩,⟨⟨(R u71 Z758 71),Z5187,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1509,Z6054,Z1509,Z1509⟩,⟨(R u52 Z2649 52),Z7186,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3420⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3754,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z989,Z5457,Z989,Z989⟩,⟨Z1654,Z6452,Z1654,Z1654⟩,⟨(R (R Z2908 u116 116) u118 118),Z7426,(R (R Z2908 u116 116) u118 118),(R (R Z2908 u116 116) u118 118)⟩⟩,⟨⟨Z504,Z4953,Z504,Z504⟩,⟨Z1183,Z5735,Z1183,Z1183⟩,⟨(R u44 Z2239 44),Z6753,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z3142 121),Z7806,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z678,Z5049,Z678,Z678⟩,⟨(R u91 Z1383 91),Z5858,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u47 Z2444 47),Z6924,(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3290⟩,⟨⟨Z804,Z5321,Z804,Z804⟩,⟨Z1531,Z6096,Z1531,Z1531⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7227,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3599,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z859 65),Z5372,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1558 27),Z6250,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2813,Z7293,Z2813,Z2813⟩⟩,⟨⟨(R u8 Z368 8),Z3833,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R Z1041 u116 116),Z5490,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1885 37),Z6510,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2945 121),Z7501,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z576,(R Z4994 u43 43),Z576,Z576⟩,⟨Z1236,(R Z5779 u36 36),Z1236,Z1236⟩,⟨(R Z2325 u111 111),(R Z6790 u118 118),(R Z2325 u111 111),(R Z2325 u111 111)⟩,Z3197⟩,⟨⟨Z704,Z5100,Z704,Z704⟩,⟨(R u91 Z1425 91),Z5970,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2486 u108 108) u111 111),Z6971,(R (R Z2486 u108 108) u111 111),(R (R Z2486 u108 108) u111 111)⟩,Z3316⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3661,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z918,Z5399,Z918,Z918⟩,⟨(R u91 Z1598 91),Z6306,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2857 u103 103),Z7335,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u65 Z437 65),Z4909,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u21 Z1104 21),Z5591,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z2086 u33 33) u43 43),Z6624,(R (R Z2086 u33 33) u43 43),(R (R Z2086 u33 33) u43 43)⟩,⟨Z2998,(R Z7564 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R Z616 u108 108),(R Z5014 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5820 u43 43),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2359,Z6831,Z2359,Z2359⟩,Z3239⟩,⟨⟨Z720,(R Z5168 u43 43),Z720,Z720⟩,⟨Z1496,Z6022,Z1496,Z1496⟩,⟨(R u98 Z2577 98),Z7025,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3373⟩⟩,⟨⟨⟨Z141,Z3727,Z141,Z141⟩,⟨(R u27 Z945 27),Z5427,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1642,Z6358,Z1642,Z1642⟩,⟨Z2874,Z7387,Z2874,Z2874⟩⟩,⟨⟨Z485,Z4937,Z485,Z485⟩,⟨(R Z1142 u85 85),(R Z5682 u43 43),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2150,Z6717,Z2150,Z2150⟩,⟨(R Z3100 u116 116),Z7687,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z665 u69 69),Z5036,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1356,Z5843,Z1356,Z1356⟩,⟨(R u47 (R (R Z2404 u39 39) u43 43) 47),Z6902,(R u47 (R (R Z2404 u39 39) u43 43) 47),(R u47 (R (R Z2404 u39 39) u43 43) 47)⟩,Z3273⟩,⟨⟨Z777,(R Z5214 u43 43),Z777,Z777⟩,⟨Z1513,Z6060,Z1513,Z1513⟩,⟨(R u52 Z2656 52),Z7191,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3443⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3767,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1003,Z5463,Z1003,Z1003⟩,⟨Z1658,Z6464,Z1658,Z1658⟩,⟨(R u57 Z2929 57),Z7433,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z509,Z4959,Z509,Z509⟩,⟨(R Z1196 u85 85),Z5743,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 (R (R Z2248 u36 36) u43 43) 44),Z6762,(R u44 (R (R Z2248 u36 36) u43 43) 44),(R u44 (R (R Z2248 u36 36) u43 43) 44)⟩,⟨(R u121 Z3150 121),Z7817,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z682,Z5056,Z682,Z682⟩,⟨(R u91 Z1388 91),Z5863,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2448 44),Z6931,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3299⟩,⟨⟨Z810,Z5326,Z810,Z810⟩,⟨Z1537,Z6174,Z1537,Z1537⟩,⟨(R (R Z2748 u85 85) u118 118),Z7236,(R (R Z2748 u85 85) u118 118),(R (R Z2748 u85 85) u118 118)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,(R Z5378 u36 36),Z892,Z892⟩,⟨(R u27 Z1566 27),Z6264,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2830 u39 39),Z7301,(R Z2830 u39 39),(R Z2830 u39 39)⟩⟩,⟨⟨(R u8 Z372 8),Z3854,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5494,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1907 37),Z6526,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u57 Z2955 57),Z7511,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z586,Z5000,Z586,Z586⟩,⟨Z1245,(R Z5789 u43 43),Z1245,Z1245⟩,⟨Z2341,Z6795,Z2341,Z2341⟩,(R Z3206 u118 118)⟩,⟨⟨Z708,Z5127,Z708,Z708⟩,⟨(R u91 Z1429 91),Z5982,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2511 u33 33),Z6980,(R Z2511 u33 33),(R Z2511 u33 33)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3668,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z924,Z5403,Z924,Z924⟩,⟨Z1621,Z6319,Z1621,Z1621⟩,⟨Z2861,Z7342,Z2861,Z2861⟩⟩,⟨⟨(R u65 Z450 65),Z4914,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1108,Z5601,Z1108,Z1108⟩,⟨(R u121 Z2102 121),Z6666,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7640 u118 118),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z631,(R Z5018 u36 36),Z631,Z631⟩,⟨Z1321,(R Z5825 u43 43),Z1321,Z1321⟩,⟨Z2367,Z6838,Z2367,Z2367⟩,(R Z3260 u111 111)⟩,⟨⟨Z724,Z5172,Z724,Z724⟩,⟨Z1501,Z6028,Z1501,Z1501⟩,⟨(R u52 (R u35 Z2600 35) 52),Z7036,(R u52 (R u35 Z2600 35) 52),(R u52 (R u35 Z2600 35) 52)⟩,Z3380⟩⟩,⟨⟨⟨Z175,Z3743,Z175,Z175⟩,⟨(R u91 Z970 91),Z5436,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1646,Z6372,Z1646,Z1646⟩,⟨(R u52 Z2878 52),Z7399,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z491,Z4943,Z491,Z491⟩,⟨(R (R Z1146 u85 85) u118 118),Z5700,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u98 Z2163 98),Z6725,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u57 Z3106 57),Z7711,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z670 u69 69),Z5040,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1365 27),Z5848,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u47 (R u44 Z2436 44) 47),Z6909,(R u47 (R u44 Z2436 44) 47),(R u47 (R u44 Z2436 44) 47)⟩,Z3277⟩,⟨⟨(R u8 Z785 8),Z5294,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1517,Z6072,Z1517,Z1517⟩,⟨(R u52 Z2665 52),Z7200,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3449⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3799,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1016,(R Z5470 u36 36),Z1016,Z1016⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6472,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u121 Z2933 121),Z7442,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4964,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u8 Z1209 8),Z5749,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 Z2281 37),Z6767,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3168,(R Z7852 u118 118),Z3168,Z3168⟩⟩,⟨⟨Z686,Z5079,Z686,Z686⟩,⟨(R u91 Z1392 91),Z5871,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2452 44),Z6938,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3303⟩,⟨⟨Z819,Z5348,Z819,Z819⟩,⟨Z1541,Z6202,Z1541,Z1541⟩,⟨Z2766,(R Z7245 u118 118),Z2766,Z2766⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z827 u72 72),Z5364,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1547,Z6226,Z1547,Z1547⟩,⟨Z2776,Z7270,Z2776,Z2776⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z3816,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨Z1029,Z5478,Z1029,Z1029⟩,⟨(R (R (R (R u35 (R Z1787 u33 33) 35) u36 36) u39 39) u43 43),Z6488,(R (R (R (R u35 (R Z1787 u33 33) 35) u36 36) u39 39) u43 43),(R (R (R (R u35 (R Z1787 u33 33) 35) u36 36) u39 39) u43 43)⟩,⟨(R u121 Z2938 121),Z7467,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4983 u43 43),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u8 Z1220 8),(R (R Z5763 u36 36) u43 43),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u37 Z2294 37),Z6777,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3176⟩,⟨⟨Z691,Z5090,Z691,Z691⟩,⟨(R u27 Z1399 27),Z5955,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2476,Z6947,Z2476,Z2476⟩,Z3308⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z908,(R Z5390 u43 43),Z908,Z908⟩,⟨(R u91 Z1585 91),Z6292,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2839,Z7309,Z2839,Z2839⟩⟩,⟨⟨Z406,Z3875,Z406,Z406⟩,⟨(R u21 Z1097 21),Z5503,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1915 37),Z6607,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u121 Z2976 121),Z7521,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z603,Z5006,Z603,Z603⟩,⟨(R Z1253 u72 72),Z5796,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2351,Z6805,Z2351,Z2351⟩,Z3211⟩,⟨⟨Z713,Z5144,Z713,Z713⟩,⟨(R u21 Z1456 21),Z5998,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u121 Z2529 121),Z6990,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3341⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3692,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z930,Z5409,Z930,Z930⟩,⟨Z1630,(R Z6338 u118 118),Z1630,Z1630⟩,⟨(R u52 Z2866 52),Z7352,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z472,Z4919,Z472,Z472⟩,⟨Z1113,Z5648,Z1113,Z1113⟩,⟨(R u44 Z2118 44),(R Z6706 u118 118),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z3052,Z7665,Z3052,Z3052⟩⟩,⟨⟨Z645,(R Z5029 u43 43),Z645,Z645⟩,⟨Z1345,(R Z5833 u43 43),Z1345,Z1345⟩,⟨(R Z2377 u102 102),(R Z6871 u118 118),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3266⟩,⟨⟨(R u71 Z752 71),Z5181,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1506,Z6044,Z1506,Z1506⟩,⟨(R (R Z2644 u99 99) u116 116),Z7180,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3415⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3750,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z980 91),Z5450,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1651,Z6398,Z1651,Z1651⟩,⟨Z2905,Z7409,Z2905,Z2905⟩⟩,⟨⟨Z499,Z4948,Z499,Z499⟩,⟨(R Z1173 u7 7),(R Z5727 u43 43),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),Z6749,(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩,⟨(R u121 Z3136 121),(R Z7731 u118 118),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z675,Z5045,Z675,Z675⟩,⟨(R u91 Z1380 91),Z5853,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u47 (R u44 Z2441 44) 47),Z6917,(R u47 (R u44 Z2441 44) 47),(R u47 (R u44 Z2441 44) 47)⟩,Z3282⟩,⟨⟨(R u8 Z795 8),Z5316,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1524,Z6093,Z1524,Z1524⟩,⟨(R u37 Z2703 37),Z7209,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z5369,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1551,Z6238,Z1551,Z1551⟩,⟨Z2806,(R Z7290 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u8 Z365 8),Z3823,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1038 u116 116),(R Z5485 u43 43),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R Z1869 u99 99) u108 108) u116 116),Z6502,(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z1869 u99 99) u108 108) u116 116)⟩,⟨(R u121 Z2942 121),(R Z7486 u118 118),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z560,Z4987,Z560,Z560⟩,⟨Z1231,(R Z5774 u36 36),Z1231,Z1231⟩,⟨(R u101 Z2311 101),Z6782,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3188⟩,⟨⟨Z701,Z5096,Z701,Z701⟩,⟨(R u91 Z1422 91),Z5966,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2483 u108 108) u111 111),(R Z6956 u118 118),(R (R Z2483 u108 108) u111 111),(R (R Z2483 u108 108) u111 111)⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z913,(R Z5394 u43 43),Z913,Z913⟩,⟨(R u91 Z1592 91),Z6302,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2853 u103 103),Z7318,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u1 Z417 1),Z4905,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u21 Z1101 21),Z5507,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R Z6619 u118 118),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2980 121),Z7545,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z613 u108 108),Z5010,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5811,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2355,(R Z6826 u118 118),Z2355,Z2355⟩,(R u47 Z3225 47)⟩,⟨⟨Z717,Z5162,Z717,Z717⟩,⟨Z1483,(R Z6018 u118 118),Z1483,Z1483⟩,⟨Z2548,Z7014,Z2548,Z2548⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3707,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z934,Z5415,Z934,Z934⟩,⟨Z1635,Z6346,Z1635,Z1635⟩,⟨(R u52 Z2871 52),Z7376,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z481,Z4932,Z481,Z481⟩,⟨Z1133,Z5659,Z1133,Z1133⟩,⟨(R u44 Z2133 44),Z6714,(R u44 Z2133 44),(R u44 Z2133 44)⟩,⟨(R u52 (R u44 Z3072 44) 52),Z7677,(R u52 (R u44 Z3072 44) 52),(R u52 (R u44 Z3072 44) 52)⟩⟩,⟨⟨Z656,(R Z5033 u43 43),Z656,Z656⟩,⟨Z1351,Z5839,Z1351,Z1351⟩,⟨(R u47 Z2385 47),(R Z6882 u118 118),(R u47 Z2385 47),(R u47 Z2385 47)⟩,Z3270⟩,⟨⟨(R u71 Z761 71),Z5189,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1510,Z6055,Z1510,Z1510⟩,⟨(R u52 Z2651 52),Z7187,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3433⟩⟩,⟨⟨⟨Z247,Z3756,Z247,Z247⟩,⟨Z992,Z5459,Z992,Z992⟩,⟨Z1655,Z6461,Z1655,Z1655⟩,⟨(R Z2909 u118 118),Z7428,(R Z2909 u118 118),(R Z2909 u118 118)⟩⟩,⟨⟨Z506,Z4955,Z506,Z506⟩,⟨(R u71 Z1184 71),Z5736,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u44 Z2242 44),Z6756,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z3143 121),Z7807,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z679,Z5051,Z679,Z679⟩,⟨(R u91 Z1384 91),Z5860,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u47 Z2445 47),Z6926,(R u47 Z2445 47),(R u47 Z2445 47)⟩,Z3292⟩,⟨⟨Z806,Z5323,Z806,Z806⟩,⟨Z1533,Z6098,Z1533,Z1533⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7230,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3602,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z866 65),(R (R Z5374 u36 36) u43 43),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1559 27),Z6261,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2824,Z7295,Z2824,Z2824⟩⟩,⟨⟨(R u8 Z369 8),Z3835,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u21 Z1047 21),Z5491,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z6512,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩,⟨(R u57 Z2949 57),Z7504,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u44 Z578 44),Z4995,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1238,(R Z5780 u36 36),Z1238,Z1238⟩,⟨Z2329,Z6791,Z2329,Z2329⟩,Z3200⟩,⟨⟨Z705,Z5115,Z705,Z705⟩,⟨(R u91 Z1426 91),Z5971,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2487 u108 108),Z6974,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z920,Z5400,Z920,Z920⟩,⟨Z1606,Z6308,Z1606,Z1606⟩,⟨(R Z2858 u103 103),Z7337,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u65 Z441 65),Z4910,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u21 Z1105 21),Z5594,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u121 Z2093 121),Z6628,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2999,(R Z7565 u118 118),Z2999,Z2999⟩⟩,⟨⟨(R Z617 u108 108),(R Z5015 u36 36),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5821 u43 43),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2361,Z6833,Z2361,Z2361⟩,Z3246⟩,⟨⟨Z721,(R Z5169 u43 43),Z721,Z721⟩,⟨(R Z1498 u85 85),Z6023,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u98 Z2587 98),Z7026,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3375⟩⟩,⟨⟨⟨Z149,Z3729,Z149,Z149⟩,⟨(R u27 Z954 27),Z5431,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1643,Z6369,Z1643,Z1643⟩,⟨Z2875,(R Z7395 u118 118),Z2875,Z2875⟩⟩,⟨⟨Z486,Z4940,Z486,Z486⟩,⟨(R (R Z1143 u85 85) u118 118),(R Z5683 u43 43),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u98 Z2152 98),Z6719,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R Z3101 u108 108),Z7706,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z666 u69 69),Z5037,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1357,Z5844,Z1357,Z1357⟩,⟨(R u47 (R Z2406 u39 39) 47),Z6903,(R u47 (R Z2406 u39 39) 47),(R u47 (R Z2406 u39 39) 47)⟩,Z3274⟩,⟨⟨(R u8 Z779 8),Z5217,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1514,Z6069,Z1514,Z1514⟩,⟨(R u52 Z2658 52),Z7194,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3445⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3773,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u52 Z1004 52),(R (R Z5465 u36 36) u43 43),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u98 Z1752 98),Z6469,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u121 Z2930 121),Z7436,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z510,Z4960,Z510,Z510⟩,⟨Z1201,Z5744,Z1201,Z1201⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6763,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z3158,(R Z7840 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z683,(R Z5065 u43 43),Z683,Z683⟩,⟨(R u91 Z1389 91),Z5865,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2449,Z6932,Z2449,Z2449⟩,Z3300⟩,⟨⟨Z813,Z5329,Z813,Z813⟩,⟨Z1538,Z6186,Z1538,Z1538⟩,⟨Z2757,Z7237,Z2757,Z2757⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3614,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z898,(R Z5379 u36 36),Z898,Z898⟩,⟨(R u27 Z1572 27),Z6270,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2832 u39 39),(R Z7304 u118 118),(R Z2832 u39 39),(R Z2832 u39 39)⟩⟩,⟨⟨(R u8 Z373 8),Z3861,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5496,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1908 37),Z6530,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u57 Z2956 57),Z7514,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z592,Z5001,Z592,Z592⟩,⟨(R Z1248 u72 72),(R Z5790 u43 43),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2342,Z6798,Z2342,Z2342⟩,Z3207⟩,⟨⟨Z709,Z5136,Z709,Z709⟩,⟨(R u91 Z1430 91),Z5984,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2516 121),Z6981,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3325⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3670,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z925,Z5404,Z925,Z925⟩,⟨Z1622,Z6320,Z1622,Z1622⟩,⟨Z2862,Z7345,Z2862,Z2862⟩⟩,⟨⟨Z455,Z4915,Z455,Z455⟩,⟨Z1109,Z5606,Z1109,Z1109⟩,⟨(R u121 Z2106 121),Z6670,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7641,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z5021 u43 43),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1324,(R Z5828 u43 43),Z1324,Z1324⟩,⟨Z2368,Z6857,Z2368,Z2368⟩,(R Z3262 u111 111)⟩,⟨⟨Z725,Z5174,Z725,Z725⟩,⟨Z1502,Z6034,Z1502,Z1502⟩,⟨(R u52 (R u35 Z2604 35) 52),Z7173,(R u52 (R u35 Z2604 35) 52),(R u52 (R u35 Z2604 35) 52)⟩,Z3394⟩⟩,⟨⟨⟨Z176,Z3745,Z176,Z176⟩,⟨(R u91 Z971 91),Z5441,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1647,Z6378,Z1647,Z1647⟩,⟨Z2879,Z7400,Z2879,Z2879⟩⟩,⟨⟨Z492,(R Z4944 u43 43),Z492,Z492⟩,⟨(R Z1147 u118 118),Z5703,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z2166 u108 108),(R Z6728 u118 118),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z3111 57),(R Z7720 u118 118),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z671,Z5041,Z671,Z671⟩,⟨(R u27 Z1372 27),Z5849,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u47 Z2437 47),Z6911,(R u47 Z2437 47),(R u47 Z2437 47)⟩,Z3278⟩,⟨⟨(R u8 Z788 8),Z5301,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1518,Z6078,Z1518,Z1518⟩,⟨(R u52 (R Z2668 u36 36) 52),Z7201,(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,Z3469⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z3810,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1018,(R Z5471 u36 36),Z1018,Z1018⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R Z6481 u118 118),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u121 Z2934 121),Z7443,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4965,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u8 Z1211 8),Z5750,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u37 Z2285 37),Z6768,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3172⟩,⟨⟨Z687,Z5083,Z687,Z687⟩,⟨(R u91 Z1393 91),Z5872,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2453 44),Z6940,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3304⟩,⟨⟨Z822,Z5350,Z822,Z822⟩,⟨Z1543,Z6204,Z1543,Z1543⟩,⟨Z2770,Z7246,Z2770,Z2770⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z828 u72 72),(R Z5365 u43 43),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1548,Z6228,Z1548,Z1548⟩,⟨Z2777,Z7271,Z2777,Z2777⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z3817,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨Z1032,(R Z5481 u43 43),Z1032,Z1032⟩,⟨(R (R (R u35 (R Z1788 u33 33) 35) u36 36) u39 39),Z6490,(R (R (R u35 (R Z1788 u33 33) 35) u36 36) u39 39),(R (R (R u35 (R Z1788 u33 33) 35) u36 36) u39 39)⟩,⟨(R u121 Z2939 121),(R Z7476 u118 118),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4984,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u8 Z1221 8),(R (R Z5764 u36 36) u43 43),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u37 Z2296 37),Z6778,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3178⟩,⟨⟨Z698,Z5091,Z698,Z698⟩,⟨(R u27 Z1400 27),Z5956,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2477,Z6948,Z2477,Z2477⟩,Z3309⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z909,(R Z5391 u43 43),Z909,Z909⟩,⟨(R u91 Z1586 91),Z6294,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2841,Z7312,Z2841,Z2841⟩⟩,⟨⟨(R u1 Z408 1),Z3881,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u21 Z1098 21),Z5504,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2011,Z6608,Z2011,Z2011⟩,⟨(R u121 Z2977 121),Z7540,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z605,Z5007,Z605,Z605⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5797,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2352,Z6818,Z2352,Z2352⟩,(R u47 Z3214 47)⟩,⟨⟨Z714,Z5146,Z714,Z714⟩,⟨Z1470,Z6000,Z1470,Z1470⟩,⟨(R u121 Z2532 121),Z6991,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3351⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3694,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨Z931,Z5412,Z931,Z931⟩,⟨Z1631,(R Z6340 u118 118),Z1631,Z1631⟩,⟨Z2868,Z7371,Z2868,Z2868⟩⟩,⟨⟨Z475,Z4920,Z475,Z475⟩,⟨Z1114,Z5650,Z1114,Z1114⟩,⟨(R u44 Z2121 44),(R Z6708 u118 118),(R u44 Z2121 44),(R u44 Z2121 44)⟩,⟨(R u52 (R u44 Z3066 44) 52),Z7666,(R u52 (R u44 Z3066 44) 52),(R u52 (R u44 Z3066 44) 52)⟩⟩,⟨⟨Z647,(R Z5030 u43 43),Z647,Z647⟩,⟨Z1347,(R Z5834 u43 43),Z1347,Z1347⟩,⟨(R Z2379 u102 102),Z6872,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3267⟩,⟨⟨Z753,Z5183,Z753,Z753⟩,⟨Z1507,Z6046,Z1507,Z1507⟩,⟨(R (R Z2645 u99 99) u116 116),Z7182,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3417⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3752,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z982 91),Z5452,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1652,Z6400,Z1652,Z1652⟩,⟨(R (R Z2906 u116 116) u118 118),Z7410,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨Z500,Z4949,Z500,Z500⟩,⟨(R u71 Z1180 71),(R Z5728 u43 43),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u44 Z2235 44),Z6750,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z3137 121),Z7732,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z676,Z5047,Z676,Z676⟩,⟨(R u91 Z1381 91),Z5854,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u47 (R u44 Z2442 44) 47),Z6920,(R u47 (R u44 Z2442 44) 47),(R u47 (R u44 Z2442 44) 47)⟩,Z3283⟩,⟨⟨(R u8 Z797 8),(R Z5319 u43 43),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1526,Z6094,Z1526,Z1526⟩,⟨(R u37 Z2706 37),Z7213,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3596,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u21 (R u1 Z842 1) 21),Z5370,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1552,Z6246,Z1552,Z1552⟩,⟨Z2808,(R Z7291 u118 118),Z2808,Z2808⟩⟩,⟨⟨(R u8 Z366 8),Z3824,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R Z1039 u116 116),(R Z5487 u43 43),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1875 37),Z6503,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u121 Z2943 121),(R Z7487 u118 118),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z565,Z4989,Z565,Z565⟩,⟨Z1232,(R Z5775 u36 36),Z1232,Z1232⟩,⟨(R u101 Z2320 101),Z6785,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3194⟩,⟨⟨Z702,Z5098,Z702,Z702⟩,⟨(R u91 Z1423 91),Z5968,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2484 u108 108) u111 111),Z6957,(R (R Z2484 u108 108) u111 111),(R (R Z2484 u108 108) u111 111)⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z914,Z5397,Z914,Z914⟩,⟨(R u91 Z1596 91),Z6303,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2855 u103 103),Z7319,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u1 Z424 1),Z4906,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u21 Z1102 21),Z5508,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),(R Z6620 u118 118),(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2981 121),(R Z7554 u118 118),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z614 u108 108),Z5011,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5818 u43 43),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2356,Z6827,Z2356,Z2356⟩,(R u47 Z3231 47)⟩,⟨⟨Z718,(R Z5165 u43 43),Z718,Z718⟩,⟨(R Z1494 u85 85),(R Z6020 u118 118),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u52 Z2554 52),Z7015,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3359⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3725,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z5416,Z935,Z935⟩,⟨Z1640,Z6354,Z1640,Z1640⟩,⟨(R u52 Z2872 52),(R Z7385 u118 118),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z482,Z4933,Z482,Z482⟩,⟨Z1135,Z5660,Z1135,Z1135⟩,⟨(R Z2142 u34 34),Z6715,(R Z2142 u34 34),(R Z2142 u34 34)⟩,⟨Z3091,(R Z7685 u118 118),Z3091,Z3091⟩⟩,⟨⟨Z657,(R Z5034 u43 43),Z657,Z657⟩,⟨Z1354,Z5840,Z1354,Z1354⟩,⟨(R u47 Z2392 47),Z6883,(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3271⟩,⟨⟨(R u71 Z764 71),Z5191,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1511,Z6056,Z1511,Z1511⟩,⟨(R u52 Z2652 52),Z7188,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3437⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3757,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1001,Z5461,Z1001,Z1001⟩,⟨Z1656,Z6462,Z1656,Z1656⟩,⟨(R Z2910 u116 116),(R Z7431 u118 118),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z507,Z4957,Z507,Z507⟩,⟨(R u71 Z1193 71),Z5737,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u44 (R (R Z2244 u36 36) u43 43) 44),Z6758,(R u44 (R (R Z2244 u36 36) u43 43) 44),(R u44 (R (R Z2244 u36 36) u43 43) 44)⟩,⟨(R u121 Z3144 121),(R Z7815 u118 118),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z680,Z5052,Z680,Z680⟩,⟨(R u91 Z1385 91),Z5861,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2446 44),(R Z6929 u118 118),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3295⟩,⟨⟨Z807,Z5324,Z807,Z807⟩,⟨Z1534,Z6100,Z1534,Z1534⟩,⟨(R u101 Z2738 101),Z7232,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3604,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z878 u85 85),(R Z5376 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1560 27),Z6262,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2827 u39 39),Z7296,(R Z2827 u39 39),(R Z2827 u39 39)⟩⟩,⟨⟨(R u8 Z370 8),Z3837,(R u8 Z370 8),(R u8 Z370 8)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5492,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1901 101),(R Z6522 u118 118),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2950 57),(R Z7509 u118 118),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u44 Z580 44),Z4996,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1240,(R Z5783 u36 36),Z1240,Z1240⟩,⟨Z2333,Z6792,Z2333,Z2333⟩,Z3203⟩,⟨⟨Z706,Z5116,Z706,Z706⟩,⟨(R u91 Z1427 91),Z5972,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2488,Z6976,Z2488,Z2488⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z921,Z5401,Z921,Z921⟩,⟨Z1616,Z6317,Z1616,Z1616⟩,⟨Z2859,(R Z7340 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z443 65),Z4912,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1106,Z5596,Z1106,Z1106⟩,⟨(R u121 Z2096 121),(R Z6662 u118 118),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7635,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z618,(R Z5016 u36 36),Z618,Z618⟩,⟨Z1307,(R Z5822 u43 43),Z1307,Z1307⟩,⟨Z2362,(R Z6836 u118 118),Z2362,Z2362⟩,(R Z3258 u111 111)⟩,⟨⟨Z722,(R Z5170 u43 43),Z722,Z722⟩,⟨(R Z1499 u85 85),Z6024,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2589 u116 116) u118 118),(R Z7034 u118 118),(R (R Z2589 u116 116) u118 118),(R (R Z2589 u116 116) u118 118)⟩,Z3376⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3730,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u91 Z964 91),Z5432,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1644,Z6370,Z1644,Z1644⟩,⟨(R u52 Z2876 52),(R Z7396 u118 118),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z488,Z4941,Z488,Z488⟩,⟨(R (R Z1144 u85 85) u118 118),Z5691,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u98 Z2160 98),Z6720,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7709 u118 118),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R Z668 u69 69),Z5038,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1358,Z5845,Z1358,Z1358⟩,⟨(R u47 (R (R Z2407 u39 39) u43 43) 47),Z6905,(R u47 (R (R Z2407 u39 39) u43 43) 47),(R u47 (R (R Z2407 u39 39) u43 43) 47)⟩,Z3275⟩,⟨⟨(R u8 Z782 8),Z5256,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1515,Z6070,Z1515,Z1515⟩,⟨(R u52 Z2660 52),Z7196,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3446⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3793,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u52 Z1005 52),(R Z5468 u36 36),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u98 Z1753 98),Z6470,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u121 Z2931 121),Z7438,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z511,Z4962,Z511,Z511⟩,⟨Z1206,Z5747,Z1206,Z1206⟩,⟨Z2276,Z6764,Z2276,Z2276⟩,⟨Z3166,(R Z7841 u118 118),Z3166,Z3166⟩⟩,⟨⟨Z684,Z5073,Z684,Z684⟩,⟨(R u91 Z1390 91),Z5869,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2450,Z6934,Z2450,Z2450⟩,Z3301⟩,⟨⟨Z815,Z5336,Z815,Z815⟩,⟨Z1539,Z6188,Z1539,Z1539⟩,⟨Z2758,Z7240,Z2758,Z2758⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨Z35,Z3615,Z35,Z35⟩,⟨Z904,(R Z5380 u36 36),Z904,Z904⟩,⟨Z1577,(R Z6282 u118 118),Z1577,Z1577⟩,⟨Z2834,Z7305,Z2834,Z2834⟩⟩,⟨⟨(R u8 (R Z374 u7 7) 8),Z3866,(R u8 (R Z374 u7 7) 8),(R u8 (R Z374 u7 7) 8)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5498,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1909 37),Z6532,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R u121 Z2973 121),Z7516,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z593,Z5003,Z593,Z593⟩,⟨(R Z1250 u72 72),(R Z5791 u43 43),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2345,Z6800,Z2345,Z2345⟩,(R Z3208 u118 118)⟩,⟨⟨Z710,Z5139,Z710,Z710⟩,⟨Z1446,Z5985,Z1446,Z1446⟩,⟨(R u121 Z2519 121),Z6984,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3326⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3689,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z926,Z5405,Z926,Z926⟩,⟨Z1626,Z6325,Z1626,Z1626⟩,⟨Z2863,Z7347,Z2863,Z2863⟩⟩,⟨⟨Z459,Z4916,Z459,Z459⟩,⟨Z1110,(R Z5628 u43 43),Z1110,Z1110⟩,⟨(R u121 Z2109 121),Z6672,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7642,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z640 u5 5),Z5024,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1325,(R Z5829 u43 43),Z1325,Z1325⟩,⟨Z2371,(R Z6860 u118 118),Z2371,Z2371⟩,(R Z3263 u111 111)⟩,⟨⟨Z727,Z5175,Z727,Z727⟩,⟨Z1503,Z6038,Z1503,Z1503⟩,⟨(R u35 Z2606 35),Z7174,(R u35 Z2606 35),(R u35 Z2606 35)⟩,Z3397⟩⟩,⟨⟨⟨Z181,Z3746,Z181,Z181⟩,⟨(R u91 Z973 91),Z5443,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1648,(R Z6390 u118 118),Z1648,Z1648⟩,⟨Z2893,Z7403,Z2893,Z2893⟩⟩,⟨⟨Z495,Z4945,Z495,Z495⟩,⟨Z1148,Z5705,Z1148,Z1148⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),Z6729,(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩,⟨(R u57 Z3112 57),Z7721,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z672,Z5042,Z672,Z672⟩,⟨(R u27 Z1377 27),Z5850,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u47 Z2438 47),(R Z6914 u118 118),(R u47 Z2438 47),(R u47 Z2438 47)⟩,Z3279⟩,⟨⟨Z789,Z5303,Z789,Z789⟩,⟨Z1519,Z6080,Z1519,Z1519⟩,⟨(R u52 (R Z2670 u36 36) 52),Z7203,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3475⟩⟩,⟨⟨⟨(R u71 Z343 71),Z3811,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨Z1021,(R Z5473 u43 43),Z1021,Z1021⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z6482 u118 118),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u121 Z2935 121),Z7462,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4979,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u8 Z1217 8),Z5751,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u47 (R u37 Z2287 37) 47),Z6771,(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,Z3173⟩,⟨⟨Z688,Z5084,Z688,Z688⟩,⟨Z1394,Z5946,Z1394,Z1394⟩,⟨(R u44 Z2454 44),(R Z6943 u118 118),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3305⟩,⟨⟨(R Z824 u72 72),Z5357,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1544,Z6210,Z1544,Z1544⟩,⟨Z2771,Z7247,Z2771,Z2771⟩,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z829 u72 72),Z5366,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1549,Z6234,Z1549,Z1549⟩,⟨Z2778,(R Z7280 u118 118),Z2778,Z2778⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3820,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1036,(R Z5483 u43 43),Z1036,Z1036⟩,⟨(R (R (R u35 (R Z1791 u33 33) 35) u39 39) u43 43),Z6492,(R (R (R u35 (R Z1791 u33 33) 35) u39 39) u43 43),(R (R (R u35 (R Z1791 u33 33) 35) u39 39) u43 43)⟩,⟨(R u121 Z2940 121),Z7477,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4985,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1228,(R (R Z5765 u36 36) u43 43),Z1228,Z1228⟩,⟨(R u101 Z2307 101),Z6779,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3181⟩,⟨⟨Z699,(R Z5094 u43 43),Z699,Z699⟩,⟨(R u27 Z1401 27),Z5962,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2481,Z6951,Z2481,Z2481⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z910,(R Z5392 u43 43),Z910,Z910⟩,⟨(R u91 Z1590 91),Z6296,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2845,Z7314,Z2845,Z2845⟩⟩,⟨⟨(R u1 Z411 1),Z3883,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u21 Z1099 21),Z5505,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z2032 u36 36) u39 39),(R Z6617 u118 118),(R (R Z2032 u36 36) u39 39),(R (R Z2032 u36 36) u39 39)⟩,⟨(R u121 Z2978 121),(R Z7543 u118 118),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z608,Z5008,Z608,Z608⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5798,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2353,Z6821,Z2353,Z2353⟩,(R u47 Z3219 47)⟩,⟨⟨Z715,Z5159,Z715,Z715⟩,⟨Z1476,Z6006,Z1476,Z1476⟩,⟨(R Z2537 u97 97),Z7010,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3696,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z932,Z5413,Z932,Z932⟩,⟨Z1632,Z6342,Z1632,Z1632⟩,⟨Z2869,(R Z7374 u118 118),Z2869,Z2869⟩⟩,⟨⟨Z478,Z4921,Z478,Z478⟩,⟨Z1115,(R Z5653 u36 36),Z1115,Z1115⟩,⟨(R u44 Z2129 44),Z6710,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u52 (R u44 Z3069 44) 52),(R Z7675 u118 118),(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩,⟨⟨Z648,(R Z5031 u43 43),Z648,Z648⟩,⟨Z1348,(R Z5836 u43 43),Z1348,Z1348⟩,⟨(R Z2380 u102 102),Z6873,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3268⟩,⟨⟨(R u71 Z755 71),Z5184,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1508,Z6053,Z1508,Z1508⟩,⟨(R u52 Z2648 52),(R Z7185 u118 118),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3418⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3753,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z985,(R Z5456 u43 43),Z985,Z985⟩,⟨Z1653,Z6450,Z1653,Z1653⟩,⟨(R (R Z2907 u116 116) u118 118),Z7423,(R (R Z2907 u116 116) u118 118),(R (R Z2907 u116 116) u118 118)⟩⟩,⟨⟨Z501,Z4951,Z501,Z501⟩,⟨(R u71 Z1182 71),Z5734,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u44 Z2236 44),Z6752,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z3138 121),(R Z7805 u118 118),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z677,Z5048,Z677,Z677⟩,⟨(R u91 Z1382 91),Z5857,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u47 Z2443 47),Z6921,(R u47 Z2443 47),(R u47 Z2443 47)⟩,Z3284⟩,⟨⟨Z800,Z5320,Z800,Z800⟩,⟨Z1528,Z6095,Z1528,Z1528⟩,⟨(R u37 Z2708 37),Z7214,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3598,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z5371,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1554 27),Z6248,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2811,Z7292,Z2811,Z2811⟩⟩,⟨⟨(R u8 Z367 8),Z3825,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R Z1040 u116 116),Z5488,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1876 37),Z6504,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u121 Z2944 121),Z7488,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u44 Z574 44),Z4990,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1234,(R Z5776 u36 36),Z1234,Z1234⟩,⟨(R u101 Z2322 101),Z6787,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3196⟩,⟨⟨Z703,Z5099,Z703,Z703⟩,⟨(R u91 Z1424 91),Z5969,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2485 u111 111),Z6958,(R Z2485 u111 111),(R Z2485 u111 111)⟩,Z3315⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z916,Z5398,Z916,Z916⟩,⟨(R u91 Z1597 91),Z6304,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2856 u103 103),Z7332,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4908,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 Z1103 21),Z5587,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z6622,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2982 121),Z7555,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z5013 u36 36) u43 43),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5819 u43 43),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2358,Z6828,Z2358,Z2358⟩,Z3233⟩,⟨⟨Z719,(R Z5166 u43 43),Z719,Z719⟩,⟨(R Z1495 u85 85),Z6021,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2559,(R Z7024 u118 118),Z2559,Z2559⟩,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3726,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z941 27),Z5417,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1641,Z6356,Z1641,Z1641⟩,⟨Z2873,Z7386,Z2873,Z2873⟩⟩,⟨⟨Z484,Z4935,Z484,Z484⟩,⟨Z1138,Z5661,Z1138,Z1138⟩,⟨(R u98 Z2148 98),Z6716,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z7686 u118 118),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z660,(R Z5035 u43 43),Z660,Z660⟩,⟨Z1355,Z5841,Z1355,Z1355⟩,⟨(R u47 (R (R Z2403 u39 39) u43 43) 47),Z6901,(R u47 (R (R Z2403 u39 39) u43 43) 47),(R u47 (R (R Z2403 u39 39) u43 43) 47)⟩,Z3272⟩,⟨⟨(R Z773 u111 111),Z5196,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1512,Z6058,Z1512,Z1512⟩,⟨(R u52 Z2654 52),Z7190,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3441⟩⟩,⟨⟨⟨(R u8 Z262 8),Z3763,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u52 Z1002 52),Z5462,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1657,Z6463,Z1657,Z1657⟩,⟨(R (R Z2911 u116 116) u118 118),Z7432,(R (R Z2911 u116 116) u118 118),(R (R Z2911 u116 116) u118 118)⟩⟩,⟨⟨Z508,(R Z4958 u43 43),Z508,Z508⟩,⟨(R u71 Z1194 71),Z5741,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u44 (R (R Z2245 u36 36) u43 43) 44),(R Z6761 u118 118),(R u44 (R (R Z2245 u36 36) u43 43) 44),(R u44 (R (R Z2245 u36 36) u43 43) 44)⟩,⟨(R u121 Z3149 121),(R Z7816 u118 118),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z681,Z5053,Z681,Z681⟩,⟨(R u91 Z1387 91),Z5862,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2447 44),Z6930,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3296⟩,⟨⟨Z809,Z5325,Z809,Z809⟩,⟨Z1535,Z6170,Z1535,Z1535⟩,⟨(R u101 Z2740 101),(R Z7235 u118 118),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3610,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,(R Z5377 u36 36),Z883,Z883⟩,⟨(R u27 Z1564 27),Z6263,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2829 u39 39),Z7299,(R Z2829 u39 39),(R Z2829 u39 39)⟩⟩,⟨⟨(R u8 Z371 8),Z3841,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5493,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R Z6524 u118 118),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨(R u57 Z2953 57),Z7510,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u44 Z583 44),Z4998,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1242,(R Z5787 u36 36),Z1242,Z1242⟩,⟨Z2339,Z6794,Z2339,Z2339⟩,(R Z3205 u118 118)⟩,⟨⟨Z707,Z5125,Z707,Z707⟩,⟨(R u91 Z1428 91),Z5974,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u57 Z2490 57),(R Z6979 u118 118),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3321⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3666,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z922,Z5402,Z922,Z922⟩,⟨Z1620,Z6318,Z1620,Z1620⟩,⟨(R u52 Z2860 52),Z7341,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4913 u43 43),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1107,Z5599,Z1107,Z1107⟩,⟨(R u121 Z2100 121),(R Z6664 u118 118),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7637,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z624,(R Z5017 u36 36),Z624,Z624⟩,⟨Z1319,(R Z5824 u43 43),Z1319,Z1319⟩,⟨Z2365,Z6837,Z2365,Z2365⟩,Z3259⟩,⟨⟨Z723,(R Z5171 u43 43),Z723,Z723⟩,⟨Z1500,Z6026,Z1500,Z1500⟩,⟨(R u52 (R u35 Z2597 35) 52),(R Z7035 u118 118),(R u52 (R u35 Z2597 35) 52),(R u52 (R u35 Z2597 35) 52)⟩,Z3378⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3742,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u91 Z967 91),(R Z5435 u43 43),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1645,Z6371,Z1645,Z1645⟩,⟨(R u52 Z2877 52),Z7397,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z489,(R Z4942 u36 36),Z489,Z489⟩,⟨(R (R Z1145 u85 85) u118 118),Z5696,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u98 Z2161 98),Z6723,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7710,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R Z669 u69 69),Z5039,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1363 27),Z5847,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2435,Z6906,Z2435,Z2435⟩,Z3276⟩,⟨⟨Z783,Z5266,Z783,Z783⟩,⟨Z1516,Z6071,Z1516,Z1516⟩,⟨(R u52 Z2662 52),(R Z7199 u118 118),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3447⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3794,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u52 Z1008 52),(R Z5469 u36 36),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u98 Z1754 98),Z6471,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u121 Z2932 121),(R Z7441 u118 118),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z515 27),Z4963,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u8 Z1207 8),Z5748,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u47 (R u37 Z2278 37) 47),Z6765,(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,⟨Z3167,Z7842,Z3167,Z3167⟩⟩,⟨⟨Z685,Z5077,Z685,Z685⟩,⟨(R u91 Z1391 91),Z5870,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2451,Z6935,Z2451,Z2451⟩,Z3302⟩,⟨⟨Z816,Z5346,Z816,Z816⟩,⟨Z1540,Z6190,Z1540,Z1540⟩,⟨Z2764,Z7242,Z2764,Z2764⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3616,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z906,(R Z5382 u43 43),Z906,Z906⟩,⟨(R u91 Z1580 91),Z6286,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2836,Z7306,Z2836,Z2836⟩⟩,⟨⟨(R u8 (R Z377 u7 7) 8),Z3868,(R u8 (R Z377 u7 7) 8),(R u8 (R Z377 u7 7) 8)⟩,⟨Z1095,Z5499,Z1095,Z1095⟩,⟨(R u37 Z1913 37),Z6605,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u121 Z2974 121),(R Z7519 u118 118),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z596,(R Z5004 u43 43),Z596,Z596⟩,⟨(R Z1251 u72 72),(R Z5792 u43 43),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2348,(R Z6803 u118 118),Z2348,Z2348⟩,(R Z3209 u118 118)⟩,⟨⟨Z711,(R Z5140 u43 43),Z711,Z711⟩,⟨Z1447,Z5986,Z1447,Z1447⟩,⟨(R u121 Z2523 121),Z6986,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3327⟩⟩,⟨⟨⟨Z88,Z3690,Z88,Z88⟩,⟨Z927,Z5406,Z927,Z927⟩,⟨Z1628,Z6326,Z1628,Z1628⟩,⟨(R u52 Z2864 52),(R Z7350 u118 118),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z469,Z4917,Z469,Z469⟩,⟨Z1111,Z5636,Z1111,Z1111⟩,⟨(R Z2112 u97 97),(R Z6702 u118 118),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7661,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z642 u5 5),Z5025,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1330,(R Z5831 u43 43),Z1330,Z1330⟩,⟨Z2374,Z6861,Z2374,Z2374⟩,Z3264⟩,⟨⟨(R u47 Z728 47),Z5176,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨Z1504,Z6040,Z1504,Z1504⟩,⟨(R (R Z2641 u99 99) u116 116),Z7176,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3412⟩⟩,⟨⟨⟨Z182,Z3747,Z182,Z182⟩,⟨(R u91 Z977 91),(R Z5446 u43 43),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1649,Z6394,Z1649,Z1649⟩,⟨Z2894,Z7405,Z2894,Z2894⟩⟩,⟨⟨Z496,Z4946,Z496,Z496⟩,⟨(R u21 Z1152 21),Z5721,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R Z2219 u108 108) u111 111),Z6730,(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨(R u57 Z3118 57),Z7722,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z673,Z5043,Z673,Z673⟩,⟨(R u91 Z1378 91),Z5851,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u47 Z2439 47),Z6915,(R u47 Z2439 47),(R u47 Z2439 47)⟩,Z3280⟩,⟨⟨(R u8 Z791 8),Z5304,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1520,(R Z6090 u118 118),Z1520,Z1520⟩,⟨(R u52 (R Z2673 u36 36) 52),Z7204,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,Z3488⟩⟩,⟨⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z3813,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨Z1026,Z5474,Z1026,Z1026⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z6484 u118 118),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u121 Z2936 121),(R Z7465 u118 118),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4980,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u8 Z1218 8),Z5752,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u47 (R u37 Z2290 37) 47),Z6773,(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,Z3174⟩,⟨⟨Z689,Z5085,Z689,Z689⟩,⟨(R u27 Z1395 27),Z5953,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2455,Z6944,Z2455,Z2455⟩,Z3306⟩,⟨⟨(R Z825 u72 72),Z5359,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1545,(R Z6222 u118 118),Z1545,Z1545⟩,⟨Z2774,Z7266,Z2774,Z2774⟩,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37044 ok37044)
