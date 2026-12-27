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
private def s27010 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6346436651858344083484) (lf 57349) (lf 57349)) (node (lf 95119098552483) (lf 9298276037806919712880) (lf 95119098552483) (lf 95119098552483)) (node (lf 13960290440) (lf 8117360110635189665818) (lf 13960290440) (lf 13960290440)) (lf 141303956283577)) (node (node (lf 5436088333) (lf 963864889531924520) (lf 5436088333) (lf 5436088333)) (node (lf 103915728511117) (lf 806241101060374560) (lf 103915728511117) (lf 103915728511117)) (node (lf 105180088500219139439820828) (lf 8781641085360360095824) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 70926621089889)) (node (node (lf 88520954929301) (lf 8855247897879028072492) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466535) (lf 6051198663690790535176) (lf 1466535) (lf 1466535)) (lf 2007269) (lf 3260709)) (node (node (lf 121506840682645) (lf 1035945574522470458) (lf 121506840682645) (lf 121506840682645)) (node (lf 139101174472877) (lf 9445453618654073847820) (lf 139101174472877) (lf 139101174472877)) (lf 1144046262788374758) (lf 3285391))) (node (node (node (lf 1409392645) (lf 9297933718055750565916) (lf 1409392645) (lf 1409392645)) (node (lf 6912598055) (lf 1112492471180820488) (lf 6912598055) (lf 6912598055)) (node (lf 16107839688) (lf 8117306070738196004896) (lf 16107839688) (lf 16107839688)) (lf 16846250171)) (node (node (lf 14161240211) (lf 7084387486198430908456) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 1112519960850972708) (lf 16040452263) (lf 16040452263)) (lf 1008927827197329564) (lf 141304224555201)) (node (node (lf 10404224882845128286226) (lf 963886880033243180) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416622745) (lf 6493974564656153624584) (lf 12416622745) (lf 12416622745)) (lf 8121016361) (lf 3277117)) (node (node (lf 4228112411) (lf 9372026958916594040896) (lf 4228112411) (lf 4228112411)) (node (lf 12953575599) (lf 8117504218126684389388) (lf 12953575599) (lf 12953575599)) (lf 16175194321) (lf 963856092365029400))) (node (node (node (lf 1122439) (lf 9150539909450900865052) (lf 1122439) (lf 1122439)) (node (lf 92919941079177) (lf 806241099718197260) (lf 92919941079177) (lf 92919941079177)) (node (lf 16443482325) (lf 9445723845626832846880) (lf 16443482325) (lf 16443482325)) (lf 16980549821)) (node (node (lf 99516339658901) (lf 963886879764807720) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751766697) (lf 1153018270221000752) (lf 106114751766697) (lf 106114751766697)) (lf 8657838161) (lf 3326211)) (node (node (lf 18143888236565) (lf 9372026947921477763116) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224227824150620029082) (lf 9445525674049088651272) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16846282987) (lf 3244363)) (node (node (lf 4362346521) (lf 1008923978503028820) (lf 4362346521) (lf 4362346521)) (node (lf 96718788228421268019740704) (lf 9445453623052120358932) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 2056439) (lf 7822194189957278826520))) (node (node (node (lf 9887797121271134789636) (lf 9372062967922403770396) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1342130966965354530) (lf 806232304161914900) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1794139) (lf 7674692308155511570480) (lf 1794139) (lf 1794139)) (lf 70927023841401)) (node (node (lf 14429659287) (lf 8855464068462118993960) (lf 14429659287) (lf 14429659287)) (node (lf 103916265447589) (lf 1112519964609069148) (lf 103916265447589) (lf 103916265447589)) (lf 123709823778976) (lf 3178773)) (node (node (lf 33537050976269) (lf 1008923976355545140) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221912093) (lf 7674512144379207122956) (lf 35738221912093) (lf 35738221912093)) (lf 1957999) (lf 3277149)) (node (node (lf 1008911880453062808) (lf 9150612004428334268512) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 7121298999747529801888) (lf 8781641052375011262484) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16712114389) (lf 963886878691065880)))) (node (node (node (node (lf 286739) (lf 8264898035527627112476) (lf 286739) (lf 286739)) (node (lf 95119098552453) (lf 806221308240166920) (lf 95119098552453) (lf 95119098552453)) (node (lf 181426532859980) (lf 8117414153830718210074) (lf 181426532859980) (lf 181426532859980)) (lf 136905708437688)) (node (node (lf 5436219401) (lf 9150359772062875484200) (lf 5436219401) (lf 5436219401)) (node (lf 12684992677) (lf 1112503467907874848) (lf 12684992677) (lf 12684992677)) (lf 105181121531399715324264476) (lf 116061638510497148659695712)) (node (node (lf 101715631349909) (lf 8264979109117012951084) (lf 101715631349909) (lf 101715631349909)) (node (lf 2023615) (lf 8117233999950018412552) (lf 2023615) (lf 2023615)) (lf 1892455) (lf 3244331)) (node (node (lf 103914386137229) (lf 963886881375420480) (lf 103914386137229) (lf 103914386137229)) (node (lf 9298023808194401697964) (lf 8117306059743079727116) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1974385) (lf 3424627))) (node (node (node (lf 10000343173) (lf 8855247889082935050268) (lf 10000343173) (lf 10000343173)) (node (lf 11745419427) (lf 1112510063367127048) (lf 11745419427) (lf 11745419427)) (node (lf 14698586323) (lf 7674638256163890004000) (lf 14698586323) (lf 14698586323)) (lf 70926889361469)) (node (node (lf 46731190542357) (lf 963875884648366120) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416622121) (lf 936845484885434416) (lf 35737416622121) (lf 35737416622121)) (lf 192422991364186) (lf 141303419248833)) (node (node (lf 87421711769747) (lf 1008923975818674220) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711688377) (lf 8781370829800298774536) (lf 16711688377) (lf 16711688377)) (lf 8121098281) (lf 3408193)) (node (node (lf 10805829783) (lf 126458200129638) (lf 10805829783) (lf 10805829783)) (node (lf 12819325087) (lf 9445723834631716569100) (lf 12819325087) (lf 12819325087)) (lf 132507191877809) (lf 6420223625954293252120))) (node (node (node (lf 1368199) (lf 8486511165991677591580) (lf 1368199) (lf 1368199)) (node (lf 101716168319113) (lf 936825693676134412) (lf 101716168319113) (lf 101716168319113)) (node (lf 1098999269653364884) (lf 8117360116132747804708) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8658083951)) (node (node (lf 117110136316053) (lf 9298113868637915480104) (lf 117110136316053) (lf 117110136316053)) (node (lf 1080969475564880044) (lf 1112510066856788028) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 8657838173) (lf 3227913)) (node (node (lf 15944730714125) (lf 8855301942174068244526) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738222026805) (lf 9445579717244617195528) (lf 35738222026805) (lf 35738222026805)) (lf 16980467941) (lf 3211601)) (node (node (lf 123705863954589) (lf 1026943874704900192) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197744817) (lf 6936768486617095995412) (lf 141300197744817) (lf 141300197744817)) (lf 2056419) (lf 9150359763266782461976))) (node (node (node (lf 11544002701) (lf 8855211861385427648542) (lf 11544002701) (lf 11544002701)) (node (lf 4094042157) (lf 1112503467102568468) (lf 4094042157) (lf 4094042157)) (node (lf 14832853203) (lf 8117504237917893689392) (lf 14832853203) (lf 14832853203)) (lf 70927023808625)) (node (node (lf 14429708439) (lf 9150620980841263448104) (lf 14429708439) (lf 14429708439)) (node (lf 6936804533563976614036) (lf 5460866824533992112136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 13060772241828668530722) (lf 3293461)) (node (node (lf 88521223397525) (lf 9150593965840568942644) (lf 88521223397525) (lf 88521223397525)) (node (lf 68723570810925) (lf 6493947545257412608012) (lf 68723570810925) (lf 68723570810925)) (lf 69826572574767) (lf 3211615)) (node (node (lf 811043) (lf 9372026976508780085344) (lf 811043) (lf 811043)) (node (lf 9445602263833815416992) (lf 6493974574551758274586) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16980549813) (lf 1117010365533585432)))) (node (node (node (node (lf 1335429) (lf 9150341751067296202780) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 1112473779482869768) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436448781) (lf 8781587012478017601562) (lf 5436448781) (lf 5436448781)) (lf 8523833403)) (node (node (lf 1204243) (lf 8855220874082240544808) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 1112519960582537248) (lf 1433647) (lf 1433647)) (lf 139103053766869) (lf 141304359002337)) (node (node (lf 720660063086346376) (lf 8265006130714777223212) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9076653869361316282518) (lf 6051225685288554807304) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1108016365720846502) (lf 3440943)) (node (node (lf 6936696433977169445004) (lf 1135024766727454784) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9298023808193998979228) (lf 7674638245168773726220) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 70926084202577) (lf 3219847))) (node (node (node (lf 11074117765) (lf 9297996768450533867548) (lf 11074117765) (lf 11074117765)) (node (lf 15503515783) (lf 1153057303420731400) (lf 15503515783) (lf 15503515783)) (node (lf 1744981) (lf 7674692299359418548256) (lf 1744981) (lf 1744981)) (lf 16980599005)) (node (node (lf 83418980840616371656237074) (lf 9298023796645367906344) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4362477613) (lf 990890336124108848) (lf 4362477613) (lf 4362477613)) (lf 1843297) (lf 9482770506746634698944)) (node (node (lf 120407194820755) (lf 1144031964640034860) (lf 120407194820755) (lf 120407194820755)) (node (lf 9150449853405299277976) (lf 7674584199774221926408) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1621361844068073512) (lf 3162439)) (node (node (lf 855771900802187414) (lf 1080987069293920352) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 17114325151) (lf 6936669407425293664276) (lf 17114325151) (lf 17114325151)) (lf 141303419117745) (lf 8412471985918548705304))) (node (node (node (lf 110511187370117) (lf 8855464061865049227292) (lf 110511187370117) (lf 110511187370117)) (node (lf 792726454291169416) (lf 990890333708189708) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16510541974) (lf 8117414159328276348964) (lf 16510541974) (lf 16510541974)) (lf 141304358985919)) (node (node (lf 7822230220957885309074) (lf 1080981569588297768) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 483379) (lf 990906279244038224) (lf 483379) (lf 483379)) (lf 8657838161) (lf 3195149)) (node (node (lf 51129237069837) (lf 8264979113515059462196) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064504365) (lf 8781641045777941495816) (lf 33539064504365) (lf 33539064504365)) (lf 16175112365) (lf 3342673)) (node (node (lf 106113677893785) (lf 1144037465016746080) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197728441) (lf 9445525680646158417940) (lf 141300197728441) (lf 141300197728441)) (lf 1859763) (lf 8855247886883911794712))) (node (node (node (lf 1294470) (lf 1080981568917209118) (lf 1294470) (lf 1294470)) (node (lf 4094009357) (lf 720660610760835098) (lf 4094009357) (lf 4094009357)) (node (lf 16846119067) (lf 9445723854422925869104) (lf 16846119067) (lf 16846119067)) (lf 70927023743041)) (node (node (lf 13745439023113) (lf 9298275998224501112872) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857884217955877012) (lf 6493884492663606050824) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15504007331) (lf 3195163)) (node (node (lf 86322065875085) (lf 9150666023434607001652) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557187741) (lf 8781343810401557757964) (lf 106115557187741) (lf 106115557187741)) (lf 13503584177088541573222) (lf 3342687)) (node (node (lf 1017911383462019235) (lf 8855473108646722584676) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 15302557896) (lf 8781370839695903424538) (lf 15302557896) (lf 15302557896)) (lf 2040055) (lf 8486529178191163850776)))) (node (node (node (node (lf 89070240841860) (lf 6862963500321660567580) (lf 89070240841860) (lf 89070240841860)) (node (lf 8412526037914533249156) (lf 1112479277041090568) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1513271053890756684) (lf 9445804907121590779930) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 16980598971)) (node (node (lf 10403094675) (lf 900818892795314216) (lf 10403094675) (lf 10403094675)) (node (lf 11142328850567662002214) (lf 1112485875990003748) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 123709890928797) (lf 141304224751841)) (node (node (lf 828750302635262088) (lf 117661167353900) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4362543129) (lf 8117261021547782684680) (lf 4362543129) (lf 4362543129)) (lf 8121016421) (lf 3424567)) (node (node (lf 8117414155484147122316) (lf 9298167925027583557696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523358271) (lf 7674692288364302270476) (lf 8523358271) (lf 8523358271)) (lf 8657969201) (lf 3383707))) (node (node (node (lf 1351813) (lf 8855301932278463594524) (lf 1351813) (lf 1351813)) (node (lf 3288670245) (lf 806232303625043980) (lf 3288670245) (lf 3288670245)) (node (lf 6241820693) (lf 8117504229121800667168) (lf 6241820693) (lf 6241820693)) (lf 17249050845)) (node (node (lf 117108257235091) (lf 1035937876733116456) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318524526761) (lf 1071953476324278320) (lf 97318524526761) (lf 97318524526761)) (lf 6510321697) (lf 3227907)) (node (node (lf 981886983952629915) (lf 8855473077860397006892) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105016045559963) (lf 6936768480020026228744) (lf 105016045559963) (lf 105016045559963)) (lf 1958123) (lf 3293511)) (node (node (lf 4362346527) (lf 1117019164847833190) (lf 4362346527) (lf 4362346527)) (node (lf 70922862567457) (lf 6936696429023057936404) (lf 70922862567457) (lf 70922862567457)) (lf 2056437) (lf 9297915701458217795608))) (node (node (node (lf 900812293645844612) (lf 9150666010240467468316) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3959791651) (lf 1071933685114978316) (lf 3959791651) (lf 3959791651)) (node (lf 8120967193) (lf 8781587017975575740452) (lf 8120967193) (lf 8120967193)) (lf 1153061709118619838)) (node (node (lf 2080579607) (lf 9150593959243499175976) (lf 2080579607) (lf 2080579607)) (node (lf 1466515) (lf 1071971068510322768) (lf 1466515) (lf 1466515)) (lf 123709890896033) (lf 3326221)) (node (node (lf 51129505521685) (lf 8265006135112823734324) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723570860077) (lf 5903624713299868942348) (lf 68723570860077) (lf 68723570860077)) (lf 131957100675244) (lf 3342681)) (node (node (lf 864779649745649816) (lf 1144040763551629414) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115288670369) (lf 9445579723841686962196) (lf 106115288670369) (lf 106115288670369)) (lf 8389566565) (lf 9371810764144247308312))) (node (node (node (lf 2214699017) (lf 6862963506918730334248) (lf 2214699017) (lf 2214699017)) (node (lf 33538124849165) (lf 936847139119169562) (lf 33538124849165) (lf 33538124849165)) (node (lf 53332555767837) (lf 9445669817824467091516) (lf 53332555767837) (lf 53332555767837)) (lf 70926889590849)) (node (node (lf 1677893641) (lf 6862999537914772619308) (lf 1677893641) (lf 1677893641)) (node (lf 1515687) (lf 8781280757807751200776) (lf 1515687) (lf 1515687)) (lf 7852564517) (lf 3326235)) (node (node (lf 121506572230797) (lf 8265006138411358617658) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100906021037) (lf 6936696424625011425292) (lf 139100906021037) (lf 139100906021037)) (lf 132507192090799) (lf 3309929)) (node (node (lf 88253503491431971867082756) (lf 9150666050922397696102) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 2670694) (lf 8781388854094412939290) (lf 2670694) (lf 2670694)) (lf 2039929) (lf 9150620972045170425880))))) (node (node (node (node (node (lf 155653) (lf 7084306414808068325404) (lf 155653) (lf 155653)) (node (lf 125905424130211) (lf 9372063014101892137072) (lf 125905424130211) (lf 125905424130211)) (node (lf 745549) (lf 8781442897289941483546) (lf 745549) (lf 745549)) (lf 140754200477940)) (node (node (lf 5436219405) (lf 8412490009113151242280) (lf 5436219405) (lf 5436219405)) (node (lf 12685025453) (lf 1112485875721568288) (lf 12685025453) (lf 12685025453)) (node (lf 105181121531399715726983196) (lf 9445723872015111913552) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 70926621089857)) (node (node (lf 84122774184073) (lf 9297969755648862617644) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466519) (lf 6493920521460625080328) (lf 1466519) (lf 1466519)) (lf 16443547813) (lf 3309861)) (node (node (lf 103914654638221) (lf 9298167921729048674362) (lf 103914654638221) (lf 103914654638221)) (node (lf 139101174472861) (lf 6493992581253686394892) (lf 139101174472861) (lf 139101174472861)) (lf 1080995317913796782) (lf 3309935))) (node (node (node (lf 2483134469) (lf 6862999529118679597084) (lf 2483134469) (lf 2483134469)) (node (lf 11745435815) (lf 936847137911209992) (lf 11745435815) (lf 11745435815)) (node (lf 16107962577) (lf 8781388857392947822624) (lf 16107962577) (lf 16107962577)) (lf 16846119099)) (node (node (lf 7748434236364146507923) (lf 900822191330246696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 1153019921904435236) (lf 16040583343) (lf 16040583343)) (lf 1135030266232520860) (lf 141303956250849)) (node (node (lf 10404368998033204142098) (lf 8265096202707324796972) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16711622837) (lf 6936696422425988169736) (lf 16711622837) (lf 16711622837)) (lf 8121098341) (lf 3309885)) (node (node (lf 88521357615255) (lf 9298276011418640646208) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953575583) (lf 8781587004781436207116) (lf 12953575583) (lf 12953575583)) (lf 16175194289) (lf 8486204919017992585240))) (node (node (node (lf 10134560903) (lf 1008923974744932380) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824393) (lf 1112485874379390988) (lf 97318121824393) (lf 97318121824393)) (node (lf 14832803989) (lf 9445804910420125663264) (lf 14832803989) (lf 14832803989)) (lf 16980353213)) (node (node (lf 117108525703317) (lf 8265096200508301541416) (lf 117108525703317) (lf 117108525703317)) (node (lf 864788446912544936) (lf 1153057306105086000) (lf 864788446912544936) (lf 864788446912544936)) (lf 6510223393) (lf 3383707)) (node (node (lf 18143888236557) (lf 9372062976718496792620) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126003273486450842) (lf 7674692286165279014920) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16175161573) (lf 3260747)) (node (node (lf 6510092321) (lf 1035945576267300948) (lf 6510092321) (lf 6510092321)) (node (lf 106115691421857) (lf 6493992585651732906004) (lf 106115691421857) (lf 106115691421857)) (lf 2023651) (lf 963864888458182680))) (node (node (node (lf 94568470126724) (lf 9372080982320913285148) (lf 94568470126724) (lf 94568470126724)) (node (lf 1342130966965370914) (lf 806241100255068180) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 761947) (lf 8117414165925346115632) (lf 761947) (lf 761947)) (lf 70927023841393)) (node (node (lf 10671546515) (lf 9150611973642008690728) (lf 10671546515) (lf 10671546515)) (node (lf 103916265447573) (lf 1153057309057876060) (lf 103916265447573) (lf 103916265447573)) (lf 140752589652128) (lf 3195157)) (node (node (lf 51129237020685) (lf 1035945574119817268) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311917) (lf 8117234002149041668108) (lf 68723839311917) (lf 68723839311917)) (lf 62129856929895) (lf 3293533)) (node (node (lf 1335331) (lf 9150621011627589025888) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595545776) (lf 9445723839029763080212) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16712114357) (lf 1008923974476496920)))) (node (node (node (node (lf 1161947396767268868) (lf 8412471988117571960860) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 125905692598437) (lf 1112466082901360648) (lf 125905692598437) (lf 125905692598437)) (node (lf 1925339) (lf 8781496940485470027802) (lf 1925339) (lf 1925339)) (lf 140754200477880)) (node (node (lf 5436219425) (lf 7084333443002902364200) (lf 5436219425) (lf 5436219425)) (node (lf 11611185293) (lf 990890335050367008) (lf 11611185293) (lf 11611185293)) (lf 123709890978005) (lf 116061638510497148122693696)) (node (node (lf 101715094446217) (lf 8855274919476792344620) (lf 101715094446217) (lf 101715094446217)) (node (lf 1368215) (lf 8781316786604770230280) (lf 1368215) (lf 1368215)) (lf 909415) (lf 3260715)) (node (node (lf 121506572181645) (lf 1035945574925123648) (lf 121506572181645) (lf 121506572181645)) (node (lf 9298023808194401697948) (lf 8781388846397831544844) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 8657969263) (lf 3252619))) (node (node (node (lf 11074084997) (lf 9297969746852769595420) (lf 11074084997) (lf 11074084997)) (node (lf 15503515811) (lf 1071955126732570632) (lf 15503515811) (lf 15503515811)) (node (lf 14295916691) (lf 8117360113933724549152) (lf 14295916691) (lf 14295916691)) (lf 14020102025499227619388)) (node (node (lf 46732801187861) (lf 8265006128515753967656) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719401) (lf 936847140595564592) (lf 3288719401) (lf 3288719401)) (lf 192420978049054) (lf 9482770506747171700960)) (node (node (lf 102815008792731) (lf 1035945573582946348) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416524441) (lf 9445453616455050592264) (lf 12416524441) (lf 12416524441)) (lf 1621361844068073572) (lf 3506497)) (node (node (lf 12819112095) (lf 131955758268528) (lf 12819112095) (lf 12819112095)) (node (lf 17114325179) (lf 9445804899425009385484) (lf 17114325179) (lf 17114325179)) (lf 17248952529) (lf 7084306412609045069848))) (node (node (node (lf 1122313) (lf 8855446047466539712540) (lf 1122313) (lf 1122313)) (node (lf 101716705222793) (lf 936847138179645452) (lf 101716705222793) (lf 101716705222793)) (node (lf 16510542034) (lf 8781442902787499622436) (lf 16510542034) (lf 16510542034)) (lf 8523833455)) (node (node (lf 117110136348821) (lf 1008923975550238760) (lf 117110136348821) (lf 117110136348821)) (node (lf 1080969475564880040) (lf 1112519962461585468) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 6510321697) (lf 3260681)) (node (node (lf 33537051025429) (lf 1008923975952891950) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738222026797) (lf 8117504215927661133832) (lf 35738222026797) (lf 35738222026797)) (lf 15772459181) (lf 3244369)) (node (node (lf 106113677910169) (lf 1035951073959657568) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744801) (lf 7674638249566820237332) (lf 141300197744801) (lf 141300197744801)) (lf 2056403) (lf 900818891721572376))) (node (node (node (lf 94568470126724) (lf 7084360459103108497438) (lf 94568470126724) (lf 94568470126724)) (node (lf 3288702989) (lf 1112519959777230868) (lf 3288702989) (lf 3288702989)) (node (lf 16846135515) (lf 8781587024572645507120) (lf 16846135515) (lf 16846135515)) (lf 70927023808609)) (node (node (lf 14429642887) (lf 9371981909726180720680) (lf 14429642887) (lf 14429642887)) (node (lf 9002857885867424759972) (lf 5682227753418909384712) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15504023779) (lf 3326229)) (node (node (lf 88521223397517) (lf 9298167918430513791028) (lf 88521223397517) (lf 88521223397517)) (node (lf 95507501207548606221221916) (lf 6936669403027247153164) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 69826438324327) (lf 3244383)) (node (node (lf 11208532131) (lf 9298276029010826690656) (lf 11208532131) (lf 11208532131)) (node (lf 15369674953) (lf 6936696432321592819738) (lf 15369674953) (lf 15369674953)) (lf 16443547861) (lf 1135024764043100184)))) (node (node (node (node (lf 1204359) (lf 9297915703657241051164) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 806232303356608520) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6241755149) (lf 9445669799132769419290) (lf 6241755149) (lf 6241755149)) (lf 17114833147)) (node (node (lf 1812111379) (lf 9150368779262130241576) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 1153019921635999776) (lf 7449485359) (lf 7449485359)) (lf 121510733455517) (lf 141304359002305)) (node (node (lf 828750302635278484) (lf 8855301941074556616748) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515577) (lf 6493947543058389352456) (lf 1515577) (lf 1515577)) (lf 135255434215590) (lf 3391797)) (node (node (lf 8117288054694580748428) (lf 8486511185782886891584) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4362592315) (lf 8117360102938608271372) (lf 4362592315) (lf 4362592315)) (lf 70926084202545) (lf 3391869))) (node (node (node (lf 1155205) (lf 7822284264148849655836) (lf 1155205) (lf 1155205)) (node (lf 8486285992611741450374) (lf 806225706555179020) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241820755) (lf 8117414157129253093408) (lf 6241820755) (lf 6241820755)) (lf 16980598973)) (node (node (lf 83418980840616371454885892) (lf 9371810772940340330536) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362477609) (lf 1112510066051481648) (lf 4362477609) (lf 4362477609)) (lf 794717) (lf 9482761497348356702400)) (node (node (lf 120409073901723) (lf 8855446056262632734764) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 8117306057544056471560) (lf 1531963) (lf 1531963)) (lf 1925227) (lf 3211591)) (node (node (lf 1318945) (lf 1035953272043389028) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 7674539170375017906196) (lf 1581121) (lf 1581121)) (lf 1153054011731607728) (lf 8486258962213521129496))) (node (node (node (lf 110512261243017) (lf 9150611967044938924060) (lf 110512261243017) (lf 110512261243017)) (node (lf 828755251310133384) (lf 1112510063635562508) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8120967253) (lf 8781496945983028166692) (lf 8120967253) (lf 8120967253)) (lf 141304358887615)) (node (node (lf 7822230218758660702340) (lf 1117010366607327272) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482931) (lf 1112510068198965328) (lf 1482931) (lf 1482931)) (lf 6510223393) (lf 3244301)) (node (node (lf 51131384569883) (lf 8855274923874838855732) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064504349) (lf 9445723832432693313544) (lf 33539064504349) (lf 33539064504349)) (lf 16980517037) (lf 3178841)) (node (node (lf 123705863938201) (lf 1080990368768327782) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557105825) (lf 7674692292762348781588) (lf 106115557105825) (lf 106115557105825)) (lf 1728691) (lf 8855274908481676066840))) (node (node (node (lf 1425542) (lf 9298167906335885885470) (lf 1425542) (lf 1425542)) (node (lf 33538393350181) (lf 1112477079225761818) (lf 33538393350181) (lf 33538393350181)) (node (lf 1126020867820241050) (lf 9445804919216218685488) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 70927023611969)) (node (node (lf 1677910025) (lf 9372062974519473537064) (lf 1677910025) (lf 1677910025)) (node (lf 93696104730989123072213014) (lf 6936606350433440595976) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 15772442787) (lf 3244315)) (node (node (lf 103914386186389) (lf 9298239976024551850036) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472891) (lf 9445426597056309575692) (lf 139101174472891) (lf 139101174472891)) (lf 13503521126143666995246) (lf 3514795)) (node (node (lf 1351717) (lf 9150621013826612281444) (lf 1351717) (lf 1351717)) (node (lf 14228717700) (lf 6493992588950267789338) (lf 14228717700) (lf 14228717700)) (lf 2089207) (lf 8855464059666025971736)))) (node (node (node (node (lf 872488965) (lf 7084324429206577840156) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 806241099449761800) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 132506252353737) (lf 6493992592248802672672) (lf 132506252353737) (lf 132506252353737)) (lf 17114816747)) (node (node (lf 14161191059) (lf 8264952085320225423400) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 936847139790258212) (lf 11879702695) (lf 11879702695)) (lf 139103322218653) (lf 141304224751809)) (node (node (lf 1269787) (lf 1035937877001551916) (lf 1269787) (lf 1269787)) (node (lf 8120705081) (lf 8781343808202534502408) (lf 8120705081) (lf 8120705081)) (lf 6913040425) (lf 3440955)) (node (node (lf 8117414157133615890572) (lf 9371954901322555981888) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8523341883) (lf 8117414146134136815628) (lf 8523341883) (lf 8523341883)) (lf 7583965233) (lf 3309953))) (node (node (node (lf 1105927) (lf 9298023790048298139676) (lf 1105927) (lf 1105927)) (node (lf 2751766537) (lf 1112477078286237708) (lf 2751766537) (lf 2751766537)) (node (lf 14832804051) (lf 8781587015776552484896) (lf 14832804051) (lf 14832804051)) (lf 17249050813)) (node (node (lf 99516339626131) (lf 1080973873006903336) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783081) (lf 1112519961656279088) (lf 106114751783081) (lf 106114751783081)) (lf 794705) (lf 3260675)) (node (node (lf 981886983818403986) (lf 9298194935630231552044) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 138001394393243) (lf 7674638242969750470664) (lf 138001394393243) (lf 138001394393243)) (lf 1925347) (lf 3342663)) (node (node (lf 6509830175) (lf 1117024662405972080) (lf 6509830175) (lf 6509830175)) (node (lf 70922862469153) (lf 7674566191972782178324) (lf 70922862469153) (lf 70922862469153)) (lf 2007267) (lf 9371702677753190219800))) (node (node (node (lf 900812294652502150) (lf 9298239962830412316700) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1342104577880981538) (lf 1112519959240359948) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 189124053827668) (lf 9445669804630327558180) (lf 189124053827668) (lf 189124053827668)) (lf 1153061708850118846)) (node (node (lf 10268893331) (lf 9298167911833444024360) (lf 10268893331) (lf 10268893331)) (node (lf 1482805) (lf 1112519963803762768) (lf 1482805) (lf 1482805)) (lf 141302345474209) (lf 3440913)) (node (node (lf 33537319477261) (lf 8855301945472603127860) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738221977645) (lf 6051198665889813790732) (lf 35738221977645) (lf 35738221977645)) (lf 138554573144236) (lf 3178845)) (node (node (lf 1008894837821505688) (lf 1117024663345496176) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197695665) (lf 8117504222524730900500) (lf 141300197695665) (lf 141300197695665)) (lf 8389566517) (lf 1008916277895102488))) (node (node (node (lf 3288440841) (lf 7084324435803647606824) (lf 3288440841) (lf 3288440841)) (node (lf 103915728511141) (lf 1112503467505221658) (lf 103915728511141) (lf 103915728511141)) (node (lf 68725987057693) (lf 8781641074365243818044) (lf 68725987057693) (lf 68725987057693)) (lf 70926889525345)) (node (node (lf 2214797321) (lf 7084360466799689891884) (lf 2214797321) (lf 2214797321)) (node (lf 1515671) (lf 9445363544462503018504) (lf 1515671) (lf 1515671)) (lf 1876195) (lf 3178789)) (node (node (lf 121508719730843) (lf 8855301948771138011194) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557138605) (lf 7674566187574735667212) (lf 106115557138605) (lf 106115557138605)) (lf 132507192058031) (lf 3211631)) (node (node (lf 88255274378863047984037892) (lf 9372026979807314968678) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 2670598) (lf 9445471640749164757018) (lf 2670598) (lf 2670598)) (lf 991349) (lf 9150666008041444212760))))) (node (node (node (node (node (lf 155655) (lf 7822176177757792567324) (lf 155655) (lf 155655)) (node (lf 99517413499043) (lf 9372081028500401651824) (lf 99517413499043) (lf 99517413499043)) (node (lf 876621) (lf 9445525683944693301274) (lf 876621) (lf 876621)) (lf 1153058410315284664)) (node (node (lf 3288604681) (lf 8486276985408123666472) (lf 3288604681) (lf 3288604681)) (node (lf 11879686285) (lf 1112492472791433248) (lf 11879686285) (lf 11879686285)) (node (lf 105181121531399715726917660) (lf 9445804936808404729936) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 70926620958785)) (node (node (lf 88520954929289) (lf 7084387488397454164012) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564839) (lf 6936642379230459625480) (lf 1564839) (lf 1564839)) (lf 1876133) (lf 3162411)) (node (node (lf 121506840682637) (lf 9298239979323086733370) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100905906333) (lf 6936714439023520940044) (lf 139100905906333) (lf 139100905906333)) (lf 1144046262788374702) (lf 3342703))) (node (node (node (lf 2483200005) (lf 7084360458003596869660) (lf 2483200005) (lf 2483200005)) (node (lf 11342766215) (lf 1112503466297262088) (lf 11342766215) (lf 11342766215)) (node (lf 1728595) (lf 9445471644047699640352) (lf 1728595) (lf 1728595)) (lf 9372081034554964132026)) (node (node (lf 1220629) (lf 8855274917277769089064) (lf 1220629) (lf 1220629)) (node (lf 1071961176731410598) (lf 846775148047990832) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 1135028616763703452) (lf 141303956250817)) (node (node (lf 10404369013426501156891) (lf 8486457131592242069548) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12953526441) (lf 7674566185375712411656) (lf 12953526441) (lf 12953526441)) (lf 7584129065) (lf 3350935)) (node (node (lf 10805829787) (lf 9372062987713613070400) (lf 10805829787) (lf 10805829787)) (node (lf 17114341567) (lf 9445669791436188024844) (lf 17114341567) (lf 17114341567)) (lf 141303419363537) (lf 8855139800492854706200))) (node (node (node (lf 11208302727) (lf 1035945572509204508) (lf 11208302727) (lf 11208302727)) (node (lf 101716705222821) (lf 846775145632071692) (lf 101716705222821) (lf 101716705222821)) (node (lf 134705007206549) (lf 6936768495413189017636) (lf 134705007206549) (lf 134705007206549)) (lf 9445872513900345000124)) (node (node (lf 99516071190661) (lf 8486457129393218813992) (lf 99516071190661) (lf 99516071190661)) (node (lf 8855301943827497320616) (lf 936852088599216188) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 8657838113) (lf 3178761)) (node (node (lf 33537319477275) (lf 9372080991117006307372) (lf 33537319477275) (lf 33537319477275)) (node (lf 1126004372998078618) (lf 8117414143935113560072) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16980517099) (lf 3342667)) (node (node (lf 88521357631641) (lf 1117010369560117332) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197744829) (lf 6936714443421567451156) (lf 141300197744829) (lf 141300197744829)) (lf 2023635) (lf 8264916047727113371672))) (node (node (node (lf 10470137988) (lf 6862945487022662680606) (lf 10470137988) (lf 10470137988)) (node (lf 1417261) (lf 1112485874916261908) (lf 1417261) (lf 1417261)) (node (lf 6241869851) (lf 8781496952580097933360) (lf 6241869851) (lf 6241869851)) (lf 70927023841377)) (node (node (lf 14429642899) (lf 9371972902526925963304) (lf 14429642899) (lf 14429642899)) (node (lf 101716973625493) (lf 1153052358504087662) (lf 101716973625493) (lf 101716973625493)) (lf 140752589553824) (lf 3227925)) (node (node (lf 51131384569877) (lf 8412724202890844700724) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311901) (lf 8781316788803793485836) (lf 68723839311901) (lf 68723839311901)) (lf 69826572574827) (lf 3342685)) (node (node (lf 303139) (lf 9150666047623862812768) (lf 303139) (lf 303139)) (node (lf 9445602264933595480224) (lf 9445804903823055896596) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16980549861) (lf 1035945572240769048)))) (node (node (node (node (lf 1106053) (lf 8486258964412544385052) (lf 1106053) (lf 1106053)) (node (lf 125906229469349) (lf 806225706286743560) (lf 125906229469349) (lf 125906229469349)) (node (lf 1917146) (lf 9445579727140221845530) (lf 1917146) (lf 1917146)) (lf 8523849851)) (node (node (lf 1225023082331373580) (lf 8412499016312405999656) (lf 1225023082331373580) (lf 1225023082331373580)) (node (lf 12684992653) (lf 1112510064977739808) (lf 12684992653) (lf 12684992653)) (lf 139103322218715) (lf 116061638501487749844697152)) (node (node (lf 101715631349897) (lf 9297996777246626889772) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023591) (lf 9445399573259522048008) (lf 2023591) (lf 2023591)) (lf 843815) (lf 3309867)) (node (node (lf 121508719730837) (lf 1080981571198910528) (lf 121508719730837) (lf 121508719730837)) (node (lf 9298023808194401632412) (lf 9445471633052583362572) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 7584211025) (lf 3449251))) (node (node (node (lf 1122437) (lf 7084387479601361141788) (lf 1122437) (lf 1122437)) (node (lf 11745419399) (lf 1112519958971924488) (lf 11745419399) (lf 11745419399)) (node (lf 14698569875) (lf 8781442900588476366880) (lf 14698569875) (lf 14698569875)) (lf 114852675792889672658288700)) (node (node (lf 83417800140907063963435012) (lf 8855301938875533361192) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362477615) (lf 936845487502917680) (lf 4362477615) (lf 4362477615)) (lf 1576329145255411742) (lf 9482770506747171700928)) (node (node (lf 120407194837147) (lf 1080981569856733228) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622825) (lf 6493992579054663139336) (lf 16711622825) (lf 16711622825)) (lf 1621357445350457384) (lf 3522881)) (node (node (lf 10671579287) (lf 136353804779640) (lf 10671579287) (lf 10671579287)) (node (lf 12819226783) (lf 5903651739295679725588) (lf 12819226783) (lf 12819226783)) (lf 17248952497) (lf 963862689434894360))) (node (node (node (lf 2751537159) (lf 9298167905236374257692) (lf 2751537159) (lf 2751537159)) (node (lf 6789194545579406164104) (lf 936825696293617676) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 135254360342678) (lf 9445525689442251440164) (lf 135254360342678) (lf 135254360342678)) (lf 8523735103)) (node (node (lf 6641530511650192507012) (lf 1026938374059753512) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1080969475564863656) (lf 1153024870713393212) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 70925010313297) (lf 3326217)) (node (node (lf 51129237069845) (lf 1080981569990950958) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738222026781) (lf 8781587002582412951560) (lf 35738222026781) (lf 35738222026781)) (lf 16980467885) (lf 3260753)) (node (node (lf 123705863954585) (lf 1080987070233444448) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557171377) (lf 8117360107336654782484) (lf 106115557171377) (lf 106115557171377)) (lf 2056371) (lf 8412526029114077249560))) (node (node (node (lf 11745353863) (lf 7084387480700872769566) (lf 11745353863) (lf 11745353863)) (node (lf 4094009381) (lf 720660606197432346) (lf 4094009381) (lf 4094009381)) (node (lf 14832853147) (lf 9445669811227397324848) (lf 14832853147) (lf 14832853147)) (lf 70927023808577)) (node (node (lf 7895918115861830975622) (lf 9150666016837537234984) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759956) (lf 5903588682303826657288) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15369789603) (lf 3375385)) (node (node (lf 103914654638235) (lf 9371954894725486215220) (lf 103914654638235) (lf 103914654638235)) (node (lf 95509714830349899919622172) (lf 7674539165976971395084) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 69826438324271) (lf 3277151)) (node (node (lf 15235063971) (lf 9372063005305799114848) (lf 15235063971) (lf 15235063971)) (node (lf 14295834757) (lf 7674566195271317061658) (lf 14295834757) (lf 14295834757)) (lf 16443547829) (lf 1144031963297857560)))) (node (node (node (node (lf 1335431) (lf 9371702679952213475356) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855906) (lf 1112477078017802248) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1712209) (lf 8781641055673546145818) (lf 1712209) (lf 1712209)) (lf 16980599019)) (node (node (lf 82814444134824463330082835) (lf 6862999535715749363752) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468967) (lf 1153057305031344160) (lf 7449468967) (lf 7449468967)) (lf 139103053766813) (lf 141304358969569)) (node (node (lf 828746454143238280) (lf 9298023798844391161900) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543157) (lf 6936669400828223897608) (lf 4362543157) (lf 4362543157)) (lf 135255904018598) (lf 3359031)) (node (node (lf 8117414157133615939732) (lf 8855446067257749012544) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4362592303) (lf 8781442889593360089100) (lf 4362592303) (lf 4362592303)) (lf 62129856716849) (lf 3416479))) (node (node (node (lf 11074183301) (lf 8265006121918684200988) (lf 11074183301) (lf 11074183301)) (node (lf 1384489) (lf 806229005090111500) (lf 1384489) (lf 1384489)) (node (lf 5704933397) (lf 8781496943784004911136) (lf 5704933397) (lf 5704933397)) (lf 139105067049149)) (node (node (lf 83418980840616371656237060) (lf 117661167321128) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7583703081) (lf 1071953475719815216) (lf 7583703081) (lf 7583703081)) (lf 6510321745) (lf 3162371)) (node (node (lf 837756402579759250) (lf 9150593961442522431532) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4094124059) (lf 8781388844198808289288) (lf 4094124059) (lf 4094124059)) (lf 7449960547) (lf 3227975)) (node (node (lf 2214846489) (lf 1117018065336205412) (lf 2214846489) (lf 2214846489)) (node (lf 35738221944865) (lf 8117261028144852451348) (lf 35738221944865) (lf 35738221944865)) (lf 111830139851395718072385586) (lf 8855193843688383250456))) (node (node (node (lf 756688309476966532) (lf 8855473069064303984668) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 828759099802173576) (lf 1071933684510515212) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 6510256153) (lf 9445579732637779984420) (lf 6510256153) (lf 6510256153)) (lf 1153061709118619886)) (node (node (lf 7822230220957683957892) (lf 8486511172588747358248) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1532083) (lf 1071971067906097203) (lf 1532083) (lf 1532083)) (lf 8657838113) (lf 3260685)) (node (node (lf 18143888187405) (lf 9297996781644673400884) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860085) (lf 9445804897225986129928) (lf 68723570860085) (lf 68723570860085)) (lf 16980418733) (lf 3227993)) (node (node (lf 123708011454621) (lf 1117019165787357286) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197728433) (lf 8117414150532183326740) (lf 141300197728433) (lf 141300197728433)) (lf 9224480056518695862450) (lf 963875883574624280))) (node (node (node (lf 1425566) (lf 6420241649148895789096) (lf 1425566) (lf 1425566)) (node (lf 26941055082509) (lf 806241100657721370) (lf 26941055082509) (lf 26941055082509)) (node (lf 1810525) (lf 8117504244514963456060) (lf 1810525) (lf 1810525)) (lf 70926889590897)) (node (node (lf 18143619751945) (lf 9372080988917983051816) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515699) (lf 7674476113383164837896) (lf 1515699) (lf 1515699)) (lf 1053968771944571042) (lf 3277083)) (node (node (lf 121506572230805) (lf 9372026952319524274228) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100906021045) (lf 6051252709085342334988) (lf 139100906021045) (lf 139100906021045)) (lf 13503584177088541573166) (lf 3309923)) (node (node (lf 29139809902627) (lf 9150666049822886068324) (lf 29139809902627) (lf 29139809902627)) (node (lf 15302459524) (lf 7674584209669826576410) (lf 15302459524) (lf 15302459524)) (lf 2023655) (lf 9150611964845915668504)))) (node (node (node (node (lf 1409359877) (lf 900814493943431196) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113757855876) (lf 1112485874110955528) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 131956429430984) (lf 6936714450018637217824) (lf 131956429430984) (lf 131956429430984)) (lf 17114816731)) (node (node (lf 10403111059) (lf 8855247895680004816936) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 1112503468176310308) (lf 12819243183) (lf 12819243183)) (lf 139103053717661) (lf 141304224686305)) (node (node (lf 32437673631771) (lf 1080973873275338796) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526453) (lf 9445426594857286320136) (lf 12953526453) (lf 12953526453)) (lf 8121098343) (lf 3178813)) (node (node (lf 1302559) (lf 9150666030031676768320) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 8781496932788888633356) (lf 4228243487) (lf 4228243487)) (lf 13577380161132323012656) (lf 6641530511643681980440))) (node (node (node (lf 73735) (lf 1144024266984898588) (lf 73735) (lf 73735)) (node (lf 3288670217) (lf 806234502648332300) (lf 3288670217) (lf 3288670217)) (node (lf 121510330785941) (lf 9445669802431304302624) (lf 121510330785941) (lf 121510330785941)) (lf 141304224522429)) (node (node (lf 117108525670547) (lf 1117002670025932840) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030849705) (lf 1153018270220443696) (lf 132503030849705) (lf 132503030849705)) (lf 1056865) (lf 3293443)) (node (node (lf 981886983952621714) (lf 9150666019036560490540) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 855787295844221082) (lf 8117360100739585015816) (lf 855787295844221082) (lf 855787295844221082)) (lf 2056427) (lf 3162443)) (node (node (lf 2214830105) (lf 1144046260170244208) (lf 2214830105) (lf 2214830105)) (node (lf 96718788228421268288241712) (lf 8117288049742616723476) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 2007251) (lf 6641602569237720039448))) (node (node (node (lf 1155085) (lf 9372026939125384740892) (lf 1155085) (lf 1155085)) (node (lf 1342130966160048162) (lf 1153019920293822476) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 189122443116568) (lf 8781641061171104284708) (lf 189122443116568) (lf 189122443116568)) (lf 1148555360443678910)) (node (node (lf 10671562903) (lf 9371954888128416448552) (lf 10671562903) (lf 10671562903)) (node (lf 33538661720085) (lf 1153035865829670992) (lf 33538661720085) (lf 33538661720085)) (lf 141302345375905) (lf 3490065)) (node (node (lf 51129505521677) (lf 9298023803242437673012) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738221977629) (lf 6493920523659648335884) (lf 35738221977629) (lf 35738221977629)) (lf 138554170441900) (lf 3195229)) (node (node (lf 8265006124671624773784) (lf 1144050659156279416) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197695649) (lf 8781587009179482718228) (lf 141300197695649) (lf 141300197695649)) (lf 16980582645) (lf 1035937875659374616))) (node (node (node (lf 5435924489) (lf 900814494748737576) (lf 5435924489) (lf 5435924489)) (node (lf 97318390243469) (lf 1112519960179884058) (lf 97318390243469) (lf 97318390243469)) (node (lf 68725718556701) (lf 9445723861019995635772) (lf 68725718556701) (lf 68725718556701)) (lf 70926889525313)) (node (node (lf 3825410057) (lf 963869287846936620) (lf 3825410057) (lf 3825410057)) (node (lf 2023609) (lf 5682263782215928414216) (lf 2023609) (lf 2023609)) (lf 15369789605) (lf 3195173)) (node (node (lf 88521223348365) (lf 9298023806540972556346) (lf 88521223348365) (lf 88521223348365)) (node (lf 139101174472885) (lf 8117288045344570212364) (lf 139101174472885) (lf 139101174472885)) (lf 140203907735727) (lf 3244399)) (node (node (lf 88255274414894044026257412) (lf 9298276032309361573990) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 21878325254) (lf 6936768489915630878746) (lf 21878325254) (lf 21878325254)) (lf 1056889) (lf 9298239960631389061144))))) (node (node (node (node (node (lf 286727) (lf 963862689703329820) (lf 286727) (lf 286727)) (node (lf 125906229436579) (lf 9372081032898448162936) (lf 125906229436579) (lf 125906229436579)) (node (lf 876635) (lf 7674692296060883664922) (lf 876635) (lf 876635)) (lf 1153058410315284664)) (node (node (lf 5436088329) (lf 8855211866882985787432) (lf 5436088329) (lf 5436088329)) (node (lf 103915460010125) (lf 936847139521822752) (lf 103915460010125) (lf 103915460010125)) (node (lf 105181121517887267174711324) (lf 9445804943405474496604) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 70926084087873)) (node (node (lf 88520954912905) (lf 963872586381869100) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564823) (lf 7674512142180183867400) (lf 1564823) (lf 1564823)) (lf 16443547813) (lf 3195179)) (node (node (lf 121508719763613) (lf 1144024269400817728) (lf 121508719763613) (lf 121508719763613)) (node (lf 7084401006900703232156) (lf 7674584201973245181964) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1144046262788341934) (lf 3408241))) (node (node (node (lf 9463472261) (lf 963869286773194780) (lf 9463472261) (lf 9463472261)) (node (lf 15503532199) (lf 990890333439754248) (lf 15503532199) (lf 15503532199)) (node (lf 14430150867) (lf 6936768493214165762080) (lf 14430150867) (lf 14430150867)) (lf 2072701)) (node (node (lf 29138736029715) (lf 9297996775047603634216) (lf 29138736029715) (lf 29138736029715)) (node (lf 1450033) (lf 1112492473865175088) (lf 1450033) (lf 1450033)) (lf 1135030266232471708) (lf 141303956119745)) (node (node (lf 10404369013426366930962) (lf 9150539918246993887276) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953526425) (lf 8117288043145546956808) (lf 12953526425) (lf 12953526425)) (lf 8120999977) (lf 3375425)) (node (node (lf 105014166282395) (lf 9372081002112122585152) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325103) (lf 8781641047976964751372) (lf 12819325103) (lf 12819325103)) (lf 141303419363505) (lf 9371648634557661675544))) (node (node (node (lf 1237127) (lf 1080981568782991388) (lf 1237127) (lf 1237127)) (node (lf 97318121808009) (lf 1112492471449255948) (lf 97318121808009) (lf 97318121808009)) (node (lf 16443416725) (lf 7674638258362913259556) (lf 16443416725) (lf 16443416725)) (lf 2089087)) (node (node (lf 117108257235077) (lf 9150539916047970631720) (lf 117108257235077) (lf 117108257235077)) (node (lf 1080961229026328744) (lf 1112503469786923068) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 6510321745) (lf 3211529)) (node (node (lf 51129505521691) (lf 8265006131814288850990) (lf 51129505521691) (lf 51129505521691)) (node (lf 1548349) (lf 8781496930589865377800) (lf 1548349) (lf 1548349)) (lf 16175161517) (lf 3178833)) (node (node (lf 106113677910173) (lf 8855446078252865290324) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691323553) (lf 7674584206371291693076) (lf 106115691323553) (lf 106115691323553)) (lf 2023603) (lf 8855211858086892765208))) (node (node (node (lf 11543879812) (lf 8855193846986918133790) (lf 11543879812) (lf 11543879812)) (node (lf 3288703013) (lf 936847138716516372) (lf 3288703013) (lf 3288703013)) (node (lf 745499) (lf 9445579739234849751088) (lf 745499) (lf 745499)) (lf 70927023841345)) (node (node (lf 10671546503) (lf 8855473075661373751336) (lf 10671546503) (lf 10671546503)) (node (lf 103915996881045) (lf 1153057310265835630) (lf 103915996881045) (lf 103915996881045)) (lf 1153045214430625952) (lf 3277077)) (node (node (lf 51131384569869) (lf 8855446060660679245876) (lf 51131384569869) (lf 51131384569869)) (node (lf 33538661785629) (lf 5903651734897633214476) (lf 33538661785629) (lf 33538661785629)) (lf 69826572574823) (lf 3162463)) (node (node (lf 319523) (lf 9298240000213807661152) (lf 319523) (lf 319523)) (node (lf 9445602264933327044768) (lf 6051252716781923729434) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16980549845) (lf 1080981568514555928)))) (node (node (node (node (lf 1204357) (lf 8855193845887406506012) (lf 1204357) (lf 1204357)) (node (lf 99517413499013) (lf 806229004821676040) (lf 99517413499013) (lf 99517413499013)) (node (lf 6241787981) (lf 8117504225823265783834) (lf 6241787981) (lf 6241787981)) (lf 8389615675)) (node (node (lf 1225023082331373576) (lf 8486285992607378423848) (lf 1225023082331373576) (lf 1225023082331373576)) (node (lf 846773498580074636) (lf 1071955128343183392) (lf 846773498580074636) (lf 846773498580074636)) (lf 123709890977949) (lf 141304359002361)) (node (node (lf 6789122479188201341064) (lf 963875884916801580) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2023575) (lf 5903651732698609958920) (lf 2023575) (lf 2023575)) (lf 135255904018658) (lf 3326251)) (node (node (lf 121508719730829) (lf 1117010368217940032) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298010295745849426076) (lf 6936768482219049484300) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 7584210993) (lf 3187075))) (node (node (node (lf 10000375941) (lf 8855274910680699322396) (lf 10000375941) (lf 10000375941)) (node (lf 15503581351) (lf 1153019920025387016) (lf 15503581351) (lf 15503581351)) (node (lf 981902380739747986) (lf 9445525687243228184608) (lf 981902380739747986) (lf 981902380739747986)) (lf 17249050875)) (node (node (lf 83418980732527781374738436) (lf 9150449844055423057960) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7583703087) (lf 1112503468981616688) (lf 7583703087) (lf 7583703087)) (lf 192422991364126) (lf 9482770506747171569856)) (node (node (lf 120409073885339) (lf 1117010366875762732) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622809) (lf 6936714436824497684488) (lf 16711622809) (lf 16711622809)) (lf 1621361843396968488) (lf 3547567)) (node (node (lf 12819095707) (lf 139652339662974) (lf 12819095707) (lf 12819095707)) (node (lf 17114325167) (lf 6493947549655459119124) (lf 17114325167) (lf 17114325167)) (lf 16174948529) (lf 8264898033328603856920))) (node (node (node (lf 9740061028098481635332) (lf 9371954881531346681884) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 828759099802173604) (lf 1112503466565697548) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 135254360342678) (lf 7674692301558441803812) (lf 135254360342678) (lf 135254360342678)) (lf 141304358985967)) (node (node (lf 7822122132367603810436) (lf 1035945573314510888) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 434227) (lf 1153057306910392380) (lf 434227) (lf 434227)) (lf 53332555735073) (lf 3178765)) (node (node (lf 33537051025421) (lf 7084387492795500675124) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311931) (lf 9445669789237164769288) (lf 68723839311931) (lf 68723839311931)) (lf 16980517093) (lf 3293521)) (node (node (lf 123708011454623) (lf 1117015867252473952) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557171361) (lf 8781442893991406600212) (lf 106115557171361) (lf 106115557171361)) (lf 1859795) (lf 8486313005409049673752))) (node (node (node (lf 11678236806) (lf 9298023791147809767454) (lf 11678236806) (lf 11678236806)) (node (lf 3020201997) (lf 806232304564568090) (lf 3020201997) (lf 3020201997)) (node (lf 14698569883) (lf 8781641067768174051376) (lf 14698569883) (lf 14698569883)) (lf 70927023743073)) (node (node (lf 1253401) (lf 9372026945722454507560) (lf 1253401) (lf 1253401)) (node (lf 9002839869819446395028) (lf 6051162634893771505672) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15772475619) (lf 3162395)) (node (node (lf 121506840682651) (lf 8855473082258443518004) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115557187757) (lf 8117261023746805940236) (lf 106115557187757) (lf 106115557187757)) (lf 69826438291503) (lf 3318163)) (node (node (lf 15235080355) (lf 9372081019704308629600) (lf 15235080355) (lf 15235080355)) (node (lf 15369576581) (lf 8117288053041151606810) (lf 15369576581) (lf 15369576581)) (lf 16443416757) (lf 8855446045267516456984)))) (node (node (node (node (lf 1335443) (lf 6641602571436743295004) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 806234502379896840) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6510223437) (lf 9445723842328297963546) (lf 6510223437) (lf 6510223437)) (lf 16980599003)) (node (node (lf 10134659219) (lf 7084360464600666636328) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 806241101328810020) (lf 7449600047) (lf 7449600047)) (lf 139103322218709) (lf 141304358772929)) (node (node (lf 828750302635278472) (lf 9371810775139363586092) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543145) (lf 7674539163777948139528) (lf 4362543145) (lf 4362543145)) (lf 7584145509) (lf 3408183)) (node (node (lf 8117414157133615939724) (lf 9150593972437638709312) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4362592287) (lf 9445525676248111906828) (lf 4362592287) (lf 4362592287)) (lf 8657969233) (lf 3539325))) (node (node (node (lf 1220741) (lf 8486367050803601473564) (lf 1220741) (lf 1220741)) (node (lf 26940786647049) (lf 1112473779751305228) (lf 26940786647049) (lf 26940786647049)) (node (lf 7852499029) (lf 9445579730438756728864) (lf 7852499029) (lf 7852499029)) (lf 17249050869)) (node (node (lf 99516071190675) (lf 1026930677478359080) (lf 99516071190675) (lf 99516071190675)) (node (lf 7583834161) (lf 1071955129416925232) (lf 7583834161) (lf 7583834161)) (lf 8657838173) (lf 3195139)) (node (node (lf 981871590655615122) (lf 9371954890327439704108) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 94905178124558541550665754) (lf 9445471630853560107016) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 909419) (lf 3260743)) (node (node (lf 35736342749209) (lf 1080990367828803686) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862567473) (lf 6493974571253223391252) (lf 70922862567473) (lf 70922862567473)) (lf 2023669) (lf 9150341748868272947224))) (node (node (node (lf 900803497552822404) (lf 9150620974244193681436) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 828759099802157192) (lf 1071955127001006092) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 8120868889) (lf 8117504231320823922724) (lf 8120868889) (lf 8120868889)) (lf 9445881521099734106302)) (node (node (lf 7822230220957885309060) (lf 8855446054063609479208) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466531) (lf 1071971072536854608) (lf 1466531) (lf 1466531)) (lf 141302345474257) (lf 3293453)) (node (node (lf 33537319477269) (lf 963875885453672500) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064438813) (lf 5682263784414951669772) (lf 33539064438813) (lf 33539064438813)) (lf 138554573144292) (lf 3277145)) (node (node (lf 123708011454617) (lf 1135033564296872038) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197728417) (lf 8781496937186935144468) (lf 141300197728417) (lf 141300197728417)) (lf 8121131061) (lf 8855301930079440338968))) (node (node (node (lf 11678236806) (lf 6641602578033813061672) (lf 11678236806) (lf 11678236806)) (node (lf 33538393350157) (lf 1112485875318915098) (lf 33538393350157) (lf 33538393350157)) (node (lf 68725987057749) (lf 8781587031169715273788) (lf 68725987057749) (lf 68725987057749)) (lf 70926889590881)) (node (node (lf 2214797333) (lf 7084333445201925619756) (lf 2214797333) (lf 2214797333)) (node (lf 1564857) (lf 8117197971152999383048) (lf 1564857) (lf 1564857)) (lf 1876069) (lf 3293467)) (node (node (lf 103914386186381) (lf 963875885856325690) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399599773) (lf 6493974566855176880140) (lf 103916399599773) (lf 103916399599773)) (lf 13503584176538450182190) (lf 3178857)) (node (node (lf 55528894308389) (lf 9372026978707803340900) (lf 55528894308389) (lf 55528894308389)) (node (lf 15302557828) (lf 8117306067439661121562) (lf 15302557828) (lf 15302557828)) (lf 2023639) (lf 8855473066865280729112)))) (node (node (node (node (lf 2483101701) (lf 8855211860285916020764) (lf 2483101701) (lf 2483101701)) (node (lf 3154452519) (lf 846775145363636232) (lf 3154452519) (lf 3154452519)) (node (lf 15034097864) (lf 7674584212968361459744) (lf 15034097864) (lf 15034097864)) (lf 17114816699)) (node (node (lf 14161207443) (lf 9297969753449839362088) (lf 14161207443) (lf 14161207443)) (node (lf 16040468655) (lf 1071955128611618852) (lf 16040468655) (lf 16040468655)) (lf 1135030266232520916) (lf 141304224686273)) (node (node (lf 50031738707987) (lf 1117002670294368300) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416622761) (lf 6051252706886319079432) (lf 12416622761) (lf 12416622761)) (lf 7584145449) (lf 3244349)) (node (node (lf 2214846491) (lf 9298239982621621616704) (lf 2214846491) (lf 2214846491)) (node (lf 12953575611) (lf 9445579719443640451084) (lf 12953575611) (lf 12953575611)) (lf 17248952559) (lf 7822122132363240767512))) (node (node (node (lf 188423) (lf 8486457122796149047324) (lf 188423) (lf 188423)) (node (lf 97318121824421) (lf 1112479277309526028) (lf 97318121824421) (lf 97318121824421)) (node (lf 14295916693) (lf 8781641058972081029152) (lf 14295916693) (lf 14295916693)) (lf 16980549853)) (node (node (lf 117110136283283) (lf 1135017068535447592) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607919) (lf 1153019922709741616) (lf 132504104607919) (lf 132504104607919)) (lf 794657) (lf 3318163)) (node (node (lf 1286173) (lf 9298239971626505338924) (lf 1286173) (lf 1286173)) (node (lf 1126004373065261234) (lf 8781442887394336833544) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 16040943843) (lf 3195211)) (node (node (lf 53330676293661) (lf 1144050658216755320) (lf 53330676293661) (lf 53330676293661)) (node (lf 96718788228421268288241696) (lf 8781370836397368541204) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 2007219) (lf 900814493674995736))) (node (node (node (lf 3020136461) (lf 9298275991627431346204) (lf 3020136461) (lf 3020136461)) (node (lf 1342130966965370924) (lf 1153057303689166860) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 189124053827608) (lf 9445723847825856102436) (lf 189124053827608) (lf 189124053827608)) (lf 2105473)) (node (node (lf 10268893319) (lf 8486529186987256873000) (lf 10268893319) (lf 10268893319)) (node (lf 93091568025198314593337364) (lf 1153057308252569680) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 140752589652176) (lf 3391763)) (node (node (lf 51131384602653) (lf 8855392017465150701620) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723839311925) (lf 6936642381429482881036) (lf 68723839311925) (lf 68723839311925)) (lf 138554573095084) (lf 3244381)) (node (node (lf 1008911880453079196) (lf 8855464099248444571744) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197630113) (lf 9445669795834234535956) (lf 141300197630113) (lf 141300197630113)) (lf 16712114405) (lf 1080973871933161496))) (node (node (node (lf 3288604685) (lf 7822194198753371848744) (lf 3288604685) (lf 3288604685)) (node (lf 11879686309) (lf 1112479278651703328) (lf 11879686309) (lf 11879686309)) (node (lf 105181121531399715726983244) (lf 9445804925813288452156) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 70926889394241)) (node (node (lf 84626873552489231146975240) (lf 8264952087519248678956) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564851) (lf 5903624711100845686792) (lf 1564851) (lf 1564851)) (lf 15369789605) (lf 3227941)) (node (node (lf 103914654638229) (lf 1008923976758198330) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557073053) (lf 8781370831999322030092) (lf 106115557073053) (lf 106115557073053)) (lf 140203773452463) (lf 3260783)) (node (node (lf 88255274414894044227608580) (lf 9372063008604333998182) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14027399305) (lf 7674638252865355120666) (lf 14027399305) (lf 14027399305)) (lf 991289) (lf 9372026936926361485336))))))
set_option maxRecDepth 524288 in
private def p27010 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a9635287129a5b0cb43024cf18bea33c2394c5f50e5132f62f88cbc998f17c46634cbf8bea32fa113c5f5044d19562f98654868b0b541a2434385aa0d0a32ec5f30cb9195e2f986568c1317c430446038be2180a32dc5f30cb5028e16c80a285db0b4c17645138bea144a287c5f50a1d0ef62fa83bc8a2317d428845158bea14520f8c2d703e1112e2fb844a88a317dc22845c78b8e34b23bfc575095a1dfc3b6c7810ed9340e0a480931a0601826d5c0390882141c1fb4da98c92280a6c1c46b1b05369e0d28d309b2f041c6b8824b0486345c6cb81d89b4b10241fd873f0f221cca119c29b04650f1e0d28ce503be004c04e83c707b201bc6d1c29b06211e0e3b787829b43100468d4d9b88020fd2398c7310f1e1d4c6cd4d9f834a35846724d9d8c9215d26cdcb43080217f468d8bd301f236420fac1f50159366614f85829b2f345c1e382bb0622011c0374d95852215ca6c9c035042d363e0218d8e9b2312f422f4d8f808a0c42295c50b0a5536360c28d8b804e0192366c7250d99353e24e8d4e843b135c2114215843a004410a4d8980920a840394d87885211ca6c2c1ad0621360e23485d49b0306746984d7f80f62c926bec25f1af71c3437b46f18f221bc26bccbeb16f22dac0a38b9a97d72fac0a1815d18112fae619815117d51b463c886d080b7010402d4d77841609426bac03907e9322e16a8c8a9ae70c940f04d33834a34ca47ac61d0cb123c647888db0cd623d26b8c04100520152329c653054616121a0c2d507520d026b7cd6f02b605140af8b6e9adf35bc0b3815316cd35be5be814f17dd33162f88cc49adb0b541a0433f85aa0cfa377c6ef015e1e3c3704d6b80fe2be2227c5f7089d35a6124810b00a9359e19a8b169acb005410b4d63802a084a6b0c01300e1357e093800904c135760a281571765346606e8d189ab712046acc75d0e91355e36386e38f221b8a6aac30707c1353e6a7849e9aa7088c1524d51806e0fda6a7c4411a9b10ec2a046e58f161b922a0c541081911362fb844c8a83150429f85d49a971c2c37a81249a93086417283109a8f024c0564d4589b2107a6a1c619067d229e004825c913f05ac0324751914e0d2444f4705809e1d443824d41864e0f8269fc4b7090934f602080729a77000c0304d0f89ba343a69cc4dd084534de08380568e431e0439046d98e4a1b6269ac0ef01991d763c8875c9a6702646724d31808201c2697c18500c934b618085d10a2134ae0c381e09a530a7c0394d278122033a37ac7810de9349613d82c29a470f2c1ee83109a430b6416b80189a3f043402b4d1d897612f42598c829a3700dc22183f29a33016402b832b0225345e0d481ab0621345601683f49a270cac08b47158be60eac38a46598be61962688c2d301820c84176433d85aa0cf2687c5a50845343620d83f49a1710fc2ea47518f1e1b123a2c74508111c6636c87250ea10cf61d4833c8d931e2c36447138be21c62305c5f10c150cde1928054859f1c4c16742d185a20cda684c1d507c9341e04981229a0b190c2514d038246340664a86ce8f2f0ffc20f472f8ece1e3c3a3472d8e5a1cbc3cb4cff82a22c3a303c5f1065a181a302c5f10c0933f62f886068b97172c3224cfb875e160a67cc14b02c20b7e0b28b6e859f0b3c16f4cf78be6184c32a4cf585aa187c1a245e58bca1912178c2d305e12ec65d8815117a933ce2f885e306461812394c4eb0a251c4e39487950e251c5630f86588d871b0c38a82f299e308bc2bd851499df05745d64ced8b9a0c42675c15102862ef2175c2d305d50bbe16982ee99d306040f04ce781b604523e0c7c908a61f02119c1eb04651b9e3c086e699cb11b409b42e985a60ba2671c2d50c320d0a670c5f701c21136213844c99bf17c42ef8cc68f330b5419e47278be2337a1cac39507820bcc3cc8726998717c466143e98bea08ac2788510823316e42e584488223046417d811087cb0fa417b83e4915f22cc455866b115d328600084630826059c204806119421cf266fc32d0bc2182266ec99b13d21a0c4f64cdb85ee0c141294a01933a28043338a0299b3060422184a099af026409b4cd5830a334e019806499a30cac12a4ccf82fa1de2061c0c30ef300bc03243c987b60f2418846bf8d7e1de2666c28b0062019a665c02f0316019238cc3290c151c4601983f485330a6417987110f1a1c6213ec5f104f93326019806684fb0cb4305425784fa019a113c2270a29094612882f904ad331e19686088fc71f8c3f44cc5865e182a661c32f0c11330646988cb08a623023f1c7e30fc3114c3f04cbf845e13ac2884cbd8bbe180a65dc78f0e0932e62428cb78daa1d863c08760996b14e465a801103e2144c282858107ee155c30e85e70852175265ac22b0452160a386c6bf0e1932ce29c840c996316bc21147038ede1c0a657c5a10a721562383c7910e0d32b6235840c995714dc149825c8c0f17743034ca980b2015c195824e994f1e3c39847998f321c52652c24700b1328e3828ca18f1e1b3a64fc5a1084132761d88c8f8c26323a64dc5af084132662828558992f04141884c958f1e1bba649c1fb19231b4c37fc78b0dfd323e2f986910cb132362fa82270621322e1d5861f0681322664489f90a4a23a2644c5170a3623b21dec2270a210c5618a83490779082610082090031) (q (ReplayFast.packedGroup 6 0x2b1c2828dab07ee0bb421d82191c7607b46fd4e0b8a02034418f82ea9ae72b1c56280a703ea0f1c016804100aa382c71583eb0876110471d8d73051e38826b9cd89081a093c2458d729273142c49c4e0b808209041248d1700de07640ed83a109b60f8a1e3c3c718ea2e6405381f5158a2b1c6cb8bd302c601046948c77004200b421c8e3d01de389c70580050dc202ba1e3c1f5008234a463b80a7158a2b1c6cb8bd3173200b471e80ef1c5638fc21883eb078d38fe28583f8878f00840538ac5158e1ccc39b86e30e820f1c6038093029202ba71ec04100aa092c1218d1700de0aec0ec4e3b8a7a38e629d85d49c6f17f46d44e358bda0bc2719c62708fd38c6016850504fe091c1fb8215042e17bc00a8055020e04341764e2f84de2e62716c7350ebd38ae0538ac5158e38641fb4e299b0617543c8c53d081907d65a18b9903ea1e4463a803d1c4e31dc6fac5391bea1032713c4630826142c1fe8e258e66388e29b86de83eb2e645a1840103ea1e42710c5590aba18e42d947318e52160a344c58b0bfa1a220facb431a36364c5e98c4f04761cc47108c770a720a7c6c485830e5207d2710c03d0036142c1fe873b01f21b340274731968600f42d185ad18ee31e4285873107f9387e04d842e9c3b005c10b4d938a0a35d206bcd9305d9034606b800f01a135b6235846d1ad9386e20981a5180e05446e44e1989f614041f58d83094a15262a4840c9c2f11bc2ea4e158c7e37ea709c1a51b6d38461d387249c17118c2098dc58a6e1aea0fac03d0036029c5628ac70f260fec5e987330e6e1cec07c86e30e821b34027807b18c20f1c6038093029207d435b43c788da0f1c0d281370962003c6e2845c9beb14e43c785a3053e36240d285830b0a144c30e85cf08e537460ce8d078292341a494c53904fe37d20c2c70d0dd1029e49480a7030a31d40b58c0708ca34c40ce8dd10de212cc6ddc769095536ce0ce8db29253029c0208dbb158a2b1c0168e0b1b1234c46948d17039207140d4805504920cb414784510f8624a422c892e9c17382c63b8dbb18c2383e14985370b1e142c706c5730ef61df438387351956001c1fe4e0b814e00b45628ac71a62382602081c5035606a4703c78900a9381631b85d49c0718e42ab40a7814e333462781e5168605f45e9801d02d6301c049803d0d6a1b146668c4f003a187c63082370f1b03e4027461f850a332208fc5890aad029e08f8c770a72029c5cc8b43081a1e342098c750926187c700c28f1bff00e428283f68c3f029c5cc827f053e313c0f2861e8f1b2e6400d8dbb027e01843c886cf194e14e401e85a3053e160c28483fc823f2d0c5cc8791027e36ec5a18b990a6e00f4053801b04fe313c0f2878d00c21b5c367870d0d6a1aec130825d023e0a446038dfd834a01d23c6c1e51b762d0c29b803d0036104c30f8c75052206040b7825d17a6301c38480930d71187e5a1803d003604fc201841318ea06040b78bd3180e024c35b800b0e661bd4091819d0f1a01ba1d5c3ab0c3e1972053c0a7173137ee6c1840c814f2d0c3c88dbb014e14e429d8c770a1e142c200891a9bf3345c0388075008e0a741884df780e2011c18840a79be2313c0f28b43003636ec09f823b014e2f4c0c0803718ea104c03086d70e0607ec27b8d9a814f08ec01e801b1b7637dc0fd81f909ee15642d18c770a160ff4399873b0d6e1b34053804e9bef36ec09f86fb0dfe1ad4369809300c2301c209816f18e937d62d185589bc3009c0334dbb9b7637826f9c6f5081137865cc8de11732099401c850507ee09ac6f88c610082091c02a82150bde34426f8c0390a0a366a6f7c617081937b62318480992f043464b4dc988c637226f5c3a71ad937a62558de78eda1cda6f2c5010aba179c1fb4de38bce19126f0c26f189d377e5628ac70a7a14ec1378c4f007236ac28285d508760fda6eecca70d89376e21580a29bb31c3412e4dd7812605340914dd58c460d026e9c0e301ce00626e8c13f02d605f46038d0717a5373e0c280689b9b079412e4dcb8c3a17526e4c4b30901371e01281ff016613dc6e2c43107ed370e22e873f0ebd37063a2870f0d82097401d8db29b7f36f412e4d8f9b1e01526dec70f0e8936ee1328cc89b7319743564db782d2335a6dac62300ea0a7419f4db3852201da6d8c4650249169e1ef85a7059536be0b1802100c136b627f85070ba9350e21c84809a671194681c093024d33ae28583fc8fc30ff43cdc5730f061ce23cac02b048e01523c9c03708860fda3c8c07b18c10406080810906211e3e14f80748f1b00ec1fd462d8e5a18b23c5c46908d613fc2ea47898486092c1884781800e09723bac19d0ee7119c3b7c0211a051d9e0a48cea872711643f0431587260c523abc1691a651c9616a8d428b6b1e342da46c18e4a1b02387c7250e1d1be639286f88dd71c9437546df8f221b7a35bc7910d6d1bf63c886fc8dbb1dcc36e40958f2a02523aac7950f2513a63b784e88e871dbc3cd47238ede1c8a3a0c7810ead1ae63c586b88e7f1e2c3aa47358f161cd235dc78f0d751ad63c786b48e7b1e3c3b345b58f1216d2274c77509d110263a184088e2f1d0420446df8e7e102235dc73d08110bce38b82f2812b1b7c04a400b8d76002a35bc6b700151b06360800a8d7b1af400546b98d72002a35ac6b50015) (ReplayFast.packedGroup 6 0x16023f1c03501990e4e3f18393138a11544e7439388ae0e4c4e04c07806a034406782d3180d3b6e39a83f8883b169420e4ed982a211940914ed7996e120276ac4630dbd3b4e07380dd00ad3b460138e6c9d9f1d6c2424e9d82763a7409b4ecd8b5e0ffc2104ecb8656094a764c3d305913b1e0b78ce4820b0414762c10d1b45375e2328dd69d870ffc64f4ec18872372275fc6cf00c13af6324884e9d770f4c0ec4eb9834a01c275bc10b05c6033275ac03d07f53ace0208d289d6300646908229062137be30a8dee9d5f003400a821a936b0a8c4d9c1ab00e91846149825e877f136421142d18c220b421ccc66707320efa45bc9b3117a22e428c88b6936726d42938521136526d64dc851b13693ab620c872f09513aae29c855a8c27184c32c4d3f88c634fa754c5a30b053a9e25a84189d4b142c751c52d1d431afc39c4e9f8762197266bc4cd0b221062110c5330c4e156a0f3c1e7044209723a9c75319ad3a761d487249d37102c2ac4e99808e0f2274bc53d0a76342e2238d0a9d2b05442328480881310243b0847e9c73157c2ac86151c713a4e13781e500c21ae43694e9185ee1c92747c4bb014d39566e484631ca93a3625d84189d170a4403a4e89893e3a1e29e853b088210ec2ea42f381f202ba04ac09505e52f161378bc49c8b141472241fb8a2e07ea739c1e503f537ce39a874a8e6314e42d1829f1b121cc42ac4c7580fa029a618c081014d095e29c8584814f029c09f8256841309241208209180f025c1884ac7958e0ae406e8d70878f37cc093425799a60f1a053c3c719a60f1c12b8171180e029c618819f031631d425c84651ce536ee36f8dba8e2f1cd438b4e8582e2334a741cd31075a34f2740c19500c939fe0138bd382f201925a1c6490f4d128625184a10bce18542ea4753875204ea12bcbd3014e30c412b8c75168610e423184b9014e30c407b845d1a621d4c0ce873d095539b6142806698c31d0439b4b4398c22d0a734c7611bd9399e238846f1cc131860538c31078e00cc0428067050a3182730c4fb0a02175272ac7610811095e1e38e5504ae2f4c0538c31012634c40ce84671c9e397625f8d198de236ea627cd1900ad095e0538c311686095c0428c6084af0f1c72a8b43007a029c6188bd3003a0f1c019809304ae313c0f2800b0dea393a72acc071bbf05e46694c778dea002a5ccc03304ad2b1e0208da30f12377a1e3ce551732029c61883c702aa2f4c0a18c070132057463a813f1cba07cc562c02908861e4c06780d50bda042c17543c79cba07cc72a804117322b1456383c7005231dc2098c750f26140427d8d83081a38ec04d801903e208a40394c779732029c63b8c309c9b1b640304e2f835a06bc3c48e0f8622377e0858d7081d303a42284c779cda39740f28b991cba008c72a804100e609bc0308ca31c990f1e7338b99078e104c63a8e2f08da103429c8c771cba079472a80411c1e31840398e4d1ae739ec38443c7878e029c63a8bd3173239540208c31087201fc0398c61053e35ca1e3c3c70dae1c345cc8e5d1cce11b42068ddf1caa01047308c6103ca39a2733cbd3014e301c0c88e669c5f38bc72e4e679cce395401680931732397401180a718620fcc21880f71cf9399e0498b991cba008c0538c311cfe31d407b8e669cff024c5cc8e5d004639540538c31158a2b1c01680f71c320fdc2188e7d815e39f437043c79732397401183c69cfb32547274e7b8e6a38fa736c07f18c1397672a8c4f00822e640538c31158a2b1c03f8c611cbe39747364e79813200640f58311035e0a740374e77828639d6233819f1ce712ac738c7690ed61bc439a81231cdf00141fd4da380e2368c0394e6d9caa2e640538c3100fe318472f82470056141413f83f7042a17bc735c32105d939a672680729ccf104c23284390996120405786eb8dd61d92732c3a7067d398620685391cc231da150c2a105460c42731c43d1c7539863678ca70dae1c3467580071955397e02087949cbb01c4039810b0206368e1d68da2994b00ac0208ca49cb706740384ded897237b272cc0931c9d395e0ba8099027539565cc80a7186201e45a14e53881a04ec310833e840f081c00c4e5185ee06c2727c19f08ce048a726c291053e31dc725c53704b9392601c847108de36b41fb4d85835e3612723c09919ae129409d81af0e49391613f82149c87005410c4e3d887238f2720c093015d38f607b80ae9c57024409e4e1f8c7e11142524e1b9c3e1752494c505125107d62828792814f029c66981f49bf70a2c018806a878f09bc03041f5958e2b140fa8dfb021a185c0828041078e31dc016805908a2089c705c50b135137ee0fa8041078e201e0168056878f07d45cc880718ea104c5628ac7078e041c0868bd30c2e058c21c8d7398ee22066e48e2d1c7d185e6c48880878f07d40168b99100e31d41e38c610082029c5628ac700aa35cc62782751bf62f4c70583eb087e111c71d8d31081a0694239828f0c2e1572705ce0b07ed37ee05384631732104c0b184391b5e1b543b08e1b090212c40ed4d73805a010402a88cd84820924440cd171a61201e1e38c6103ea2e64053802d1ae6041c029810d020a2f4c6fd8c4f04ea08e471583eb088211346618881119a201c4698523029217f44688c0718f2154c2368e2789b6128a6fdc02d158a))) (q (q (ReplayFast.packedGroup 6 0x385a567c041159d37de205855c85c30b8410a4daf8bda0baa68bc38902da0d12646cd171bed039e14f85391b5e34a42c282c7059201d407383b1064a32327b2c63b0c253d1e0bf810103b13c9616382c9064a094a4fdc50b0b1619244fd4ecf9eda3b3a78fc3cd05993c6e0818d709e23328c12d4eed81ba044a306c2e704290c5e333860c83ff00940ff421f862e087a749c0231d251cb667b872c937309a47a3434d93720d3247cc14911f13ade2328f1e9bb300a475b4dd58b6208726d7c29f1d5134de0148f1a8737136c77642d187360b42699c4131b5d34b60a68d3286fb0df47b24d1580660fca154c321055133ee2ef8d2c98ff14dc1304c7d87a60b3206bc0d7042931e6236840c98cf11b40b784a298ab190c19c4c3788c612aa606c6590b0913ae67d8580877b13ac1de4bd987fe34525a4c46b1cc10ce6236817b0949069e0b68339034e04d23cbc28d00cd04166068bd91baa2d240828c7909c61e5a606c10518f237547b98b4897b3041463c8dd516920ffc6a2810518f237545a483ff1a3600b47884b9f897e12aa567c0291a6d1e560838794959b34c469e83ad054904166ea8b4917b22e7c0418c671d6631fc6068c37159e2b342c68105048e3c9462a82b9057a089c1378938820b37545a48041005a2b3c566810500a930365ec8081173d2f666ea8b491ed60ffc0538bd9081e31f46ec8f8297b33e4c6068f6b1baa2d241ff80a717b21d2420c4f939ed637545a483ff014e131c2698f8318f92f667b58dd516920ffc0538bd91bb3022c7c94c0d9ed637545a483ff1f2a029a5ecc75d186e3e0c63e8f971bb230342328cd3199e04fc6a18bd89f2f3e0c2638c7c9f2b166c7c9ced118cd313e69e8c4f1a613dae6ea8f6b169137666698dd5169234c4013889f00822b345678d3d189e0a4409f817902e204a40968c7d17b233241ff8019081a099405381e30a66103c7608dd90ec53e460b58cd29f1f1bfc38440b7816e00627c6c48d08193e2e23184849f1300ec72d4f8782f211b4032800f19ca06bc7294e59828239627c2c28b0ab939060a08e409f07335461b4f818bc2180a2a0c43b09161502365c6cb009d37d62188efc9bab37d4053807d1ba93dfe01b8d9a9ef3191c2c04df59bea2e7c019861f18ce08f401e8ccd18aa007c0f28085186e333c44f8bd9181a024c7a8c6b70d8e1e326facdf518fa01e403d8f51186d37d623a807900f630dc6338f791bea31fa6eacb9f011233241428c66826704cc6ea4f7d8232378a7bdc42708953de67bd8c371ee63de45a4841300f631f47a8cf5118cd3dee03f807918ce3b345a44f799ee62d2403d8c670b5e0efc63e8f77807a3dd61fd84631c493dce0208d31005a0ffc20f8f71839a015a7b7c4d909453db623186ba9ed72b3456780271b1601046988d3d00ae07146274f6986f238421e3c3350a6e0f1a7b3c09902691cb632d8715074a0e32306c60d0e5a0e626bccd6f1af139ae2f780c91cd51cb6396862a9ecb0c747b1c5e905d51a6e34d832919f93d862ee86029ebf0ebc32d4f5d87163d6e1d3834484bf32ec64a825f04b6101c0048126992332440fe4f598c7a128a7abc31f0bda08341774f558bc60c8c3044f53992207e27a8c5af077d3d3e2d483be9e9b16b431d855a9e970e9c3cc4ed38c86156a682c1871a091a3e3478cfc989f0eb402b80591da6313c085822306213d262f08cc29e8f119419a8f1f1af618427a2c30b05493d0e19583109e830dfc1f2468b876e18a43454f3f83ca32aa79eccc303c10a1e018828700cd3cee23283351e3e00247894d35812234d21b6c3b706d9184629b86109e73067403a469f8d3e078279bc32105d13cd629b81e504de15cc3c2825c9dab103c76a4f33824206dc1b54f31887211726accd5909093cbe13c80609acb00346b2479b8f363c3a796c64913d93cae2b987858e1e1e12794c4eb0a1d3c9e0278d57015937766ee804e9e4b010412582431a2e01ba1b6c62906d934ae1e98d2a9e471bdc790c70d04c13c7e19a8153024d068e04e81a3026d3c760bf83d707213c6e04b810301a53c0629b8f008eff01c4039819d05221dfa78cc64309b2061c2ae84a30f17140c3c54f178a7223d42064069851a01a278ac03d1bd20fea789cc951976049412d819d1d153c460208c4f1a613c3e01e83fc9e1b13ec2808d83093d3c2e1d082a4885f02842174ed782ba3b5c0304f098bce1122783c63b0abd3c161e6824505993c0e0408bbe9e0319242b84eff8bfa222277ec03307ed1e7616e879c9df70c1c17b81169c8700347214ef9802e086277bc02d07ed3bd60c680d09de70ec432d40c7831e01aa05cc0c701720062778c0530801340601c83f693730d841b38357129d0d761ae834d102e0d2440d434d86ba0d341a988fa920b26e445e851d117123e60498021024e3404030435d903223e41ae8904922b2a6c0448a16921b061c1c649039de22454481834912193bc6778890506aa23ea778c34f06be23e254cc23d04762a62154c0c90551036e06f80db00313bbe0c08443006e0352776c1870c7a129a775c6f50e9907fe11c82dd03fd3ba62cf8eaa9dcf1c0c0fc40e581ca00621cac2190b760bb2154c5ef05dd087e154821f07293b9617a86089dc7102c770c59f0aad3b7e2908854937314a428f89b89dbb102c4e0c5f50be6) (ReplayFast.packedGroup 6 0x426c6b98041178e01cc60f829101ee14dc830850b097e38fc39c87371cee1e0c3a08bf50aee1174324843108723ef48448c56a13709bc6b9509988ce4232844c639067135ce0208d730b1a422403950979fee100c84650898a160a4429b90890ae537a671f84bb1bd141a6759858d08220204834509585ba25827fbc58d1fee38fa6b9d095008235cc5c35095808201cc84a8c1f178e055401082910f020184848c40321211e0629b86d70d9e1c346538780a12b01046b9cd7300e5424e31c86aca123010472d908c9ae70a4429b8d731b993cae29b8f2b1c95423e29281f8a11b2e7c6f38e3ea11700b41ff8c4ea0d341a47fbc7351fed42263bd877d0e0e1cd43c0c78119d5421e012815705ba02b2070c0e108a131fe0f28c7ea10b119c0a59083866a3c8e0f2853704da3c8c681508185ba07f278fc2831e3d41fe1fc856f095132460b082dd19220182031c28100c52b1e69e8d311bc20a745634e71833e3f1c23381451ce141f651b8a35062141ee46789d30a522752822c02b208941e628585fd0b1627e283bc26d014d41d61368b9ca0e71bc43b484aca0e309b452249398b1a24e2837c6e70e0141b66538e3e9fa73f4c817c59717553d5e7ab83889fa73f4c8178b8098130524604506b897e39da834ce3f1845411e2cb902ea06f069481b45cb8b7a172a815cdc50e8d0146028902a976b0f7c26d81e097632ec40a781671769383e78d8e0ea07716342cb8c42909b0a0c42645718f0615c27d6c2830b5a40ea76cc0dd036129fe0408a7e99ff04f409b816d067d21362d690468947190c2514371827a04dc1b88377059920d641a884d0cce213a676c5c119d92c161938112937705fc1738386887b10f404d80ce936f33fc0ae81431631241648289bb136e148445d48419f5a2c540a48b04824304840928009080e098241fc805107e1484420423f848a08fc1884d2789023b642188d26a0cf09e4053506586160be408950639d6208b41884bc584e22f12828c27120a1418613880a6a0bf115c22a89349c37387c25286311c3541763a486fd03f1416e141855f0c8238e282cc1671f7e34fa82bc17f07a6078269fc6291a7d274625e864913a1415631c84db0d613c1e1418f06a0a7102c252505184de2cba827c26f163d0dd61ba80d4a09b190c2ae4cff99fe2c9a825c2911a794126653850900760ff270ece1d014d403e16c900ea08f0f54166504585a60b5c109504382ba05545845041847639ca81fccfd0c0a17842524d49806a3f7c00a80471a9140f634c8cf2a0770f54164503980fa02045954f8f9f1e39ca81bc16d03b140d60b3814f181d40ce239840ca06337140b38ebe9a4b0f4c692502f89821062816c4cd1f75408e1e990228e331c64030502b9a42325a814c1e101ba077a813c4db094e07847a486b2a04b385c09e4ce9820e33a2811c27b059913a619a814f04be3afa20ec4d70839128e236817b094507a60f484e8989f01046274e4782ea11b47234fcd82ea3f32810c07d167d407e7ea8427889616f42138fd91a6e05fc175501d82921aec75f501b897e3f1a7c5c4b91f15406602082490c2d405e03c8b3a9fcb025c7f250158302129a809c37d01a13ece0b7846d1f6535fe03f8d7ea02307b400c500f85a6034a428c52710a140361178514a01711b409e500980fa02045905007830e129a802c0f9029a02ba308c3350c21400e0388013019a0c740ec42e585ca0342800c50b18dd3ffe6c489b505a60c746464ffd852614dc0f28dbe9ff7142c2964ff9866a2062763c1a51d8d3fde3a58e8c9feb235c1598994849300ac08682489fe7088c1274d47828a03d416e8d469fe30edc61e4fef874a196a7f6c04703613fae0a98f3a9fd318841a14fe7833e119c2564f99828a0cd47cc4fe5813206c27f1c1ed09e93f862318b9e9e8b0c1c7a24d7d9afa04827efc2d305ae08627eecca707f53f6e2858fc080c706240314fd98052040c04b80ce9deb042c1718ef49faf001c1fd4fd58206025c0764fd3898610627e8c3a7054935a601580411ad236127e0c5371f81339610d82db0165027606e809d19c93f3e0bc8fcd88da1292377c0f51cb2050404986ee9f9709a40a283350c223f266bd8f989f8f067c23384aa9f8b19244d04dbb88c612e46dd44a1894210327e1c08b16fd3f0614985729caf11b472b4e1d82b605845dd4cef808200ac6904767853a01d41d182c884231d9c108815502c62fba108c76719de2ed2103c211040d35be0078e1c82773e5409d80a11c752fae02e8d6f17d53efe65b80609f7b09bc62d4fbb88ca05442424fb987a60e427dbc40b0ab537e601a8df9042a3abc10d823f048a3eac16b8c8c9bf30b4c1728df906163ed60248da29f67069409c4fb19f62053c0b38c149f63302c0a88c7a97733ec40b3816317713ec6619816117793ebe61a8167187d3eb60a7816115f9314e137827118a53eae14e81ab00dd3ea60838d7081cf0a7c4da85390b46161407382c90b9a0f7c32c4fa78506190c2af4fa585063b4a725c1e51c953e8e0ae8dec9f43155c205849e9f3f163420c4f9d960e396458b46bb88ce1aea7cdcb4d1b8b118c6e242e1848a0b827ccc467033e04927cbc2d305aa0e3a7cac2d905aa04ea7c9c071035a368a7c1c467024d3dae285864913b1367e0b78d9e8493092402a4e1788e2)) (q (ReplayFast.packedGroup 6 0x38428580971e3638fc39986d11c46119c5f681031776008404e82710496029a04ec061027e387404e827b022624ac79482e08207018c72f810b02060104121802b1cf1025e0318e5f01de38fc25f87370e8211742188dfe80c701047598063012e00b47668ed115b6296c0de8a910976104455085f30be2170c18681f103ca09bc00c81e9020e026453e84670986411c7468ae70b120f7c35686270c7218ec5708acb1f62121465b8d968987119c01187490e8e1b4439e80611b2e12ac09f8acb033a3aea0f4caa10b6e0bf453582ef1f2638bc5708acb0c86061c1418fb8837b018c04b8eb31da2296c766808115b5025e03185f10bea17dc0258ecd1da2025c0de81e90a1616344ea89d30bfa16b452f42d18d7e14c20f4c09700c6012c7668e07037b06cc2f985f10bea17dc153850b13aa276404785ff0bfa193436e8adf0e560f7c1e0898a812f3b447668063012e06f42c6850b147617d42fb90551492274a0dec09700c629fc04b858d0a16412c79a40979d9a018c04b8ed1149d025e0318ecd15124244016804100c6170c1868309153a2a2401181f1003214dc0f2826f012238245348fe5013237042338a7a80c701041218eb303d200b419382d10eee025c03181bd0806103c3b884ed09862dfc6658c3e8987067c759802d064e018c2618e71173e1da43b586f10e6a0fec0028e4f027e334c5d38ef517391dc61938eb31d0a2e9c221824b1c8d06f675981e9005a0c9c1688777012e018c3b88fbd0f12130c7e387690ed61db437887350e7e1d341fd83f91d1a001472781bd0a3a117a3c4ceb309d9018e5d18c3b00c6334c25f80a702e239c46084097864e0b443bb81e91d66025c20884131876320425f8e771822026412581751589025e526832705a21ddc0f48eb30ee2025c6118bf9098639da04bc771149a3acc19382d10eee00b402081e901022fc42338ac705220a6c14e8de91c1e07941378789057a36fc04b85330ab200646b9c4fb03e12b1e23384bb00823acc037819d09561da43b686d10e9a365c7468c351f5a40ea526c32705a21ddc0f48eb318761dc48358c108ee30c9c6ca82d08e371b643b843279ee6422a168c02d00821c6c52681e91d660b447688b6485a329340f48eb305a20c9c2018eb3158e13b47688b7f1cb2067c72e4ac7880a100c7598db3081e3b447598041004a2dfc5d384c3049641d456387090ed635cc6e64eed85ba0cd441142d1949a07a475982d1064f3b445c542d19e0629340f483271d6612ec7768265199213b41688b7e9ddb12ec2768eed1f7b3b445bf4eed804a2b1c3b58fc689db3b445b842d185a23962193cf03149a07a4759832704ca09b46648b9d16fe130c07b824b174e056421c8dc31d810c9e020807109763acc0f48041005a00940ce81af035a1e2402a84ed1dda0c9c1978b7f158e1d2c3b58fd3186e12bc2d68ba70c8e424a781ca4d03d23acc6d9ced1174529365268db29a33119c68c8d069b6707a47598db318b202046114db383d23acc6d98f0317b936ce13781e91b663ef27ecc4f71ce53ef60f28eb3187601042088e2f186a3e4c61f824b17e2396c3b94f9382c634cc65b8ec08497010425184e5109a092c7c94e2f8046058416e83a919221b5c3678703194e07e428d83f89b67008c7048403080a09bc0208ac70e121dac6e68db3173d2b1e37f8735158d382613781550046018436b86cf0da61c0c6538ac78e7e03dc25f83f908be148428c8e7283d301040f48243805a34820f4c1e9158e090a6f4c29b053a0ae4707424383d21ddc1214d97829e0ea26cacd3d1a620a6c7174777805201047d58fa91b2e1e241258e09203d090e8458fbd0082090c2858fd90b1a1ddc5b384671fee38fc6f484051b291dde7de908b04863f643bb90971fee067c2078b6e8eef07a47de824321163f642c6850b0f2641dc27b82350a5a41b43bb4fd996da2dec797c19f21313bd62218ef51fb10ea60118f2e8487422c12183a91e37381c61c8da39c7e34de29b841308c61c5a1d4c2431f7a142c845804103d23acc221879320ee3ca41258fd91b5e34dc3c48451053a01bc1d48e0717da029c19a898084873ef4845804103d2090c221879320ee092c7ec8daf1a6e368a121c1e90052010475984e11e36090c1139089012e00640f885cf089641a2844cf1b00823acc3c48451053a426c0374f1b83d201047598d711e360384844909b89c206c483483050a2941de0209076a11301bc14d829d1c1d3f660208443031a3f646d14fbd808207a47de90779ae23c6c0858da2a0d3142c82a50619b8a3afa82ac4bf13953ef612580411f253b166bd8d029cf716b482a4a4d80822932703c4111fed365639c819d0f0636540374d739b6612aa3bac26f0ee907a602081e9149b00b438dc71b00e1158e1fc85631d191c6e0208fab03523b1470341e99da207a2276ccd3004e3bb406e82f905ee06c473f8129003207c42e785bb09da11241fb41e9a11601047de81e9170e01cc285858d05221c6a0f4c1e91a7929262d684e483d335cc7de829103d21634285871b8a6e15cc21ace7b0ef90b467e382638df21dc20f4cb7b16c234f45268a49052241dc1a381e501ee14dc28584bf1c7e1ccc39c87370de21c1c3c187411cb2098c2b9857708be117416885230c9617ec21a871b03d216d27ded09b20d2) (ReplayFast.packedGroup 6 0x39a40d290710f1e3aec52b8537020601d2767ca51081e1f7416a82d3146a11940a68eed07a60a0c1c48a6b01ce189c52e8a57099a14dc7674eed94a228d40a680a505aa0b4c52281991dd931de0498c771a5930362e682ff0a720a7c7018c0c9deb289c507902d145d3b5616a82d307a60a0c1c3438f85060e3a75dc30105fe0bd418182d508c6119c5288fb320f93ace11d823914353aa60c180689d470b7444e477782de1dda735c24f00a90a0616a82d3050239aa73cc16b1b152d2630f8b49147939be18082f512760b5c13f825494d70b54169828314d50b5e16b82d30a0a0862735c3d3070d39a616a82d9034a05b409a438f85aa0b4c3218187071d397e31d828e9c9f09ac1378a969c8b19743554e2f90762092715c4951c3b04b40cb4ddd80720a2449d47dd9bba1f740458083147137763ee808b1bb938261af834f12a537a6019828b127537763ee8ddd008236ca6eec0891425370637f81f88fbb1f74028861f1b82284c0408a089b83021c03e8a389b6700cc6904d9585aa0b648054d2583ca00948404ce18502065266bc117019932ee01b8443201d24e60c68938969309fc49d4a6b8c760e2249dc2d705a6141410d4247848e411249cc6431f2d0c5614f85391d510b3e1a482cf062920ee41d8355105924960bd877692370bd418181168fbb2a040438a1b04870104121477788da3e5238ccc951d6d1a3613890308a9f38e431f855e8a2317f434644ef89de1442085c10b15961ddc085856100a229ac5928aed142a284c3ee8b49163e008c55082831efe2c9c794904f0a16104448d893907d616b42a78925165624ec66b847d0e312d26085805114f91f763bb805114d62c942c68aed0822042c5918a7d163e3684593816707521b443ee4a6b94d601f43bb810b150e2a243e587331692029c5508c39194b104c2318e2296931ddc3e587330dfa006c08580511efe13dc2828c1f047609e47394a6b8eee042c02887cb0e721afc5bd858d1be23dfc5ba84f704763fea3bbc10b15961ddc0858b49010201445358af7099e2b862078ae096931ddc085805115ea29ac5a5815d072a2cc4137805115ea2d2c209802300c21b3c2b08f9a95c340ac7cf43e9844e3ca41f482168eef1ddc0858acb805e39b23bbc0870eed2b1e1368dcc8ae315c439c477780f201440858a7d0eee2e1a550c18d153b346c53fce190f2529f62828f7e94d701446d04a4d89ee292620087108fbf103c76a87dd8e923a9a085c61f021514c60f285308f1310041f9410b82160e560288df0821701440858395183e2cc403c8b86872b01441ca8b1f01022bba1cac07d010e2dd2085c39502161e223edc4691691042e043801f00fa042c5ac47cb807a33aa3dfc4131f251e263c48395003e2eec085c0f902151e560cf8e5908ce41ca3c4c3950eef03ec390c01f02150e561ca872100a21ddc57f8aed164e058c2088025098e3e7c3a486d1209e01823bbc051022202045748af7099e03dc200858d0fb61f7c2d684e68e431c840288ae915da158408880f70f1201445748aed01ee044457982dd08021dda390ce07072b014457a872100a22bd45a58413164a2c1c08880f708720e54141840104de1efa390c051160e2c942b0811101ee1c843c4c2830802142c3ee8f290a1e14ec826472180a22c1c05382790e42100c07b84bf1ce22c5c23687890dc2421c00283fb0e661cdc383876d18fe2e7c199819d1c551e2665d8ca70e7a41fc725472181ee05541d486cf0da6329c37287208eef1f2c17885010bde0fc23b8c7831e011c8673790868e173ad4324864d8e6e1db4254453181260cd435c870918fd092e136824a89db0b74049833518fe1c2438586e50dea1c84799908689873ca448d439596962bd45929043014e0ea473486d485c307f41aa8c7e84970cd463f423388c607a638b8eb4837b3a8c787410b807a08ec6ee8cea82070a446df40979b8a1d6c7c5406388c63c52028c04100c6091c02883090b6e17042e280970f2a040a04bc051012e3acc0318ca507fe2b6c5cc8a5b01022a42028c051012e018c1238e5f1d66042c20a8b99037a2dfc2698dff1c8a33847aa8e6b109a2eac272809c837b042c0318051012e397c759841101de091c04084bb1bfe39142188e6b08ba21343a08c430e9a411a085c051012e018c1238e5f00823acc1218327187637fc7228ce11eaa39ac4268c8509ca131404ec5fd139d025e0318247013a01043ca80970b8a17042db8309020737fc13f85051c6211246b783d30c863b1c1a2890c813b018c72f8247012e0bf4187809d0225025e04b805180c6397c020879504923eac123802b194a3acc0288233053607ac794850f1a4a0e5204bc063048e00ac72f8eb3012e06f420a8b990216142c6ff827f0a0a391410b8f551cd60fa44268b8109ca130408141bd812e018c020810b04860c9c5cc8b7a8217018c123802b1cbe01047598243064e142c6ff827f0a0a391467082171cd60fa442684e520a9040e2fe89e2819338ec82640979c0e025a04ecdff04fe14140648214812f018c72f80ef048e0104759809708061014121832701c2027478d8dab1bfe09fc282843b042a38ec8268e6a813b38fc39b87410e721e0c2858041097e423422e845f033a10c42fc806f1dee0a4479485730b1241ea04bc0631cbe01047598243064e)))) (q (q (ReplayFast.packedGroup 6 0x1044365cff718e5051e7b98c6c8247048c60282131b4e046a091c377172e104c109814702450dde109811b06ee31b473c8c0501263634638846519a6060c082813f16d6350a1bbc2131ee6046a109c6cb18e2046c1bb82131a890dde5a08c6d06ee1c6a365cb4106ee2e5c0b184130a0f3ad47168ec086ef1b2c5a042599bae098c61b421384262d02116c09308ca00743754213803a046c07c803d0d962e5c1098c711b3e301404981491d6a1ccc39d86e30d9a02bc0278431047637fc6264213807a03e400e811b02c6104c21c8259180a069403a8071002600541168f03016a0b6c109804f0d8e1d747604213957e2b0c11a823b189a00e4109821907d632f428384ff0e523924812883f081a18841bb8e6484b310e401e801d0126401437086e7192a1ad436a8d2d04b234ca365c01d023600cc66a8cd3113e31c40c18c05087204140499005064f1c643704287810230ba08dc11b172e05de6178abf1586020403c8c6d064e2d0208dccd3027e00cc61780f70e462d0401e8db118e210e408d8c0502ee3334082801d189a0b7405a86e70d95046e61780330e462d046d88c71087200f400e80f719a6029408d80931c82065437082870d6a07946264db197a6301425f8ac1833e119c78a47238e462af655f8ac3064d1c8e6368cd3185e02940438b4109a634c40ce872318e2103c55e812d081a14cc6dd4abd98e230140ca803f050e3132391ccd3006630bc5e9818f180a39c4082471b80fa2e5a0a3c14d02b2058c6028c2f1cf22e5a01fc03f185e021c0408b41172e30bc0a38cc904ca009c0208797020a079419a807100e60674148821f9b6235ec12d403f836611945608abd0e362e5c6698cc91d52333c09f8265020a2f4416e8335004a024c0f28d030dee1bcc381870d0e461ae40fc825b06d600fc10f471b881e11d420a807d004605445a080411a3a01c4137819d00c21c6c61b4a05863e3d8a4a7c2d3063e0c421b4c67113dd0d661b48359129d255634b865a86b719b433888ec86970d2c1b1835b12a928064cf8a01140a26827cdc4fb1c510b4616887389f2f08f411c8b2e9f2b05740aa8bd4933f191c4cf4db38cda36ca737c0391cdd35fe0418d7e9f27020c8044ea7881e3a9a377c01d0ddd3c1613d8f049ee3104c7d14f3f84ce3cfa140c18305011d4e04c875285af00e416b493b807224ea535c3d514d53cee12183269e0f16b47834f3380863f52543c7dd150d3c9e00e8f269e330a2478c47178a6e1c5c3e547718f96142c3b887389e63186c2064ef39de63d7c03a4f1b815e3c0e3708ef5994e3ad2365c23b0d951bae21c8d430dd640126a1c40f098e350a091cec108ca024c3ad8c951b02048a777c4b31e613bb66c489b51919347e0208d1f0c2d3b562d686391f6e303274ccd291b123a62767c50b05261e6a75dc58109d623d275bc3bb020939a62e785bb089137e62828df8997f32f47c08d508af715ec65f4e339a6201047b84e27820e05fc0ec4cb982c632e46994e1b82ce0ea26f3c6470951247e2fe891e9b7b1be41524a07940a28044d1ca05140d267e4d18a01140a267a4d1c6690ce2198c4d14a078cfa281a502c6830cda28124cfc6690cc2267a502c679140936ce330866b1331357e18185d3089d0af615e8ff298ef0f3c0f04b9f9b06386a562c3fb1bce2e7a1bac02d013205d42218ac506ea0ce2606c6391c4d2dae38c875a96933bf42ab84311c65169e14f85a6818f0a340634ab19d0e103253ac1890ef1298e0248fd100e928d62f08608946718ec7744a1f804e1e5a4bfc5a1084525862098fba80ef010403b4915866a097c38e836a91f308ac278851286eb063404c83751cad22461338ffc884f109c228482d8a0a2f62343c07900f6309a1aec84312fe0d4c4b0434d86ba0d34343882306962092343c35b06a220b210dc21b0d0e265c33889ec911709cc48146878cde1a1c4d2421b8d061a04334899a81bf00d4173821a81bb037406f80708eef2e6c5af814d16d513d629d84f4817b038c09480bd1bb51be603983ad00e105f60be8d8a871f178430242af871e0adc157888a871f224415688ac83fb1be43878d5e809b1f74121804d071e1ddc04481fd1466187c53141fd8fba17342e982d305b23bbc01b8ccf14a2040c20781fd1692291483881e50a6228d4232833508e623e46de826091f314cc206453185aa0b6429847779412333c506438f809a090c3ee82d505a60b64208808300fa286c5068eef006e289c0fe8a1f04e2059c7378a1707521b3c1c78a0f0a6306940b48134871f325479d41fd82fe3b52026c243009a020c03e8a1b03fa09c41378a1f1bba285a0fec4110fba07f43bb838f141e287c19a846711f107f601084110fba289c69986cf0daa32543b081fd141e39a40d28a1f0f1e1a3451541fd944e10443ee82d505a6046c0498eb7143e0f4c141838914d6189c77a404d848601343ee8415020636cc6f48ea919aa334c01d81fd02d6079401289150112287c5138531141d24565528ab114ea14c619a8c7683fb245454b410394820224504404d8c3e01345a48039147901363ee861f1412007417a830105aa0b4c0f981030eee0e3c51a8a4505ba0cd40fe804d04a622520fec38f148a0b743bb8a35012641c40f286bd0a621c0c52b81fd0b4613dc606410383ca1f74528840f1d9e) (q (ReplayFast.packedGroup 6 0xbd42e983030c0a232415382550062040c6388a2f089e17f425e89cf083626b2636ca2f0ba60c0c6364c7185ea16fc30285d3060601ec52e823d18db113c631c5fd11a500c617a830111920a9c12a8c6300623194636808518e2013415382ff05ea0b4c1f185a115ba2a1c54d80a7199e0edc53382dd112d31c62d08ea9150d31b602685a11445319611e8239142d318e2a88cc8806300c47ef48c9809a168c2d08aaa8207040c5208aab00fa286a081c8c90106040a464ca4b00f6288a404c8c910122e4a613c26f16592f466138bd0897312e46154c4da0a63b4a622c66310c130de0ce8076984f309c5418083151130c62e28448980b00ac6024c2f87460e8403b48c980ba202461580791679230e02e8f93167235fc80b48099012021403f8af690132df403d8b26900b01f45c9447980a22e4a23bc479101211ec23b880488f3232446d8479102520264618808984f01fc0408aae981311b423480a2980b09043bb4bd19476290c0458a4e97930a9403a4bb1861a3ed25cbcaf104762e0a5c7cb6317b6020c5e64b4180fe02046344225844608940394b39967235fc7c98c2896732ddc576808916f52b260258116897312e425a8c28958711b424f4abf83da1752553c0a702ca054c5d949f596322bdc0a78b4493e709640b3815316d1230e461847d11b513a613884e893e30e8c0d8486390ae19d4330885c8eef07ac10b42df85be1ddc5d8816318111dde16f877690bf042c5bf485b8be217cc355485790b6217c3348862901b215c4f8880d0a3a203a4f8c5291dbd215e40888590a3e215a4b5c19b2016064216fc96b05be2d5c0a98b6285bf052c16f496b82c22ec22ebc66111b90c6e18d8c8913ea175c4f9490f921e28ec529815f148d243e4878ac902b62a32487c15d02ce2a12483c39f067d23f60248070818b012414d806e816f031405b46879c5a0fea167c01d0872401212cc687184e096459c82cf19aa334c6678c63027e05ac5e48bfd003a024c07c84391e350b3e5c7825916720b3c63a48e18bfa22f2466c47108190b3e12c8b390d0e309c4b588e3020909661678041119a0ffc12c48cd805a016212cc2cf014e096401688078082015212cc259171e10443438c27154e2a940868ff70c2e3192167c687184e2a9c55288cd04b22e3c40380a7082231143438c27154e2a947fb8c65136a185c6988da7064a0cb418f826f051e1e640ce80e917fa24bc47e890f120e1dcc2fe82ce900f201c1118d3c900f0ffc0208687184e093c086880684b31a1c6138d8d18c639e45fe8ccf17923dcc05384b51b020962343c8e1171e30c44708687171d23864708c631996334c5e4817917fa067c2338e5d1cb123864f880a7154e3cec4708b38957b162c53fc5fd14051a1e0d98aa71e761a1c59c49f181022e3c669813f13e23a143918bfc93e302045c78cd3027e133c2078bc901ee10e46e18dec91c3118c25c80fb1d6a238478a8737171e067c3a08bfd1dde3a145e4496b8cbe012c75a84bd0bfa1cdc3a0845f08b603e42188bc91bfe32fc62282510476234c48ac0e909e1238e26e85ab084523860d9868691bf14e46c4829f062a1ca403a8585193a155a2eec603197a17742ab489f8082362402b80590df203747a1471f854e0bec18583e1049a0aba1b5c1e5066a24541b582ab1b821c7a439c61b0ca921be25e845a907f136c31c84a689e313c403847758eea312411e8b328eeb08e411d8b3c8ed3067c7cc84671cb91c8e25f8e748e37336c7f641b98e3626640dc88728e37070c0dd886e8e330d0c3118fe908191bae4b58349133117262e785c908e51b9e00f90408d971a9c27144f383e2173c2e484f3206508c611880728baf147c471431b8636175c470851911cd175e293852113e10c6e294851d0a46237a167c31b0bae0b3a278c0eb08a108ae11584f103e115ee3cc833f013211c4729444d8a6e163c7674287887e111c71c4189992a3faa0bbc545081905c62c28581045e144a0a3cefb1db1048e0fe87448237346c3c9818b1c3100fe08d8bd1007e2e5c6678c2f02461da46658e8518e2301425c8fc6824700fc5cb8123185e046c5e886f119a606240b881051f323012091c11b199e2f4201fc11b17a22b0c01f8c6d02ee048c5a08eb50e661cdc3ae87410eda1b2c0a38d4518e2104c2598233186e12a40ce803707e601c403a83f5084210c400980470af611346e4845d135204fc077856b03b203347ff8c72828f00fc636814708360a1c4bf8c728d97046c5e8846108ce384c6024287807e31b40a3841b02462d0475a87370eda05dc08d8bd1157e2b0c285828718e20dde0c08a7e850f12cc61b819d00e201d40238cf108a2272a0a3c12316823ad439b876d007e31b40bb811b17a22afc56183bf18e2104c23184b304663c542548533033a191c01b8071081a01240238451028e31cc28a850b042715944e9414780e2011c0248075136a160415081010a26400c2e785c902d211ca091c03f157a31b201fc411050e01f45a086cb0082104408d8bd1157e2b0c80c8d31189a06940398023180a0a4413784e9020a00fc5508c7082372afc561811b04260ddc5cb812318e2051c1ff8c6d08221b9c63990191b3e34c4626877518091b9e1bb8b970426051c1ff8e0718d9051e08d8213028e084c016811b157e2b0c68f8377172e) (ReplayFast.packedGroup 6 0x374c0d845d18a1617361498f2a8227044c5b3447b81222fa4666847a86cb118c6e4836508fd16fe3c28caa8b4f12ec255421180f62c3a089c09101062fa2048c0910421025606d81128123024404a459d87aa1ab22c3c4990926353a2a0cccd17cd0246048807d17d91096743904c852f14e42d18fa4852b33246708cd28423014458740f388821502048c091012b187c5b3409184222f9c0f2826f0b062fc429b805d1d9a2c3c00f85af14e629b45388a6f047600f43e587210e661cec07780fd01f203cc37e8707175a00dc6e686e703f21b0414b829509ee0b6c04880950f260334212905b032d0846108882d161d08465cc8b6704fe32c4258858317e216bc5398a6f0a0a37fc2af85590862179c3e58627092e38ec3998bef087e1d7420982110911160e2d788df196111ee0418b66858f01cc02382c70ece08fa1ccc3af0c250ca61948604871f0ca4353838e86470e9447a41bf837e11ec316839885df04ac19e40eb8bc60c8c17740e581d603922b7c87319ee156a2b5cdfb0a0a37fc743849d1f0901a60c780688ac7101c20284bb0ac61db425485650ad63a346f983f88ac7101439b874d0ac50b5625e870a859314dc3a242138b161dc20dec10f00a2043c01885d10b9a0c0417f82f505aa06f414f82131a52003428985870cb2343c1ef85a70592094c1058d9a84270a7c2e883010a26084c2b780310b0614cc03c8a8b089f104c1194213944e284c0398075007606742318ac4837b0b54087856f006216fc17a85d30606171c2ce86570846108448d8609089e06f4690803b0426289c5098a2b0a1633ac399875d13aa3dc422b87e48427084c03c8a8a8427104c25885c7006201e4547850b19d61cdc3b684630466084c25446578fba042c56b459d85aa043c2b7804d0b3a288c56b8ad10c5734dc3e5459d86020bd473782530b8e00c42df85d30606108c26e8609089e16745158ae5153e183e2fe823b11a5167618185d3089e16fc17a860900620afa16ac10f1abe15bc2ce82d50bb7013451142d58b7e0bd4304803106060b541df8dd50846284c08b8a2f096239dc2fe8a0f0fd2395c07b8a0c8b3b357c2e883010a2616fc17a86090062167420089a9135614744d6459d8ade01e401e83fb0e6e1d042df82f50c1200c418182d305b20efc6ea8421022e06f454985fd0fd221bc07c843101a629822b7c0310b7e0bd42e98303009a187c525856f07fe1824504844f0b3a0efc6ea8a39022e297407d85fd0fd11676026861f149600c421184b10ade0ffc50483030ba6113c2df82f50c121744180851314a2118c78a819d00ea0a7c52b850b20f6094c15c893a837b0ffc18082f500720fbc12981bc8adf013430f80310842292a16bc7331d690afe285907a821f043c54b8e6f021e33bc54b410f8486043a140c99f140e269a123c03d1d6a1cec46588d30d9a1164027410f860207cc17a824d021e16fc2e983031d66091c2aa804d15560a041f58609089e330415f8c63007d0afe50d82f506061374540811701f61eb2140c04d06020bd4126803105aa0b4c14089050b8e158444c88a3117622fc45e85db0c1e0d5433a859d0c561d543c342818b7e3b92123c30103e60bd412681bd806217442df830105ea1824289831a821f0bd40f98301049e0134555810f037a00c42df82f507fe182448241bd8ba20c04289410f83e633245208e4f05ea0c0412785d11d66043c2898884821f00c444385bf05ea147430488888063043c0de803104ca24ec72741bd837a00c412382d704d20afc1408a4485af043c5208ccd152d0afe0de82470502377451e428185ea16fc2d5860505fe1684087803104ca0c041528de104aa333454f8aa318ca0a4c2fe8892848f013443a8a4a837b043c018804d048e06f41338aaa848f043c018826704da2a920dec2471d5206f2123c10f0062099c52041bd85fe1684087803104ca0c041528073037a00340338a38837b1684087830105fe00c413282a51a7a01cc0068067112a2902087c5af006217342df830105fe0bd418181bd0b4616b402685c715ae195c3028add153609bc1368a4b014e3b441408a751446094c5438a67021e08ec07a87b30f761edc2b7866d0f520afc3d541bd806209941238e6e806306f42d780310b8e0b5c447850b0ba60c0c22789a8911f06f4028840090eb333454d42d780620b5c0268ad685af16bc0dec03105fe0c04447803105ae21d42d58ae505ea16fc30282ff0b9a195c2e381bd060228ac12a823d1142106c2fe888911e623642a9866511e1228645088b6912b01fc44a48a18aa221f216bc03106020bfc44781bd10ea0bd4180825505ae31942df85ab0c0a11346364897915e23c433386790cfe27b244ac0851411223644688b0837b00c418082ff037a223e1528d3c837b286c44a80310b120c0417a825505ae2a5c759888f0379225643a80310b7e0c0417f82f509ee16ac2e3803f0c0a090c12a8897152e22547ef48979d66223c2fe88e8912b00341528072911f142c55b487590ea0c0417a824f19de095243ac04d111e21d411e8243144521d643a888f809a2aaa43ac04d10e9223616a82d3112e0d544504875806221d456b475185aa0b4c3a882d505a60d3c1af889490eb00c42e385bf06020bfc17a8293054a21d44478551111a146430488928063090c2cf85bf0602))) (q (q (ReplayFast.packedGroup 6 0x3a72337c66f0d02250a44cc93d128219ac49947c1860a144c275478d97720e8c5ac816516f91b0e3e0845508b2249a1d1c3a31f2a1e345cd43a397722de21d0c3a3074201d21cbc0d9072e1b0a1f3c3a105760f9a126c2bb0499224e5e5818118d122160e88d4090df0c9416083e08fd333ec2af45e18bc20ca218ec31d06f60f8a117c581045e16123c6c15902be2d7a3c5c8f900311e1e01e878c8ed73e3c79f4635805a0fca256c30b049d0ff625a8463053e0ff479c84ac87fb1dac39a83fd007634a230bc5391382360c659447785aa041208ac63b05ce0a2478e40e78c6a027457e80e7162e045430b8b1902ce2c545088a0f08ee141425086798512157a23bc0e7162e027457e8635027e045430b8b1902ce2c54588878719622c4c128823908ee2c7465f85fd0cf111de31d83d70d621acc23b8f550bc218241c582f719e91e1e58880e7162e027457e8635027e045430b8b1902ce2c5426e8b1d197e17f433c8b1307a60a0c3c3805f125d1e1e07080e903b119e61538599047209444764635813a2bf40738b17006e045430b8b1902ce2c542d785ab16262c7465f84c90bfa18d4588825104ea08e444488d90aa2343231ac5ab163a17f465f85af1626364c144841b04d624d230bca11141e13643c987db19b117fe3c9878b19b1130e2219014822b027404889b702b60452089c6430225032614480c8822b2bf408a8b14881301fc58941159422283c55040e781ce020404841139da6044c62640e7822a2c640b38b1501ce0a0c26140e7822a2c640b38b15013a2bf409f80e7082a28445078037081218cc730843f0f11102601b84150f12039c21f8a110a02283c71d8e61081a188c1c683d30985039e5088a0f01ce37dc2068e971aa1039e6a884c30c76189c0738b1b0a6e2c7421884cd0822118c20444a18c6619046ff8505087e2afc3c34115813a2bf409f8a11141e2a72054c9e513ce19e44ca409d822a052404e80a9014a21042508155012204fc32185ff07a60a0c1c8890d1daa224c6798715163a2c6c324805f110917fe58b84c381062c4a154c4db1eb102a604e84c30292058405384a102aa024409f80a918260e6c1eb863d09b6303423585ff05521abc2f08f550c120e2c17b834485533034235839b07ae18f426d8e9f075607741c5890d05120aa22ffc59f204d04362f08f3c8153197c2618149013a05540488161014e014401685710bfa2ffc2cc8a7b14f202a41e786170cbe30442d98fef1b5102a6250865f0986052404e813f02aa0244028802d0ae217f45ff859914f629e408681d903c203a43f489db015216cc07989c4821b043407086170b66276a261c051098517ee66186ae8ae332f47c083f6898710442508155029202440b0813f0106096453b804d005a3fdc60186171966227c08683cf1c32078424583f68943058c04e8149181e045458c808300a23002118c77b1b3902760b1809d0292055404881151ee62c6204ec161029205540488115094205540a48091022a058404e41bf8bfa21ba04ec4d9077e04fc321897f0b563dbc803846908d63e042258655039606fc04e8c18839714546788230837f142c0e58b1d037e34c20e5c5fd13fa27fc33289e2837f142c4ec89d51396275c332864b0bf617fc22c81bf0fca072c4c544a189b22c5469e8d31084625fc2d58cf11ebe03a46058f6b02090c8628585710f9509ee6c184a084271f6c6fb411580f601f40a4811517fe058405380f9009610041098c110a161c845fa827b00be130c6ba4213822a012c200803d00f601f40a48bff02c2029c07c80210f1e03a475a805f0e762464366827b009e08ec5fa411580f606f407c889902aa0524048802102c2029409f803d022a2ff475a873b0d9a013c11d821317e5091e2fe8d90842729dc3218f6f08163c6208ac4d91e9e375408a81050426302a08ac04b07a634ac0ef9029022a038466281ab06420cac31a827b11422fe411d824691431c841098bfa8c6b0e1c7dc8635068922660a48163113201ec600489982c601f40a48c0f0b5e05540a4809102c6017405282df004203e401e83fb0e761b340278235204608ec5fb489593da27bc33c899a9127168c755488f9b063532442c945122e19e44a148758c863132416c50b1e5227e23d4c31d064a086210ec5ab04391e1e14480de8ee317a417645cd84ce17323aac30505ee0952060c0c11e6d1d1676381a5002601ba110c75d0dbe0884242406b850a01aa167c093059d161e2c38d148e173a1c701424d864a088c12646a79672230c5c8808715e1150608c8efc8227102c70f8e628123044c0488be904d6099c2a08b668caf169410e447b8df206c204ec4bd013908467018f16822702445f4847b16ce044c5f68a731e760842316c43b1f3511ee0488be902262fb423d83ff161e18b42268bf08c5b044c5f6803300ca11ec1ff8b0f1b12168429c840d12fe118424784b10b923ad428987370b021db46f345d38bfa23b223dc0330e2211ec2a8806688f700cc0488be914e629bc23d823d189e2c3a23dc03314e629bc627871102262fb40488be908f6163c64f8bf088f724746bb88ba854716842c24113822602445f48089161e334c09f847b17ce166c5398a6f0ba22fc46988d3d1b1232cc15184610ba635cc77e84310b0e2fbc26385e3881e356c20c45d38066) (ReplayFast.packedGroup 6 0x28ec3ee84150b3610946c4804119662984039807116ea08e4133839f068e174c1278313065a0c943a784d10c76167c77186b309f614046c184e089a310545c084d10bfa139427cc9e5132e15442a9857d13c227ac44a84f9062d1d3e5198415170213442fe84e512690e7e5ba8b7704ce08e45bc828f02661d3c127831f064a0d34445812d092a0e7a530c5051bfe14e40168a3b0fba0104659842914c20a246f2904d0aba12842244a619bfe32cc21484610862141429c8b770b3628ec3ee8a610b3e3b8c70186370c5e2df422485d5098e178c0f68a451af129865bc8b7714761f7420a8b8107ca3e041db84d10bfa2a944cb45d3843e118429c821115da00b451d87dd15462aac2e9863b1dc613ec280822f1b06191c25d8a611d59174e5c085dd0ba52aae51d87dd082a167c2a88b8107ee13442fe8f8111b22a9607984e6954714e46f288870b3e2e043018efe90f70ec451c474f96f22ddc443859f17020f941db887a884b087c5bb859b14761f745bf850b154637fc2828fc110421e0c5bc874f05123a9c2128b7c9547087c5bf850b16ee166c2e68b74855b262c3c182ad0ae52a7e132826f0aba36b460d4a979aa60152410c269052614dc706481796462c9c0b38a510752168c29c8d291b324124367439f812235e40cb833510320d0c6718799073e16e441082f710360bac1af8816952702445f581971ff12a3e20a8b38950b423c692458788c6178a12fc465001236fa10fc211082a087c5478a50843f097c2c38a4d00661e5c12f858710be087a537c0410412383a10fc0910b0e34f41488d31033a334c09f8cc904ca2a14615825914de0cd40f2821e950b097c2c38cc904ca334c09f8d31033a34f41488091199a32cc2308a97150a06243a3859b1d4d2a166668cd3032a3a0c6988d890fba2a145498e0e952f30cc610833503ca096a549c24f05f606c22c3ccd304be08443ee8415142a161c019879704222c9c12f8b2116462a4c7428aff081e332450a8cd3027e099401987dd199a32cc58f846108de11c40f2802505ba398425a83f70862178c24082b51dce1d8a549c21116462c9c12f8cc91642334c09f826501220cd40c4871d199a0db429c8b1f1656167c329879904a2166c11c88a494e332cc234846b1cc22922526ce7f1d0601040138d311b1233340d882fb01ba39aa42fcd31196604b46c5425b9a96096a27fc463096a121212fccd3027e332413280330f2e097c6168a6f04b2217c6658bd3176e0244049833518fe35ec7c1425f80661e5c6668cd3027e3324132825f19962f4c0488a710b2a293427f4a7194e230d41078bbe84bf2a4c12f8595199a332413285d10fbe308212fc0330f2e334c09f8cc904ca29c461f8c3503ca166c11c8a9701220cd42328ea70e921d1c378825f024a2a761488c36952f33241328e85177e3a9c01282dd20b92a4e664826504222c845948595199a174458f420f804a0b7410747df8a6e1f7a540c14b041d2936383850b0ef63f0242fc537185616343ef44ff9e7e184460e43fd880236ac1fa83f309fe223a108c07d009610545268b3910be0c546c4829f0b4614e4394807504ae0ec410885a307f929360448a4d15022a3c6658a6f176e01a4659801f047609647c3846104da0b7404881e503f20cd40a58f130df52a065268a81151f34a40068e6c95032934044804b0fba10545418a6f13aa32cc0198cc919a61e5c1328259150211bc2388a8b9cc2366a540c04b14f702440ca8a7383123dfc37d84f70dcd293630f8089007a012c20a8c2d14de08ec2858ceb0b1a1ce435f8a4d0a590ff618a829f16fa142412b864707f929c66668c2294df333460d45878802161a536c26d1a492986207841116f91a4e1d286930c252976234843b085d295e282855e8b7b16f42394a5180a2042c5944217842e08540f685ef0ba9291604c80b5806e0062058c1691ecd000e05a80030161290672386431f9928f67b38db708e2241a106c31f041a36ba51cc8f51e621962517c4631b4928ae11c8b3494370f5c3594a0d87020f82504c2fb1aa9281e17e830907c527fe19a8bfe93fb0c3415249e385fa0c241f046198c320e7c1b9833e93b3314c1368b8a93af142c63549d59856021c59e49c58be217cc35649ab85f60c2c12a49a99b7a01ca4a1c02512850d8e1b18c4e8c2309a430842a9830e0aa24d3c2831e9915ae6f4856a86c738cc20f435986c60d6249bc671126d08b60a6822c92ab0e944aa463587fe18d2191c6970645268e76e8cb489db050427641098212400a4a2c0212039250e13c8c908d1b104c346493b8092352249bc5891345249e2098cb8923b056471e491b8b1a3fea48cc1b30215243600f8d468277102c09d41ff84e607fa47cc41b09cd23a62098fbf0909237e03f807b16550f9e19283e691932324028803f0116020c5c048c9a0722e040438afa917f17bc17848bd801207e21b5c09d1619083e19a81e506d60acc15681f904be1bea102ceeb1d4d06de22a845711b103fe102820f0031036606c81b701fd11e65d08b7d011611e241dcc6108b920c641d834906be20c2458c46d196522be232814d1a850a8e29c82a28f1b165c01f43a38f1a0e8c0ad815f02ae2d8a450c07b18d108be11787290b0122662fa85f11209121e20984868cdf226433789370cd224d2340c48d0936)) (q (ReplayFast.packedGroup 6 0x103400f880100f62e1461f8a4f05ba205c43b8c1316d920060538b91179609bc4004c6395ea2cec5988b07169609d460e880185ba07947a98d3280d736242ae8539081a11844da8b5d18da20044588d6d092a00f4044807d003a2e0c0358b68892b31b41478251092a020c49d8aeb066a2bbc1368878892b31b41478a1d16262bc4109814f092a318a636c2590112020c57948019b1215745ae828f04a214e42068461100200f4044807d003a290c5c18b9705ba01ac1368b6910ee304e73382f10bd237da400c80115de020c596480196ba0a3c1288c1319f20664636808304e624ec4004c6d98da2bc2609c539081a0694238846f00e200345fc8e611416020c50e455d8a7210346d380411a6200b40d48bf1181200646b98ef7092236342ae478f9b1214e418a878f1826144c0d287dc96d7345c7dc491f84de247a542c4b7124d209e22888268b6b12ec207816508c610e476084378bc61d8c38181e504da0b740128a84886710dc21985b4915f2dac4574c7f85e217bc2808ef690df2f344378025111531d66238bcb102e2ffa0ffc02505ba07fc83780b298e7315c6348bdb041e303a638c40f0c52356459c47db87721f6c1544b39899a165c20c455d851e1572450c8a11741230e01987968d4f230c59c86a7010a022c57a4b5d96ba02240418ae895032cc40128a8098db01f42088b13165a2cf4049826f08ca1dbe3b78e9298c7096403e90511ff22c4a5aecb0300fa2d72630c66d10b9083e133820e989b01ec60e826b16622c5c5a58d3303ca024c20984650d9e1ad43b7cf890edd30fe583807b16c130de01d8fdc9857022c0294817804a079419a826d00d6024c40b486f980221bc4454a8185ba2cec5408b1698430cd45b645e7806e179a60ec02300422f1a609c5a3053e0c546c489b504ae1ca41dc8f168607054c5b642d985e217bc31f84a485a70b64169830305ea335a606ca25144629c2526cd8d1499301e04e814f17652ff6121839d1f520bf41274a8f8772167c27e85030c2d0e760168107030210f4221879308962a3a072c0e508a1081e5348a670ba9037e1448207002e037a058c1a501610a661ce829897f314e46f285590aba167c5fb4bad8aa2028a4d1c28917590d9625983648bcf342c1fb40a3848601040168cb309f6028c4d18bf8841314e44e08cb31b2614146ff8be90802155c21482430bce082422440a38a7232cc12189c1045e18747338472808b0c2c17c804501463ac25fdc47309e62fe6216801892772fb411c8aee8137026c04c84728fbb172420646fd8dc61bf43ee45bd9bde16f432249359cce1032172cf9704b102de05b80a683db32cc29c8bf911ea08ba05dc5fd126902de1088ff1185100d60f680351276404410c80b7017602fc1724811901e202c291881097df2fbc59d823916612fe677e85570bce2fde6f7864497e313cc00c842d01452fbe11e823b188d2fb611e8b96970b14e41328bed0b4232bc755822f17d6099c1348f6517092fb61338b8697d70c1439484ea975b00e46ff85391bca2eb21fec03907f92fa629c828919312f9e282867893eb039c0a889f485cf0544073420785ce05fc3f140d5840e03520eec1870786077208fcdff088e10fc71d8505023d2ee60ae815b18f5171680c85c10b8908266ff8447008214e4282802b1bde1914685859f0ca607b48088c99041202fc10c45c5a03232cc2e28da708e52eb62248429196519e63218678888b11147314b9f851241325bccf7b1bfd2d9e29c859f0b010ee62cf83b8961f17f44ed4ae594864064578433b82da0cec09c4add887637fa568c00f1df12b1629d8fe2957f3dec4e64ab78b1a166c5ca4aab80a22be2552c05116692a8e31c84db1f6e216c744855a953f136c2514a8f8a0213ec5cf4a8385063b22537c2130819298614785588c5f18bc3564a518bde112251dc1ab00ed28ce0b38d3e945708f451549e1852201da0c7c18f1b15246e28585cc917b142c410488b999a3122437c093066a079403588178d7a101c79047dd804a059413982dd117a09cc16e8dc68bdb17b477e4753804e1e5c740411b80a22c02035c14b0126079419a86b90de6340a017c18b005e01ac50e811a8e9f1f2c750891a85cb0b9460347318a123de2306c2890c190ee629c8e028423084401f83b904b1134636386e3000512e6617886e894302643a98e52843f0b7421c821e873f0b74001421f81ee000a108c3b51d6d014e20a821100a60e7c10f84110b4614e449480511b3232cc6c48d290e622c7c394800d05060fdc2ab8491102d10961f5870a843f087c029821100a22bb21cfc05304221054528411f851212842ae4053884a0e7c10884d11642014c0208071033a362454184110fba32cc29c8dff0a0a10a408f846b08da110c2488091176e2a7c3b9411f885210c42308a830fba105425c8c2b0ba62edc22481630bce047c2f145d380821be40388a6f1ad215742becdef08e5014e0208071033a1be454187dd005a227c6c48411183609bc659846100a611a4235846d1cc202443c9876f176d014e2308c2b00a62edc0b18d33196e350a029ca830fba383c029824f05f60c7c7f281b1025a0332268c083073d10961cf821f151e00b40208083185a142c2c680730df20a446a982a51e6a015417c82291836025405c8dfe873f084410f8aed16ee) (ReplayFast.packedGroup 6 0x7b42cf8f8111f20a646238b9104de081214cc07f170e11e45d2823909960eec2fe88d9064a265a102cc47172231a401184cb08263b5a0f6c4290ab2155c1c2864108923f946ec41e7851e2fe205dc539126a06c2051c00b01d62f44020807304863624016814905420c4c0938539183e30e4614823903ce0d1c051859f187a139c26485fd03da379430180ba83db167c2c4802d175a0fdc7c084f907ce2362051c347001630e402080730a72028c2ac8557070218ec61e84e70bba166426485fd09f1079e005812716f603ac6148c1f04ea14e42068bd100e2029c147813317f224d454941278016014c045808701d6049c596800b0d4e32cc23080530116021c50e804d0a72334c6648a71027e0a3459e8259099e31c401f859f03ce3a147bf8b13045e191c7cc819f20e5079e59e840f04b204fc2308a1d009a2c0c0ca8e671dfa2d242188436824f03ac005812710be009c5268d8b1bc21d4c0208071017b36245d68d51017a13cc00c4127801603ac5e880410df201c40268d89005a052409381a9916206c2093c00b00a6020402084d300e2067423c8127081e162420c87470e7a3f820a4c0410df20bec06e824f1b1d049e005805301d602042698539081a118401684790146103c1fb85590aae10c4147862708fe18ec3b088c90e9a2ce2075cd8900a20c546948729001a366a05dc4e718722dec61e826f099202ea005c00b1be2002c6668539125237fc28280eb136a33bc02085c5196640641248a8f0f262e7c249848b092223d45348a4f07c62b7c0538161097a20d2075c00b0a0a37fc6668539009a03ac04189b50082171465990191ef609243c98441173e35b4249848b09760bb41ae8a4681e3118c0b285e281d7002c666804d0a0a24a40258da71a62171480c8ae5033a1e4c53b8a6509763462035c41108ca131c240875b0eca325436c8d3b024d00960a5820e80171e3c6c489b50a7210340358ea9001605fc01282511efe040c27d872901d6323408083cf05c60cc40688d0b1f0218745b340eb81d615742668a1c804b01ac005817f006e14e4206878f1b12369c0208fa9159e041c5fe8bfb049e0c7c19281e101a218cc26f83eb1dc5002e0358ea90a721034230878f1b1226d42b081a9020600945f780eb191a1254189800b187e03c45b68af5170e024c01e801d066503c60128539081a01ac0d48ea90ac21e3c23089b51b12040c0758495191a0c4c0058c3f079e2fbc128834703660274626846908d6190c0c387db1cc2204c4018f171016176418b881480172fbc59d8b91188e2aa45568bcb17fe00f400e809d04de079404986bd0d6a1b040058e930e1a1b1439d86f5080a013c7878d071b9a079c078829881d7293c557807b144900963c7806b1d5214e420681a9020609446c489b516ba07b40a4808901062bbc5058aeb191a08e41e7802515ee11ac32181870fb60d141c58afb080203ac47040258b3600940ce82051bad00960f280930b360094038803b0d6a1d1c75341499d5214e42068461029200f403e8bed003a2da45c18093066707947a8414996262bc4596814901261044137876e83db1e3c0358ea9020614e445881a502da01d40388291002604d4199849503da15760448083141507b60f684cd80fa290a24ac1a500e200341b6c9351b3507b65788b3d165a09bc69981e51e2106a66c489b51b4e01046988243005a06a45f88187181200640f88d730b863bdc6468c9701e631da035c78f136a01ac667828f06da1e6424a80a703da09445f784cd04d221e46b3807b18411336053828f1722311c5ff826f0ab912560358ccf0a721034230878f1b12125412c8c6d010634c45fe819d1736166c2d3872f1d4d12564da806b06da1e643c78ccf051e14e420681ed04a21254044807d17da2e0c5b4826d0ab91256128804d051e118424a84cd01062bbc57582730472157619a8878899b2cb45898af1167a27cc0f2833504da10441d48f130d9d0db60b4857b016107b63c7806b199e0a3c01b8539081a36244da8da7008234c47d48bfd0f322fec127831f064a37bc1a68ee91206072468e835906962662035c78f1b1226d42ae825100d63e443cc81ed014e2fbc266836d17e913363c78d890aba01ac7c88cc904ca07b405384cd003e334c09f803d18ea33546398bef136a1e6401982510e021bf436387868e033e441b68bb2899b2a0458341ed80d633547c8878f03da02242668bc3111608b45f944cd83da08ec0f6878f011209640358cc904ca334c09f89b51f221e6466a8d890aba14e42068461099a0b7400f803d1f22079443781f90e021d846a144cd8f1e09647c88251175e0db619a8401114507b60358cd3027e26d47c88799199233543c78d890aba094429c840d08c20db412c82e5168a166c400810503da13342a888779bea178a400c59f080222ea1b6c04d19920994669813f19aa00cc7c882510a721034400836d16022ccc588871d812622ba1b6c36d041e2c6411c859b0dfa1d24753436d96122bf411c859b03120cd4452871d0b3e0db458648019f2236245818b2d143a2c4c40b8eed00760bec5f8406b8f1e36242ae810300d6029c40088b110ee00f463a807b187e2db440b8b8690ef2bd459d8b31160e09d4540480197de029c6318801188e01ec5c34801814e2fbc63188a1007a0a3c08182510a72))))) (q (q (q (ReplayFast.packedGroup 6 0x2c23e86190c66196c0e782c100a2031428a84011209196e32f800b04b6196c7af830505ee0b2c02882528c673e042ee857120a600340e480708c33002c26085970e9a11f632f83b11fde1c4c1b643b18cbe0ec221bc61f0cbe002c21b847d0c661d3431f848d0936180c1b4881f0532073c1be861910d204e448583510e5d1d3632f84de8e5f047460546338cbe002c30f843708fa0da4499447d8c6616f221bc65f0abe1414280843706d224f423e86bc87630ec437ac5a3015113b65ce83610bfa26721c5c19d1e290da62768c5317390d3e1a7836913310b16260865f00160a0c2cb838b0dea192427282c48deb0e2c141800b1992185e30b808100fa014459446178dea2dfa30ac32919fa14042af438b87a60a0c166800b0c2a197c2b7861707150a6632f82990d791c7e30382cc829b02745d3814d16e1199e7cc8d7b04950b1632f866713d20ecc67b8f5f01521fa4162470184de3afa37ec07900a22d3237ac0871555044e14181128243053c138833509d2018414886d70d9e01dc3868c95033a0482375c2490cd915d614985748463164c29b82931c4608c2361c46308ce303a360c65b1ebe26ca35ec56f12811ad632d8f5f14751a5e5a38b1b004a2c2a33dc08915f119b661783e285372a0c14e829b1e0a3232279c16909e6076230bc6070c2d15d629b85751e7d199e4f48fef132907de65e897511de07dc4fb46158cbe190c7d2818705060f4c7dc887319e6096a2bac7850ae9174e011827920b1171629b894486b722b41ad88ee8147028c2e2438b85060f4c2af856f0ab6140412d853d0c0a33cc17b838a88fb198449f40ab93ce259c42589c708fa02ac5c7447b8d8611ea2decdff193218546f143578b7a10321a9c4971bfd0d461a8881f12020d4c485435186a20d9c1ab895286a320bc1a88828861f174c303830e8ba700ac2aa8cfb19fa33cc2e94299927a19b4489421b84360a6433386850ce6280a333c29904362684335899c8c67190c7188df08c5f12dc64046179a3a137c14c45d990b2318441c45d7893e075425245d39ac609222e8c27f14ad17162c5859918d50816102840c8b47196c32a82f70b7218122cfcf811bfd15ee2078b388abb01744fa44ff8b1e3f6a27cc051159913ce0b48a3c89db0d1c4ec41139272044a267c267099d139e5dc8fae869f19f41a74319882628ca08fcddd023d036618c80d889030c0424044d389fa2b12183c3070e3d06362b0882c8227063408944cf8b1e1742266c26d09d9131e0058e20892b00743c3439786320e5a240c30b176111fe2fc8862865f0bf41868254861f00ac6798cfd1c860cbc02a40bf95a202fc5284201808201c437c802b05f60c3c06e8dd30402363a21bc329086d11ee3e2905f12450db64f2836d13cd10de67d82cc826f069409b43e79eaa1ab21d8c9e913ce199c4ca438b87a62daa1c0c34d04b10db633089e8858f0b1c053435f94122c121aec5391dc10d6648488ff06922442054c0a906b227ac341899886b319f433d8675132d0d3e331867b13350d2e331867b12d90d0e418882310560d3c412433391e2175c46c4331807e09a40824317912a36cc4f58667132d0c563178e050d590c4e18186eb13050c0e181835f06aa25e2181c951069e2562176ce0912e60d244c242a18542029a171c3b1075a1612163c2c7174205945b042c782ce05845ed42a1a06a0c0c5d04299843633744f2866d13290a0640882810a522142140c8590a4a214a107c20f12060d644ae835112f9096e4cf8281140224dc33a89a4841f0ecc1a5890284132f2c0a58bfe840b188c19f41a9835222aa0f6c40f09fd079e7ec85568353236c33388dc82931a5c15741339bde155a093c5fd0bba137c4f240f38102014a075c08700a5038e23d8070817b17f45d240bb909a337c35640a38b361e32005c5390016028c66680bb0d4e0a9c2d1827f053e06f44e082c68177010437c80710016028c666805117a233bc0158dff017622c46d5888f0362038c80840bb817614e420680a31bfe10a4282804100e2002c666805117a233bc6c482090ba6167c4d183a30336046422480b71bc60f9405381330bde38ba05dc539081a028c2828dff001633340288bd119de014c045808109a602ec4588a8f08d603cc5cf834316d20f941088979066a096205dc00b00a601440518ccd0102134c29c840d08c237fc21484310a0a2f446778d890412174c23c858913460e8c2f140a381d6002c05186a71966049c6698cc9027e0a3405380bb1162332c5248c0d08d611a428084fb0aa200f430b820718ea2a6c1078a788177049c075800b01461a9c664828d014e0994669813f1966118429c80bd0292021459881e5017601cc0388291033a04b458b8d6704b502ee05181270a72002c07586a7017a2fbc0a4808519920a340538cd304a2011c05d8b17032a359c7bf84fb0aa21f040d88799033e219205dca25144602ea0a4ccc9051a029c1328cd3183e30e45928a7b150e2a2405d40bd99920a34053826519a6311c6348b3b017a06545398bfe817b2abc08780bb80660db2051c0a31bc201040388d8b01d62934005885f0ea6009c05e40a3801603ac5e880410df201c46c4802d048605240d4802d0016010403886f901d62f441218d89029202ec1fb843100e60a8429c840d08c2227c09380a303ce) (q (ReplayFast.packedGroup 6 0xfe428e845a80d707fc041800b06c200fc2088ff7020e0294208804b18de2ae455a8d711b4e12ec11a82271806054406c81fb189637fc08a843104b20cd4138806a83f709bc0fd439789762b820ffc39703fe00fc0878aaf0ad907fe1cb81ff0b7b38fc39c878309fd15b626d8639021a2a8c1cec1d11d0e380c282828e83ff0e740058c8515b62b5c5ee84db0c7204340e88c67014e10c4743809d1822380c04984f70a0a07fc62c439d8f26041c0fa844319760604280839d01a20bf42f88adf069e0baa1cbc00b072e31ac634841308c612cc2b68bcb0b47058c2c8c439110115b60058c6b13ae0d8471f87330e6e1b7c3b684a90aca15b44e9900d12990e5e1cb800b05360104016855f0b1e15be28589d3095b03842288b7900aa0bec256429b84d60a6a2afcf290a1e39a41fb43978016041c1b083971ae2089c2a0c58f09d91436011827500c113b628589d2872f041c052800b00962b5456c826b1902104c2598d711b4e08d41138c1102a20d8406c81fb18b2090612084f883f7008c03086d70d9e1c0c65383fb07f2001c0fd43619ef637fc1b040d9939a274c3f38847039207542868871131a0e5c37680d8898304846014427884e39121e5c3cb038e354c0374109806e042223ec0ef1ddd0f760b18d4286eb05fc0f040d5805a1e4c1ba844302ea026406a41db89b61d5c0b781a51d8e076c0ef83dd19cd112e5578475037a2f2c449844319d2405408385ff202510de39884a8884f1acc1d286aa8533166c14c43c38082015419b81d31fe90e0e1c18134876716dc61843b199aa30aa1becbab09b62e9a086c4db030e0f5c1a7810d07350db67128e3e86cf2274452834911590d8622882fb084d0d3e26d863d1435010e016845101c20bec18580431cd50d2e28588e6866f30bc44243299d4a38fa162c7331c7d0b065e88c4e82af055c3ce42b19ef60fac4e4429b99021efc5ee42998872178a100cd311bc23a0c73f82010361049e15381bd04fe36ac15840ab8e9a017a054c4130ba5017e32f800b0152028c02f8649097a0b1202fc0ab0152017c25e800b18d6197c05185910c86029c1db89950d3618ca055c00b0cbe02a405180ab0c92347416240ab8016197c05480a300be31ac31780ab05322e8c0938cc88533002c317865f04d624cc093c54d024d02ae005865f014611f2054c0a90c9212f414d40a98c3e0a6402f865f001602a467b84bd0c86029c31f800b0cbe02ac13f855518b21e4c5ee82f105ba25944b385230a4a25a4303889a8157002c30f8ba3054e06f419483b3058102a602f800b15b6187c14c82a7037a197c0e880ab0882110c74380a71f022f742ab84bd0bfa14142c880a913d631641788fef05ba0d2a187c0230d190a6632f8d1d0532192414dc00b0b160b1214cc05f0cbe002c5d18c810c5e0c3c2b7829906521a6c337829b0dfa30ea14dc00b15b60a6c62c83d320cd0ca632f871f04350a6e15381bd0cbe0a6c2de430f8826002c141827f014e174c62c42c180162b6c32180a70c7e0ac462c82790cde1a6c48842b18a0a2b7471c42998abe140432f856f05320ec4194836c8533157c280865f0ade0a641a783290b450a6632f856f0abe0d3c4f785010cea0ca44f641d19e1a3e82055c2a7037a0a0c7d28fb71d11017e32f81d109ca0744005865f015633dc30c82c100be192414c802d061e1d3424d849710ba3bdc2aa86bd00820ac44d081d7066e19b2158c2b106c2096214cc2c10c3202ac0e8805f0c92197c0058cf7080226f202fc65f086e002c67b831d005a0c3c3a6849b092e15c46ff8ef70aaa0a641be85fd10b225c449e836700be2e7214cc2990bb2017c276430f8c86137a0e8c00b0cbe02ac67b82c103a200cc6648cd30f2e15541fb849d1bc63e0410d83e5199e15020e8c00b0982186416286490cbe02ac67b82c1009a0c741e18641061e3d844f2821b140e112c31881d10cb610ec7438e6114c1196e0168ef71c320fca0e8c1d1093a1fbc22b89c68897172c22589cc861f002c32f8cf7061e0104375821a8c83197c32086030c6717f44f24437886e1554664443780660fdc24b84de8157186426080ab0c92002c162865f09ca002c32f84370c663fbc53f46338cbe002c360825a8157186416084c10cbe002c055863307ca13941d8463389820b0430c80ab0cbe002c3198cd509be11f2319c65f00160c74016847d0e9a18cc30281d70cda010419b4615851e157a302c65f00161ad412d40ab801602ac46183c380a602040458b948157197c0058ea901561d34319831d07863bcc12d43c3805a002c1e181cf03ae01dc0208a968bc3155c74383f6863b0c74041867a863b40845ca40ab9d52197c00582c50762164432383cf07860db430a8605063a17841bf85011aa202aa2c8c65f13ce0b141d886610b22279230cc2c10cbe165e00580a285830b04260865f0016165c30c864909ca0b1230cc2c10016187c30b45a38cc619a44f545918bc20ca42808fa08a4f14042ab42c185821644324865f0016149c67b865f1ec229fa293c65f0016149c7f7856f0b4609fc32d452794fe10de32f8f81197a3bdc20083f0858b197c4f48fef19ee1bd2160c597058a130432f800b086e186467b854d05823e343a642c18a9a155432f89df0bba279410d82c10a4e235a30cc4c1058a165c21b827f0cbe) (ReplayFast.packedGroup 6 0x2d9206cc1a5018a0f4c0b6903703be3b2c42684de81571054005408f9bfe141414340558c461032022c04109720cdc02a4043811e00b4021804d048202ac31e839b09b6319c21d800b008902ae12080d90156023c021804d0cbe3aa401685890016157c0fd80f100820d843ef82ac81b3023c021804d005a002c31d80d907362a7c26d84c30876011206cc10701b2010c00580ab082216240a68da7024105367fb8c6e8243104414c809d0419041e021808f009a0364055841107ae16246d3814d1c4e12c40ce84190e8e1cf42d3846304bd011602080730df213e4186804481b3020c055c08f1d5202ac5c8800b174603640be40ab811e010c02680ab001631ac71f87330de232946348a9f0552136c2258d3117fe11846e840ab811e010c02683d7001618ec055818707360aa426d8d31088211ac0f08e9f0bf502ae00580ab01b3023c2828289180a13e2055c00b0156315c2678c808157002c021808f009a0f5c01684131b4e09ac05580d9053617140ff40d982a209ac2098463020e05fc0a68e270962067406c80610a1a00047ba8c5881b3054420986cf0daa32543b08d26815730442678bf4811f023c021804d09b602ac005863918ce03640908259005a010410483611b1a060c5ca850b0976272a104cf290a2a1e2c1fb830b1bb5060e208829900423fdc260412181b2023c021804d09b6002c02083611b1a04840418b9d0a163a3c4e5822719e2232c155894a8303052c0c04121808616240478d8d0016013426d863918ce03640908d930156020c0c18dab008209243048dff06c222f45b884bb0296119c19a82b1139e340c28c8edb0de504866c684db015601041b08121010631fc2c488bd171612ec84a412181062d945ad84bb0a1608e44e58227119503660478043009a136c005863918ce02ac05380d9089631ac1048bff1c7e119c39986f113fe340a06cc0a7011e010c02684db001618e463380ab1b1a16241ba8c0701b209dc45e812083db27842b941218042304423383350242340c20286f70de61c3439a8fd704c1060630884670795036645e8bdc8167115405940ab89b6041c0c080ab0985023e020802d00861624005836101b2096404781ed0abe0af473c8ccd18fe0f0c4458bcd2002109215ec2bd04b2103c14c8165041b10e410641ed999e07b415ecc6f1c0e2e4a0f6cda7199e16244f981ed1bfe10c4106c4b50b0d07b60838ccf1f52369c4f98259005a162414782bd00ee0cf40f6408f8082010c1b0804d0b1206cc0258aad155231a44eb8c6b08c612cc71f87330e721cdc3ae87830eda12ac254819d0c9601dc1488cf10ae6272c20285350d52023c4c586db08660d9206cc043001616241068cd31cf2333c6668de1027e154406c839d07ba31ec48d8c50873b0f7445e839c884b0b744b143dd896a118c43b40d9814e07fc45e80d8841b0104021800b06c201341ee820d005a157c32f8083084a03c21b0c02d095908361ee800b008601347d48361044e08340418b9d084b0e5c156420d9f52089c1b08da70b12020c15684b51d4e118c3a38ca7041a37fc21885e302a638fc5b8420d8b123ea415e8077033a3a9c23187470e7a169a0f6cea70e921d7423184b50bc607b4218862707ee083406881c7041d0ab62c48ba7097638fc285856313961ce435482ac87bb002c0218589014e09041ba88bd05350906005824086eb22f45d142419f520904021804100e60af66a982f7057907fe0ff8bdc84bf119c600418396be22f45b240ab8d3a1a7a051c6490ae9013600585b28087002c026865f008637fc2cf80410d6a09240558be70cda181424b821a80870134005865f014600b42b885fd0086276a0bec4cf170d05360838374822b14dc149825f1371013608a804d1b16060c09f8d8d02fa39e4005814d04b20f0c4458c6f179a3004233908287970cd476243c384b2103c14c83970e3a300a14ccff7179d05360058115009a362c0c18d8d004e05f46668e790abe0a641ce859502990e7663d8c5d17c2009460a4299853212d42318595081e106471187488533362c09f839d08c612d414c439d881e009c0338d8b030604fc0be8be508c612d42cd88771d5a14042aa864700820f0c66383cb0d5904560268d8b030604fc6c6817d199a39e400580a7022a31ac6238bff179627fc3618f22822b002c0268d8b0306029c0be8ccd1cf204541bec58f117907fe2678bc6822b2f7406ccc11004a3162035c0931371013608a804d00d6002c06c837d007e290c26d8639156e12ec0ff437d873a0df20e8c1d1084a26c21cec5950976158c2858ff71c7e100c39c87370f061db42b98a9d09550df623a804d14b62eac1be84bb0c72166c0ffcabf03a1036608a806b001603640fdcb95072e2e4a06cc0d900d6002c08a80f10b2a002c016855f029b142c2b789d3002a0392078cbab16ca2e9c25d84390b36118c75385e301e21d2c0a68b9d0e7e0f5c23e903681b30d84083806b00160454026859b01b2166c28589d3044e35c206cc107014a012c52d8bab14b229545d384bb08c63a9c3a3873d008235c42d38227033a0364799806f027e088c69181d8822b01ac0058ba30b7a2e42035c1ff009a01ac041803f09b618e40868aa310b60e72035c1ff0016020c03584111fee2f3c63784bb0872118c1ee81630eb61d7c2f18ca70e7e))) (q (q (ReplayFast.packedGroup 6 0x94163456f804a301a2b6c02517dd158e0128c1c816f009405b40bd804a02f22aec0251acd081e01282068a6b00944eb44f9804a3572279c025154d13360128f9c8987009451244c1804a2b4a053c025014d12ee0128a4a897300945d144b5804a30ea256c02514cd12ae0128af488fb00945bd4479804a2db222dc0251749112e0128ada88670094544408d804a023220cc02518d5105e0128c68882b00945574411804a2e82207c02519050f9e0128bdc87bb00945ed43cb804a2c1a1e3c02516c10f0e0128bde876300945dd439d804a2f2a1cbc02516990e460128c80871b0094642438b804a30a21bbc02518790dd60128c3886d300945d94365804a30421b0c02517e90d260128c0e866f009458b4321804a2ffa18ec02516950c3e0128b4e8593009459242c3804a2cea15ec025188d0ac60128c5a855b0094598429b804a307a14cc02518ad0a1e0128bc684ef00945c34261804a31620f6c0251535079e0128b9082d70094527414b8b1638da090cef313d903ce2d88d38818f03e40f3408b804a010c61440898e0629b2040c6a90099014e2fe864910c1009620a800b011203cc012808902420204016808b018e014a045c415004a010c0a54053882a00940218053011609645ca8e7f0ed2300a0a5cfc3172903ce20a8025008603ca090c025082a022402180530b1a142c29b8e3f212e1ce40ce878303d902ce41d8e3e815b024c0a580b30159045671a82f108823bda044c05100490206012841500a2010c02980810112022c63740898102105401280510086014c5a0808b08f24004664888b0b1a099484b8a9d1e55020620a802500a2010c029802d072e022c0408b95199a1e5c62582590ed216d46018e85179d020e05d84de805f0cd40fe4025811200bc20a800b0116014c0418ccd199e3aa40908cd302d6009408a8697166904562078cc904ca334c0b5802f099e2cbc08a8b10824300bc1d88083882a37c40178083082a02240058121099e2bba12fc55111cd076e7a280e282eb03ec07c8bbe82430c74153802e804b2c645a28b33004a2c22075c14301cd0226044802e81770a0c0ff863b0b5a02ec78340ab88da05d42504087829e039a03ec84115d6052c574406f853a26ca017c0ab199a01bc03e8415005e002c59f402f80de01f45968087167a02ac66a8b21006606f401780c7160609645e984cd162502ae20a800b00de01f459f806f00fa381c578407d815601f401981211a5e03aa090c07d00de021c63789d5024207cc445412198923e446008ea904b2333c8428bcc80fb02ac20a8df1024201bc20a807d063a2e0c6d0872101f22d720e8c3771a3504860378087100901be30f841500161054090806f010e097c20a81d115f237c459a8da1161609840b78ec708da076c0d1840108a2003c5aa85fd0ae226b2130c26f08222c6c04e80930ee63e2474941d1810e01bc12f81bd1c0e16342858a0b1fee105c0e88afb086a3c0212fc4150016187c5a88e0715ed08261048d9684931f443eb83490fa501be30f806e830b24340c2824a84830bc422085ec80df02ac037422785ba1ef2104cca3049501be043807d044e03ac03784151be22e2c75a873b0d9a100468d823b092a2d92037c1bd007a10546f8840100de1d140ed85370522082428587e080df14dc2c683210c9201bc51f8b8d09760742037c58d0a161e6c14887cb0e6e1db468d872104761d3c27b83f5001a01bc0ce824101f22d5a120c4670b4d08b607c8720844f01f420a8ba7044e37c45c44227882a1c8411d874f09ee3dfc07c8b62841b069408341d18c7216b426d81d08413163481741ff87561cb431d838c83cf024c0a582dd1e4d03161d3814c810f02ac0628087072e2cfa043c0ab018a07fc04380531f22333c1cb81e683ff0e5c18e41fb81f603e45db41e7979e08b460140d98eaa354a062c0c50c3e02ac20a80d90243042c30b40d9824203640fd8397163610540f38df11549079e0a88023081e09bc03086cf0da23db43a48533134e15ec5aa4153859209bc72641238046371438040d988ea105406c4121824207fc0a984750aba103c104905102462cd458d8023075212d405484e90dae1b3c36a8b5505221c0c7b6876107be16b429989610596189c11a81e68247103c1878122841310546f8412382462c420a9c40f15f22bcc575815308ca0f1c71180050e6633aa090c12103f508160d28e131b6a02c2090c12103ff0e5c5a34121882a37c425a8167034a103c0de8397145a2cd40f283a90152118c36786d516aa3db43b085ad0a661214313855709ee140427d894302422c2a0fdc39715f1048e0a88465024503660b681a507a6077c26f863b0b5a174406c41238a6e09c419a812283c337fc59a41d9934e3c1c2808e3a83070a0c31d85ad07ce0e42062c39701890156310805482fb0d342a6834282031404080414d867e188410241219c2e36da083c5371d163732080ce3b126903c601b8788818b03ac0de80ab082a37c4078807d007a105430f8b8b16e203145ce8369102e2d947bf84f70dce3bd437d40c58c3e01f423184b507160f4c5c581e5003e296c01e80c502020a747a3822d16c9040614183d315060b0c2c48ecb1d4e07643a4817f0d6e024c5b240f1834a031403e8f9114b62e2c23a841501b22e746fe829d01e2040427940f18b6a) (ReplayFast.packedGroup 6 0x18603083d3017606940b68082817702ec02880e1078e12ac23c8f03059d0386091805101c1048e0b1815106d1038620980e1079616441cb40e1882618ac28383e680c302ec02880a7058e01841e384ab018703e42c68eb480c3014413880610f7e0f2a030c4130036018477a86ce8177048c1e9817f01c2030c05d40e1824605fc1e984b90506060a05dc28302fe0f4c02880bb03fe038468e84df061e0e5c1738ebc81c3104c0bf83d30176347426f905701c2210c0a88f7706c9048e10280a7004a048c23c833508ca12e429b8051095605ac15381bd05aa3ad422d873b0b5a07f42ec80288247029c028841302460e5c261833704120ab413f8df88247006c2098025014e09c403086cf024606241b241238826029c138906081870694041c08303bd00a6138826d04ed0026004802901863324091828d014d048e20b837d0721030e1ba841700fe1042014c009005101ae03f8276805300a403584190716030c1ce843902b2057c50f81e708262202061c06b082a0e2c20c802914ea079c209815d023e048c15e406b805201ac061815302be287c1e384b90a16163c149853709fe1f843bd8001000a1b8c48e415f8052230c353415380fe030e01480c3118611f2061c06b076209ac3df406b805229d403584b902d6047c040c4cf04ed01ae03f8029096a10cc08f85ee805301ac05380290832079c1c58081073a333415e816520da1b82040c06b0052079c1c58419014e333474282bd0cce0c82014c06b014e054c26583b50052030c0408de1004e362c666804509c2178c2af89591326031c16e850b04c1031e1f384cf050d020605383b502be132c25c819b078e10e407b80c71cd2143c2c7850b0101031e3cf835f1065030e01480a702a61a9c0428ccd07960e5c15680c702c900a60a980a703c6083474284e100521da41b24029814e0ed42658779005237840228e850b2a163c4ca85510aa6013477b89990186032c1818d711916331c357420d814e01ac0fcc37d0971020642a8837010221220f1c085014e1a9c1cb8e851f960cda063c0c70dd1054e035847d0bf612d2035c413014e01ac20c853704e202be6508a2e80d7029c03f837d096900260358009015e3aa4208401f88263a52004c06b008600246f88ea903ce010c25584b904ee08dc00f83c71e7e1c243648494803f3aa402184ab03ce09dc11b801f097205fc01b8f3f04ce079438486ff03f20b6c364803d0d7234d4027400980860834209806b02a6002413a8415023d0026144804304be14146ff8039086201ec1e58163004214dc149826b1a661b5c369870d0dca097400481e319c9097e2828d930c1a3bc406f41538826097c0a982758b460e720a9c6410826054c1908e1308c21c5a0a9c2bd0046104c232815102a5097e021832700f60ab41e5827504be34ca193c413008601ec156832705ce384c2308890864f0ab416bc50d04bf1b5c063c70d1e7d02be20b80430d3d01ae053804300d6333406384b9082212ac0f3825f078e0b1c07c8439003a14dc149826905ae1b8c38388a7015d097e0218a7c818f010c3558043018e08361cb807b0831031e20980a702ce37fc218888080d7029c021806b072e10641c8807b09723e44667836507ce024c19382ce80d7029c106869d014e010c0358411082e0c747c88ccf046e00f41a480c707b901ae053804304be0e7c25582c307963e440358336873f029c00f839f1f22332427982650d6a0da4190803d01f208dc3828f3e8d6b14dc19a84650d6707f439d8eb4873f079c1e3823701f210e424a8d57073d097e0538043199e12ac0f38273046e079c12884011efe163c285887d1e52097a34ec29904ee0af47c88ccf06c201ac143420d814e010c34e86ab04e2122420986d704121c3479f820d06411a76021869c8d57105c34fc07b06391a7615e807b05591a5e29c89c112691a3650a8a130a7224d233dc93b172d06fe21881be8cdf166c29c822f17d628e2336cf690e2a0a8a32dc289137513ae2cd85390b0213ac7b246598e2a3d6c151464b9f0232f477e46459732105a320c043058518ce20e8efc8c5f191412d46238852372a310cb2b01f22f021c2c59b0a7216cc1c285568c3316bc7d3441d8852149a1dcc00b077218e426b841d07d6129a1a1c343020915f62be840c8c2f08bc32c85d3060a1ca2308c46d081a111452045279e12149c2244607866a029a302c17501ee2c2a2ffc3fb0e6e1d0422f45fb999a17be267829a8bdb1c3c3ac45e981ee1e8a2f1ce3505e217bc77e45d984fe023a1bfc75d0712189c24142f39d52029a022c37f0089087e00e82f282cb059410f45d388163aea2e2cec3001516d62cd8be889030be4240442f88de10ba151c2a30015160e2c1800a8b6732bc00545a792fe002a2d0cc9f0015166e2d0800a842f3f7c10b40358b8600d205fc42b017d13262648316867711c419d42d18a160b422cac501088e3542268c4d1009d163639b87411ddd12262098e1a830707fc259818308b602f465f84df1e59120e244840309050e7e163839f014d068e4e88b0c82f305bc23681a302c20b74413415782f2029c0ab82f10bd217bc7e7458781f603dc1e5457b81f603dc580422781ee089a08bc86d06aa21aa06dc0db022d15d612d820f020915ce77987fe85433ad439d86cd0929009601282a0858f)) (q (ReplayFast.packedGroup 6 0x76c34a857f20f60c7446841db82e208bc2e785bb0b923bf47428448829305242c241bb814e063401281050b56108c10e8d39199a00cc30f82e504a23324032825901c601cc1838075055e012436589f10a2a04b4206854b0635038e2d5821d1a7206340198cc900ca333430f80e311fa01c47e882a51e16004c18482ff05ee3bec1d781bb032a1654175860901a61ab421f854d0af906ee742813d0816399c31940e39e8a01b407189a9025208a400c418d806634c469e85c507fe0632012c65f014e33240198065199a187c12882e5037600942cd85470aa61544779840d1dfa1c442498f81083631ec2598332804b029c66680330c3e0b94128865f00ca09642118d09004a192c0e1859906b5070e1d78a388377187c12c85930ac2333417282510cbe33243248ef311de15440e58efd11ca23ac7c0851911e506e60ed807283633a7c32e83af00e9063e5e089fb177d055e3ba823d09922caa0a8c4cf166d051617580d2828726a402381b11791045e7c8847281eb07045a840bb8a26174a059c08500cd024e033836106d203d416e808504da1ef414283208103019c377828680ef07ac4d440678016020403f8067001201dc028800304ba029a03bc06700a2020402e8077018210c40d9814301660c841ce809301ee008473e40b380fe02060338003014e002c004818f0976002c25c806700a2079c0b580090182000c053843b088202cc1f580c9010102ce25d8067005a01440d982c080ef019c034c00b0182110c00440678366000c05381e900ce01a4353406b8bd618b2033c4c30006029c0f481b30506190c2ed8213081a3a1c24f84e503d2000c05386430506176c2618213001606cc2068e87093e12c419c833700ce0ab430f84ab04de2a841e583970b5a161c08884cd0f8e1bdc3ca870d0ad2392a033c003014e0a0c0f486430986176c6ff8e8714dd000e02284c30bb607a400182ad07fa054402281e900060ab426182c30ad60822022c00303d20114035806700fe002c0fc406b8182110c028839d00a2002c20c80c1086203dc25f80b280cf06cc6778200808b010402882bd04d201146658e7f050e0d8427c83350126002c13082930a6e396c6be404580a201aa013c27104d2079a001c1e9036602ec06080510006332c73f8d8b004e126424e8067008a0d1c0f980c1117e01dc25f831281130c4c0dd81c3022e06e203bc33d1e9601da001c0c1088601441a381f3018222fc147814502b610c41218157082a0e7474382dd01ee131c00184f701121ba20abc34703e622fc147807f028b0bcc1a381b3078e079c16e8227076a0d7c47d40bb8366002c05d81450366055c66586a682af07cc1a381b30b0e04441e581570d4d05160058337028a0e5c2ae8fc904950bce137827303cd028e2c980a285db01fc25a418d808201441d68d5300b1030606081e882571f0c4978457124101ae03582bc822b163c19440c180160304185802d1dee37fc27d811503e2374c03b411580a23d1206ac6391e190306741802d00a20634060865f009a15c402880430cbe0f9406a8a390435035602880430cbe1392060c18d014e00b477b824300a2010c02082f31a6211440d8846d01aa10bc193800b1bfe18e427d85011e520454252812b06560d242a58045138a1754312869501820c0c15b8535073a109415e40c185da03021a4c20f13c638a2195c5510d52083a193c63915850c7628e851f11a50c0e05389c51b0612944c6898b0182337c28f88a88183264435683ab12ee0c0c1aa80c112ad0c0e4c787d508ae2622179c051007e002c6ff838d099e0ac20c6cd31031a063c02880430532116c01f82c780fe0dda14cc63d067206c20c6c0510cbe165c2fe802d0cbe15c477b8299005a15c4028804d0086063400584b48533014432f804d0086135427289e48287050c23e809d0761050e0a1847902820f1a0a1c09d02860da214ac29b099e12d213ac649098a1e5212fc15b0751097662a892508da105455842378016042c1f3420d874e01d2104c07f09550816009800d019907a6005800883bf1ff433087fa8383077c0e081e9082e2acc79d41e980a207060ef8b3d063a32c40ef8b3d0382187c57b41c1896224540ef8b3d063a16bc2408a271452158428a850b1c7e274c39b858b0e822d4c4718b271cee2c640ff80711b0a0f6c4c581c108be1f942fc81e883ff003400a803b008e0f244c581c10bfe1f942fc80db03d30cac83d41df83be0c740f488e316a6164c29b8293086a36720fec64d07f507a60ef82a7101233342678b3283bf15840ef800883c7106c4d741df80821be469e85611e760a9c4fe41d984d616fc27f418987d2134a0c1c5cf0b7613f4064416595960a520b1c5931f89057e3278170820f102c25040f19d0e3e92030c043072d009615782cb04b1002600482a700a201841c8831d004a042c01e8f910c8a0d2414c8ccf07ba205c179402587221044012810b034a014418e8eb50e661c1c1ca829904de041a012c02507ba014418e80f9072a1c8414c402580a2104426082a7037a03c421f8537004a0a0c08f81d908020a642078cbf123d00961a4841100a20c74053802502b309c419a84670d65054e23381e880c3002430f8061001105460288919072d01860308123810602ec03c80e1821612e205dc05102160e5a041c10b0969) (ReplayFast.packedGroup 6 0x2b20a3c441087601ac714814709e90496092814911c624540b3856103823bcc1df84d90b5e274401f416782ce2cf459f859b077d052609284750292059c59f80bb817632ca0b3c91511c6160c14183d30b5e0b345aa8ef304fa17f44c789db0ce227720a4c561024a238c0968ef305ce05240b38dff0a6e06320cac03f030b12cc0ab416784ca104c2318c27196216bc25882210589052648a84b3029200fc0abc649013505262b08481050616bc28a892b1262159c4964125824a05240ab80f508c6238c096840d08260b9c299816705ae06146ff818d88620b9c0c5c4131ca906161188b3682cf0b9c2098b1b0d76395436784310a1a07820abc4d91a090526205812511c605241df85c9122a177428781518a822d542cc8b0e8293049409688e31de6245409281cb0062238c0a484bd096628c45aa81c10a16061c550836b10890526153814516aa17f40a48d9304a228ac45a41498836273c352827d0b3e3d8451581a8828b142c4e5841b1c1504be20d89ed0d4a09f47b0899b056606a2096c8e3008a2be457d8649097a026a092ccb30b360efc05dc5c90b36238c6c480ba822f192445940e391c60302065c30b008e26a2060c07f010f0b240438b290196108c2d58b2b0c9212f406040cb810e2ca416480cb0c922cac10e8b271b46038a065c4b10183021c594809b8a1638fc39c87370f061db425484af080e0674745857681133a6403980750e360222043c59b0a7232cc060819d0136032c04385b51645021e6668aed0122118419a8087024a32543ad8dff0a0a10c42ab86270922121c59340cb808a026c29c859b01820b8c0658def068a160c5908b1f04ce02446598aed022e2c8c1478335010e38ac40c40cb963e07942c18b2104ce026c29c859b0aae04bc065812d164d045e04d80910b062c843138643164e26dc209850d0daa169c3b084b112c1026e29c859b01820b8c659846111621a3459385570ab2189c132809b022e0a34275863b1eca2bb41158b2b04ae12dc0368927148a2bfa04dc59b0a721a342ac88b1164e026c65941178b06011414740c18b3614e4060868d0ab222c45938cb3022e026e666828915da2c8c0b38b27199a2bb42098471142a284c01c8e49086210746e4809b1a161d6c61b9010822f166c29c80c10d1a156413285570c4e22c45938cb308c2160c0228aed051e0de41c2863b1ece2cac5428afe8183030408b8505025f160c59082c9163e099c0f2812d043a2c9a096cb1f047213dc23a804515da104c4db80231926143208bc66f0181032e2cd8cb30a7211ac30b40c18122160c59085390b36155c6f780cb16561964060864316460f942cc8335076e25ea060c59b0a72155c6f780cb0cb22cac2ac8091196611cc2e582890181032e06580e3808a2bb2065c59b0a72155c31d8cb31bde380c6c385590b060174680828e81832c7c2c18b210b36094411c859910ce229419a811d16460e14407400783b2001c3f0409388263e2a021c051008502262d482ca803b007407c84d0810312f418b4065802a1ea41f182551aca0dec721400380060b22022c0650016002466a861f004a33241458081009601140444081804a0194005800919920a2c66a861f0112000c04080850831022600582950715020630f8065001600240448cd303160304664828b004a33540718111068e0904218809301960202071c00b018e0e72065c18500050306032803301821e22044c0650016377c00440658066187c0128347199a01940c68cc904a2051477e871101963a147c88f870bc6052408c80890846155c25884e30a72038c2af81b100e601d401d82ef022e1b2c18d411784a21ab42fc8117025a04bc59680fb0bfd04be088812f179e2c0c0fd8720825f03dc16e82490f9a145c3e7412d976e30b4590822d1835045e15782ab05660ad44a44089868e166c2a385ab083606c42068f8107ca04b409783130112055c0dd40cb828a3bf4664803300ca00941a380cb02a2151c20684930852046408b819482a300cc0328cc9028a3bf40658149199a00941a3861f031a09442118557093214e40ca855f11c63e0418d41498a9a154c24e841d0819032e0a28efd199610fc06585390b3615f42ab40cb806601940a28efd019610fc6658595199e00941a387190e220634666861f037200540248515028613d418482ff05ee0e842ea8e3b0c1237bc20685570c3a16ac20d83130292055c0a88085037712cc62041578292094444b84c502ad0526128803f112e13243ba4147802a07bc4d44145837605247428ccf1992152c20685510842108c1f5803300ca123c280818d199a187c012834709c606e40718013009201d40a1814705ee05120ddc033029233242a8854b081a108c032848f096211846668d89045e35cc323861d0136006401d81fc829333242a5840d006601942a88423091e155430f818d199a09440128347029227041178beb064623d469c8195126a06f46328751111905266668025068e178c664854b081a1544211803300ca123c2aa85010c3e063412881490e32065447181d50c063bcc48a825b007e054411e8367056e22a20a8c15116a90526664854b081a00cc03285510846123c01283471f2204b427180e300e9009601987970c3e029c12c8ccd031a09441728025020a16ac10e8423122a06ec29c8cb30292)))) (q (q (ReplayFast.packedGroup 6 0x17f41378cbd0c0a04443e4405381520136001804503d212ac26180670bb6029c0438aa10796013404e81a51d8e0cec00780a11515013603380870006029c0f4800b072e061c2ed84c303e6014c14180eb04a215b42c7880f0b9a01342848147107d014e32181870016084c15484a501ce1cb47c080528007024c001800b072e176c26181e901360d1c0f981d10796421419b816f08da0b640bc4093821e16bc00c84810a2a32c425882a7037a02a4043809b04f2245404984e3022e01cc0388291033a04bc0c28b550ed201b463c86110a6618146e685ed048d061614882790f024234201825e822f00ec00682a7037a021c097811702b6199c036415b98f22974743810107ed045e0438b550bfa1da42ff806d0c221812049c09b0032043c6ea80f509121b543b085af054e06f4054808702b609e40118093022e189c2ab84f7030a28b449a876900d9061636b870d0e06079417041178a66122436784131ed9043e087809b808a12ac00c804515f2045c65885af090212c428a89151c7e026c27687330ad215943838ac6822f02a4043834703e603ac13983b5008a2be4075858f0cf60944054850b030a16ac57d8ef307ca045a0c2c887115a239c79485150c2a0be41828a0c811303ac00c8045010e35ac04380eb003205b40448649098a3bcc0c2841b13363d04427418581d6006404486491de6261c7a0883c811302a4022808882db05b40bbc0a9010d05b60bb801901d6011405480871ad603ac054808707760064779807f0b2605b42fe86490e26280a0bbc04502ca2bea0b6c04502c62be20b3c53909dd059603f80ea821f03ac05480c081d70b0c0228af101d62cf4209846300320db459f40f7829a06bc10640eb81d60b0c0878a1d043a22c46cf8611010e05941f282111606367c0438b3f007e3bcc324811101ee1f620b2c04515e2043c50e86111606367c043815511622cfc01f817b02223bcc07b8b4281d72c4c161804515e202a404380eb0e45054611d823d1835052632f8597009a221a0a2c65f02921ebc20d87b5028a1ee433a867d02c905160a487af08361ed40a287bb0cbe05443db86830d261eaa0a8c68f05ee184a0a2c6690cc619c40a2414982a205243dd41518cbe05443dc86770cfe05963db87130f55054632f8f610f6e1a143d583a514710526332866b0ce605163dc87b70d361eaa0a0c04b01f61882096c40b1d7206940098075027a0e9c67f40e7861e019c02183768113237c57d406d80da2c7403381b3008a04b457580e700fe2c4c24085830b5e2c6c2c585150a1617f442a89f9197e064a036c0671422283c0448141162616c428285d91e0e01b2044c0891626050603f804515d502260a08b1900ce284450781b309022454231816501122c6c28a81450a16423476581b50fc9022614f8088828b2bac0738b1b0a2a142c422884d032d050658880670366375426b8b1304a201fc11c8aeb1996108c32b81cb15fa044458d850b01ee1eca096c067008a2bac0a0812d1baa10220a0ca11141e37fc28281f51d0e2e7c036412d808a2bac033812d0b5e1022096cb1d00ce006458d812d026f1924258809a825b2c440338cb1162609442c9823909aa235a03ec0eb15d60504574406d8152021c022806d03220064088813700fa120428a876915fa2c6c28585e880fb021c0368137025a01f209bc723162904b63b4807f15d501f6589876904b101b603e884115e50066036859b0a72270465980a9010e00642358469015a380c1dc8e61027e1c8c50740ad996614e42c1859b008a19bc2d985570c8612447004019815201b465985c90a72166c0b8861d1b0e11cc2168dff08c236242d385a103e212c427186910aae0fbc00c803b015a05c2092c1191b0d01b64588cb30a72160c2cd80a9008a169c2d084e30ca601b40388131024a0d742d98c8f0c76160414780390f1504962cd869707de3482036c5a7096232cc05484610b3614e401d806d018b08bc056c64703f901b601d800d0026166c29c88b109c6194c2588583008a0d741fb8627191e18ec3928431054601b409a813f015a2bdc3438482815b0fec04387330eba024c40440a981523ae40d2801300ea02b409b813d02da0312056c8e3015206942788d9f1d72003405680490a2a04b4092812f081611bc2ee80bb07ee04040a881bc825f28c4516858b09d904966cf80f5034a01d475c80490026238c2d78145025e069c15240bb8816069403a8d9f084210741f580b10ab23da42ab40ad8b3614e4659866f1d3611bc1fb85570a4e19b405840a9815a02ec05688e3024a04b407a82e7082604bc0a28423096202a45aa88811c7e10c43998dff0da2122459b40a98c520c6405487630ebe1d0c39f8149166a06fc6ff41498c921a220a2c5af0396162448a84b3029205145aa4149896618a418c87630e86052459f83b70a210526324868b032904be0828185168d02b648a88e3024a0efc6a284d90b3616bc779812f015a04144e88b46825f28c450e8a2d097a17f4324812e815b238c1df859b1de604b40e585af0062136448a8125028e37fc0a4840b08d611a473083f7001a004403884f51b063854056901503462c2a0a4c177093d02b60ce85b90c7e0d04253849f038e07142308149015a0b7425e8b3682930c4c7aa8392815b02b425e8b1c815b008468386f30dca) (q (ReplayFast.packedGroup 6 0x32c402884a1020e3a6c2ab827f0d320c6c7658a0501990286022819b1ca6102c20e40179baa00540d685af0b0602c424080170132028427a83b3089204641e483110c0206c418a40af802a03a42c184810a2a011415381bd1baa06942d780511bfe10bc057800f00260264094813107ee01cc1d18549020227142f8824d101902be00a80b101d2160c2408515008a0a9c0de8dd5034a326c65885af00a202bc6a883f70336003472980c100e502be2178dff008a0fbc6b981010a020bf42f8890f04a60bac06d80d30336203200ac0b1193632c42d785830902014400082a700e201d428a8013001a005473680af01ee04d409e81bd016a238c4b580e30a0a0fac05d40e3827a030620585590aae0ae434c831a817716541fb8e6705fa0bac06d80d2816b11c4236840b0bba138c0ea80bb07ee399c2f2806d01ba297a057c28300e2011c0588cb10b5e120406480af018202d47828ced01c6138a060c5af1b2a03c462a40b5816216bc038804701920a0c65880b50ab614f409684e2816b02c42d78071008e032465880510506004c24080f5059a3b2c05a40af816216bc03880470192030414180130b06120428a805100020bf4057864301ba03b412982cd01eb0dcc1c140ed8b823bcc071807901d727ec54840e3825a326206ecae70c562b8a057c5f10b8202c42d78071008e03240608283002601d402880010ab63edc0968371057601b405740c98b0601440728a6b109a18ec1ea89c5047d0306038800d1cda160c24085150b5e03042f885f314b627ec52f863b0b3903060388047001a02c465885af0b06120402882a7037a0c4427883cd1e3e3c140ad8ecb01ca02d681b84e281630a740d78074815f01e454a40a9803623a204fc50504a1025e07d80f916b1024e028805281132e343908baa810f329c39e843707f101f63f8851d0fe901b651c825a80ab0214000405380f20002011c0230a6206940b481091dd9013628a900d009201ca011c0b11d72069453140198b92057c6c3400380aa0d12000c023010e0004001827f01d601fc011808700ce0004001827f003203ac02285bd15f1000e01180870006011457781650006008c04380670002024c00c8b350a6e0134599804515de104c13280ae8003000402980030046021c03385af0ece120400c8b350a6e0134599806d00fa025c2ac853b03e2022204bc001009a000c5998023010e019c00c8b350a6e014c2d7848100fa01b43b38d730113008c0388fe5016901f6001804515de104c01d8a2e80db008c0438067000600040298019166a0134599804515de104c0ae85910235014e00080030046021c022816515dd00060118087009a019c036801901ea014c075807d0b1e011450582930a6e008c043850b09fe20843f0877b15e6000400286e3123a047c574405380da014a03ec023010e019c036801901d601146b5406d8046021c03385af0ece013465884e3003203d424082a7008a06f42e88dff0a0a326431386370d4218ec2188f7b0a660b34122806d00fa282c1888e3908c6011c06e809f01da0674846407d809a008c0438067003203d40ae8413012d01b607a804515f2139c0c5404d8046021c033804d1baa0134011808700ce000c03e827f0126286450b8b37003213545528649015201b43088111011102a67cc82631fcd02260018023010e019c00c8aa5166e19242d7857b0b1615ca03ec04d00fa0a5c011808700ce16bc00180451de602245778a19166e2a940898649023615ec088815504ea1e9c0bd806c81130d1c044407d8046021c033804d0b5e000c03e804d0046021c03385af0006011400c8ef301522bbc8288aa50c92162c4a040a98046021c033804d196216bc04dc3530ba1024e001827f05062cba044c023010e019c2d7812717ce288203ecb371462049a029c0eb00460302026c0eb0046021c0018045009a01fc577404d809a008c0438067003201146ff8dab0a0a00e456e81f51cde364c029841b01263a1c0648c79042201f40c88089031209ea049c023010e03ac022807f1415014e011808702da019a026c023010e019c00c80eb000616ac26b863910b601346ff85051cde1c2a026c04515de2cd4003c58f0a6e0a4c2858006804702a40018df10559000e04d804d0126000c07180ea8007026c011804d0126014c00181f30b56006447180f5010e104c0ae80e5168e414483040e5890218ec14189a707aa0394426409b809a024c2d5800303e6011457980190c76026c14189a707aa213424080e58ece14f4129832d1b71026e022801915f2133c0754093808a024c57d804d00322be42c5805315ee000c57981f308c6192425b809b0b5e0a0c2408f250a6e0a446ce877f0efa00ec39a8cea813701140498afb009a006457c80a301d5024e02681770366013404d80eb00a6138c6584053809a011402980870032024c0758d6b009a087404980eb00a6021c03f809301d601140518afa8137014c0604093809a006400185af1baa3bcc049809b020a19242c58abd19e609f40fb409b812601346ea80191de616bc0228619197a026c0a58afa8137008c02685af090207cc1418f25052218646b98dd5197a13dc049842100a609bc72587090dfe39cc11a83eb07de3c7c07280db0255024e0268dd50b5e00640298087000601145558a2d168e2d5430c82830226) (ReplayFast.packedGroup 6 0x46f78de30bca0fdc0068071039a0322057c02f01e60a9c0de808f014a16bc6ff85d101c23df2047c08d011e0344057802f196211d427180470826160c028800104663ad429985370e66269c61186d1091230d2057c0e3011a034405780d3011e00bc24085af00a203741488253020102be068808f005e16bc658858300a202bc07284e2815f034401784810b5e3e940b3858305061d9c0768dd5054e02340de80af1542063a071c0d1011e023401785af1962160c00a805105ee000c07180d305063c7c1e6831f01ca0e1c1c4849b09c5038e00a80d101e201d414880dd808e0144000801b002a0234068809109d210140a7815881a70054048802f0b0601440008c33186a3754233847681a30a9c0de808f005e03cc2d783bf00de1204658858300a2145406883d907a6075c0ea81cf0e26094c64680710b6e004c00682eb019a03f2068c2a7037a023c017858301e63bcc2d783bf00de1204023805100020344129860b191a0b342db85c101ba0a0c31740d1811e00bc2408051002a01bc00180f305fa03bc765827d063e03441418387071204fc0bf862701a6011c209802f196212c4028800108c6121477a875a81a700bc07985af077e32c42c18be3026e2f82068c2a7037a03d429d853d01a6342c06840d3805e005403780030b5e0efc047804700ba01440008199178a0b7c069817d0c4e038c5ea40f5805e03cc2d783bf002a10342e480f501a20d5c069c02f0b5e0efc00a804700ba0b7c0cc806f000603cc036834281a300bc658803701a2034c0e48d6081eb00bc20685af1936041c20e40ef85fa0a9c0de802f193612042c1851501e616bc1df80151e3e03bc20685dd0b9203f407a810787d604cc68540fd805e16bc023805d002a066416f880c81eb00bc2d782cb05223c7c16684810b06145448a80f300de35442aa806d020a03d401780f30b5e0efc2c180510002011c00d8015190e306420984e881eb00bc2d782be81df00bc2d782cd054e06f429d853d0a96179c017801500de000c07985af077e32c42c1804700ba066416f80ef19e605f4082813717ad03be01785af059a152c140408f805e09fc153808d037a16bc658804700a200046ff85d1013632646f7853301c2378c07980ef011e113c5de40ef802a0244023805100022a34209815281c300bc65885af013614146ff801504fe1d9c00184811e0e3c142718c8d07a6196c1d940838cc6077a017c0e108ce0e542c18009008e00540288001080200bc13080f51a363ad416a82870e660ac404e86f10b5a340c0868606805f014420085830012346c2c18051000208ec01782a107cd00be07084670b06002402380510002020c11b8eb50e420b5439d80ef078616b45da810d027e09bc29b802f014d020e028840101c2011c00a809d0b0600241379085011a029c041818705062072070c3950b06002400a805100020d941b084011a361c8407c8368819303e43d040c3883626fa049c6f9001a0a7402883f307ee106c08087670416336a046c093008f160c022804680c711fc42b8c4510b1011e00a80e11962011c26c8dd50962041c0ab810e808f038465884b10b5e120400a805100020a9c02381bd14b62dc40848ba700c6030c01e846511c601bc646819d16ca07f45d583d90b2a32fc7a38bf7133d011e240851501c232c4258801500a200040238b6f08ce0b5478a8ba9033e03cc5be404780a200043e587370eda142c0708915054e06f408b8113080632c425885af002a018c16a8fc7033a0684046807500e21b7414e80470e56000c4c0811d108a03240e981d501d6262c07e83c0819303842d78015021603240cb41178226100c0708cb1096216bc240801500a2000451b806305aa142c0ce8b7300e203cc0ff8090822701447bb800082030054080410f96fe12fc084410b96e62e040cf8b7321322e02084c01500a200045b88ac116fd041e5b98bab1e5e2e02080c073059601d402389f081eb042c13040f185f63942070c00b0012011400a847901c2119c0058051000203c422d83df1cf606c432880ec81e3002c16a84b881db197430d8cac81c3011400580e0802b00546cf80f0802b011400a80ec81e300540f440ed8016048a075c0bb0fce14743f240e981d603a43d985250fe103ae3fb87b50a361fca074c5170a3e1ec2071c4b308c602a206dcb7d01862d62060c64903c6274205dc03d0bfd02d601e85ff0fce19a43f640b1808e06b403840178282005c3fd87b50a421fda00bc0170f6614743db40178a3e14a43fc4015816216bc6588c9b002a06b40d280170192138c30c83eb18a901e62388790802f160c2d78015034a005c77984811962138c63c84ef00f202bc15381bd00a202ac0888c9b000203a452e809b0202056c2a7800d00e60ae405a814118861c8461240b59de627ec611817504760512057c0eb152901e6028800100f2005465881a5002e138c2d7809b00a2160c6ef84b1000203ec044803d0bfa17fa050c5170a461fe200bcdd5002a06940588cb10962326c2d7858309020a9c0de80450a2a02bc21883eb002e02842ca843f016a04fc70e840d1c7617c417e85830a2a011402880010636094c2e886270176294c03c8a8c8177120c3ad8ca70f962a4403c8a5a816b02c42d78015034a375405782a7037a160c240851519360fac00b80a107da))) (q (q (ReplayFast.packedGroup 6 0x7401f8649097a17f455e80c30241004e001804b001a141404f88e31896245465e860f007d0036001803b00322f64000804d001a00e46ba8d01083600bc18d89ab0eaa0cbc112894f04aa0c9466880230026005c0fd84d909ba046401f806d1bc60a2475789a8802f000c0098bd9007600346ba841b0032013401c8d01005e0c6c1128cd104aa0c943aa8793002e137401f806d1bde037c6f14013800601145ec803b001a35d420d8019009a00e4680802f063626ac00080131a26008c01a801780062f6401d800d1aea106c00c804d00723404017831b044a0954192832f0eaa005c3c9844709c600dc3568def09a6342a01bc65d0c36011a017cf550e4e0172009c045001a340401d8d7508362f6401c8019009a136426e802f0b3e0c6c112800313560cbc3aa894f19a23bcc00080d9135201d40098eaf034a07243f18125081a153412d8086805f000c26e81cf074201c447e8064801b0114001803b001a137403b8bd904a20064026831b1eaa015c01780371aa23d2451a82f700fa0be434c8bc9000603c40b9861480fb08140668fe500e100be0018001022200ba006c00300ee015c5ec82510032013401d80010636192c7aa8f81198a32fc38986031ec20fdc07485b9001a07ec03880731d7207247ae8deb051e0e0203bc00317b2094400c804d0076106c1f880771f0222da03bc0030836094402686a3116d015e0018bd904a20064026803b00ae106c1f888b70d463e0202bc00300ae2f64000823d04a20064026803b008a0c6c03b86f900e60a9417c8a350c16354426e84d700f6036a03bc0030032013418d803b001a01241fb8a35071e0bdc15282ae80af2f6402a403b8006015c5ec803b065e006421181cb0002011403e8abb153201da02bc00317b200ec19785f30be20c341848423003200e4042865f1352015c032808c810b000c21180850b5600fa042c0031a022f6401d832f0032108c0e58001047a021403d807714b62a4466a8ccf076501de2fb850b119d00ee00c842317b201142d58ef300ee01f401d8001010f01ec2268baa80fb000c2d581cb0b120004128823d010e01ec5d5808900fa142c22c88d4810f2454000823d0006094404340778006006421185ab1de600fc03b803b8006006421181cb006234040a385ab0b3e00e45ec803b00ba02fc02b80ff0aa6012404083a100c9015e00180568077000c00c842300a216ac2cf803917b21d54112803b129e0194757808d8aa6020203bc00317b2006421185ab00ee094401f8915010f12f4465407d85a21f2a03bc003007e000411d8c4b1de62454060406f88aa230202ec0030432390c03b40578eee35944d440518006032a023c40d1fc6188a01dc003044a00644d4401f910622242918886802f0c0400b40198032169a00ec87b038601d200cc045003e1e4c00e84e3006e0fd420d8d510862006409f84b117b216cc659853906ba099423086270076000c000804700a21d7c241880880a303ec39f845c808f2df424180870eb500ee00180010152202200ec01f006e0fd420d8d511a1e007200fc019003e343c0e48071001a0fd41fb841b0039007e00c801f091e32ca00fc019070a066a00cc01f0032340401d40198a72006201ac07b012d00be0fd80e880331034214801f0b4a194c4e084d709ba2f642108d8907da00640588471083a111c16980990baa00bc01a803b800616cc72f835c805f000c1288cd1129e1f8a011c0230fee1fec28c87f28047028403e401f803e106c1fa83f1001a00dc0398579081a122c08c84e31d72361a00fc01d07ee003405686f91472138c75c801f0a7205c200fc53f0fb9005e0018016803b000c65985390852122c76e8557083a138c011857c802f0bd412a8fde802b000c0a840058006090c016804106c62f6431a82fd061a015c654820301720252001c02f002a007c0378003002e11d4023808f013a029465884b10b5e0144000801b00ba03e421c8005033207240ea828300e231f401d8235009e007436382db06fd001600b808f0872014400080f9005e007c03782a7037a11d40238015013a029424085af1962006c048821f000a0234364804f046a024c3b286d91a66099416683d903ae32341d9879e8127005c0478439008e104c00a809d1b91023604780170872011c00a809d08260232048c017011e10e40238413002a0274372808d8ebe372200fc017011e00bc65884b1008e00540288001011a024416784390dca1d7c00f4017805e32c405785af00a2136404d89150902160c28a808f014a04446ea8ef3008e017400a800101f202d424c849b0322024c1418fa700063c9465e87ed0fd6020c00b82bb1ead02d60478051000203e401780af1962136448a84810b06145405281111baa3bcc0238015013a12c42d7808d0f461e943d38567016a310a057c08f014a00bc65884b1090216bc2c18051000214540578111122a03e407540af811e00bc65880c907a600540378003050616bc63e8051090202bc129831f070e0724038803b046a011c000801b01f2013c3628ca700a23ad400040c9805e160c0798ef3002a2454240851500a2011c047809d014a16bc02e8001033203240688063198a09f465e80f901d1034601780af01e6023c2c18015020a317c60b9085190d032600a808f014a011c02e8199005e03cc04e8cb100a2) (ReplayFast.packedGroup 6 0x136c65e89050076171c035401b9b2601140018023003601040168d2107e63a1c01a855a80470bf4186802f1131007e022800b0012007c011816b000e112a00fc0110052004c053800b000614141f5850109f638d401f84db0076007c2fa9079089500fe004803d096a0a6c01382dd0b1e0ef4285896e8077002c00484db003e014c1db8047007e0b7401d8042807f257c4ad897112e600fc0eb84570105011e02981ed0087360c2fe85d7133900fe4ad895512e9009e013800880530114053800b001217c47aa80230a0a337c65e84db004f00f425a829b0b1e08e475140238006155c04480271a01004621180030012002c02280a7002212e4021847d18ce060423c401180be011400580030162216c00880230aae0224013c0571d0d008e005801107d63ca47bd80551c16018425a401190b6127c7d080d508d6140417a8609084d000e00186390022011402f80b08023108c001c639091a126c0018105003e0efc2068549006e1534008903d19fa3a441a6401f807e01140574003891a32cc24d863f0c72007c1df840d0a9200dc2a680110be233f417c82f7029a04ec001401f803e18c431c848d1966195424d84970c7e004c02280a7004e37fc17880350046241c02983508047002405383b7016a245c47b881b122615a40b08046803f1234659849b0c72007c1df840d0a9200dc2a68099207e004200fc63907321234659849b092e029c00f80451bfe00a46598053004600b403083f70c9215544a0402380a63d840148009003608f4047835b11da203c7b481cf017a04e402c401f801202cc05440118c7e18e42d98ef3003e004424d849d043602dc04380490132008c10a8d1108f5012600f804900e5004600f80490c7216cc31f863100ca0134039809900ba0042026cef3017202da008cac90046085406b8d6f0ee200440f5804d019e10f418482168047088c0114049809201047578d65063e008a032c3bf0026029c04b834d0ee20c7c04c8d6500e5007e31c85b31de6156431f801f077e004c05382f100ca0d3404bcce31c221d12032cdcf077e029c014800902de126c24e8fe9016e0d6400d823d013d007e31c85b31de6025c05d821b016e00fc082823d00ca007a05dc6390173001427240978036010404b40b78436108c07340b5814e00241db8163097102c600480af88b602b603d80e68153002401b8077096a058c1bb40a5800a02860598008812f0894048403980720cfc107400f808201c40d290650c16016c000841b001e00ac340803505d2025a04fc88908a621fa04dc06708f9026617c82f70099012e02080728047012c011401b8096006a000c8070001016e02d8000805b00b4000402b80560002020c0410001025e1c48574812b0e6c14c408d8026031a045c2670ed5020e3138082810b03dc38c407d8b86060a03ac1ab03b901a60098206802f005c004406584d2002202cc0130add015e6778e6e80ab01ec00440538cbe0212027c0130ac500ce0198064808f004c1f3404380260f1a01ec013076100ee00984ac8067012c0338043150d00260028009011637c4002803300b20024027808d0f961cec366808b0026015c03e849480130024019c005001500260028009000a019c02581b300ea0014009805700ce00cc01e84310dde2f4c01d403d800a019c68a804b0801007665980908033012c03a4015802a02cc23e401784d611f2009c01303d2346c0218400802701140348074801b06c430d88cc800b011402a805300260014000800d01f6007400b87210a0a006200ec05300aa004c0028001007a0fec39b876d2036011c07d801d007e06f400685a50d2d0156009800500a9014e009800500a5000e00181428127000c0dc4091800626a2013c003004d023e001814880c3000c030408d80061902045c003011502260018614810f000c19840858006165a03ec0030ad901de00180b680eb000c353406f8006354a036c00317a101960018102807f000c01f405d80063d1202cc0030831015e001839c809f000c1c5404d80060a92023c00316d100ee00183208073000c1f0403780060f9201ac003051d00be001824e8047000c12a401b8006094200cc0031705005e0018b94802b000c0f34013808a000c009800d000a000400b809f0046245445a4013802a0014000800d0032006c0094019800600340028001002e008c00a891507d613dc04f88e30cde00bc2cc801908362342017c1151755008e00185050cf500762fe84bd017500560068505008a005200cccc10bbe330c3d6806f11950056001800504a2000400a800d003a0fac00b8b750032106c2d5859b170232f45bf85fd118e06dc3904019800600140008017007a2ddc1288015001a108c25880191e522dfc2c7834a803b000c002800d013e0034282801d001a01243948421000a000400b8015008a22e4285859b16fd0076006842100e206742a1840d08c20014000841f09623c52002c0411ee60ffc016800500b1005e03d80168037343c3374017802e00f42d3859b0962003400cccb30a72118406240178006006c025800d09ee004c616804d0a1600f43e587390e761afc36680170a5e013c29684570b1210841f5809f1189005e28280148027004c00684f7009a245400b84dd083e108c1f585891d6a142c39c89cb13861afc229852a802f004c0068cbd0006)) (q (ReplayFast.packedGroup 4 0xc1a380250012004c00b8015058e000c1a380250016005c00a800905da00240018347004a005c00a807f0012005c00c80a3053500665f38002802f004c0058003068e009400b8be70031005e0098009015a000c00b83cf0016004c7f781870c86182c031801b0bae414c19c846b08d2155c04e850109f601a200dc00b0026005c7f78003030e190c1e7860b00c62f9c004843b0882006c769836f1f660274046401b8a7a14ec0348d9f01390066004845b0972028c13b40178036000c0c38013001600241a380250c86006482988750aae0a2465e84f704b6005c073401b8026002c77940198006004c1a380250c863e0412d80b0802f116c1c682b1047a013c04540138016000c3218013002e0d3c1cd82a909b63d2423586b100ea197200bc0190142000c1a3802508fa00f4010801717ce006c14d40198142000c3218557002627140058009068e009423e8a8700f6014402086f900e23a1c04a40138016000c1a380250c860f5c1e283d1006601b400c80670136005c01e802100260a6c01685e10037002c25a8009052614dc6e687090dfe13dc11c8e7280270104001807d0cf2140c0158e2900a201cc03880950856418a001c0a50005004604c860a8007001400980450006007c6c9808909f6140471a80a700160044011801b004e) (ReplayFast.packedGroup 3 0x281e90002011402a80108003001400080030b3601840048045000e0042000c0410006166c01880010c86002c02586f90122004c037830d094631e419c84450836419402d400b808a0044001859b0015000602280110006166c00a8001043a002e0048067000e12d2000c0030b3600dc000800900ce12d403b80e709ca0a4c32484bd128e3d7c4cd4001806e11b402080450006166c025800b00f20034206801d0df2021405580990a8e15141129065001e0204000810500560ba401c40158082004e001859b0125004600280030b3600242de84b8801700440254003800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27010 : (runProg 6 (evenMask 217) (s27010,get4 s27010 0) p27010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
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
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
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
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u36 := (R u52 (R u44 (R u35 Z1826 35) 44) 52)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u47 (R u37 (R u35 Z1969 35) 37) 47)
  have u43 := (R u47 (R u44 (R u35 Z2175 35) 44) 47)
  have u54 := (R u118 Z2753 118)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s27010 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5073,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z910,Z5869,Z910,Z910⟩,⟨(R (R (R Z1869 u99 99) u108 108) u116 116),Z7337,(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z1869 u99 99) u108 108) u116 116)⟩,Z3091⟩,⟨⟨(R u8 Z368 8),(R Z5319 u43 43),(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1135,Z6302,Z1135,Z1135⟩,⟨Z2351,Z7806,Z2351,Z2351⟩,Z3281⟩,⟨⟨Z592,Z5439,Z592,Z592⟩,⟨(R u91 Z1384 91),Z6750,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u118 (R u98 Z2584 98) 118),Z3493⟩,⟨⟨Z710,(R Z5682 u43 43),Z710,Z710⟩,⟨Z1541,Z6945,Z1541,Z1541⟩,(R Z2853 u103 103),Z3823⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5100,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z954 27),Z5988,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z7405,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u65 Z450 65),Z5352,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u71 Z1193 71),Z6396,(R u71 Z1193 71),(R u71 Z1193 71)⟩,(R Z2377 u102 102),Z3306⟩,⟨⟨(R Z639 u5 5),(R Z5473 u43 43),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1423 91),Z6781,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u52 Z2656 52),Z3602⟩,⟨⟨(R u47 Z740 47),Z5749,(R u47 Z740 47),(R u47 Z740 47)⟩,⟨(R u91 Z1584 91),Z7010,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u118 Z2888 118),(R Z4913 u43 43)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5162,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1018,Z6054,Z1018,Z1018⟩,⟨(R u98 Z2160 98),Z7478,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u118 Z3202 118)⟩,⟨⟨Z497,(R Z5382 u43 43),Z497,Z497⟩,⟨Z1238,Z6491,Z1238,Z1238⟩,(R u47 Z2443 47),Z3327⟩,⟨⟨Z672,Z5505,Z672,Z672⟩,⟨Z1496,Z6828,Z1496,Z1496⟩,(R u101 Z2740 101),Z3665⟩,⟨⟨(R u8 Z794 8),(R Z5789 u43 43),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1631,Z7201,Z1631,Z1631⟩,(R u121 Z2935 121),Z4957⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5191,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z6174,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2276,Z7635,Z2276,Z2276⟩,Z3265⟩,⟨⟨(R u91 Z548 91),Z5404,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1344,Z6668,Z1344,Z1344⟩,(R (R Z2483 u108 108) u111 111),Z3412⟩,⟨⟨Z688,(R Z5625 u43 43),Z688,Z688⟩,⟨Z1514,Z6909,Z1514,Z1514⟩,Z2806,Z3746⟩,⟨⟨(R Z829 u72 72),Z5840,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1653,Z7281,Z1653,Z1653⟩,(R u121 Z2975 121),(R Z5021 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5081,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z921,Z5954,Z921,Z921⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z7347,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨(R u8 Z372 8),Z5324,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u118 Z1139 118),Z6320,(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z2355,Z3285⟩,⟨⟨Z603,Z5447,Z603,Z603⟩,⟨(R u91 Z1389 91),Z6758,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2594,Z3521⟩,⟨⟨Z714,(R Z5717 u43 43),Z714,Z714⟩,⟨Z1548,Z6953,Z1548,Z1548⟩,Z2859,Z3837⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5123,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z973 91),Z6008,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u121 Z2096 121),Z7426,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3174⟩,⟨⟨Z472,(R Z5365 u43 43),Z472,Z472⟩,⟨Z1206,Z6461,Z1206,Z1206⟩,(R u47 (R (R Z2403 u39 39) u43 43) 47),Z3310⟩,⟨⟨Z645,(R Z5481 u43 43),Z645,Z645⟩,⟨(R u91 Z1427 91),Z6791,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u52 Z2665 52),Z3615⟩,⟨⟨(R u71 Z755 71),(R (R Z5763 u36 36) u43 43),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u91 Z1591 91),Z7026,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2895,Z4938⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5173,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1029,Z6069,Z1029,Z1029⟩,⟨(R Z2166 u108 108),Z7506,(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u47 Z3219 47)⟩,⟨⟨Z501,Z5388,Z501,Z501⟩,⟨(R Z1251 u72 72),Z6512,(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u44 Z2447 44),Z3353⟩,⟨⟨Z676,Z5538,Z676,Z676⟩,⟨Z1501,Z6838,Z1501,Z1501⟩,(R u118 Z2784 118),Z3690⟩,⟨⟨Z807,(R Z5817 u43 43),Z807,Z807⟩,⟨Z1641,Z7227,Z1641,Z1641⟩,(R u121 Z2939 121),Z4963⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5218,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u21 Z1097 21),Z6204,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z2307 101),Z7661,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3269⟩,⟨⟨(R u91 Z557 91),Z5409,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1354,Z6714,Z1354,Z1354⟩,(R Z2511 u33 33),Z3418⟩,⟨⟨Z698,Z5635,Z698,Z698⟩,⟨Z1518,Z6920,Z1518,Z1518⟩,Z2815,Z3752⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5849,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1658,Z7295,Z1658,Z1658⟩,(R u121 Z2979 121),(R Z5033 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5085,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z929,Z5968,Z929,Z929⟩,⟨(R u37 Z1909 37),Z7375,(R u37 Z1909 37),(R u37 Z1909 37)⟩,(R u57 Z3118 57)⟩,⟨⟨Z406,Z5336,Z406,Z406⟩,⟨Z1148,Z6344,Z1148,Z1148⟩,Z2361,Z3293⟩,⟨⟨(R Z613 u108 108),Z5457,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1393 91),Z6765,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2642 u116 116),Z3539⟩,⟨⟨Z718,(R Z5730 u43 43),Z718,Z718⟩,⟨Z1552,Z6974,Z1552,Z1552⟩,Z2867,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5136,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z982 91),Z6028,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2117,Z7436,Z2117,Z2117⟩,(R u118 Z3192 118)⟩,⟨⟨Z482,Z5371,Z482,Z482⟩,⟨(R u8 Z1215 8),Z6470,(R u8 Z1215 8),(R u8 Z1215 8)⟩,Z2435,Z3314⟩,⟨⟨Z657,(R Z5487 u43 43),Z657,Z657⟩,⟨Z1446,Z6798,Z1446,Z1446⟩,(R u52 (R Z2672 u36 36) 52),Z3642⟩,⟨⟨(R Z773 u111 111),(R Z5770 u36 36),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u91 Z1598 91),Z7177,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2905,Z4946⟩⟩,⟨⟨⟨Z182,Z5179,Z182,Z182⟩,⟨(R Z1038 u116 116),Z6078,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),Z7516,(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩,Z3241⟩,⟨⟨Z508,(R Z5393 u43 43),Z508,Z508⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6606,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u44 Z2452 44),Z3373⟩,⟨⟨Z680,Z5591,Z680,Z680⟩,⟨Z1505,Z6872,Z1505,Z1505⟩,(R u118 Z2792 118),Z3696⟩,⟨⟨Z815,(R Z5822 u43 43),Z815,Z815⟩,⟨Z1645,Z7237,Z1645,Z1645⟩,(R u121 Z2943 121),Z4987⟩⟩,⟨⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R Z5288 u43 43),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R u21 Z1103 21),Z6235,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z2322 101),Z7677,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3273⟩,⟨⟨Z567,Z5415,Z567,Z567⟩,⟨Z1358,Z6719,Z1358,Z1358⟩,(R u121 Z2529 121),Z3443⟩,⟨⟨Z702,Z5647,Z702,Z702⟩,⟨Z1529,Z6930,Z1529,Z1529⟩,(R Z2827 u39 39),Z3757⟩,⟨⟨(R Z878 u85 85),Z5853,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z7305,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,(R u121 (R u91 Z3029 91) 121),Z5042⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5090,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z933,Z5976,Z933,Z933⟩,⟨(R (R Z2032 u36 36) u39 39),Z7397,(R (R Z2032 u36 36) u39 39),(R (R Z2032 u36 36) u39 39)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z437 65),(R Z5342 u36 36),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1173 u7 7),Z6356,(R Z1173 u7 7),(R Z1173 u7 7)⟩,Z2368,Z3302⟩,⟨⟨(R Z617 u108 108),(R (R Z5465 u36 36) u43 43),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1400 27),Z6773,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u52 Z2649 52),Z3575⟩,⟨⟨Z722,Z5736,Z722,Z722⟩,⟨(R u27 Z1560 27),Z6984,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u52 Z2877 52),Z3881⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5144,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u52 Z1002 52),Z6042,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u44 Z2130 44),Z7462,(R u44 Z2130 44),(R u44 Z2130 44)⟩,(R u118 Z3198 118)⟩,⟨⟨Z489,(R Z5377 u36 36),Z489,Z489⟩,⟨Z1228,Z6487,Z1228,Z1228⟩,(R u47 Z2439 47),Z3321⟩,⟨⟨(R Z668 u69 69),Z5499,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1476,Z6818,Z1476,Z1476⟩,(R u118 (R u101 Z2729 101) 118),Z3649⟩,⟨⟨(R u8 Z785 8),(R Z5780 u36 36),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1622,Z7191,Z1622,Z1622⟩,(R u121 Z2931 121),Z4950⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5187,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 Z1047 21),Z6095,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u44 Z2242 44),Z7544,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u27 Z518 27),Z5400,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6623,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2476,Z3380⟩,⟨⟨Z684,Z5601,Z684,Z684⟩,⟨Z1509,Z6902,Z1509,Z1509⟩,(R u118 (R Z2802 u102 102) 118),Z3732⟩,⟨⟨(R Z824 u72 72),(R Z5831 u43 43),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1649,Z7247,Z1649,Z1649⟩,(R u57 Z2951 57),Z5011⟩⟩,⟨⟨⟨(R u8 Z364 8),Z5315,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1112,Z6262,Z1112,Z1112⟩,⟨Z2342,Z7711,Z2342,Z2342⟩,Z3277⟩,⟨⟨(R u44 Z580 44),Z5431,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u91 Z1380 91),Z6729,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u52 Z2556 52),Z3449⟩,⟨⟨Z706,Z5656,Z706,Z706⟩,⟨Z1535,Z6935,Z1535,Z1535⟩,Z2836,Z3799⟩,⟨⟨Z904,Z5863,Z904,Z904⟩,⟨(R (R (R (R u35 (R Z1786 u33 33) 35) u36 36) u39 39) u43 43),Z7318,(R (R (R (R u35 (R Z1786 u33 33) 35) u36 36) u39 39) u43 43),(R (R (R (R u35 (R Z1786 u33 33) 35) u36 36) u39 39) u43 43)⟩,Z3052,Z5048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5077,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z913,Z5870,Z913,Z913⟩,⟨(R u37 Z1875 37),Z7341,(R u37 Z1875 37),(R u37 Z1875 37)⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R u8 Z369 8),Z5321,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u118 Z1136 118),Z6304,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z2352,Z7807,Z2352,Z2352⟩,Z3282⟩,⟨⟨Z593,Z5441,Z593,Z593⟩,⟨(R u91 Z1385 91),Z6752,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u118 Z2585 118),Z3495⟩,⟨⟨Z711,Z5691,Z711,Z711⟩,⟨Z1542,Z6947,Z1542,Z1542⟩,(R Z2855 u103 103),Z3824⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5115,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z967 91),Z5998,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z7409,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,(R u121 Z3150 121)⟩,⟨⟨Z455,(R Z5353 u36 36),Z455,Z455⟩,⟨(R u71 Z1194 71),Z6398,(R u71 Z1194 71),(R u71 Z1194 71)⟩,(R Z2379 u102 102),Z3307⟩,⟨⟨(R Z640 u5 5),Z5474,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1424 91),Z6782,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u52 Z2658 52),Z3603⟩,⟨⟨Z751,Z5750,Z751,Z751⟩,⟨(R u91 Z1585 91),Z7014,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u118 Z2889 118),Z4916⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5165 u43 43),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1021,Z6056,Z1021,Z1021⟩,⟨(R u98 Z2161 98),Z7488,(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R u118 Z3204 118)⟩,⟨⟨Z498,Z5383,Z498,Z498⟩,⟨(R Z1248 u72 72),Z6492,(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R u47 Z2444 47),Z3341⟩,⟨⟨Z673,Z5507,Z673,Z673⟩,⟨(R Z1498 u85 85),Z6831,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u118 Z2780 118),Z3666⟩,⟨⟨(R u8 Z797 8),(R Z5791 u43 43),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1635,Z7203,Z1635,Z1635⟩,(R u121 Z2936 121),(R Z4958 u43 43)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5192,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z6186,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u47 (R u37 Z2278 37) 47),Z7637,(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,Z3266⟩,⟨⟨(R u91 Z550 91),Z5405,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1345,Z6672,Z1345,Z1345⟩,(R (R Z2484 u108 108) u111 111),Z3413⟩,⟨⟨Z689,(R Z5627 u43 43),Z689,Z689⟩,⟨Z1515,Z6911,Z1515,Z1515⟩,Z2807,Z3747⟩,⟨⟨Z830,Z5844,Z830,Z830⟩,⟨Z1654,Z7282,Z1654,Z1654⟩,(R u121 Z2976 121),(R Z5029 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z5082,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z922,Z5956,Z922,Z922⟩,⟨(R u101 Z1901 101),Z7351,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R u8 Z373 8),Z5329,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u118 Z1140 118),Z6326,(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z2356,Z3288⟩,⟨⟨Z605,Z5450,Z605,Z605⟩,⟨(R u91 Z1390 91),Z6762,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u52 (R u35 Z2600 35) 52),Z3522⟩,⟨⟨Z715,(R Z5727 u43 43),Z715,Z715⟩,⟨Z1549,Z6957,Z1549,Z1549⟩,(R u52 Z2864 52),Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5125,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z977 91),Z6022,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2100 121),Z7428,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z3180 u54 54)⟩,⟨⟨Z478,Z5366,Z478,Z478⟩,⟨(R u8 Z1207 8),Z6462,(R u8 Z1207 8),(R u8 Z1207 8)⟩,(R u47 (R (R Z2404 u39 39) u43 43) 47),Z3311⟩,⟨⟨Z647,(R Z5483 u43 43),Z647,Z647⟩,⟨(R u91 Z1428 91),Z6792,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u52 (R Z2668 u36 36) 52),Z3618⟩,⟨⟨(R u71 Z758 71),(R (R Z5764 u36 36) u43 43),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u91 Z1592 91),Z7036,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u118 Z2899 118),Z4941⟩⟩,⟨⟨⟨Z141,Z5174,Z141,Z141⟩,⟨Z1032,Z6070,Z1032,Z1032⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),Z7510,(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩,(R u47 Z3225 47)⟩,⟨⟨Z504,(R Z5390 u43 43),Z504,Z504⟩,⟨(R Z1252 u72 72),Z6528,(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R u44 Z2448 44),Z3355⟩,⟨⟨Z677,(R Z5559 u43 43),Z677,Z677⟩,⟨Z1502,Z6857,Z1502,Z1502⟩,(R u118 Z2786 118),Z3691⟩,⟨⟨Z809,(R Z5818 u43 43),Z809,Z809⟩,⟨Z1642,Z7230,Z1642,Z1642⟩,(R u121 Z2940 121),(R Z4981 u36 36)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z5236,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u21 Z1098 21),Z6228,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z2310 101),Z7665,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3270⟩,⟨⟨(R u91 Z558 91),Z5411,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1355,Z6715,Z1355,Z1355⟩,(R u121 Z2516 121),Z3420⟩,⟨⟨Z699,Z5636,Z699,Z699⟩,⟨Z1521,Z6921,Z1521,Z1521⟩,Z2817,Z3753⟩,⟨⟨(R u65 Z859 65),Z5850,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u98 Z1752 98),Z7296,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u121 Z2980 121),(R Z5034 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5086,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z930,Z5970,Z930,Z930⟩,⟨(R u37 Z1914 37),Z7376,(R u37 Z1914 37),(R u37 Z1914 37)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u1 Z411 1),Z5337,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u21 Z1152 21),Z6346,(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2362,Z3294⟩,⟨⟨(R Z614 u108 108),Z5460,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1394,Z6767,Z1394,Z1394⟩,(R (R Z2644 u99 99) u116 116),Z3564⟩,⟨⟨Z719,Z5733,Z719,Z719⟩,⟨(R u27 Z1554 27),Z6976,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2868,Z3874⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5139,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z985,Z6034,Z985,Z985⟩,⟨(R u44 Z2118 44),Z7438,(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u118 Z3193 118)⟩,⟨⟨Z484,Z5372,Z484,Z484⟩,⟨(R u8 Z1218 8),Z6472,(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u47 (R u44 Z2436 44) 47),Z3316⟩,⟨⟨Z660,Z5490,Z660,Z660⟩,⟨Z1447,Z6800,Z1447,Z1447⟩,Z2700,Z3644⟩,⟨⟨Z777,(R Z5774 u36 36),Z777,Z777⟩,⟨Z1606,Z7180,Z1606,Z1606⟩,(R Z2910 u116 116),Z4947⟩⟩,⟨⟨⟨Z187,Z5180,Z187,Z187⟩,⟨(R Z1039 u116 116),Z6080,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u44 Z2235 44),Z7520,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3246⟩,⟨⟨Z509,(R Z5394 u43 43),Z509,Z509⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6608,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u44 Z2453 44),Z3375⟩,⟨⟨Z681,Z5594,Z681,Z681⟩,⟨Z1506,Z6873,Z1506,Z1506⟩,(R u118 Z2794 118),Z3725⟩,⟨⟨Z816,(R Z5828 u43 43),Z816,Z816⟩,⟨Z1646,Z7240,Z1646,Z1646⟩,(R u121 Z2944 121),Z4998⟩⟩,⟨⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z5296,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨Z1106,Z6236,Z1106,Z1106⟩,⟨(R Z2325 u111 111),Z7687,(R Z2325 u111 111),(R Z2325 u111 111)⟩,Z3274⟩,⟨⟨(R u44 Z574 44),Z5416,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1377 27),Z6720,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u121 Z2532 121),Z3445⟩,⟨⟨Z703,Z5648,Z703,Z703⟩,⟨Z1530,Z6931,Z1530,Z1530⟩,(R Z2829 u39 39),Z3763⟩,⟨⟨Z883,Z5854,Z883,Z883⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z7308,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,(R u121 (R u91 Z3038 91) 121),Z5043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5091,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z934,Z5982,Z934,Z934⟩,⟨Z2054,Z7399,Z2054,Z2054⟩,(R u121 Z3142 121)⟩,⟨⟨(R u65 Z441 65),Z5345,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u71 Z1180 71),Z6370,(R u71 Z1180 71),(R u71 Z1180 71)⟩,Z2371,Z3303⟩,⟨⟨Z618,(R Z5468 u36 36),Z618,Z618⟩,⟨(R u27 Z1401 27),Z6777,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u52 Z2651 52),Z3593⟩,⟨⟨Z723,Z5737,Z723,Z723⟩,⟨(R u27 Z1566 27),Z6986,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u52 Z2878 52),Z3891⟩⟩,⟨⟨⟨Z88,Z5146,Z88,Z88⟩,⟨(R u52 Z1005 52),Z6044,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u98 Z2148 98),Z7466,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u118 Z3199 118)⟩,⟨⟨Z491,(R Z5378 u36 36),Z491,Z491⟩,⟨Z1232,Z6488,Z1232,Z1232⟩,(R u47 (R u44 Z2440 44) 47),Z3323⟩,⟨⟨(R Z669 u69 69),Z5501,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1483,Z6821,Z1483,Z1483⟩,(R u118 (R u101 Z2732 101) 118),Z3651⟩,⟨⟨(R u8 Z786 8),(R Z5783 u36 36),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1626,Z7194,Z1626,Z1626⟩,(R u121 Z2932 121),Z4951⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5188,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z6096,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u44 (R (R Z2244 u36 36) u43 43) 44),Z7545,(R u44 (R (R Z2244 u36 36) u43 43) 44),(R u44 (R (R Z2244 u36 36) u43 43) 44)⟩,(R Z3262 u111 111)⟩,⟨⟨(R u91 Z541 91),Z5401,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1307,Z6624,Z1307,Z1307⟩,Z2477,Z3394⟩,⟨⟨Z685,Z5604,Z685,Z685⟩,⟨Z1511,Z6903,Z1511,Z1511⟩,(R u118 (R Z2803 u102 102) 118),Z3742⟩,⟨⟨(R Z825 u72 72),(R Z5832 u43 43),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1650,Z7266,Z1650,Z1650⟩,(R u57 Z2953 57),(R Z5014 u36 36)⟩⟩,⟨⟨⟨(R u8 Z365 8),Z5316,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1132,Z6264,Z1132,Z1132⟩,⟨Z2345,Z7721,Z2345,Z2345⟩,Z3278⟩,⟨⟨(R u44 Z583 44),Z5432,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1381 91),Z6730,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u118 (R u98 Z2573 98) 118),Z3488⟩,⟨⟨Z707,Z5659,Z707,Z707⟩,⟨Z1537,Z6938,Z1537,Z1537⟩,Z2839,Z3820⟩,⟨⟨Z906,Z5865,Z906,Z906⟩,⟨(R (R (R (R u35 (R Z1787 u33 33) 35) u36 36) u39 39) u43 43),Z7319,(R (R (R (R u35 (R Z1787 u33 33) 35) u36 36) u39 39) u43 43),(R (R (R (R u35 (R Z1787 u33 33) 35) u36 36) u39 39) u43 43)⟩,(R u52 (R u44 Z3066 44) 52),Z5051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5079,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z914,Z5871,Z914,Z914⟩,⟨(R u37 Z1876 37),Z7342,(R u37 Z1876 37),(R u37 Z1876 37)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u8 Z370 8),Z5322,(R u8 Z370 8),(R u8 Z370 8)⟩,⟨(R u118 Z1137 118),Z6308,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2353,Z7817,Z2353,Z2353⟩,Z3283⟩,⟨⟨Z596,Z5443,Z596,Z596⟩,⟨(R u91 Z1387 91),Z6753,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u118 (R u98 Z2586 98) 118),Z3517⟩,⟨⟨Z712,Z5703,Z712,Z712⟩,⟨Z1546,Z6948,Z1546,Z1546⟩,(R Z2856 u103 103),Z3825⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5116,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z970 91),Z6000,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z2064,Z7410,Z2064,Z2064⟩,Z3155⟩,⟨⟨Z459,Z5359,Z459,Z459⟩,⟨(R Z1196 u85 85),Z6450,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R Z2380 u102 102),Z3308⟩,⟨⟨(R Z642 u5 5),Z5476,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1425 91),Z6785,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u52 Z2660 52),Z3613⟩,⟨⟨(R u71 Z752 71),Z5751,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u91 Z1586 91),Z7015,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2893,Z4917⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5167 u43 43),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1026,Z6058,Z1026,Z1026⟩,⟨Z2162,Z7501,Z2162,Z2162⟩,Z3207⟩,⟨⟨Z499,Z5385,Z499,Z499⟩,⟨Z1249,Z6502,Z1249,Z1249⟩,(R u47 Z2445 47),Z3351⟩,⟨⟨Z674,Z5508,Z674,Z674⟩,⟨(R Z1499 u85 85),Z6833,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u118 Z2781 118),Z3670⟩,⟨⟨Z804,(R Z5793 u43 43),Z804,Z804⟩,⟨Z1636,Z7204,Z1636,Z1636⟩,(R u121 Z2937 121),Z4959⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5196,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1095,Z6188,Z1095,Z1095⟩,⟨(R u37 Z2285 37),Z7641,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3267⟩,⟨⟨(R u91 Z554 91),Z5407,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1347,Z6710,Z1347,Z1347⟩,(R (R Z2486 u108 108) u111 111),Z3415⟩,⟨⟨Z690,Z5632,Z690,Z690⟩,⟨Z1516,Z6915,Z1516,Z1516⟩,Z2808,Z3749⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5847,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1656,Z7292,Z1656,Z1656⟩,(R u121 Z2977 121),(R Z5031 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5083,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z924,Z5962,Z924,Z924⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z7352,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u8 (R Z377 u7 7) 8),Z5334,(R u8 (R Z377 u7 7) 8),(R u8 (R Z377 u7 7) 8)⟩,⟨(R u118 Z1141 118),Z6328,(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z2358,Z3290⟩,⟨⟨Z608,Z5452,Z608,Z608⟩,⟨(R u91 Z1391 91),Z6763,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u52 (R u35 Z2604 35) 52),Z3524⟩,⟨⟨Z716,(R Z5728 u43 43),Z716,Z716⟩,⟨Z1550,Z6958,Z1550,Z1550⟩,(R u52 Z2865 52),Z3861⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5127,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u91 Z979 91),Z6024,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u121 Z2109 121),Z7432,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3181⟩,⟨⟨Z480,Z5369,Z480,Z480⟩,⟨(R u8 Z1209 8),Z6463,(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u47 (R Z2406 u39 39) 47),Z3312⟩,⟨⟨Z648,(R Z5484 u43 43),Z648,Z648⟩,⟨(R u91 Z1429 91),Z6794,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u52 (R Z2670 u36 36) 52),Z3619⟩,⟨⟨(R u71 Z761 71),(R (R Z5765 u36 36) u43 43),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u91 Z1596 91),Z7173,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u118 Z2900 118),(R Z4944 u43 43)⟩⟩,⟨⟨⟨(R u8 Z147 8),Z5176,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1036,Z6071,Z1036,Z1036⟩,⟨(R (R Z2219 u108 108) u111 111),Z7511,(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,(R u47 Z3231 47)⟩,⟨⟨Z506,(R Z5391 u43 43),Z506,Z506⟩,⟨(R Z1253 u72 72),Z6530,(R Z1253 u72 72),(R Z1253 u72 72)⟩,Z2449,Z3359⟩,⟨⟨Z678,(R Z5562 u43 43),Z678,Z678⟩,⟨Z1503,Z6861,Z1503,Z1503⟩,(R u118 Z2788 118),Z3692⟩,⟨⟨Z810,(R Z5819 u43 43),Z810,Z810⟩,⟨Z1643,Z7232,Z1643,Z1643⟩,(R u121 Z2941 121),Z4985⟩⟩,⟨⟨⟨(R u71 Z343 71),Z5247,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u21 Z1100 21),Z6233,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z2311 101),Z7666,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3271⟩,⟨⟨Z560,Z5412,Z560,Z560⟩,⟨Z1356,Z6716,Z1356,Z1356⟩,(R u121 Z2523 121),Z3432⟩,⟨⟨Z700,Z5637,Z700,Z700⟩,⟨Z1524,Z6924,Z1524,Z1524⟩,Z2821,Z3754⟩,⟨⟨(R u65 Z866 65),Z5851,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u98 Z1753 98),Z7299,(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R u121 Z2981 121),(R Z5035 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5087,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,Z5972,Z931,Z931⟩,⟨Z2011,Z7386,Z2011,Z2011⟩,(R u121 Z3136 121)⟩,⟨⟨Z429,Z5340,Z429,Z429⟩,⟨(R u21 Z1161 21),Z6348,(R u21 Z1161 21),(R u21 Z1161 21)⟩,Z2365,Z3296⟩,⟨⟨(R Z615 u108 108),Z5462,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1395 27),Z6768,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R (R Z2645 u99 99) u116 116),Z3572⟩,⟨⟨Z720,Z5734,Z720,Z720⟩,⟨(R u27 Z1558 27),Z6980,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2869,Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5141,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z989,Z6038,Z989,Z989⟩,⟨(R u44 Z2121 44),Z7442,(R u44 Z2121 44),(R u44 Z2121 44)⟩,Z3194⟩,⟨⟨Z485,(R (R Z5374 u36 36) u43 43),Z485,Z485⟩,⟨(R u8 Z1220 8),Z6485,(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u47 Z2437 47),Z3317⟩,⟨⟨(R Z665 u69 69),Z5491,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u21 Z1455 21),Z6804,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u37 Z2712 37),Z3645⟩,⟨⟨(R u8 Z782 8),(R Z5776 u36 36),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1620,Z7182,Z1620,Z1620⟩,(R u57 Z2929 57),Z4948⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5183,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1040 u116 116),Z6093,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u44 Z2236 44),Z7521,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R Z3258 u111 111)⟩,⟨⟨Z510,Z5398,Z510,Z510⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6621,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u44 Z2454 44),Z3376⟩,⟨⟨Z682,Z5596,Z682,Z682⟩,⟨Z1507,Z6883,Z1507,Z1507⟩,(R u118 Z2797 118),Z3727⟩,⟨⟨Z819,(R Z5829 u43 43),Z819,Z819⟩,⟨Z1647,Z7242,Z1647,Z1647⟩,(R u121 Z2945 121),(R Z5004 u43 43)⟩⟩,⟨⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z5313,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨Z1107,Z6246,Z1107,Z1107⟩,⟨Z2329,Z7706,Z2329,Z2329⟩,Z3275⟩,⟨⟨Z576,Z5417,Z576,Z576⟩,⟨(R u91 Z1378 91),Z6723,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2537 u97 97),Z3446⟩,⟨⟨Z704,Z5649,Z704,Z704⟩,⟨Z1533,Z6932,Z1533,Z1533⟩,(R Z2830 u39 39),Z3773⟩,⟨⟨Z885,Z5857,Z885,Z885⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z7312,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,(R u121 (R u91 Z3040 91) 121),Z5044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5092 u36 36),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z935,Z5984,Z935,Z935⟩,⟨(R (R Z2058 u102 102) u103 103),Z7400,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z443 65),Z5348,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u71 Z1182 71),Z6372,(R u71 Z1182 71),(R u71 Z1182 71)⟩,Z2374,Z3304⟩,⟨⟨Z621,(R Z5469 u36 36),Z621,Z621⟩,⟨(R u91 Z1421 91),Z6778,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u52 Z2652 52),Z3598⟩,⟨⟨Z724,Z5747,Z724,Z724⟩,⟨(R u27 Z1570 27),Z6990,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z2883 u54 54),Z4908⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R Z5156 u36 36),(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u52 Z1008 52),Z6046,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z2150,Z7467,Z2150,Z2150⟩,Z3200⟩,⟨⟨Z492,(R Z5379 u36 36),Z492,Z492⟩,⟨Z1234,Z6489,Z1234,Z1234⟩,(R u47 (R u44 Z2441 44) 47),Z3325⟩,⟨⟨(R Z670 u69 69),Z5503,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1494 u85 85),Z6823,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u118 (R u101 Z2734 101) 118),Z3661⟩,⟨⟨(R u8 Z788 8),(R Z5785 u36 36),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1628,Z7196,Z1628,Z1628⟩,(R u121 Z2933 121),Z4953⟩⟩,⟨⟨⟨Z247,Z5189,Z247,Z247⟩,⟨(R u21 (R Z1065 u5 5) 21),Z6098,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u44 (R (R Z2245 u36 36) u43 43) 44),Z7555,(R u44 (R (R Z2245 u36 36) u43 43) 44),(R u44 (R (R Z2245 u36 36) u43 43) 44)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u91 Z544 91),Z5402,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1324,Z6626,Z1324,Z1324⟩,Z2481,Z3397⟩,⟨⟨Z686,Z5606,Z686,Z686⟩,⟨Z1512,Z6905,Z1512,Z1512⟩,(R u118 (R Z2804 u102 102) 118),Z3743⟩,⟨⟨Z826,(R Z5836 u43 43),Z826,Z826⟩,⟨Z1651,Z7270,Z1651,Z1651⟩,(R u121 Z2973 121),(R Z5016 u36 36)⟩⟩,⟨⟨⟨(R u8 Z366 8),(R Z5317 u36 36),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1133,Z6288,Z1133,Z1133⟩,⟨Z2348,Z7722,Z2348,Z2348⟩,Z3279⟩,⟨⟨(R u44 Z585 44),(R Z5435 u43 43),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1382 91),Z6748,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u118 Z2574 118),Z3489⟩,⟨⟨Z708,Z5661,Z708,Z708⟩,⟨Z1539,Z6940,Z1539,Z1539⟩,Z2841,Z3821⟩,⟨⟨Z908,Z5866,Z908,Z908⟩,⟨(R (R (R u35 (R Z1788 u33 33) 35) u36 36) u39 39),Z7332,(R (R (R u35 (R Z1788 u33 33) 35) u36 36) u39 39),(R (R (R u35 (R Z1788 u33 33) 35) u36 36) u39 39)⟩,(R u52 (R u44 Z3069 44) 52),Z5052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5080 u43 43),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z918,Z5872,Z918,Z918⟩,⟨(R u37 Z1885 37),Z7345,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u8 Z371 8),Z5323,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨Z1138,Z6318,Z1138,Z1138⟩,⟨Z2354,Z7842,Z2354,Z2354⟩,Z3284⟩,⟨⟨Z602,(R Z5446 u43 43),Z602,Z602⟩,⟨(R u91 Z1388 91),Z6756,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u98 Z2587 98),Z3519⟩,⟨⟨Z713,(R Z5716 u36 36),Z713,Z713⟩,⟨Z1547,Z6951,Z1547,Z1547⟩,(R Z2857 u103 103),Z3827⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5119 u43 43),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z971 91),Z6006,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2093 121),Z7423,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3158⟩,⟨⟨Z462,Z5361,Z462,Z462⟩,⟨Z1201,Z6452,Z1201,Z1201⟩,(R Z2381 u102 102),Z3309⟩,⟨⟨(R Z643 u5 5),Z5478,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1426 91),Z6787,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u52 Z2662 52),Z3614⟩,⟨⟨Z753,Z5752,Z753,Z753⟩,⟨(R u91 Z1590 91),Z7025,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2894,Z4920⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5168 u43 43),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1027,Z6060,Z1027,Z1027⟩,⟨(R u98 Z2163 98),Z7504,(R u98 Z2163 98),(R u98 Z2163 98)⟩,Z3211⟩,⟨⟨Z500,Z5387,Z500,Z500⟩,⟨(R Z1250 u72 72),Z6504,(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R u44 Z2446 44),Z3352⟩,⟨⟨Z675,Z5535,Z675,Z675⟩,⟨Z1500,Z6837,Z1500,Z1500⟩,(R u118 Z2783 118),Z3689⟩,⟨⟨Z806,Z5798,Z806,Z806⟩,⟨Z1640,Z7207,Z1640,Z1640⟩,(R u121 Z2938 121),Z4962⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5204,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u21 Z1096 21),Z6202,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u47 (R u37 Z2291 37) 47),Z7642,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,Z3268⟩,⟨⟨(R u91 Z555 91),Z5408,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1350,Z6712,Z1350,Z1350⟩,(R Z2487 u108 108),Z3417⟩,⟨⟨Z691,Z5634,Z691,Z691⟩,⟨Z1517,Z6917,Z1517,Z1517⟩,Z2811,Z3750⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5848,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1657,Z7293,Z1657,Z1657⟩,(R u121 Z2978 121),(R Z5032 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5084,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z5966,Z926,Z926⟩,⟨(R u37 Z1907 37),Z7371,(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u8 (R Z378 u7 7) 8),Z5335,(R u8 (R Z378 u7 7) 8),(R u8 (R Z378 u7 7) 8)⟩,⟨(R Z1142 u85 85),Z6342,(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2359,Z3291⟩,⟨⟨Z612,(R Z5456 u43 43),Z612,Z612⟩,⟨(R u91 Z1392 91),Z6764,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R (R Z2641 u99 99) u116 116),Z3525⟩,⟨⟨Z717,(R Z5729 u43 43),Z717,Z717⟩,⟨Z1551,Z6971,Z1551,Z1551⟩,(R u52 Z2866 52),Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5134,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z980 91),Z6026,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z2112 u97 97),Z7433,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u118 Z3186 118)⟩,⟨⟨Z481,Z5370,Z481,Z481⟩,⟨(R u8 Z1211 8),Z6464,(R u8 Z1211 8),(R u8 Z1211 8)⟩,(R u47 (R (R Z2407 u39 39) u43 43) 47),Z3313⟩,⟨⟨Z654,(R Z5485 u43 43),Z654,Z654⟩,⟨(R u91 Z1430 91),Z6795,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u52 (R Z2671 u36 36) 52),Z3620⟩,⟨⟨(R u71 Z764 71),(R (R Z5767 u36 36) u43 43),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u91 Z1597 91),Z7176,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u118 Z2901 118),Z4945⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5177,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1037 u116 116),Z6072,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z2220 u99 99) u108 108),Z7514,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,Z3239⟩,⟨⟨Z507,(R Z5392 u43 43),Z507,Z507⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6532,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2450,Z3372⟩,⟨⟨Z679,Z5587,Z679,Z679⟩,⟨Z1504,Z6862,Z1504,Z1504⟩,(R u118 Z2790 118),Z3694⟩,⟨⟨Z813,(R Z5820 u43 43),Z813,Z813⟩,⟨Z1644,Z7236,Z1644,Z1644⟩,(R u121 Z2942 121),Z4986⟩⟩,⟨⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z5266,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R u21 Z1101 21),Z6234,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z2320 101),Z7676,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3272⟩,⟨⟨Z565,Z5414,Z565,Z565⟩,⟨Z1357,Z6717,Z1357,Z1357⟩,(R u121 Z2525 121),Z3441⟩,⟨⟨Z701,Z5643,Z701,Z701⟩,⟨Z1528,Z6926,Z1528,Z1528⟩,Z2824,Z3756⟩,⟨⟨(R u65 Z872 65),Z5852,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u98 Z1754 98),Z7301,(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R u121 Z2982 121),Z5038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5089,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,Z5974,Z932,Z932⟩,⟨(R u8 Z2026 8),Z7387,(R u8 Z2026 8),(R u8 Z2026 8)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z434 65),Z5341,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 Z1163 21),Z6354,(R u21 Z1163 21),(R u21 Z1163 21)⟩,Z2367,Z3300⟩,⟨⟨(R Z616 u108 108),Z5463,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1399 27),Z6771,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u52 Z2648 52),Z3574⟩,⟨⟨Z721,Z5735,Z721,Z721⟩,⟨(R u27 Z1559 27),Z6981,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u52 Z2876 52),Z3879⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5143,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1001,Z6040,Z1001,Z1001⟩,⟨(R u44 Z2129 44),Z7443,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u118 Z3195 118)⟩,⟨⟨Z488,(R Z5376 u36 36),Z488,Z488⟩,⟨(R u8 Z1221 8),Z6486,(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u47 Z2438 47),Z3319⟩,⟨⟨(R Z666 u69 69),Z5493,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1470,Z6805,Z1470,Z1470⟩,(R u37 (R u21 Z2716 21) 37),Z3647⟩,⟨⟨Z783,(R Z5779 u36 36),Z783,Z783⟩,⟨Z1621,Z7190,Z1621,Z1621⟩,(R u121 Z2930 121),Z4949⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5184,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1041 u116 116),Z6094,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u44 Z2239 44),Z7540,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3259⟩,⟨⟨Z511,Z5399,Z511,Z511⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6622,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2475,Z3378⟩,⟨⟨Z683,(R Z5600 u43 43),Z683,Z683⟩,⟨Z1508,Z6901,Z1508,Z1508⟩,(R u118 (R Z2800 u102 102) 118),Z3729⟩,⟨⟨Z822,(R Z5830 u43 43),Z822,Z822⟩,⟨Z1648,Z7246,Z1648,Z1648⟩,(R u57 Z2950 57),Z5008⟩⟩,⟨⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z5314,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1109,Z6248,Z1109,Z1109⟩,⟨Z2341,Z7710,Z2341,Z2341⟩,Z3276⟩,⟨⟨(R u44 Z578 44),Z5420,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1379 91),Z6725,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2541,Z3447⟩,⟨⟨Z705,(R Z5655 u43 43),Z705,Z705⟩,⟨Z1534,Z6934,Z1534,Z1534⟩,(R Z2832 u39 39),Z3793⟩,⟨⟨Z898,Z5859,Z898,Z898⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z7314,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,(R u121 (R u91 Z3041 91) 121),Z5047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5098,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z941 27),Z5986,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z7403,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z447 65),Z5350,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u71 Z1184 71),Z6394,(R u71 Z1184 71),(R u71 Z1184 71)⟩,(R Z2376 u102 102),Z3305⟩,⟨⟨Z637,(R Z5470 u36 36),Z637,Z637⟩,⟨(R u91 Z1422 91),Z6779,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u52 Z2654 52),Z3601⟩,⟨⟨(R u47 Z728 47),Z5748,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u91 Z1580 91),Z6991,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u118 Z2887 118),Z4912⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z5160,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z1016,Z6048,Z1016,Z1016⟩,⟨(R u98 Z2152 98),Z7477,(R u98 Z2152 98),(R u98 Z2152 98)⟩,(R u118 Z3201 118)⟩,⟨⟨Z495,(R Z5380 u36 36),Z495,Z495⟩,⟨Z1236,Z6490,Z1236,Z1236⟩,(R u47 (R u44 Z2442 44) 47),Z3326⟩,⟨⟨Z671,Z5504,Z671,Z671⟩,⟨(R Z1495 u85 85),Z6827,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u101 Z2738 101),Z3663⟩,⟨⟨Z793,(R Z5787 u36 36),Z793,Z793⟩,⟨Z1629,Z7200,Z1629,Z1629⟩,(R u121 Z2934 121),(R Z4956 u36 36)⟩⟩,⟨⟨⟨(R u8 Z261 8),Z5190,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z6100,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u44 (R (R Z2248 u36 36) u43 43) 44),Z7556,(R u44 (R (R Z2248 u36 36) u43 43) 44),(R u44 (R (R Z2248 u36 36) u43 43) 44)⟩,Z3264⟩,⟨⟨(R u91 Z546 91),Z5403,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1330,Z6628,Z1330,Z1330⟩,(R (R Z2482 u108 108) u111 111),Z3403⟩,⟨⟨Z687,Z5621,Z687,Z687⟩,⟨Z1513,Z6906,Z1513,Z1513⟩,(R u118 (R Z2805 u102 102) 118),Z3745⟩,⟨⟨(R Z827 u72 72),Z5839,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1652,Z7271,Z1652,Z1652⟩,(R u121 Z2974 121),(R Z5017 u36 36)⟩⟩,⟨⟨⟨(R u8 Z367 8),Z5318,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u118 Z1134 118),Z6296,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2350,Z7732,Z2350,Z2350⟩,Z3280⟩,⟨⟨Z586,Z5436,Z586,Z586⟩,⟨(R u91 Z1383 91),Z6749,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u98 Z2577 98),Z3491⟩,⟨⟨Z709,(R Z5680 u43 43),Z709,Z709⟩,⟨Z1540,Z6944,Z1540,Z1540⟩,Z2850,Z3822⟩,⟨⟨Z909,Z5867,Z909,Z909⟩,⟨(R u98 Z1857 98),Z7335,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u52 (R u44 Z3072 44) 52),Z5053⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27010 ok27010)
