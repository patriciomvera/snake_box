import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s28652 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326269) (lf 57349) (lf 57349)) (node (lf 15503581351) (lf 95669054717996) (lf 15503581351) (lf 15503581351)) (node (lf 106115557171377) (lf 1153029268759904324) (lf 106115557171377) (lf 106115557171377)) (node (lf 1974385) (lf 9445732852826087604256) (lf 1974385) (lf 1974385))) (node (node (lf 110512261111941) (lf 3187075) (lf 110512261111941) (lf 110512261111941)) (node (lf 105015240155279) (lf 6641602571436743295004) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906480269) (lf 891787497707962376) (lf 15906480269) (lf 15906480269)) (node (lf 974951) (lf 129754989428796) (lf 974951) (lf 974951))) (node (node (lf 5838725143) (lf 900827139132686376) (lf 5838725143) (lf 5838725143)) (node (lf 1564857) (lf 8412616116499787612212) (lf 1564857) (lf 1564857)) (node (lf 16711852185) (lf 107761535320076) (lf 16711852185) (lf 16711852185)) (lf 9445881521099734106334)) (node (node (lf 103364630315148) (lf 1135023667417153620) (lf 103364630315148) (lf 103364630315148)) (node (lf 95509714816837451367415836) (lf 999897533097164814) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15504007331) (lf 87970862596116) (lf 15504007331) (lf 15504007331)) (lf 3260681))) (node (node (node (lf 1597579) (lf 3457353) (lf 1597579) (lf 1597579)) (node (lf 828759099802173576) (lf 131953073193006) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1614019) (lf 974928) (lf 1614019) (lf 1614019)) (node (lf 141303419363505) (lf 13288128548) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 112710479093893) (lf 13087752250) (lf 112710479093893) (lf 112710479093893)) (node (lf 62125695672361) (lf 6346436652957855711262) (lf 62125695672361) (lf 62125695672361)) (node (lf 1513271053890756680) (lf 8707754990291166740488) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2056315) (lf 8781650085962545086532) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345582600) (lf 1116999921515298860) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3825639449) (lf 9298185943824139583560) (lf 3825639449) (lf 3825639449)) (node (lf 8389402653) (lf 666610815545278478) (lf 8389402653) (lf 8389402653)) (lf 70926889590897)) (node (node (lf 1318945) (lf 1135032463510175844) (lf 1318945) (lf 1318945)) (node (lf 139100905971869) (lf 1153019920830693396) (lf 139100905971869) (lf 139100905971869)) (node (lf 13208400242012121219110) (lf 107762072190996) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473689))) (node (node (node (lf 10000343173) (lf 3440993) (lf 10000343173) (lf 10000343173)) (node (lf 4094009357) (lf 136352327729216) (lf 4094009357) (lf 4094009357)) (node (lf 1630279) (lf 17181335680) (lf 1630279) (lf 1630279)) (node (lf 2023635) (lf 7305757426680649449520) (lf 2023635) (lf 2023635))) (node (node (lf 188435) (lf 878297595049787416) (lf 188435) (lf 188435)) (node (lf 132504104607913) (lf 8855274917277769089064) (lf 132504104607913) (lf 132504104607913)) (node (lf 14295916693) (lf 7305550241306580729868) (lf 14295916693) (lf 14295916693)) (node (lf 8389615677) (lf 8781713137456840015942) (lf 8389615677) (lf 8389615677))) (node (node (lf 3959676957) (lf 1116999922052169780) (lf 3959676957) (lf 3959676957)) (node (lf 16711622825) (lf 806222407751811080) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862815) (lf 8191201123528620867598) (lf 140202833862815) (lf 140202833862815)) (lf 141304358969537)) (node (node (lf 123708011454623) (lf 109961363914776) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228243487) (lf 103366105989156) (lf 4228243487) (lf 4228243487)) (node (lf 62129722662957) (lf 140747421515796) (lf 62129722662957) (lf 62129722662957)) (lf 3195173))) (node (node (node (lf 13355786375) (lf 3441009) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884109) (lf 136355548954736) (lf 130304812884109) (lf 130304812884109)) (node (lf 1477224663142137864) (lf 8190993954647226564616) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 8389566517) (lf 122057602613296) (lf 8389566517) (lf 8389566517))) (node (node (lf 117108525670547) (lf 954870333855924252) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568025198314593337380) (lf 9298023798844391161900) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 720652911562194956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606975676) (lf 9445795937305731367006) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 18143888187405) (lf 1135014321366990912) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064504365) (lf 98415686221836) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010329633) (lf 9530114062) (lf 70925010329633) (lf 70925010329633)) (lf 9482770506746634698944)) (node (node (lf 55528894308389) (lf 138548935098396) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738222010417) (lf 12013928496) (lf 35738222010417) (lf 35738222010417)) (node (lf 9298240007367613317292) (lf 107762877497376) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3211569)))) (node (node (node (node (lf 286727) (lf 3440961) (lf 286727) (lf 286727)) (node (lf 22542605918217) (lf 109962706092076) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197728433) (lf 13289021510) (lf 141300197728433) (lf 141300197728433)) (node (lf 70926084202577) (lf 8781713116566119088160) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 900812293645844612) (lf 3539325) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131404458745999) (lf 8855211860285916020764) (lf 131404458745999) (lf 131404458745999)) (node (lf 909393) (lf 792708306576998408) (lf 909393) (lf 909393)) (node (lf 2023655) (lf 8191246189211708604484) (lf 2023655) (lf 2023655))) (node (node (lf 10671546515) (lf 1080971124227833896) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 8412616123096857378880) (lf 1564851) (lf 1564851)) (node (lf 16711753881) (lf 8781541968785162420236) (lf 16711753881) (lf 16711753881)) (lf 9408965512754617893054)) (node (node (lf 6375612447) (lf 1080981571400237142) (lf 6375612447) (lf 6375612447)) (node (lf 139101174472891) (lf 1062947927880466446) (lf 139101174472891) (lf 139101174472891)) (node (lf 55531981545509) (lf 891794094777729044) (lf 55531981545509) (lf 55531981545509)) (lf 3195149))) (node (node (node (lf 1089541) (lf 3342673) (lf 1089541) (lf 1089541)) (node (lf 1342104577880981538) (lf 123157382692916) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1613893) (lf 135805524607056) (lf 1613893) (lf 1613893)) (node (lf 140753663541424) (lf 122052099571748) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 918828891447050372) (lf 14362894422) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11216124826914795126824) (lf 6862963506918730334248) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14295916691) (lf 9127460872) (lf 14295916691) (lf 14295916691)) (node (lf 17114833147) (lf 140750642741316) (lf 17114833147) (lf 17114833147))) (node (node (lf 10805780631) (lf 954870335063883822) (lf 10805780631) (lf 10805780631)) (node (lf 8120705081) (lf 9372026971011221946454) (lf 8120705081) (lf 8120705081)) (node (lf 191323345518620) (lf 720654011073822734) (lf 191323345518620) (lf 191323345518620)) (lf 70926889525313)) (node (node (lf 35736342732825) (lf 1117024662070427760) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298023808194401697948) (lf 1112496870838009888) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1108016365720846534) (lf 8707754996888236507156) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3195163))) (node (node (node (lf 13221666949) (lf 3391845) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 125357748158536) (lf 26941055082509) (lf 26941055082509)) (node (lf 127007083520135) (lf 6936606350433440595976) (lf 127007083520135) (lf 127007083520135)) (node (lf 2056371) (lf 8191237171017337569328) (lf 2056371) (lf 2056371))) (node (node (lf 945853788350218387) (lf 954870333587488792) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1080969475564880040) (lf 8265042157312772997160) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16443416725) (lf 8707502790911056789516) (lf 16443416725) (lf 16443416725)) (node (lf 8658067517) (lf 1062971565098647632) (lf 8658067517) (lf 8658067517))) (node (node (lf 155035032076306) (lf 900827140340645946) (lf 155035032076306) (lf 155035032076306)) (node (lf 516155) (lf 98415417786376) (lf 516155) (lf 516155)) (node (lf 140202699579551) (lf 882783597659455502) (lf 140202699579551) (lf 140202699579551)) (lf 141304224751857)) (node (node (lf 864779649745649816) (lf 92369446043676) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575599) (lf 16576544804) (lf 12953575599) (lf 12953575599)) (node (lf 1639378441600868396) (lf 1062937480237711392) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3375401))) (node (node (node (lf 13355901063) (lf 3424627) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877965025420) (lf 139654889193596) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 13490495625) (lf 7305577260705321746440) (lf 13490495625) (lf 13490495625)) (node (lf 16980582645) (lf 130853695766576) (lf 16980582645) (lf 16980582645))) (node (node (lf 117110136316053) (lf 1116999920441557020) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025301) (lf 8855401020266358947884) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430150809) (lf 846753699786424332) (lf 14430150809) (lf 14430150809)) (lf 2089087)) (node (node (lf 4093911069) (lf 1008916280780783688) (lf 4093911069) (lf 4093911069)) (node (lf 68723570860077) (lf 98415686582284) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010214945) (lf 8707863079980758712334) (lf 70925010214945) (lf 70925010214945)) (lf 3227907)) (node (node (lf 88255274414894044026257412) (lf 95668786282536) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35737953509409) (lf 891816092325429308) (lf 35737953509409) (lf 35737953509409)) (node (lf 69826572574767) (lf 8191246169420499304480) (lf 69826572574767) (lf 69826572574767)) (lf 3391797)))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1138821) (lf 1138821)) (node (lf 10920724719606218145828) (lf 125355869110316) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 141300197695649) (lf 1071965574978715718) (lf 141300197695649) (lf 141300197695649)) (node (lf 70926084186161) (lf 11811553316) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1155211) (lf 13087473688) (lf 1155211) (lf 1155211)) (node (lf 1071961176731410574) (lf 9297969746852769595420) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 581647) (lf 103363220307976) (lf 581647) (lf 581647)) (node (lf 13872528070710259515448) (lf 9445624786226239815748) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429642887) (lf 878304193461829676) (lf 14429642887) (lf 14429642887)) (node (lf 1564823) (lf 9371954901322555981888) (lf 1564823) (lf 1564823)) (node (lf 1117010369560772760) (lf 1071933684510752780) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70927023841377)) (node (node (lf 122606352326807) (lf 1035951072684589152) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557138605) (lf 882803943187972116) (lf 106115557138605) (lf 106115557138605)) (node (lf 134706081079493) (lf 1062930883167944724) (lf 134706081079493) (lf 134706081079493)) (lf 3326221))) (node (node (node (lf 4630585349) (lf 3178845) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 109963645616186) (lf 1417261) (lf 1417261)) (node (lf 1459221260487139332) (lf 1062971569863491678) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 111830139851395718072385586) (lf 140746078945316) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1215997190170861574) (lf 15302418532) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 106114751783085) (lf 8855211866882985787432) (lf 106114751783085) (lf 106114751783085)) (node (lf 8043744303020015894674) (lf 122054918258696) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114816747) (lf 1071965570347958342) (lf 17114816747) (lf 17114816747))) (node (node (lf 10805780629) (lf 1080971124630487086) (lf 10805780629) (lf 10805780629)) (node (lf 12953526453) (lf 9298276029010826690656) (lf 12953526453) (lf 12953526453)) (node (lf 53332690001951) (lf 891790796242845710) (lf 53332690001951) (lf 53332690001951)) (lf 70926620958785)) (node (node (lf 10625612834976808796184) (lf 1144050657881211000) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1564735) (lf 87968916832288) (lf 1564735) (lf 1564735)) (node (lf 9076870067985174806694) (lf 1062930883168305172) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326235))) (node (node (node (lf 1543577607) (lf 3457383) (lf 1543577607) (lf 1543577607)) (node (lf 59926672416781) (lf 125359358771296) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486466154191170060422) (lf 8190984947447971807240) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224480056518695862450) (lf 8191246178216592326704) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 29139004497941) (lf 1116999920173121560) (lf 29139004497941) (lf 29139004497941)) (node (lf 417827) (lf 9298113868637915480104) (lf 417827) (lf 417827)) (node (lf 12618104422856248672278) (lf 7305577262904345001996) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304224768189) (lf 17180917840) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 4093911069) (lf 1144021520219095098) (lf 4093911069) (lf 4093911069)) (node (lf 1126004373065261234) (lf 1112497968739041288) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1144037465621446814) (lf 9445615749340171108366) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304224686273)) (node (node (lf 1008911880453079192) (lf 105563585773596) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325087) (lf 2023460) (lf 12819325087) (lf 12819325087)) (node (lf 132507057823917) (lf 96767761055776) (lf 132507057823917) (lf 132507057823917)) (lf 3195179))) (node (node (node (lf 40134925950983) (lf 3252619) (lf 40134925950983) (lf 40134925950983)) (node (lf 3288719375) (lf 8412616101106624823320) (lf 3288719375) (lf 3288719375)) (node (lf 1925325) (lf 6936696422425988169736) (lf 1925325) (lf 1925325)) (node (lf 16980549861) (lf 8191246184813662093372) (lf 16980549861) (lf 16980549861))) (node (node (lf 7822230220957885309074) (lf 900827138461597726) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1098979476296319124) (lf 9150666019036560490540) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711868617) (lf 1062926485121433612) (lf 16711868617) (lf 16711868617)) (lf 115457138711701987074490430)) (node (node (lf 88521223348365) (lf 1117002671837872200) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311925) (lf 806225706689396750) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345490593) (lf 130851414065166) (lf 141302345490593) (lf 141302345490593)) (lf 3318163)) (node (node (lf 6912548903) (lf 109962437656616) (lf 6912548903) (lf 6912548903)) (node (lf 96718788228421268288241696) (lf 891820490371940420) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132507192058031) (lf 999887084515360800) (lf 132507192058031) (lf 132507192058031)) (lf 3359031)))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1138823) (lf 1138823)) (node (lf 828759099802173576) (lf 139649520484396) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 9445602264933595545760) (lf 122057803939920) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13577380161132323242032) (lf 1062952873400696868) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 147337511018500) (lf 13087604776) (lf 147337511018500) (lf 147337511018500)) (node (lf 26941189365801) (lf 9298239962830412316700) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510223433) (lf 8781532959386884407304) (lf 6510223433) (lf 6510223433)) (node (lf 17249018101) (lf 1071964470836330564) (lf 17249018101) (lf 17249018101))) (node (node (lf 10330320810210796666888) (lf 1008913530458210348) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9076653869361316282518) (lf 9298276011418640646208) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846151899) (lf 129751768203276) (lf 16846151899) (lf 16846151899)) (lf 70927023808577)) (node (node (lf 122606218043535) (lf 1144037463741677664) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472877) (lf 12013699092) (lf 139101174472877) (lf 139101174472877)) (node (lf 134155788370116) (lf 96766955749396) (lf 134155788370116) (lf 134155788370116)) (lf 3227925))) (node (node (node (lf 2483200005) (lf 3293533) (lf 2483200005) (lf 2483200005)) (node (lf 7315267629) (lf 138550948364346) (lf 7315267629) (lf 7315267629)) (node (lf 7822338331541218279556) (lf 15838666860) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2007251) (lf 15972810788) (lf 2007251) (lf 2007251))) (node (node (lf 95668115988618) (lf 16913031292) (lf 95668115988618) (lf 95668115988618)) (node (lf 132504104607919) (lf 8264952085320225423400) (lf 132504104607919) (lf 132504104607919)) (node (lf 7852433477) (lf 129751499767816) (lf 7852433477) (lf 7852433477)) (node (lf 16846119099) (lf 8781650087062056714310) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805780617) (lf 954870335466537012) (lf 10805780617) (lf 10805780617)) (node (lf 12953526441) (lf 9298276037806919712880) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862875) (lf 792711605111881742) (lf 140202833862875) (lf 140202833862875)) (lf 141304359002337)) (node (node (lf 88521357631641) (lf 94568200896536) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523358271) (lf 16577200160) (lf 8523358271) (lf 8523358271)) (node (lf 16040943843) (lf 8707863083279293595668) (lf 16040943843) (lf 16040943843)) (lf 3178785))) (node (node (node (lf 4765048839) (lf 3260781) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723149) (lf 131956697071716) (lf 59927477723149) (lf 59927477723149)) (node (lf 40136939708425) (lf 5903597689503081414664) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121131093) (lf 999895880608383024) (lf 8121131093) (lf 8121131093))) (node (node (lf 83417800140907063963435012) (lf 878296495806578716) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466531) (lf 9298239969427482083368) (lf 1466531) (lf 1466531)) (node (lf 14430134471) (lf 720652908609404940) (lf 14430134471) (lf 14430134471)) (node (lf 141304224653501) (lf 129757271130206) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 237589) (lf 1008913531800387648) (lf 237589) (lf 237589)) (node (lf 1548349) (lf 16577003528) (lf 1548349) (lf 1548349)) (node (lf 8657838175) (lf 8707754993589701623822) (lf 8657838175) (lf 8657838175)) (lf 141303419248833)) (node (node (lf 811043) (lf 125354795368476) (lf 811043) (lf 811043)) (node (lf 17114325151) (lf 882803945067020336) (lf 17114325151) (lf 17114325151)) (node (lf 9298240007368016167084) (lf 103364830920736) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3326251))) (node (node (node (lf 9740205152082650513412) (lf 3449251) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7449468967) (lf 7822176177757792567324) (lf 7449468967) (lf 7449468967)) (node (lf 1925339) (lf 87970057289736) (lf 1925339) (lf 1925339)) (node (lf 16443547829) (lf 9445624781828193304636) (lf 16443547829) (lf 16443547829))) (node (node (lf 2080579607) (lf 1080971123556745246) (lf 2080579607) (lf 2080579607)) (node (lf 516135) (lf 8412616113201252728878) (lf 516135) (lf 516135)) (node (lf 16711950549) (lf 7305757406889440149516) (lf 16711950549) (lf 16711950549)) (lf 141304358887615)) (node (node (lf 846764701413179532) (lf 1008922877850550356) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 68723570810925) (lf 882803942785318926) (lf 68723570810925) (lf 68723570810925)) (node (lf 1594330349893869602) (lf 6936696429023057936404) (lf 1594330349893869602) (lf 1594330349893869602)) (lf 3383707)) (node (node (lf 11342766215) (lf 125355600674856) (lf 11342766215) (lf 11342766215)) (node (lf 106115691421857) (lf 13154803780) (lf 106115691421857) (lf 106115691421857)) (node (lf 1080995317913796782) (lf 1153009474127659040) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3522871))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 15503515783) (lf 98967589650476) (lf 15503515783) (lf 15503515783)) (node (lf 106115557171361) (lf 108863664291910) (lf 106115557171361) (lf 106115557171361)) (node (lf 70926084202605) (lf 129753110380576) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (node (lf 131404458762415) (lf 6862963500321660567580) (lf 131404458762415) (lf 131404458762415)) (node (lf 129756131000460) (lf 74772159692808) (lf 129756131000460) (lf 129756131000460)) (node (lf 974935) (lf 130854501072956) (lf 974935) (lf 974935))) (node (node (lf 10671562903) (lf 954870334661230632) (lf 10671562903) (lf 10671562903)) (node (lf 1515687) (lf 9298239976024551850036) (lf 1515687) (lf 1515687)) (node (lf 16711950537) (lf 891789697402585100) (lf 16711950537) (lf 16711950537)) (lf 9445881521099734106302)) (node (node (lf 846764701413179532) (lf 1144030866671910996) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 95509714830349899516968988) (lf 12013649934) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15772442787) (lf 8707583860102396117012) (lf 15772442787) (lf 15772442787)) (lf 3293449))) (node (node (node (lf 1597587) (lf 3211601) (lf 1597587) (lf 1597587)) (node (lf 101166882300040) (lf 102266661453876) (lf 101166882300040) (lf 101166882300040)) (node (lf 1630403) (lf 2023504) (lf 1630403) (lf 1630403)) (node (lf 141303419347121) (lf 1062958370958917668) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 112711552835717) (lf 13087801408) (lf 112711552835717) (lf 112711552835717)) (node (lf 62126769446957) (lf 8855193846986918133790) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167571) (lf 8781541966586139164680) (lf 5839167571) (lf 5839167571)) (node (lf 8523849851) (lf 9445732872617296904260) (lf 8523849851) (lf 8523849851))) (node (node (lf 88520954929301) (lf 1144021519279570988) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120639541) (lf 9372026963314640552008) (lf 8120639541) (lf 8120639541)) (node (lf 8389304349) (lf 81373390077966) (lf 8389304349) (lf 8389304349)) (lf 70926889590881)) (node (node (lf 35736342749209) (lf 1144039662764933220) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100905906333) (lf 98417028399136) (lf 139100905906333) (lf 139100905906333)) (node (lf 13208400242012120989734) (lf 891794095449096212) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3490073))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 7315365933) (lf 138551351017536) (lf 7315365933) (lf 7315365933)) (node (lf 56630687899719) (lf 17181892736) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023603) (lf 103365904662576) (lf 2023603) (lf 2023603))) (node (node (lf 679955) (lf 878300893584719896) (lf 679955) (lf 679955)) (node (lf 8855301943827497320616) (lf 8265006128515753967656) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 117112149942421) (lf 639588118269378572) (lf 117112149942421) (lf 117112149942421)) (node (lf 8658067573) (lf 9445795924111591833670) (lf 8658067573) (lf 8658067573))) (node (node (lf 155033153011730) (lf 1135014320561684532) (lf 155033153011730) (lf 155033153011730)) (node (lf 9150449853405299277976) (lf 1112467182413004808) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699612375) (lf 103363622961166) (lf 140202699612375) (lf 140202699612375)) (lf 141304358904033)) (node (node (lf 106113677893785) (lf 123155503644696) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341871) (lf 107764152565796) (lf 8523341871) (lf 8523341871)) (node (lf 68727060930605) (lf 8781713109969049321492) (lf 68727060930605) (lf 68727060930605)) (lf 3227941))) (node (node (node (lf 10134610055) (lf 3457393) (lf 10134610055) (lf 10134610055)) (node (lf 103365905588364) (lf 138554572243056) (lf 103365905588364) (lf 103365905588364)) (node (lf 13490512069) (lf 78074452492296) (lf 13490512069) (lf 13490512069)) (node (lf 7852564565) (lf 8707863098672456384560) (lf 7852564565) (lf 7852564565))) (node (node (lf 86321931657349) (lf 963877533110681628) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025198314593337364) (lf 8412616112101741101100) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101255893) (lf 87970325725196) (lf 15101255893) (lf 15101255893)) (node (lf 1153060609606910140) (lf 130857722298476) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 2214830101) (lf 1144021520621748288) (lf 2214830101) (lf 2214830101)) (node (lf 33539064504349) (lf 846775145632071692) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838161) (lf 1062927584633421838) (lf 8657838161) (lf 8657838161)) (lf 9482770504547611443392)) (node (node (lf 55528894341157) (lf 139648446742556) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738221944865) (lf 1062947930162167856) (lf 35738221944865) (lf 35738221944865)) (node (lf 1957999) (lf 8781532972581023940640) (lf 1957999) (lf 1957999)) (lf 3244337)))) (node (node (node (node (lf 286739) (lf 3473729) (lf 286739) (lf 286739)) (node (lf 26940786663433) (lf 116559775957036) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197728417) (lf 16577511494) (lf 141300197728417) (lf 141300197728417)) (node (lf 70926084202545) (lf 846773490995822628) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7379454317793297612932) (lf 3359103) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 855780697969049742) (lf 9150359765465805717532) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 663567) (lf 96766150443016) (lf 663567) (lf 663567)) (node (lf 2023639) (lf 108864805060676) (lf 2023639) (lf 2023639))) (node (node (lf 14429642899) (lf 1135014319756378152) (lf 14429642899) (lf 14429642899)) (node (lf 1466535) (lf 8855446067257749012544) (lf 1466535) (lf 1466535)) (node (lf 1117015867253227720) (lf 999876089399083020) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 2105473)) (node (node (lf 6375596047) (lf 1135024766928781398) (lf 6375596047) (lf 6375596047)) (node (lf 103916399599773) (lf 1071955127135223822) (lf 103916399599773) (lf 103916399599773)) (node (lf 59930162274341) (lf 81369229459476) (lf 59930162274341) (lf 59930162274341)) (lf 3244301))) (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 163830319906850) (lf 131953475846196) (lf 163830319906850) (lf 163830319906850)) (node (lf 55531042054213) (lf 135805658841168) (lf 55531042054213) (lf 55531042054213)) (node (lf 140753663525040) (lf 655396) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 918828892453707914) (lf 15033524320) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11216124835161333678124) (lf 7084324435803647606824) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14698602707) (lf 1062924286098538504) (lf 14698602707) (lf 14698602707)) (node (lf 16980599019) (lf 999907975236288582) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268893321) (lf 1008913530592428078) (lf 10268893321) (lf 10268893321)) (node (lf 3825541145) (lf 9150666047623862812768) (lf 3825541145) (lf 3825541145)) (node (lf 191323345420316) (lf 8191075022739054264334) (lf 191323345420316) (lf 191323345420316)) (lf 70926889394241)) (node (node (lf 53328528777241) (lf 1135039060579942512) (lf 53328528777241) (lf 53328528777241)) (node (lf 9298023808194401632412) (lf 891811143248035872) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1108016365720846502) (lf 8781541973183208931348) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3244315))) (node (node (node (lf 882786900221427845) (lf 3359079) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 59926672416805) (lf 131954818023496) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575462789314) (lf 7231754255613330292744) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1859795) (lf 107763951239216) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 1008913529116033048) (lf 1220629) (lf 1220629)) (node (lf 1080969475564863656) (lf 8412616109902717845544) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 134704470204565) (lf 8781289767206029213708) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389500989) (lf 1071978764487606352) (lf 8389500989) (lf 8389500989))) (node (node (lf 1286173) (lf 954870335869190202) (lf 1286173) (lf 1286173)) (node (lf 1007675) (lf 846775145363636232) (lf 1007675) (lf 1007675)) (node (lf 1144037465621479638) (lf 8191237152325639897102) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141304224751841)) (node (node (lf 1008894837821505688) (lf 94568469331996) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12953575583) (lf 417828) (lf 12953575583) (lf 12953575583)) (node (lf 1639378441399468076) (lf 7231916398394055458848) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3408169))) (node (node (node (lf 13356032135) (lf 3473779) (lf 13356032135) (lf 13356032135)) (node (lf 129754989961356) (lf 6346382606463792283672) (lf 129754989961356) (lf 129754989961356)) (node (lf 110514207752328) (lf 666607517010395144) (lf 110514207752328) (lf 110514207752328)) (node (lf 16712114405) (lf 140749300564016) (lf 16712114405) (lf 16712114405))) (node (node (lf 117110136348821) (lf 1144021518205829148) (lf 117110136348821) (lf 117110136348821)) (node (lf 846777897163571348) (lf 8412724198492798189612) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 15101255881) (lf 891789696731217932) (lf 15101255881) (lf 15101255881)) (lf 70927023726687)) (node (node (lf 1946329101) (lf 1026930679290298440) (lf 1946329101) (lf 1946329101)) (node (lf 68723570860061) (lf 12013633548) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450596896) (lf 8781650056275731136526) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3252619)) (node (node (lf 88255274414894044227608580) (lf 98967321215016) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 70922862469153) (lf 1112497972228702268) (lf 70922862469153) (lf 70922862469153)) (node (lf 69826438291503) (lf 108862389141536) (lf 69826438291503) (lf 69826438291503)) (lf 3424565)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218145800) (lf 131952938975276) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 141300197630113) (lf 1112519963132674118) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129722499121) (lf 1062946276330831908) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1171595) (lf 10470121500) (lf 1171595) (lf 1171595)) (node (lf 8781505959783715618958) (lf 9297996768450533867548) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 909407) (lf 8781496930589865377800) (lf 909407) (lf 909407)) (node (lf 13872528070710259515448) (lf 999906875724660804) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7895918115861830975622) (lf 900827139401121836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023615) (lf 9150666030031676768320) (lf 2023615) (lf 2023615)) (node (lf 1117015867253129368) (lf 1152998479011381260) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 70927023841345)) (node (node (lf 105014166282383) (lf 1080987068958376032) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557138589) (lf 891811142442729492) (lf 106115557138589) (lf 106115557138589)) (node (lf 1099008066820260036) (lf 1071938082556903444) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3211535))) (node (node (node (lf 1409392645) (lf 3195229) (lf 1409392645) (lf 1409392645)) (node (lf 3288703013) (lf 123157785346106) (lf 3288703013) (lf 3288703013)) (node (lf 117111747322053) (lf 1112518865231642718) (lf 117111747322053) (lf 117111747322053)) (node (lf 2023669) (lf 14898937892) (lf 2023669) (lf 2023669))) (node (node (lf 96217938911367) (lf 15436636262) (lf 96217938911367) (lf 96217938911367)) (node (lf 132503030849709) (lf 9297933724652820332584) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 8707863076682223829000) (lf 1744981) (lf 1744981)) (node (lf 17114816731) (lf 1153030364848586822) (lf 17114816731) (lf 17114816731))) (node (node (lf 101715094446217) (lf 878304193998700596) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622761) (lf 9372063005305799114848) (lf 12416622761) (lf 12416622761)) (node (lf 6510338079) (lf 9529753614) (lf 6510338079) (lf 6510338079)) (lf 70926084087873)) (node (node (lf 10625756950164884652056) (lf 1144052856904466556) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592315) (lf 135800424103968) (lf 4362592315) (lf 4362592315)) (node (lf 16040960235) (lf 1071938082557263892) (lf 16040960235) (lf 16040960235)) (lf 3359007))) (node (node (node (lf 2617319431) (lf 3178861) (lf 2617319431) (lf 2617319431)) (node (lf 33538124849165) (lf 131956428636256) (lf 33538124849165) (lf 33538124849165)) (node (lf 1035945575395639430) (lf 76974940848136) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2007157) (lf 108863462883376) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 1135014318682636312) (lf 46731190542357) (lf 46731190542357)) (node (lf 417811) (lf 8855446054063609479208) (lf 417811) (lf 417811)) (node (lf 12618104419007622332438) (lf 666609716033650700) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139105067180221) (lf 1071986461069115472) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270365) (lf 900827140743299136) (lf 270365) (lf 270365)) (node (lf 1126004373065261234) (lf 98415418146824) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1144036915530088606) (lf 891790796914212878) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 141304224555201)) (node (node (lf 1008911880453062808) (lf 109961632350236) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 17114325179) (lf 129754385448996) (lf 17114325179) (lf 17114325179)) (node (lf 139104396091565) (lf 8707655924293503942688) (lf 139104396091565) (lf 139104396091565)) (lf 3244331))) (node (node (node (lf 40134926082057) (lf 3375481) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449485359) (lf 9298239960631389061144) (lf 7449485359) (lf 7449485359)) (node (lf 1679499) (lf 7305631303900850290696) (lf 1679499) (lf 1679499)) (node (lf 16980549845) (lf 108864268189756) (lf 16980549845) (lf 16980549845))) (node (node (lf 7822230218758660702340) (lf 954870333990141982) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098981675319574676) (lf 9298239971626505338924) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14430052505) (lf 792710505600253964) (lf 14430052505) (lf 14430052505)) (lf 141304358985967)) (node (node (lf 103914654638229) (lf 1135017070347386952) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311917) (lf 806232303759261710) (lf 68723839311917) (lf 68723839311917)) (node (lf 17248821409) (lf 140747018862606) (lf 17248821409) (lf 17248821409)) (lf 3416479)) (node (node (lf 6912598055) (lf 116559507521576) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228421268288176160) (lf 107764152664132) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 140203907735727) (lf 10738073632) (lf 140203907735727) (lf 140203907735727)) (lf 3408183)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 101166882300070) (lf 98967723868206) (lf 101166882300070) (lf 101166882300070)) (node (lf 9445602264933595480224) (lf 135804584968272) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13577312605488510795824) (lf 107757508788260) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 147337511141389) (lf 13087637548) (lf 147337511141389) (lf 147337511141389)) (node (lf 35737416622121) (lf 9372026939125384740892) (lf 35737416622121) (lf 35737416622121)) (node (lf 7583965257) (lf 891787498379329544) (lf 7583965257) (lf 7583965257)) (node (lf 16712114361) (lf 1153029265336959044) (lf 16712114361) (lf 16712114361))) (node (node (lf 10330428900450345598996) (lf 1026927928967725100) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515577) (lf 9372062987713613070400) (lf 1515577) (lf 1515577)) (node (lf 137453853434066) (lf 130851279847436) (lf 137453853434066) (lf 137453853434066)) (lf 70927023743073)) (node (node (lf 122608365592719) (lf 1035953271707844708) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472861) (lf 1062947928283119636) (lf 139101174472861) (lf 139101174472861)) (node (lf 1099008066820260036) (lf 7305757411287486660628) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3277077))) (node (node (node (lf 4630683653) (lf 3342685) (lf 4630683653) (lf 4630683653)) (node (lf 4094009381) (lf 109964048269376) (lf 4094009381) (lf 4094009381)) (node (lf 8412634141899923931268) (lf 16577822828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2007219) (lf 17180917796) (lf 2007219) (lf 2007219))) (node (node (lf 783713206178758790) (lf 17047249022) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751766697) (lf 8855247895680004816936) (lf 106114751766697) (lf 106114751766697)) (node (lf 5704818709) (lf 130851011411976) (lf 5704818709) (lf 5704818709)) (node (lf 9372081034554964132026) (lf 129755660517446) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12416458905) (lf 1008913530995081268) (lf 12416458905) (lf 12416458905)) (node (lf 12953526425) (lf 9372063014101892137072) (lf 12953526425) (lf 12953526425)) (node (lf 123710025195679) (lf 8191147080333092323342) (lf 123710025195679) (lf 123710025195679)) (lf 141304359002305)) (node (node (lf 106113677910173) (lf 95667712540696) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228341807) (lf 1062947929088426016) (lf 4228341807) (lf 4228341807)) (node (lf 16846282987) (lf 8781650059574266019860) (lf 16846282987) (lf 16846282987)) (lf 3211553))) (node (node (node (lf 9597689991) (lf 3309933) (lf 9597689991) (lf 9597689991)) (node (lf 103915728511117) (lf 138553766936676) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120453641) (lf 639585916293333000) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121131061) (lf 11811815472) (lf 8121131061) (lf 8121131061))) (node (node (lf 83418980732527781374738436) (lf 878297595318222876) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466515) (lf 9372026945722454507560) (lf 1466515) (lf 1466515)) (node (lf 14967038151) (lf 6493974566855176880140) (lf 14967038151) (lf 14967038151)) (node (lf 139104664527037) (lf 130856782774366) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 4093878285) (lf 1026927930309902400) (lf 4093878285) (lf 4093878285)) (node (lf 35738222026805) (lf 1062947927477813256) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510338081) (lf 8781541969884674048014) (lf 6510338081) (lf 6510338081)) (lf 9482770506747171700960)) (node (node (lf 124256760676515) (lf 126454307012636) (lf 124256760676515) (lf 124256760676515)) (node (lf 1581121) (lf 891811144321777712) (lf 1581121) (lf 1581121)) (node (lf 8855504637150434525356) (lf 8781496943784004911136) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3440943))) (node (node (node (lf 9740205152083657170950) (lf 3473785) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 91277957943850287122137102) (lf 8264898035527627112476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1053962173263921290) (lf 8707583853505326350344) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 16443416757) (lf 12617121852) (lf 16443416757) (lf 16443416757))) (node (node (lf 5838675991) (lf 1144021518340046878) (lf 5838675991) (lf 5838675991)) (node (lf 516119) (lf 8855446057362144362542) (lf 516119) (lf 516119)) (node (lf 15101239449) (lf 103363488743436) (lf 15101239449) (lf 15101239449)) (lf 141304358756543)) (node (node (lf 87971467526284) (lf 1026937276360065108) (lf 87971467526284) (lf 87971467526284)) (node (lf 68723570810909) (lf 891811142040076302) (lf 68723570810909) (lf 68723570810909)) (node (lf 15504023779) (lf 7231844334202947633172) (lf 15504023779) (lf 15504023779)) (lf 3178761)) (node (node (lf 15503532199) (lf 131952670539816) (lf 15503532199) (lf 15503532199)) (node (lf 106115691323553) (lf 16577495108) (lf 106115691323553) (lf 106115691323553)) (node (lf 1144046262788374702) (lf 122056528871456) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3178813))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 286725) (lf 286725)) (node (lf 8486285992611741450374) (lf 102266124582956) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197728441) (lf 135802974240838) (lf 141300197728441) (lf 141300197728441)) (node (lf 62129856946257) (lf 130852622024736) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 756688309476966532) (lf 3375485) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131403519221903) (lf 7084324429206577840156) (lf 131403519221903) (lf 131403519221903)) (node (lf 663623) (lf 9127100424) (lf 663623) (lf 663623)) (node (lf 2040055) (lf 140750105870396) (lf 2040055) (lf 2040055))) (node (node (lf 10268893319) (lf 1008913530189774888) (lf 10268893319) (lf 10268893319)) (node (lf 1515671) (lf 9298167921729048674362) (lf 1515671) (lf 1515671)) (node (lf 15101141145) (lf 8191246158425383026700) (lf 15101141145) (lf 15101141145)) (lf 9445881521099733975230)) (node (node (lf 1302559) (lf 1008923977362178134) (lf 1302559) (lf 1302559)) (node (lf 106115557187765) (lf 9530433550) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876069) (lf 8781370836397368541204) (lf 1876069) (lf 1876069)) (lf 3326217))) (node (node (node (lf 1597603) (lf 3244369) (lf 1597603) (lf 1597603)) (node (lf 3959808045) (lf 105565196386356) (lf 3959808045) (lf 3959808045)) (node (lf 1728707) (lf 129754385449040) (lf 1728707) (lf 1728707)) (node (lf 140753663541484) (lf 1071965570347876388) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 774704907278172292) (lf 13423370312) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 62126769446953) (lf 6420241643651337650206) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430150867) (lf 9445624753240890982408) (lf 14430150867) (lf 14430150867)) (node (lf 8389615675) (lf 129755526299716) (lf 8389615675) (lf 8389615675))) (node (node (lf 84122774184073) (lf 878300895061114926) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543145) (lf 9298185950421209350228) (lf 4362543145) (lf 4362543145)) (node (lf 191323345518676) (lf 9445399576558056931342) (lf 191323345518676) (lf 191323345518676)) (lf 70926889590849)) (node (node (lf 53328528793625) (lf 1080990367493259366) (lf 53328528793625) (lf 53328528793625)) (node (lf 7084401006900703232156) (lf 1112485875721568288) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407143526599) (lf 8191246162823429537812) (lf 131407143526599) (lf 131407143526599)) (lf 3522841))) (node (node (node (lf 10000375941) (lf 3539297) (lf 10000375941) (lf 10000375941)) (node (lf 7315234829) (lf 116561655005256) (lf 7315234829) (lf 7315234829)) (node (lf 12027736550504451858438) (lf 5239505895649074839560) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 2056419) (lf 8707709976285125509168) (lf 2056419) (lf 2056419))) (node (node (lf 10134659219) (lf 878307490654584856) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328744) (lf 8855301938875533361192) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16443416773) (lf 8190993956846249820172) (lf 16443416773) (lf 16443416773)) (node (lf 8658067565) (lf 9445804931310846591046) (lf 8658067565) (lf 8658067565))) (node (node (lf 155035032076316) (lf 1144021519816441908) (lf 155035032076316) (lf 155035032076316)) (node (lf 1531963) (lf 806225706286743560) (lf 1531963) (lf 1531963)) (node (lf 122610245099679) (lf 8781496933888400261134) (lf 122610245099679) (lf 122610245099679)) (lf 141304358904001)) (node (node (lf 123708011454621) (lf 131951596797976) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523341855) (lf 108863664209956) (lf 8523341855) (lf 8523341855)) (node (lf 68726792429613) (lf 87966299226144) (lf 68726792429613) (lf 68726792429613)) (lf 3309861))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (node (lf 129754989985965) (lf 139654083887216) (lf 129754989985965) (lf 129754989985965)) (node (lf 110514274869385) (lf 8781289765007005958152) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564533) (lf 8781650074967428808752) (lf 7852564533) (lf 7852564533))) (node (node (lf 99516339658901) (lf 1008913529384468508) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568007182266614972436) (lf 8855337969871575646252) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430150857) (lf 8707583855704349605900) (lf 14430150857) (lf 14430150857)) (node (lf 1139548161054703804) (lf 140753327095916) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 33537319477261) (lf 954873085252239432) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860085) (lf 882803942651101196) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510223393) (lf 1071934784022380558) (lf 6510223393) (lf 6510223393)) (lf 9482761497348356702400)) (node (node (lf 88253503491431971867082756) (lf 92369580261406) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 70922862567473) (lf 1112518862144634928) (lf 70922862567473) (lf 70922862567473)) (node (lf 69826572574823) (lf 9445615759235775758368) (lf 69826572574823) (lf 69826572574823)) (lf 3309873)))) (node (node (node (node (lf 1161947396767268868) (lf 3522881) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 26940786647049) (lf 117659287601196) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115288670369) (lf 1062958375723958342) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129856716849) (lf 891809487940616228) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 900812294652502150) (lf 3383707) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1071961176731410598) (lf 9297933718055750565916) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 778311) (lf 7231970428395444469768) (lf 778311) (lf 778311)) (node (lf 2039929) (lf 8707755023276515573828) (lf 2039929) (lf 2039929))) (node (node (lf 10671546503) (lf 878297596391964716) (lf 10671546503) (lf 10671546503)) (node (lf 1466519) (lf 9150593972437638709312) (lf 1466519) (lf 1466519)) (node (lf 1008923978503880856) (lf 9395896332) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 70927023841401)) (node (node (lf 86441664369572614550765582) (lf 1144031966183538774) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 139100906021037) (lf 806232304161914900) (lf 139100906021037) (lf 139100906021037)) (node (lf 13134604257418382426148) (lf 999880487445233684) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3260685))) (node (node (node (lf 1409359877) (lf 3490135) (lf 1409359877) (lf 1409359877)) (node (lf 163831125229612) (lf 138550545711156) (lf 163831125229612) (lf 163831125229612)) (node (lf 1459212463588810756) (lf 14899634270) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 958547) (lf 129749620490276) (lf 958547) (lf 958547))) (node (node (lf 7527046286980775231620) (lf 15033983072) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11216124835161333661736) (lf 7379472340983537303592) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14430134419) (lf 1071931485487497224) (lf 14430134419) (lf 14430134419)) (node (lf 16980599003) (lf 13288210502) (lf 16980599003) (lf 16980599003))) (node (node (lf 88520954912905) (lf 1026927929101942830) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120639529) (lf 9298240000213807661152) (lf 8120639529) (lf 8120639529)) (node (lf 1826911) (lf 87970459942926) (lf 1826911) (lf 1826911)) (lf 70926621089889)) (node (node (lf 53330676293661) (lf 1144046259834699888) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298010295745849426076) (lf 87966299349024) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1108012517094375590) (lf 999880487445594132) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3277083))) (node (node (node (lf 1105927) (lf 3408231) (lf 1105927) (lf 1105927)) (node (lf 33538393350157) (lf 139651399532616) (lf 33538393350157) (lf 33538393350157)) (node (lf 963880284776317062) (lf 7305541231908302716936) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1859763) (lf 8707746005082144538672) (lf 1859763) (lf 1859763))) (node (node (lf 29138736029715) (lf 1026927927625547800) (lf 29138736029715) (lf 29138736029715)) (node (lf 434227) (lf 8855337967672552390696) (lf 434227) (lf 434227)) (node (lf 1098995421161226388) (lf 5903624713299868942348) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 114852675792889672658419772) (lf 15838576720) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2214830101) (lf 1026927929907249210) (lf 2214830101) (lf 2214830101)) (node (lf 138001528627387) (lf 882803942382665736) (lf 138001528627387) (lf 138001528627387)) (node (lf 1008928926708973726) (lf 107761669537806) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 141304224751809)) (node (node (lf 8265006124671624773784) (lf 98966515908636) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114341567) (lf 1466404) (lf 17114341567) (lf 17114341567)) (node (lf 13429788193594314358828) (lf 7305703374689027883040) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3457321))) (node (node (node (lf 1122313) (lf 3506547) (lf 1122313) (lf 1122313)) (node (lf 1062952877965025420) (lf 6346436649659320827928) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1679555) (lf 81372987424776) (lf 1679555) (lf 1679555)) (node (lf 16712114389) (lf 9445795912016963928112) (lf 16712114389) (lf 16712114389))) (node (node (lf 6641530511650192507012) (lf 878296495940796446) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098981675520925874) (lf 8855446056262632734764) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711950551) (lf 76971182948364) (lf 16711950551) (lf 16711950551)) (lf 115457138711704186634747966)) (node (node (lf 4093878293) (lf 1035937878545055816) (lf 4093878293) (lf 4093878293)) (node (lf 35738221977645) (lf 16577036300) (lf 35738221977645) (lf 35738221977645)) (node (lf 17248821471) (lf 9445732842930482954254) (lf 17248821471) (lf 17248821471)) (lf 3260675)) (node (node (lf 1368103) (lf 102265856147496) (lf 1368103) (lf 1368103)) (node (lf 96716463925156082222497824) (lf 12617932860) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 132507192090799) (lf 8707755003485306273824) (lf 132507192090799) (lf 132507192090799)) (lf 3473717)))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (node (lf 97318121824393) (lf 136350985551916) (lf 97318121824393) (lf 97318121824393)) (node (lf 7121298999747529801888) (lf 1153030368271532102) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 70926083956785) (lf 891816085010481188) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1155085) (lf 13087506460) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 8265006121918684200988) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778255) (lf 7305793433487435923464) (lf 778255) (lf 778255)) (node (lf 1693419988264583224) (lf 13153992772) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1253401) (lf 954870334929666092) (lf 1253401) (lf 1253401)) (node (lf 1368215) (lf 9298239982621621616704) (lf 1368215) (lf 1368215)) (node (lf 1117015867118911640) (lf 122055186694156) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 70927023808625)) (node (node (lf 122606352326799) (lf 1117015865977405536) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472885) (lf 98416223453204) (lf 139101174472885) (lf 139101174472885)) (node (lf 134156258156770) (lf 792714903646765076) (lf 134156258156770) (lf 134156258156770)) (lf 3178773))) (node (node (node (lf 2483134469) (lf 3244381) (lf 2483134469) (lf 2483134469)) (node (lf 4094042157) (lf 125356808634426) (lf 4094042157) (lf 4094042157)) (node (lf 117111747289221) (lf 1071978769118249054) (lf 117111747289221) (lf 117111747289221)) (node (lf 2056437) (lf 1071978764487606308) (lf 2056437) (lf 2056437))) (node (node (lf 86871016292486) (lf 16107724912) (lf 86871016292486) (lf 86871016292486)) (node (lf 106114751783081) (lf 9371720700947792756776) (lf 106114751783081) (lf 106114751783081)) (node (lf 5704933445) (lf 8781650052977196253192) (lf 5704933445) (lf 5704933445)) (node (lf 17114816699) (lf 122059079008326) (lf 17114816699) (lf 17114816699))) (node (node (lf 10268876937) (lf 878307492533633076) (lf 10268876937) (lf 10268876937)) (node (lf 12416622745) (lf 9372081019704308629600) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701855) (lf 1071934784022020110) (lf 69825498701855) (lf 69825498701855)) (lf 141304359002361)) (node (node (lf 10625756967207516225564) (lf 85772107743256) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362592303) (lf 1112511164489383968) (lf 4362592303) (lf 4362592303)) (node (lf 15906726115) (lf 1153002877057892372) (lf 15906726115) (lf 15906726115)) (lf 3440927))) (node (node (node (lf 4764803079) (lf 3195245) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723173) (lf 138553498501216) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646665) (lf 8707493781512778776584) (lf 1646665) (lf 1646665)) (node (lf 8389599349) (lf 8707755012281399296048) (lf 8389599349) (lf 8389599349))) (node (node (lf 46732801155093) (lf 1144021517937393688) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482931) (lf 9298167911833444024360) (lf 1482931) (lf 1482931)) (node (lf 12618104422856248573974) (lf 81373255860236) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141304224719085) (lf 1153051255569743952) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1946329101) (lf 954870336271843392) (lf 1946329101) (lf 1946329101)) (node (lf 137451571470514) (lf 135798813491208) (lf 137451571470514) (lf 137451571470514)) (node (lf 1843297) (lf 8191246159524894654478) (lf 1843297) (lf 1843297)) (lf 141303956250849)) (node (node (lf 303139) (lf 116558702215196) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 130853897093156) (lf 12819226783) (lf 12819226783)) (node (lf 139104127590573) (lf 7231970441589584003104) (lf 139104127590573) (lf 139104127590573)) (lf 3260715))) (node (node (node (lf 9740061028098481635332) (lf 3408249) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61026184060943) (lf 9372026936926361485336) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794243) (lf 720650712538939400) (lf 1794243) (lf 1794243)) (node (lf 16980549813) (lf 8707755018878469062716) (lf 16980549813) (lf 16980549813))) (node (node (lf 7822230220957683957892) (lf 1008913529518686238) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516153) (lf 9372026947921477763116) (lf 516153) (lf 516153)) (node (lf 16711868569) (lf 96766418878476) (lf 16711868569) (lf 16711868569)) (lf 141304358985951)) (node (node (lf 103914654638221) (lf 1144024269602144328) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311901) (lf 98415820439566) (lf 68723839311901) (lf 68723839311901)) (node (lf 140752589668512) (lf 9445804900524521013262) (lf 140752589668512) (lf 140752589668512)) (lf 3514795)) (node (node (lf 11342766243) (lf 117659019165736) (lf 11342766243) (lf 11342766243)) (node (lf 96718788228421268019740704) (lf 135802840023108) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 140203773452463) (lf 1062937480238071840) (lf 140203773452463) (lf 140203773452463)) (lf 3424567)))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 96768366002312) (lf 105564793733166) (lf 96768366002312) (lf 96768366002312)) (node (lf 9445602264933327044768) (lf 655411) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141303419363565) (lf 13153894436) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1206988891270258692) (lf 13087653934) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 62125695688745) (lf 9372062967922403770396) (lf 62125695688745) (lf 62125695688745)) (node (lf 7584096337) (lf 8191246156226359771144) (lf 7584096337) (lf 7584096337)) (node (lf 17249018041) (lf 122058944790596) (lf 17249018041) (lf 17249018041))) (node (node (lf 10330428896601853558792) (lf 1035935128222482476) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543157) (lf 9372081002112122585152) (lf 4362543157) (lf 4362543157)) (node (lf 8389402709) (lf 140746884644876) (lf 8389402709) (lf 8389402709)) (lf 70927023743041)) (node (node (lf 855771900802154638) (lf 1080989267981631588) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 103915996946589) (lf 1112518860265586708) (lf 103915996946589) (lf 103915996946589)) (node (lf 134156258156740) (lf 103364025614356) (lf 134156258156740) (lf 134156258156740)) (lf 3326229))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 3020201997) (lf 125357211287616) (lf 3020201997) (lf 3020201997)) (node (lf 8412670170696942895236) (lf 15973376110) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056439) (lf 1071986461069115428) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 878287699444989976) (lf 1204243) (lf 1204243)) (node (lf 132503030833321) (lf 7084387486198430908456) (lf 132503030833321) (lf 132503030833321)) (node (lf 64327135043605) (lf 140746616209416) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072701) (lf 130855172161606) (lf 2072701) (lf 2072701))) (node (node (lf 12416393353) (lf 1026927929504596020) (lf 12416393353) (lf 12416393353)) (node (lf 16711688377) (lf 9372081028500401651824) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862871) (lf 96766553096206) (lf 140202833862871) (lf 140202833862871)) (lf 141304358969585)) (node (node (lf 123705863954589) (lf 102264782405656) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228341791) (lf 1112518861070893088) (lf 4228341791) (lf 4228341791)) (node (lf 1941613) (lf 129752305074196) (lf 1941613) (lf 1941613)) (lf 3277089))) (node (node (node (lf 10134560903) (lf 3342701) (lf 10134560903) (lf 10134560903)) (node (lf 130304812916909) (lf 131956831289446) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120437257) (lf 6936615357632695353352) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389566565) (lf 1062946276331094064) (lf 8389566565) (lf 8389566565))) (node (node (lf 83418980840616371454885892) (lf 878300893853155356) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1482805) (lf 7379481350381815316524) (lf 1482805) (lf 1482805)) (node (lf 14967038103) (lf 6936696424625011425292) (lf 14967038103) (lf 14967038103)) (node (lf 1153060609606975724) (lf 140752387571806) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 237581) (lf 1080971125838446656) (lf 237581) (lf 237581)) (node (lf 35738222026797) (lf 1071955126732570632) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010329681) (lf 9445624756539425865742) (lf 70925010329681) (lf 70925010329681)) (lf 9482770506747171700928)) (node (node (lf 29140078370853) (lf 131951865233436) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738356260913) (lf 98418102501424) (lf 35738356260913) (lf 35738356260913)) (node (lf 9298240007368015970476) (lf 7305793446681575456800) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3457327))) (node (node (node (lf 9740205152083657170948) (lf 3506553) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 97318524477583) (lf 8855193845887406506012) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906480325) (lf 8781370829800298774536) (lf 15906480325) (lf 15906480325)) (node (lf 991351) (lf 122058407919676) (lf 991351) (lf 991351))) (node (node (lf 2080563219) (lf 878296496611885096) (lf 2080563219) (lf 2080563219)) (node (lf 93696104730989123072213014) (lf 8855274923874838855732) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711852233) (lf 8707709956493916209164) (lf 16711852233) (lf 16711852233)) (lf 140204578824415)) (node (node (lf 103364831715476) (lf 1035944475614822484) (lf 103364831715476) (lf 103364831715476)) (node (lf 68723570745373) (lf 1112497969141694478) (lf 68723570745373) (lf 68723570745373)) (node (lf 15772459235) (lf 7305631310497920057364) (lf 15772459235) (lf 15772459235)) (lf 3211529)) (node (node (lf 11745419427) (lf 136350717116456) (lf 11745419427) (lf 11745419427)) (node (lf 141300197744817) (lf 1062957276212330564) (lf 141300197744817) (lf 141300197744817)) (node (lf 1144046262788341934) (lf 8707863089876363362336) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3277117))))) (node (node (node (node (node (lf 155655) (lf 3408193) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 105564659515436) (lf 1384489) (lf 1384489)) (node (lf 106115557105825) (lf 999907980940656710) (lf 106115557105825) (lf 106115557105825)) (node (lf 62129856946225) (lf 140748226822176) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 900803497552822404) (lf 3416479) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403384938639) (lf 8264916049926136627228) (lf 131403384938639) (lf 131403384938639)) (node (lf 778321) (lf 1152996279987765256) (lf 778321) (lf 778321)) (node (lf 2089207) (lf 891820483728162884) (lf 2089207) (lf 2089207))) (node (node (lf 14429659287) (lf 1026927928699289640) (lf 14429659287) (lf 14429659287)) (node (lf 2023609) (lf 9298239979323086733370) (lf 2023609) (lf 2023609)) (node (lf 16711950489) (lf 108861046964236) (lf 16711950489) (lf 16711950489)) (lf 9445881518900173848766)) (node (node (lf 2214846479) (lf 1026938375871692886) (lf 2214846479) (lf 2214846479)) (node (lf 106115557187741) (lf 16577052686) (lf 106115557187741) (lf 106115557187741)) (node (lf 59930162520133) (lf 846758097832935444) (lf 59930162520133) (lf 59930162520133)) (lf 3178765))) (node (node (node (lf 7158066364012550996100) (lf 3293521) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959808035) (lf 109963242962996) (lf 3959808035) (lf 3959808035)) (node (lf 1859779) (lf 129750358917200) (lf 1859779) (lf 1859779)) (node (lf 132507124990128) (lf 1153030364848504868) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 918820095354028164) (lf 14228676692) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11215908654132681343016) (lf 6641602578033813061672) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698586323) (lf 999873890375827464) (lf 14698586323) (lf 14698586323)) (node (lf 8523833403) (lf 130855037943876) (lf 8523833403) (lf 8523833403))) (node (node (lf 10268893333) (lf 900827139535339566) (lf 10268893333) (lf 10268893333)) (node (lf 4362543129) (lf 8855446079352376918102) (lf 4362543129) (lf 4362543129)) (node (lf 191321466372124) (lf 7305631307199385174030) (lf 191321466372124) (lf 191321466372124)) (lf 70926889525345)) (node (node (lf 53330676293663) (lf 1135033563021803622) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808194401697964) (lf 882803943993278496) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131407143297191) (lf 108861583835156) (lf 131407143297191) (lf 131407143297191)) (lf 3162395))) (node (node (node (lf 13221601413) (lf 3309923) (lf 13221601413) (lf 13221601413)) (node (lf 33538393350181) (lf 123158724870216) (lf 33538393350181) (lf 33538393350181)) (node (lf 127008023060679) (lf 5903588682303826657288) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056403) (lf 882802289357127728) (lf 2056403) (lf 2056403))) (node (node (lf 14161191059) (lf 900827138058944536) (lf 14161191059) (lf 14161191059)) (node (lf 1080969475564880044) (lf 9298023796645367906344) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14295802005) (lf 78074720927756) (lf 14295802005) (lf 14295802005)) (node (lf 70926889492541) (lf 14898937936) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 155035032059922) (lf 878307492936286266) (lf 155035032059922) (lf 155035032059922)) (node (lf 499771) (lf 806232303356608520) (lf 499771) (lf 499771)) (node (lf 140202699612319) (lf 7305793436785970806798) (lf 140202699612319) (lf 140202699612319)) (lf 141304358772929)) (node (node (lf 123708011454617) (lf 86871887822876) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575611) (lf 12013142052) (lf 12953575611) (lf 12953575611)) (node (lf 1639371844329701420) (lf 10737713184) (lf 1639371844329701420) (lf 1639371844329701420)) (lf 3326245))) (node (node (node (lf 13355835527) (lf 3391859) (lf 13355835527) (lf 13355835527)) (node (lf 129754184654988) (lf 138555109113976) (lf 129754184654988) (lf 129754184654988)) (node (lf 13490512009) (lf 6936642379230459625480) (lf 13490512009) (lf 13490512009)) (node (lf 7852433461) (lf 129754184122416) (lf 7852433461) (lf 7852433461))) (node (node (lf 117108525703317) (lf 1026927927893983260) (lf 117108525703317) (lf 117108525703317)) (node (lf 103916265447573) (lf 9298059827641410191404) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711868629) (lf 792710503452672012) (lf 16711868629) (lf 16711868629)) (node (lf 1153060609204256956) (lf 140753461313646) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 2214830093) (lf 963880284506996808) (lf 2214830093) (lf 2214830093)) (node (lf 33539064438813) (lf 891811141905858572) (lf 33539064438813) (lf 33539064438813)) (node (lf 8657838113) (lf 122055320911886) (lf 8657838113) (lf 8657838113)) (lf 3162371)) (node (node (lf 88255274378863047984037892) (lf 94569274638376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 70922862567457) (lf 882808893070671932) (lf 70922862567457) (lf 70922862567457)) (node (lf 62129856897071) (lf 891800692518862880) (lf 62129856897071) (lf 62129856897071)) (lf 3375413)))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 31338833158153) (lf 123156845821996) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197695665) (lf 1112518863621029958) (lf 141300197695665) (lf 141300197695665)) (node (lf 70926084186193) (lf 96762392346660) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 900812294652502148) (lf 3441023) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1071953480082833550) (lf 6862999529118679597084) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 909383) (lf 7305757404690416893960) (lf 909383) (lf 909383)) (node (lf 1693423836756623476) (lf 8781541999571487998020) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 14429708439) (lf 878300894926897196) (lf 14429708439) (lf 14429708439)) (node (lf 1564839) (lf 9298167925027583557696) (lf 1564839) (lf 1564839)) (node (lf 1117015867253227672) (lf 1062926485121794060) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70927023841393)) (node (node (lf 88521357582479) (lf 1026943873429831776) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100906021021) (lf 98416223092756) (lf 139100906021021) (lf 139100906021021)) (node (lf 130307497681093) (lf 9932406804) (lf 130307497681093) (lf 130307497681093)) (lf 3293453))) (node (node (node (lf 2483101701) (lf 3539287) (lf 2483101701) (lf 2483101701)) (node (lf 163831125213218) (lf 105565599039546) (lf 163831125213218) (lf 163831125213218)) (node (lf 1459221259681832964) (lf 16577708126) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1007715) (lf 130849266335780) (lf 1007715) (lf 1007715))) (node (node (lf 1171471) (lf 15301959780) (lf 1171471) (lf 1171471)) (node (lf 97318524526761) (lf 8264916056523206393896) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698569875) (lf 1152996279988125704) (lf 14698569875) (lf 14698569875)) (node (lf 16980598971) (lf 1062958370958999622) (lf 16980598971) (lf 16980598971))) (node (node (lf 101715631349909) (lf 1035935128356700206) (lf 101715631349909) (lf 101715631349909)) (node (lf 8120639513) (lf 9372026976508780085344) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701911) (lf 8781370833098833657870) (lf 69825498701911) (lf 69825498701911)) (lf 70926621089857)) (node (node (lf 53330676293657) (lf 1135043458626453624) (lf 53330676293657) (lf 53330676293657)) (node (lf 9298023808193998979228) (lf 98417028759584) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1108016365720617126) (lf 9932767252) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3293467))) (node (node (node (lf 1006706695) (lf 3424615) (lf 1006706695) (lf 1006706695)) (node (lf 59927477755949) (lf 131955623329876) (lf 59927477755949) (lf 59927477755949)) (node (lf 1035937878814244998) (lf 630578719991365640) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1728691) (lf 891809488611885104) (lf 1728691) (lf 1728691))) (node (node (lf 46730922074131) (lf 1080971123154092056) (lf 46730922074131) (lf 46730922074131)) (node (lf 483379) (lf 8265096200508301541416) (lf 483379) (lf 483379)) (node (lf 12618104422856248672326) (lf 6936642381429482881036) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141304224768237) (lf 15972810832) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 2214830093) (lf 1080971125435793466) (lf 2214830093) (lf 2214830093)) (node (lf 104466222637234) (lf 891811141637423112) (lf 104466222637234) (lf 104466222637234)) (node (lf 1144037465621479582) (lf 8781532962685419290638) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 141304224686305)) (node (node (lf 1008911880453079196) (lf 102265050841116) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819325103) (lf 974884) (lf 12819325103) (lf 12819325103)) (node (lf 139104396091621) (lf 792721500716531744) (lf 139104396091621) (lf 139104396091621)) (lf 3162411))) (node (node (node (lf 22541666164743) (lf 3539315) (lf 22541666164743) (lf 22541666164743)) (node (lf 1433647) (lf 8855211858086892765208) (lf 1433647) (lf 1433647)) (node (lf 1794253) (lf 8781316786604770230280) (lf 1794253) (lf 1794253)) (node (lf 16712114357) (lf 107764756545596) (lf 16712114357) (lf 16712114357))) (node (node (lf 7822122132367603810436) (lf 878300893987373086) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857885867424759956) (lf 8855464070661142249516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101255833) (lf 9395535884) (lf 15101255833) (lf 15101255833)) (lf 115457138711704186634616894)) (node (node (lf 4093878285) (lf 1080973874818842696) (lf 4093878285) (lf 4093878285)) (node (lf 35738221977629) (lf 1062947927746248716) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101321377) (lf 129751902421006) (lf 15101321377) (lf 15101321377)) (lf 3293443)) (node (node (lf 3154452519) (lf 105564391079976) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268288241712) (lf 1071960077420576828) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 140203907735783) (lf 8781541979780278698016) (lf 140203907735783) (lf 140203907735783)) (lf 3522869)))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 1597573) (lf 1597573)) (node (lf 101716705222793) (lf 138550008840236) (lf 101716705222793) (lf 101716705222793)) (node (lf 9445602264933595545776) (lf 1153030364848906310) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13577380161132323242064) (lf 12616957988) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 147336437276676) (lf 13087522846) (lf 147336437276676) (lf 147336437276676)) (node (lf 1450033) (lf 8265105201110486532124) (lf 1450033) (lf 1450033)) (node (lf 909327) (lf 107761266884616) (lf 909327) (lf 909327)) (node (lf 1693423836756623416) (lf 1062957271447371844) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 18143619751945) (lf 963877534184423468) (lf 18143619751945) (lf 18143619751945)) (node (lf 2023591) (lf 9372026958916594040896) (lf 2023591) (lf 2023591)) (node (lf 14967070931) (lf 8781650055176219508748) (lf 14967070931) (lf 14967070931)) (lf 70927023808609)) (node (node (lf 122608365609119) (lf 1135030264486920288) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557073053) (lf 135799618797588) (lf 106115557073053) (lf 106115557073053)) (node (lf 129757741859012) (lf 8191147083631627206676) (lf 129757741859012) (lf 129757741859012)) (lf 3195157))) (node (node (node (lf 4630618117) (lf 3277149) (lf 4630618117) (lf 4630618117)) (node (lf 3288702989) (lf 131953878499386) (lf 3288702989) (lf 3288702989)) (node (lf 8412670172896167502018) (lf 15839158380) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2007267) (lf 15838576676) (lf 2007267) (lf 2007267))) (node (node (lf 95667109314694) (lf 16644595832) (lf 95667109314694) (lf 95667109314694)) (node (lf 132503030849705) (lf 7084360464600666636328) (lf 132503030849705) (lf 132503030849705)) (node (lf 46734814781461) (lf 9445732839631948070920) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846250171) (lf 8707863110767084290118) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416393365) (lf 900827139937992756) (lf 12416393365) (lf 12416393365)) (node (lf 16711622837) (lf 9372026978707803340900) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418591) (lf 7305703364793423233038) (lf 69825364418591) (lf 69825364418591)) (lf 141304359002353)) (node (node (lf 10625756967207516209176) (lf 92369177608216) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362592287) (lf 12013797408) (lf 4362592287) (lf 4362592287)) (node (lf 16846266603) (lf 122055723565076) (lf 16846266603) (lf 16846266603)) (lf 3522847))) (node (node (node (lf 4764917767) (lf 3244397) (lf 4764917767) (lf 4764917767)) (node (lf 59926403915789) (lf 139653010145376) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453701) (lf 8781280757807751200776) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121131109) (lf 8781541988576371720240) (lf 8121131109) (lf 8121131109))) (node (node (lf 46732801187861) (lf 878288799225069596) (lf 46732801187861) (lf 46732801187861)) (node (lf 1532083) (lf 9150666016837537234984) (lf 1532083) (lf 1532083)) (node (lf 14967038163) (lf 8781316788803793485836) (lf 14967038163) (lf 14967038163)) (node (lf 141304224719037) (lf 1153052355081388112) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 4093878293) (lf 963877535526600768) (lf 4093878293) (lf 4093878293)) (node (lf 137451705688242) (lf 12013600776) (lf 137451705688242) (lf 137451705688242)) (node (lf 6510338129) (lf 108861181181966) (lf 6510338129) (lf 6510338129)) (lf 141303956250817)) (node (node (lf 319523) (lf 123155772080156) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 135805658841124) (lf 17114325167) (lf 17114325167)) (node (lf 9298240007368016167116) (lf 7305757417884556427296) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3309867))) (node (node (node (lf 9740205143286557491204) (lf 3424633) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3154436111) (lf 6346391615862070296604) (lf 3154436111) (lf 3154436111)) (node (lf 1925315) (lf 8191075019440519381000) (lf 1925315) (lf 1925315)) (node (lf 16443547861) (lf 8781541995173441486908) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230220957885309060) (lf 1026927928028200990) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 466967) (lf 9372062976718496792620) (lf 466967) (lf 466967)) (node (lf 15101239497) (lf 8707655913298387664908) (lf 15101239497) (lf 15101239497)) (lf 141304358887647)) (node (node (lf 103914386137229) (lf 963886881576763476) (lf 103914386137229) (lf 103914386137229)) (node (lf 33538661785629) (lf 846775145766289422) (lf 33538661785629) (lf 33538661785629)) (node (lf 6913040483) (lf 720657306655916052) (lf 6913040483) (lf 6913040483)) (lf 3547567)) (node (node (lf 11745435815) (lf 123156577386536) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228420168508112928) (lf 999906881429028932) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1144046262788374758) (lf 1071944679627030560) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3506487)))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (node (lf 101166412513416) (lf 125356003328046) (lf 101166412513416) (lf 101166412513416)) (node (lf 9445602263833815416992) (lf 1466448) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132507192107185) (lf 108857020432420) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 95118293049477) (lf 13087703092) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446959) (lf 9372080982320913285148) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 108860778528776) (lf 62128917192777) (lf 62128917192777)) (node (lf 1153058410315284664) (lf 8707863109667572662340) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10330428900450345598984) (lf 1080971124496269356) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3825639465) (lf 9150611991234194735176) (lf 3825639465) (lf 3825639465)) (node (lf 6510256157) (lf 7305577264003856629774) (lf 6510256157) (lf 6510256157)) (lf 70927023611969)) (node (node (lf 999903581619609750) (lf 1117018065000661092) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 139100905971885) (lf 1071955127537877012) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892455) (lf 882786896194338836) (lf 1892455) (lf 1892455)) (lf 3375385))) (node (node (node (lf 9463472261) (lf 3375457) (lf 9463472261) (lf 9463472261)) (node (lf 7315234853) (lf 131954281152576) (lf 7315234853) (lf 7315234853)) (node (lf 8412670172895966150788) (lf 16577839214) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2023651) (lf 7231970450385677025328) (lf 2023651) (lf 2023651))) (node (node (lf 172051) (lf 878296495538143256) (lf 172051) (lf 172051)) (node (lf 132504104607917) (lf 8264979106917989695528) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916741) (lf 8781713103371979554824) (lf 14295916741) (lf 14295916741)) (node (lf 8389615725) (lf 140750776959046) (lf 8389615725) (lf 8389615725))) (node (node (lf 6789122479188201341064) (lf 1080971125033140276) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416524441) (lf 9372081032898448162936) (lf 12416524441) (lf 12416524441)) (node (lf 123710025162911) (lf 7305757407988951777294) (lf 123710025162911) (lf 123710025162911)) (lf 141304358969569)) (node (node (lf 106113677910169) (lf 105563317338136) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341883) (lf 98418102239268) (lf 8523341883) (lf 8523341883)) (node (lf 68727060930661) (lf 130851816718356) (lf 68727060930661) (lf 68727060930661)) (lf 3326241))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577741) (lf 138553901154406) (lf 130304007577741) (lf 130304007577741)) (node (lf 1477224663142154248) (lf 7231763262812585050120) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 8389566549) (lf 1071953475720052784) (lf 8389566549) (lf 8389566549))) (node (node (lf 86321931657363) (lf 878304192388087836) (lf 86321931657363) (lf 86321931657363)) (node (lf 33538661720085) (lf 8855247897879028072492) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430036119) (lf 7305631306099873546252) (lf 14430036119) (lf 14430036119)) (node (lf 9445872513900345131196) (lf 8781713150650979549278) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 499741) (lf 1116999922857476160) (lf 499741) (lf 499741)) (node (lf 68723839311931) (lf 1112477078286237708) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332689952801) (lf 999877188910710798) (lf 53332689952801) (lf 53332689952801)) (lf 9482770506747171569856)) (node (node (lf 55528357437477) (lf 136349911810076) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738356162593) (lf 135801497845808) (lf 35738356162593) (lf 35738356162593)) (node (lf 9298226494919463764140) (lf 882793493264105504) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3178801))) (node (node (node (lf 110512261111943) (lf 3539321) (lf 110512261111943) (lf 110512261111943)) (node (lf 131403519221927) (lf 9297915703657241051164) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758931085) (lf 9445453616455050592264) (lf 13758931085) (lf 13758931085)) (node (lf 1040503) (lf 8781650081564498575420) (lf 1040503) (lf 1040503))) (node (node (lf 5838659603) (lf 878300894658461736) (lf 5838659603) (lf 5838659603)) (node (lf 1515699) (lf 9297996781644673400884) (lf 1515699) (lf 1515699)) (node (lf 14295834777) (lf 882782498147827724) (lf 14295834777) (lf 14295834777)) (lf 140203773386943)) (node (node (lf 103364831715468) (lf 1080980471888609364) (lf 103364831715468) (lf 103364831715468)) (node (lf 95509714830349899919622172) (lf 98415820800014) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15772475619) (lf 720657309608706068) (lf 15772475619) (lf 15772475619)) (lf 3227913)) (node (node (lf 15503515811) (lf 138549740404776) (lf 15503515811) (lf 15503515811)) (node (lf 141300197744801) (lf 1071964475467087940) (lf 141300197744801) (lf 141300197744801)) (node (lf 1144045712696983726) (lf 8781650066171335786528) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3309885))))))
set_option maxRecDepth 524288 in
private def p28652 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12cc21a84e7098e131457385a50b4e39fc32886f307fe1d7c3b186bd0da23a8c3108d411e9235a469d824f0a5617247fdcfed10710ffe1ff8411063139fe23684731bd30b6c16c80269b773c0c2e44ae788da1134345844f1a2e35ac76f8dbb006605ac04b8791100620ec29586bd0d9639fc205875f0eca2b9c6f486269bff08340f24de98b563cec32282810e112b9e2398201016d0d362aa8edb08da118c22684df09b21a2c227847f0b4a169c616847108e637a46ff869d0d323fec18c86511ad233141ff834d0bf61d8414186d11a7609a41288ae4869b33146b4847108de18843a48d3b0d7609441a68d4104d21b2c5734dff8a2a04ec18c83ff0ec617c46b38ff3017537a637986f90ca20c6434c813b0a2934ae2428487093a1264244848b08da15946f48dff1a56118c0338ea3089d3fee23884730d3a0c6437c8289017617ec238846f0e921a7434c83190ca20f4435d4ea39e7617c45254e91890e3a726f2c7650be61d7a6f1c48708fa3a746f28ffd08fa127424c8de31ff618745254de588fa121c6a8cea3090a122c2aa846f0ac615946a88e911ff23792751c5631d453ff623e84871ffa3a727ffc83d0fc93ff623e848509161554238846f1bc63fec30e86f70a9e17dc2238d471bbb06542b28ddc9ff7121424484db1d1d378e23e848909161554237854d0a961bdc6a7cd4f0aca06546f14ff989b606542a64ff79076149a7e5c0371f953fd60198161012d3fce0c7819306313fc60f88ee89fdf15942504fed907a216a7f5c47f01591fc634383d30fe11c1634387049fd3010c234843c9fcf1a8c33f870f0bd21bb27f2c2d501ca0cd4177434f85ae0d3a7f1c1d51e013f864098822869f0f441a74fdf81321e2c03c877f90e21dfa7cfcf9f11153f7644188549ee33dc41714fdb879a1d1420e4fd9860a0c040ce4fd7911a222a7eac1c508353f4e05f81429fa3222404c48139106204a7e7c1431f9b3c143c34fcb812e3f2621688898f22200c40d480d901a203c4444fc7826a021a3f5c8790fd53f1606a82e28d2f19f434b4fc387aa0a2a7ddc1fb0b591fa61e48fba8ee71dcc3f482e29f83040425184d29f7f3e241714fbd8d0e14f4382831109c13eee0fb82b505153ee630a86110c163b4a008c01900223ede09c80869ed71a147b54f8b859a196c7c54fb589b615327c5c67d06463e2a7d9c13101d90a561eb85f303ee0a52176c2d5066619d41764fb18d0a0d047b54faf87ae17e27d6c339079a0b0420b4fab861e086a34fc68506821a7a7d4c6850d3d3e9e33e86591dfe1a54415cf9f10551fd633a82f08f6b0bf43fa87b48fdf05bc6ce47778eee1fba171c2cd05c53e9634386a90e013e8e7ca811c9f430b541ca83310cea0bba7b9c6891ee53e7e44688729f270cb433e8f928f9b21943e64f9d85ae1ad41ab4f9b8ba61b8a404c8091f3321e443b4f978ce21b827cac77510f90bce16a82f29f27084c34a87cd10ca21ea7c8c2d506620bba7c7c5d304d13e36196867d059a196c0ee8f8b8d2a0b847c4cf6f10e93e1e08183d903393e161b18d9c9f0706cc3c48f8191061eea7bfc6750dc13df63bb880c9ef70214235485190ca21427bcc6850cd63dcc181869e9eef1a1433783370d3d3dd67aa879e9ee715ec2d64f71900e3dbe44387e88fe31ad438247798ef21fc417e484b911a212a7b6c07318d93dae334869e90c721944314f69873605fa7b3c64906313d9633c82f087db20141f64f638272022a7b0c457169d1e8e35486dd04ba1b823bac7750f453d7e16b86870d6a19427aec2d505d90bc616a82f09eb704d40454f59847a08fc67b4ce79c2609146734f57848a17227aac88d1055312e35487028523313c625845718990a3e147830f05211e6e40b86e790be1e6a175c2d505d51b8e37386350dc53d4e16b86af06a93d4633886e50c8a16527a7c2d7069d167633986e48b2f1a240ff85810b55107e2cb86370b39106e20f830108353d36180830f043d3d2e5898b390e262cea7a4ccc502de35023a3c747079a1c127a3c1711abf024402280a687fb103c1fe83189aa7124c2448d531abe3d162118f4389b611327a0c857102b21c440a44d58d06135277dc0471df51f6e13d82fd0fb61fd643c87f49e7f108c2274f3d8122011c23f80a88fbb0ce419f81d0844721943ee421d843a0c0c1114f3b812602da79cc2010af616aa79bc0350492026479ac2a91e671e2444187e09e63024c05a80b70112021c08783d5067e3bf2797c1bd033d3cb644087ce9e5702643b5c78b0ed620542174f298a523c9e3c68f2590be20da791c58b085d1f5e2c5803d085d1dc63b887d69e4316cc23d4f1f807a10bc0f48f1d90321f1641e87c49e37145c32847d191061f42780c0351e02026278cc03d041a116478bc05500f13c56139822a9e2702240438f11867e086a787c88710cd3c363e088830ef93c2e30385c69e130bf43f3888d0fe13c1e3e788810f0d038e1ec86a901c53c1644087a69e07216c41e878e9e03079c3c587c390e21f0a77fc4a309a1038e34385410e721c1206fc0df01c6009a77ec68903f60c621a9c3d30d6a0d4a77dc47f08753be61db81a707e93bde34385f51deb08042d84ef383f616aa778c4e1020e1452777c31d059a078c1b682e09ddb01a42294eeb863a0d6c1f74ee98aee1682347c67d0d1d) (q (ReplayFast.packedGroup 6 0x51478287fa8fcb343c126900f0f1e20f43f282ab04de40fc0c28151049a40348074383a01e05447e98143070606c466980bd05ba04540785057891a3b1a3cbc6f70f2d1e0642f8780a0ab37bc41147978ec21d6c19e841503360a242a784790bf515362a68e7280fb220c3cb407b80fa000403d454d9d761b2c2a650538f1a3b140db479990e21e62828c0bf028d413e7cc8840a09b1e9c825c881102141260fb828c86a30b5c1a850478f4e22043dc50118dee4042822c05b007e02223dfc8030f7d410e23d90418b7616e43285003832a400a81fc093017140f61f181b49a4f349c1a3903b8faa1eb40a2503989ce1d7a81bc421008611a421d5035830a06d2819ceb91d62124c7554eb98912121c75c454d8a9a3ab2801c571200540c631b86450dc940be37b85faa05b19a4372502b8d5e0d42814c4270ca1409e08a8074a04b349c80585c8a0470cec20a5021868e349c1bf87cf11021fea80fc5590a5107ae16e81eaa0370ffc0e8500b9e5a214a802c12d010d377602d8f3a994b12cc2954c1790be1ff25f5cca50b911e4640187908a9b122c52a854d17d6356469f85c910a622043d38c1382be06146b44beb8a9a06142438beb032a39c460b8ddc97d729545f58e751bae172442c885f106e304a7fcc4871d693b1642f87bc9cf309bc7fc82ab1bc71f3c44087de993b1724805885297d732740a88a551bc62faa6f7c8831065378e1f18ca590b2217c3fe8a68993b15340c28de3182f214c0af900a97d7172475d4a69868e0dfa2a6c48b0a9a355a52fc207010915362448a550a9a121c0498a5f1ce239e473a8e7717d62fa46f785c910b2217c41b8c131bae15c45344c138aca054c2944a5f8126122452a854d090e401480b8a5f193a328c5a78b51194a15c437b8a698a9e154428c80b501720194031828907fe13d252fc48714be304c75a4a5f8912121c52a854d01263b147618c170dc6172442a80b914c6220c13785f10be61f8452f8a6905560aa40f885a307721bc44278879111d304e2448a55200a024c2b8901b016a02e4032806304de304c37b82890a9e154428c868b1e9e13d41ff863b0dca40761a38a3889eb1a2c0e884f502761d7c18c863b0dc9304e6098ec118220ffc2e481d1039e214c42a8857022a052c0b88881110621c46d587a70fc21e6405f802d01b20aac1ad8146a0373aec80a8d06a00b37ac52a83e3200a406c2e450058aca401280dc85910be20dc2b28c8ea00b2954802501990b2404e7928528a02315b42a74ff984de349e1a3822c94ab08d411c8e748a9b404c2e4870b090e122c2a68d551a7e3fe452a8d269ff3216442f88370ad2323a52ac56f0dc6295267cc0912021323e0b4852894ab158c52a454d9ce6404c2e488551106153404887e107ca3fe22a6d0130b92216c41e878f0916323c660854d1a7d323e80985c910b620f43c78cf9202e31342a68c8ea02f024c8084cf9a026172442a88830fc2405467c83e5055a08346755015805634aa809ce7507ca158c802501180b602d2807c1650135401673a815f091635640498529107220f43f28ff9855609bc05c4def9cf21bdc73b4ddd9d6e37747384de39bda375c6eec24f0b9135f601580989adb12841568fff104d354634586870a95353e185864d0b55337e04b87870f12220444187a70efa050c003807898e711b46844a4b82aa3f4a1a6cc73069a121c24e84990912122c2b185651aa21554525806719be11b47008d0988c63d0a66fc5551dba11bc7fc4a4b88de11b46ba8d6d09b6118c2a5844b0bde292a639c34d090a158c75f4a45805601e22a6c15b01350d366f18485093a122c1a68d4f1bba11fc2a68a4518e635642278cc098e71534522847f090a1274244855508de159463981950a9e1bdc684844f1d8131ce6f6844f19bd29162428489091615542378e771a7e159437b90071bad153623f8485093a1264244848b0aaa11bc2b2854d1982337c8028d088a9b15542a68a4502ba11bc04d8097005200ac0198def0dee153c0ca8d7d18e6016c2348fc69bdf09147604a459ab20574122809a8a9b05743c7883d10b615542378a451bde3b046ad840b032a153412285c70b0a11b423980b503a2003c27984e9087929162aa846f0dee153c5228d59032a37b2522c24508de155437b854b0a9e1e1c44087a70f1e20f442d846d0b92171c35e851d0b0a403c693840b0ebe13c42738a44a01f06140ca8143017a02fc6be84c7009210f427884f30ebe03bc1c980f29d1f053c8074ddd9a9e0d342428489091615542378d471d1e1bdc6ee854ea01f3fd405f8fce8f5b217c3d6500d8f0e402e44087a71ad30d1c0a24d4f9ad2353a3dac6210bf503f60a2814701fa1ed40c6500989b6152a6a7c34d09b60d34244848b0aaa11bc236854d0a961bdc6a7847f1996118c033844c9a9f12242458d4ea00f06542a75005832a400e37b854e9ad30d346f18d68a003010c0454ffd8da21b5c3284f49851617fa6b4c0950912122c2aa846f08da159424184db08c6152c225844d0d0e1bdc37d820300ce01a46978b8b063204ec6a0c69d0a2534ae6dd8098869b378c2428487093a1264244848b1d2234ac1a68eb500ce359a69dc13115cf131c077434d869a3ad2227c6cb04b205bc21ac5c91e06026a1a6c47f0aaa11b4231844d089e1a2c26c84df069a) (ReplayFast.packedGroup 6 0x21b60198a5490d71a0c7e048698d023fc2432c6811dd1168e34085a28b431a042d044cf8d06133a268c68309a121263418efe8d2319f434846958cfa1a52269c68309a51bbe33f86ee8de319fc37846ed8cfe1bb2170c2cd05c10b9616682e490870ecc775480f85ae40aa24ec49d1007121475c47b7901e1eda3d2c80f0f491fde43c87f69003200c40047d990061f623e3c8030f8d1ec640187b08f3b200c3ce47c191061f02416c84310592086432882087bb221c1ee483d910e21223d9c88d0f6515e641e85788ed321c43b4476791021d9a318c86f0c61211e43686308fef21a431847f390d618c22bcc8470af10bf63fb82fc8edb1fcc17e400d8eda00323b7c76f00191da63b4800c8ecf1d9c0064f33808610ea787c4211fd13bee0488fea9deb0f0c7f34ef38d123eea625c68718953bbe3a28fac8e8f1a1c3a34eed8d123ce2229c42308a5112e211844a8177024c05d4ed788463bb2380c6870e010d5e16b835686ab0b5c1aa47098d0e1c22381c6870e0512c621284b08157024405540ad812202b2052c091014910e621084388e0f1a1c38340c985b60322177c2d505dd16b634485ac9d871a2477a45b18d1216c22d4c6890b5139d63328eee9a9f1a2477945ab8d1216aa2d7c6890b5d11462118450889b108c2264437884210da21fc421087d10f6210843c8877108421d41db85b2076a05ac093016902a604880a8814f024405344e18d161382321c6431a9d34a63a48fb094d3108477d4a5582aa02fc7e7809c90cf0184096804110b3119c043483984fa0c623dec40d0f791ffe01b82570b163caa3dec05d00be0c623c2c42f1e82171a047c8030f090236046800f011d1ee6365852889eb015452240b9817213d473d47a78ada1d8a3cbc2fd0c623c3c3f944f581fa12143098e74816f024c0328287016d0e0e33886e4817302e407e838320ae0e0c756449da06612342478eca8707121424386131d6d02e607e8383032a12747618485091e3b5c3718867012602e41448f4f203912760498383032a02e4137849d0ffe13d411a886707b6057c810449d870603f424286131a52303442c438381fa0e0c76184851e660f8c14b841b093a1b8c521449d81fa0e0c76184850f790e0e0af80fd093a08d453481850f2e15541c183e3068e05143d388810f7206d21c1c83907051e5e07e8a55046a18045348185052e1e5c35e838387060a7c6934a699f7203f43008a55052e15b404980b5001e006c05c82890dee1e5c2a7846f0a32029c534859d02fa105419d833101e53ee611a829704d23e060bf89ca94ab12743ffc0fd1d8234a224ec0fd0c020a5c2428613093a29543ff8d289bdb1dc43d747f985fa203c3fc4a698ec240b43b147bd8d921b2c76a47a991061ea23c0c7810f7920e63658df490673e0441947ff9bda0f8c2b68ded02d21e5c35e8529107220f43ff8a689daf3ee476b4f339bea18446fc4ec39e663abc30a8ec29e6718443098eb29d83123c7674d299a523abc73cc4891d8134a630386131d61337e0ae815319b932963be878991061e2264ec3eb1d090d4e16b8352982725644b1871712bd217e01d84bb0a5610b441bc83710be205a5f5c6b30e092ec636585c8975b3ccc1564ae18056337a54fcdbd09763a923e7d04b0f9d2a761eb828c953703cc0c04a8580b601040424a778df20a242fd4a058d3a04dc287444f8d96113a445c347145d21de32285bb0b5a17fa42dc5670a5115363d380db11021e5207ec54d090a03f473d4859832a15c444540fd8a9a03f424288558922358207ec15f01fa1534246848510aa06140ca8ec9046a1b2c64e4855812615342468485017209bc11a885910aa3b2242cc54d090a123c42c885b10ed222e04980b500c6019437b84f50aa21a2c1ff4867812602e414480b500c601943658c2518520c64364886708223b5243bc093017208d473c485b812603f405c82890a9a121411a83db07ca216c43344f5812602e414480b500c601942b886f72006154428c84f490b73d3c137829710b64092433c09301720a2405a806300ca30946148ed5063215c409d81d090b70d7c1328a04909f21e44274859812602e41378ed3049e215636590248ffb051c3f2c00b045d1a4e2528650889f40642e443e18d3a1d7a07ec54d090a03f473d43dd90ce18c207ec54d091a121407e8ec687070d1c80640fd8a9a03f4105c4851d9903f607e815107c6093c3658bea81fb093c36585c910a6215442c88811106217c3d3877d0ffa20dc609815f14d21534242848f1bee0f946fc86f707ba0f845d88383091a14ac29484b30aaa153c28c80fd0ad6210441f8879111a21dc44586f1153e2a6c3a486e5153a194c34940fd890a0f741f084911a5233e463a8055175a2ec4246817d008a0d1c1c080fd028e0b7410580bd0006409c07943838a9a123424283831a16113c76443838a9a124424283831986113c6b143838a9a121482c83e30fca1534242905902d20f8c1278a77030a05fc36585c910a6215442c885b1102220c42f883d0f4e1eec3fe88370f1e32941c14a778a9a121482c824f07c60a5c1348a770ada106c37186cb15c129de14b8485091e416482d903f04d20a24127816907c605fc5428a77150e10540d2833b14d5416e2278d10a0b337d42278ce0a07b054481e500f84de061481f500d86fe))) (q (q (ReplayFast.packedGroup 6 0x38842448e39090e38cc8c6c46f23011ee60a587b90f76208c8c5c4851c42122471c84871c6611bc8c484a1231638ec8c0c56d2301462e8018dc708de46242428e21091634cc03384891c72183c30a8e371c2212041428cef017645840c2878d036a3c943948528a0071214710848b1a66019c2448e39090e38cc23790031aa638ec30a8e10a313122471c84871c66122c69985650ac6371c8018e3a8f73052c3c48def22c246246778dc7090205dc71b8e170aca1ee28c4c14b02e24584677518789ce11328c2c20123070f54146518189b6412a877c14d21dd45fe01b912ea2fb021c04481f71e2145ee043808903ee438a8bcc03f0bc136ee6dd809ca2ef101c1635175808611948815173a0a203741b2852aa2e31b2c295516f906e14aa400c801107545b62b9840b03a545ae3d8883aa2d310b441b8526a2cf0b9c0765165806605ac04b516382ba458601b80969fa7045c0a680bf01b61e547828fd2a2bf019c879c4851c41178624090f28bb3176423885e0a2bb17c48adc2010b5545660398f928a7b1aa429e87468d5b07dc10d46ab8d561ab423d50c78092118c863515787861bb28aac289032640fa8a9c2730459454622e8870a29f196c34a514d838a0e4c20c514b80ce3cea8a4c6a30dd93f1632f832706e23f128a3c73707ae17cc6254f958cb2046c7ca86909fcb0e847f2514581aa046a8a1c3b722831c941948691227f20241f8513d8b66177289dc6a90e0944e601a825701311f3630f85f88b1b1bdc2fe41d783aa07640eb858c87bb0f7443447cb8f9a1fb22c6c2110f96163289bc19503a120f623c85da8f9720f43e551358b8210ba899c69110120fba85ec02d217944c6015912f82ce025a094c13b02520c62896c15d0a4d16d62f085db0d5616d2841c23d03aa420a895c19501691f1e3e3885ca253023c41451278dee1542850ce7b090a39ca6c3c23d1b0d3f8e11e8fe2a137015473bc02b213534fe2458d3e9ce307540f34e418b66187c14280b72142176a6ebcf03013134fe24284870912375c73b8e411a7e39c4821c19514a93c8e21190428f9f00f43e78f22a24b16cc2fd51238cf23d72890c42f1032206c3e2808f03ce447e0048078a1ab09bc86a511d898e03ca88dc13515093c7678e81e68fb70eec3ed51199072445e0cc80b4a22b15ec32851138a32145c8785111807a162c218510f89be1132886cfdd0f7543b626390eca21733e41ea8ddca213066c67c5107847208aa882c467220543fe87f842ca207018479f888108993d0e030842308ce3d0a880c4bb210a43fe41b90d6a1fb0c8c34850fb89b616ac22950f981b6001c03b50f7817e433a87ac4551e85421601d9084a1e7097c05447818f0206ca878c58f0b221942877c02d009e42f43be87a91fa543b62318438801b1eb400650eb83fe16040ed50e98b163c2a872c05b1072221c87250e7863243960998a84a1c704f40958318a1c3433c2ad8f051f8120e605a88391e75437e19a82eea1bb0a1c1448318a1b706240da50d98332066c18c483987aa20e286bc55b0a4d43560c280baa1a702f400580f505ba07a2868c301033d433e0c48142a137058484d90bca19b018c0328318a19742a423d50c98092431e23e84c708711f2682381b284271de43e48212a18b108c7904f5b80823d6a861c06b06313f4e0c38fd2a18302fc06d44b189ae12c285fc04f00ed1dae3b58096a17b045c03b50bb84e2408285cc03f014d0d261a4834b0f2d03360ea823303ca03343b450b78902097c05550b584920262859c18b10d942c619c821aa15f03b433d80eea15b065480b50ab816e3fcc80b50a98b6e16d62da8650a14f03b4077867b1eb9429633c82f283d712cc21581eb01e1428e210847d08f542867b985f895cf012457340f7843a27c2078c0f7002603c284fc249041a29166be8ca5148942761e7880ea12b425404b509b994a025a84cc2491e3232946be509782d612ec7e55067a0ce35f269dc0491a7542563c5877f00ed424e1a0821aa12312ec06d505d80864172847c469010d42364438084a1171b543285089806a075404e8f071e29421e021813920b9421625d842ca1071d9c83f508184be3cf283fc787013941f63b287630d521c221e9c3d30d6a1c2283dc57b0b5541e6783822aa0ef02d40318318a0eb131c21f50738b66187c2ed50718dce0372837c139010941b625f84c50ca141ae40d90698f22025a833c03708b213d40ef842ea0cb010c263900ca0c719cc3705027a04e40ca830c04501e9417e2c581d50b96402c1154fbb80763eea254c4a901914176232905b80c2021a82cc58520af118c534504b8dee152a819c0bf02b2050a816c109021a009a815c6c50c221732813d04d1dfd409600d8086a043075411550198cee1652806c46908713fc603080269fd71b1430885c89fd3136c2254fe7827202327e7c58b08b21e127e0c8310a4d3eee2e38f411dfd3ee623f8047014d213620981d087bb0f744264fad882618841644f3982d600cc04e4f31809210fa77fc4bb08613bc6335857b0b293bae37b87609dd3010c030846501111ef61fd87bc9d7300ac04b4d53850a3cea097c2511af9048e091812f06312956142903e911b019c05d4887842a085c18c488380ce02d2440c05b1e6121de31e887690f3125c6a94871806e3caa437c68b1de1) (ReplayFast.packedGroup 6 0x19142cc42c59fe641da086c2850b66490c6a985fb058a0b1c81f810d07b20ce477e527b8d16043c18c5279858a0b1c19c821ea4ef1d9c3bd51ab80b6024c4438081235504960928a84a4df1af42ec4f1d807a3c721f8c71107e10e061208380a10700d48414881807e2202813c03b204d417e11f905ea2a708d48a9523582ba48d27cac32f1f29450e32a9142a1c3054c8705089846e422243cc48f10f137fe0178dfe9f130c8c7c452518cba4942907c153241d3f4e0168fd29c1709447054e1984a238628a6c3312299490e14287cc9dff00ec77f523b890249ba919c3b924750efe1df9232a29f0c8c8a744b18a2e12c2876c04921d93e460ac905087270e4c7c851d7872a490a8e9c04723ad467e23f91d2a2c70cd48cf4fe58cea3f927e6c66b0d3d0b4e902878e828f05748b18fcd05a60b3c0a34faf9f5e17da93ac57b1a9d49ce2338f5a85a30b44166803503d13bee0238efaa4e31194799524d8ee249326ffc2d1059a37fa874c24b21d144060b19100a4df0984054526d8ab643d2935c83b0f224592802c041200922264448f38a4d301847b15267a1c6022a7dbc05b1f6d49961328f3ca1f31f0c3e950f7994a01ea814c42520513fde0a690f68f3b159422e80310976045c0b18ff7011e1e7487c50c1829a43020f3c00903cd498e0338d08a4c317e42fe83d90b76497e2a08704a0eb012483a525d8086119421c4f1d9e3a10ba922c20d0466013c017924500f1496e842811aa4b3136c28652458efa1f4485d509d80b6354a1c6c38d21393e269228f89233502b624080aca4af197435285bf0d99199633282e299bf057c66f50df8a620482074c67b01d2437a92ac1f30bce2192929c657065a1a42928c37903c60b82927c32f238549363c78098a4971404076524981f6046a403c3ef0cb6201a3b7c7c50edd08460f78210a48f198417152458cb60b82921c331248319d47ae4ce5847e339291fc347189148f61eb8706a4771c4c87ec6a30ddd0f3e1e78356900f202487e47e79fae1bb21f8c6a307721f9c7b78fd7100e1bbc2ad83f0a4733cb478282290016051a8a0c655228148de7fe875ea46b462c7e6809aa4671a9c3774f6586663d92177c33705dd305e19b866f1eb90e060ad8347013a0e0460b878ca46309bc1644f918cf603ac7c8522f8efe01d2786c1e51e1a01d2916c3cf1e9d48ae0ea8f1e915722b44558026a2f70f548bd4fc780823f1a8a9c347240237b48a95229872e106a913c167013547fe01f91fea44b0aa419282aa9e2b075478a50b5806a42d2911c0c101f2050a910c067004d487e26f85a70631403e1a392010016403a904c4770bfd47c61f292088ee70cd4175476d805e08342508823104e20943e08fff0efe0ab48f8807900f60fa41ef800900a2014c08b81e503ce1db43328772a43b0d1c117521ba29611aa90cc115036d485e142914aa42b00742cb8f3ea427018479f5211822a15540e8520f830e0512906cff30175482e79a809aa4131b241bf52078f5e48163b8822ea40705d412d80a4a4030d1c0af8146a3ff05d405251fd82e6102c1d741bd837a220a1a6c34d09413a8624484871d4120f6237883ca3f7010c21e51f9878a1bc28fbc0670b4a3cfa8fac237013147ce2408261015547c61f182aca3df054c0a1500d807e11fc806500f9e0a3cb40a2900f045147b6018845d085947ae6ee910b22f547a601b842ca3cf094404c51e584a234aa8f1c0b503a2018c03283fea3c318dc26651df9e123f128eec16720d314a4834883a9a13108c684518591063cec26d918508a5476e7e68096a3b3019c7a251458db2176229fc8830a7e291a82dd05b01351f6e3ed822e85ef0c848a241218202212208cc12105ee0462861c0692185475e23f8438a3ab3b3422b8ebaa3a7011c21f51d1826a14528e7c05508b201da8e6c6150941472e211847a8f2f15dc3cb51c9a25201ea8e3c0670899471619d841885cb3e2417249d5936a273406a89d484a7094c04e51c38cb21a428e0c541237f0f6438351bd9a6635342c58d6ea36709141208e8099fb46cc67e51bb9c2633da8dcc4571815202e1a985fa8447088c405519f81d2467a8dbc037013146d65ab845d17f1418616a82db20c146ce1288e12a363187489e476b806e1daa8d7c10b004d46b62d28452a33f19ec1784e0b84b2095c7054e139c3239141298e129c3309341248e1899fb467c67e8cf1848e33c28d5c109004d46a6677858b1a31469e02780b0a34b3f5c41f51a38b4a3b5a8d0cc6d1b4211746d7519f84a2092c1278ce8a33b11e4237861d0bad466e32d90fca33300dc7e8842ca32f11e48c7c6890d0e17da8afc04f00f131ce009800f0225111e27084470a291ee63dc8e1d1c56463c719848b090a34cc710915f18e54656142848b1a65464e25085c708aa161421e47b58dee1ed28c8ce33231f121c71547b98f7238aa8c5c15d0285462601f8086a1eb05ac8b2905b9e4e149a3dcc7b91b8e122c24384851a6638cc7109003832a220a3dcc5650f7120d622e8c848f731ee46c7846d029a122c24384851a6638cc71080670976149c41a881521ea42123dcc7b908ae388422e8c85026a010422a905a8f7311bc8c487b90f76208c8c584a102a6400c6e347b9a31e38ec3dc87891fba458c6778481008a38dc30786c50b9208c4052518f890a)) (q (ReplayFast.packedGroup 6 0x143a258c0c70961161e70184cf899e30ec6c48bd0899f4c643b68613104e3fbc6c480311046204c8f6842f0cc6161c2b28def191e12d47ee8613047217242438feb0d7e148c719844109b64a845e78bcb1c2e38ec42381770ada20b42678a96904f4c643b68d8921e51db62438ed90eda4c2c71b820d104e205c40d8ec5011e01ec08a811700ce110426d821d08a63fbc30a92f11dca36f49438c3716a2169c0938e8106321014173869d0685209e9858489085247b43dfc4b300ce136c61b8ee3153e114c7f78b51024e169c30a8319140a3b923b6c0311046209c41288290f82204c7ff877f0f7e47b478c8e37041a01ec03c8115022e0024003876d187236f43d487c109663b6411981e505ba03c40a590ce987308348f684b3006208cc0f282dd0c2a11046de92f11dca03c494381771d011db63e0820d046637fc15681af18721db278cc8250efe4cbc78c8ebaa66308347c4532f890a388a502c56d1409172611c85c8a65b122477144d789ae412a943c6f70ada4a1a995c6c916294a1e75d84db250e1542994c55718ed4c6665c8d8919094c3e03384db08a54c062448cbaa5f31b2c6484c8f8d96323a067c0cf0ecd4b4667a92d11a3121ee428887aa5a322046778d898c264bda099c133184604cc9588485181504ce6c48e5b1b122204968813325f147ae71787d7007a4c3a099c1331bba09bc99481998c0e3b3a099cdf3026606648f59319024906666d791011d8d04ce88580b719f200fc980819900b6307c18c8133010a081c11c8e2b03aa4c92994d00b1c551f3e3e792fca61f4bb440c530199f206148268daea5f3362468652d19d9a362644092d126024c3c6c492f91ba14c9e7f685cca20f214c0028f2d220d4c962c58f1ca6470f2c1cb8414a5f3362497c53218b16371a97cc61325f2377298fc03d262d4c761b88f88a62f162c3c24d899b124c5a728c485090e394298dc58b1c214c666ee91eb03ee0c1410d5317a62e04d467c8185209a366298bc03f00b602141038e1103aa162c11f8f1ca627000c8f75311890a3fe2963c333073a0baa8f5d10b033e33e26c4c613007e37748f5826f2626081c24280b90aca3fbc9888823104e3f747ff92c7055236241189308a62b1ee405453138c2600fc02d8429010a446c282841f090a15949888a510b163622988c03b09763f82987d2d1261541c640b82df017e41c2986c4871db11e9e37b87a69cf3121473c530b890a3aea984c177014947ae01f805b012647ac4528de8a60f30dc87151358012000489a822aa60b040c18c5303831240f2980d2d125ff121468352d180b6024c21192d1007e37a488252fd847e408297dc23f0f094be6137900b1b8d4bde01e858b04961e12968cb6b08ce4b4297ac6051cd14bce3078e6aa5e3183477147df846a1f7a8dcc5490ebd2d460cd828985122232440c88123724ac45a88b5508b230125a8c45d08ae2d428dcc88118461a2c344845500b611448dc52ef990600f4976c58b25d7092c7f6829d25c542460a98031022e02fc84852e9849e2ec2973c03104720834972c58b1ce14b8e11c85c6853b1dc43e28e71053a4082966c06725994b8622b8d069103220460f842908ae46d4604805b0126108c6f4803f16d54b7e2a984ef0a9d4b760a98526a5b7322422c8e4ea017092c80552d987d615840da4fc18ab6058c25d8fc0a017402c96350e984e608e4874500ba01640822a6c1171fee053405f854c8fbf0f8c0a88347055648e43ef52d782c612ec86b50e9a042402c87452c78b16092c2e351839106460c8a54881910211549638d0d23d64b4e756845919514b1e22a845d08ae327c68391eb80b600fc8f5488188aa019c2268f3f258e4b4c6868881043a10a420f8ecd1cb632a496ac58b041a27e2969c06708aa117496592d180ce3cfc2268881259f3d0c96452c7a5a21154033914b11060f54226810f259e4b1a968c45500ce4b34967c0671e7e11344408ceea59b115422e92cb890e4a6a964c4871a294b1e949819e906b20d471552c5850240fc1e582c6a587151422952c1806e057495e92bf9e4e027288bc063222d4af60ae8528a577108c23588a4a57311bc23c85dca56f019441c52b5850240fa959c0671106063c41c52b18d121a2c03384529af305bc0b58d78a55f05bc6ed52ad88ce4aaa7e4cfc901390b4e01b815b068e0b4c04e52ab82724a92954c23d1c414a9e140819301754a962cb808ca09b42148269032a54712242428ca2996f155c2b18cb6a54312ec6c7529f825a2a12086c28524fe45542d9861f0bf60434163864908261c12444c889210931fe2b18c7ea35715042a4850e824f018c0cc84dd018a049c0894e018aae158c700510382d63602872c59722960a0413e88830846016c0498041024a2a146f4813321ca49ec77ec68908a5165e8a582811106427402d82170b2e020479f844d0c86043c77e4597842e452c140827d1106108c84e805b012637a4881927b08a61a242cb91aaa53b115c6f5529b9e8a32c294cc16721ad4a5e11e8dc6a52b08f4715529388aa32a422c91d91d594a4609a8a85042e446602d9118a51f06240a2528d891236fa945c4b320b54a2602d9004a50f06142b2903c9fc310b47f084a0a50b00dc8fa528388de11e42ef528188aa3d1293fc195207d49f61e3880ea4870d5c1d350778c6a) (ReplayFast.packedGroup 6 0xdc04c8789090e208c25085551db220d60ca84db201e3202320c0b3039a20d4320932c906b32e471b87bfa1323aea320d2b10bc600dc2148e03046e47d48cc87891046121c3df8ed88a6718cc3208685099a14420e6c1cd0a661ede7a18a968a6707347a185330912121c76d861308ce016c7518f3e8a670734148cf43261907365e580b3006e4c2c309813384a2479c8cc87891046128428e91e4817315a425040b382660a440598455039a2c1405c85330a4a4b6a299ce63017204cc059845505222c140e6853308b2149475890e91c3d149603385248a6732b48748c828a4b3cfc201d14b0402460a05cc1cd1cb604cc14881cd016611545828ecd016e455405c8883016a40fc031826f0806116470f92e721f24bf2201cc8316aa2d4c82f812917c61b1465740b982660a440e680b308aa2c1476680b722aa10a40c280b902ea100c41a821d083e4b52201cc8316aa2d4c977803d0b160b1409488190862409c2598c6b068b0b9c07840b99d9a39ec127818502be02e48a581c984de349a059c0b30392003c05a41c982660a440598e63039a06840578cf9016a006c2018345026205c405281c901da0e44132440380761edc82685331a7d02ce0c28e6305220734059803f008a41341a2cdff18d502ce09981951cc6073405983451cb2124c72f4345832a47ac30392f7092638a2059c1851cc604cc14881cd016e413405980311cda09bc7708dff1e8e05c423880a504ca0d148c78bdf179218048054345832606147f9812905ce100c07680f103a602f42598555085a204440b8f051e4a052429283450d7a0ea26ffcd951bfe362a770c2db1dc139b60598031030a413405b81950326452c79d801b1dc2404c7f98129203605c407780ed09664b441738e6d0859406e6d1848d1b59404e3448687172e17fc2388f469dc30b545ca8845826205c407640b3830a413405b8ee1016632a409c8fb7010a307c6118ff306660ce44228dae9dc302dc0c98ddd1e762d4c5aa8c6b00360b14094817101de03b425992d105ce320c8888e6d83a639ec40b855502be1b2c8094e63839a3b32640c19501750a4668681cd82660734148845508ba3204731803f1915398e7db8c8a9c8b2f948b590329903117422b8e450c261154640800f007e4a1a640c6131f6e3204728c487196132067db900324fe09bc8058c809c8b115465c8b05807e3eda148c133039a0a445824e278c0a4c5a148c4870521303e0b880a48523303c14884891cca400c2428e56981f121c1488c0f1863122476d4c0f981e30c26dcc5571a7f421441b8be49863121c1488c31200639e2618c4891dbd0a461488c31090e39840ca856f25d2455405b8db924fe09bc03381a117c204a40e58175090a34fc70686cb20bd36e68958a96986705c40e94c318522121c6078d891c65303e6c48613032a400c2b7912b009a121460784a10172158c0ba81cf0816389a607c613006220943bf8077022a072c0ba80fc8523303c14884871cc52f9625d81590a4d2f8e2b9901a852302dc5f1915517ca0b1409481950ade074420884031cda1b8c7228f4f0521303e60786151ca2121c05b9155186630c47708129058a15cc20881d103a606140b8904d1b713946801930a981f121498680b722aa0654801856f181a303c162812903a2100c07e4b05826607345828e50a5f7107c52c4e51991642b401f8fb708ce3942582cb05223e4bec981c487091232d297dd0032545447e856803f1f6e119c4014cb3890e32ca75bc4871d6d2c162428b05223e184c24392f71902400c658511f890e447a582cb0519714ba634586870aa14b4605b915505aa0cc416252879e7609bc8058c84a3db093c36585cca23f33e40c290ad185a4134617805b027200fc0428fb7215a42ac19c8333108a36da582c05b027200fc0428fb719f206145828c3b209a42ac6de833306722112582ce7f209a3d1c5cd484582e22112148c5630d920d1c58241cd826610a40e6845d08ae121c22a8291208f019c7a28d1485230a448568d049fd7019c82341cd839a33d2675c563094107360998d190912346c24384850c26073441184a10aaa158c6838d151a3a211e0ca8fea839b121c2428d890c263f74409908525d233ac9588b6b1a2a335467d81950ade04c44238173039943ce365815f0a51411e26d81950ade154422985f50175073620181cca01f114c2fa85509fd71bdc26d855098971cec625488182e6100c173884583a613dc07844cf8d0a144a099c8810266133c4228e5a9e8310bc7a085ca9e330f946fc458782a2161c8239302908b32a478c8ecc8f6f421440b8f250dce204478284bb02b202fc8268f9101b6149c2959223077a1b140c6856b0f6e211278cce2b1bff00c43eb858b0496083440d8f1d011e447a3cdd0850f364242260c3cd0e0d12c626084b0899f04cc44084cf25a137be2448e68940b18142c592fa899f133c5028a969873208c7f74a97890e3982502ca97140a133c6e8803108524c6c20f8c390ada15945284c39a63610bc40a882525e63fba5e7c15f201d1afe03384db235a4ac49798d990ada412c42385170a3204dc34e86bf0ca12f2e2428e52952f133c64546b78d6e0d52502c4cf1ccd211e0338b5109b6049c18c88298b4e114a413c1510b0f0d1c94744cf8b0e133c6c48dc68edb42146c046bf8992)))) (q (q (q (ReplayFast.packedGroup 6 0xf342fd427f84fe211a565c2db16a529c61228c730172449c84e87ff091238e252ccd33091638aa426c4090595211e14183189037425c6c546bf8fae2064312c771026502e68ed80b90ffe3212111c56d209502e6122803701321e244118489090a45443ff801d1c724c8471080b9090e38ec71986210dee088c2fd84792301088e3ff91948173183c05c401d885221341118455003a452c312805b200a4a9c05d818f056604e47f388870d1614ca312c84d003a452c111827b8d7e4b4a00ec84d0446115413d92ab050209f400e84131fce15cc10b82b723420b14159cc1f08ae302200ec5bd08522134111845504f6107c1428a591bae09143128ee7003a2bbc1578fe684f72134140828504fa09bc111845514b2091413d841325ca4a4c96985732562220c0338f3f031e190c18c869d20fa088c42682450b7a10a420f82b325ca2f8a206c58b25fa43e4738427b806e09ec92692fc84f7321c22e8e3084472134111909d04f5088e426827b1aa601341428223082618847d68245040e00dc80d80371fbe3212111c84d14b209ec1228285229610a423580b714aa178c05781a1052e16f401b841f1bae10bc5718af910361e4404e8223081a0b24584821f067e0ccc1a083b5063629c45808b1f07ea196c068836f1ee1088e14b82bd057e2b2c1118b0884f7213459b927f108e310c7674223876a07bc192827b04460fd2621c4871db52cde1378847006e2cda206c413081a31046218ff2908f09144234c1b89263b1a438c51b08f50076302801c908f21c42448846966f3eec21788190ee24bf471c4a598e1621342de8429226e0914657845514b2016c856909d254e189496a841f108e1c1c5778b371d9e307c7f386eb042a085c1578c1b241929666578455226e1c2c42685bd25a6452c0338f3f050a3bb431292d5108e2962657c245226e2134657909d222132be1229137109a4b9c142914b195d4b9e89b8245222300dc42391111d9d4b9622e8457085246d464f90f7229632c41428493197544de426913725b70a148a5927f262144de244884d090e30f476d90f7a4fe0a042b7819525d244ac0328129058a103489b4f418b163d026ebc58b1c7517366eb85cc9f77162c71c47f58fea0e92426cfbb108e09144268ed11bae43da90fc6e314b543de36285ca9f77122c2de8429224e115c1228455109a46f490f8d5721ee01848028fbb1a45180e993878e803b180c7684015803a005404352d980c2114296ac6031d9d2d665ac8b5706314b462b18d3ea59b1a1c2fe52cb82de3242943c1551a4148c62b192bca43f183c6b9501b8b161f5c40c87c50ee24bf480d8e70a223180c3c250bf9afa329485f4f2b8b0a3caa426d111243e095c12c8413006e15cc09c81d3109a052c0c28e17012e05cc3c38d8f1e0a40ca90fd1272222487c09c841308aa00dc04682070ae6074c0a5809d0f1e1f149188037250e122c7388e2aa50f162c423923988ae3882918c207006e3d0c43392e51b1e42cc719521fa222104c2de8429237a487c31080371ac235c4874885d0ae604e43c881d30296027290fc5bd0852444489391bd083e487c22a8139011a0abc508521f88260b241038413006e34cc2b9813903a6052c04e878f0f8a39c28d0c6850d0e1d8a893d127048a122c6395127848a00dc2de8429237a3caa888d111224e476c654857325a6211c22a8037085238ac12b8d7d0f16205421884b31dfe4684098850d09b647ae24a8ec6a3b71ffc7154dd7806e375a8b5c7650ec21a7437c90c3089a487c79f5135a1863d12893cd612223122c2de8429237a43dc1228870a1ef117463150e98c0a171a83fc58b0b95409e1a3815b247241fa80dc2072461404e0b3885aa01f053c0c492d890b71b1442d4579897631ba0ecc1d90af13cd610690f721693b960a781b2826709bc97e40b3826602cc72d4ee1892636b2751c4bb22e139de062819e9cdb0e244074e678d8a36ea731c45909e9033e0c28dfe80ef033c03b4dff90da36ba657d2d318e7211c4384c6b829e476c41a4be3908e28425efc26714212d4e16a80f2908f162c71541cd8ada449a059c1cd016604cc01b91e70f1e4bb47154835829e433a3dbc4dd18e507367668133826611740e68c8b039a1edc0e6813308ae394a0e6c1cd093604ca3dfcf9f0dd90736059813308ae117422a81cd0f7e20d422a8067259520d6059813308ba115422b81cd193e1efe01b8139011a081c3df914b04de3cdc71b82511e6a479a3dfc20700b600dc75d825123ce1e3c7ff82a9052309bc79d41cd8266073496682908d7f115c22e8c9e839b0a440e68f430c83121c6fd41cd816600dc0e691e702661e34792878f1fda4b8c0a7842b0932149a148c0b3006e07348f3878f0266115c9768e20839b04cc22b845d19720a4475d413382660734733864125ea121c5e592f3108e3982320c0b3026607347338def048a00dc2428099090e1e2441184a10aaa394c3208e60839b02cc0e681331bde00dc3df8e671796452c5f08c8b1ba209bc12280990f1e1e2c3b88815226a121c73b86bf1cc11efe7338245006e02643c48c391ba119060338834826702cc3208613006e04ca320c0b3039a19043df8b530c2a4bc4772884726192d4e05981cd0c824cb45a987be96ab092471147bf99721efc99748478ae6211a5a9c23700ce) (ReplayFast.packedGroup 6 0x33bc09587f513a904ae84e812b13b638e2582d2391c55276e09584891c5518666ee803f055e4c52095c5af213a04ac30c90ad160a276c35f8ed31b8636e476f4b0588aa2c124edc12b0c3200fc90190ad1612162c11f89db1cf6388c7704b098c3204ac6ee827d007e016c95385af20de085c15780a91cfe30ec1624acb973a2e6c18c4a0d9d9e281622b8ebc8c3304ac01f805b0c3211540448597040e16bc8ea8ddd04de103230cc6190d7f1afc6ee46198b5e3b346ee827d025600fc14085af00b628146de8a0d222e1862506cd8f187630dc8464619829a1862502c5af1c0518666de803d0c32440476c46199bfa155c25d916882574274040812b1a35103601e823f081904f62d780811a3104ae0408d0d010204ac2cb876d0b5e2812095ca0d08aa023409e812b01021862506c5af0102377413787cf1a3128164ea8d1893b700f471349d5807a28124dcc5331a1918f62b28ce28c33016c5b586188b5f18f48bc8ddd0502446c8728081213a16bc093849c8feb43943fa4839902a10c231ec63d08aa016c84e8ddd04fa0a0459391790feb02043b6d2e11a191c262b28d3e8c7b45e4040805b213a02d40c2904d251a334a30ccb6d107116be5b58b6d110d14ce24484871a2d10b660d8ece8103020484e90ad255a12721a8c68b0a1d05e60c081d2810302046ee826f0a6629c41a890e5161205e2092c12521cd0d4604085330c3105e601b80990f1e1dc48108e3681b308f45e940818a6602040bc80d9008204d41a88467213a12740a78fcb09662b2c504929081b303646ee827d213a0d44233817904620a042998095093a445c0bd815d0ed63f2c2c2842d1392085c15b82b50c7a17641ab87f4885b077c95040d99bba09f484e835108ce16bc0bc80810a660254036829701b2060c79581611f96276c259821701060bac4ea41799bba0a0413e853300b6024c3b6852d222e02d40bc825d0e12010409a911b042e0ad48cc889b1372281c6f48327063249ec3428a0d142a03ec7d341799bba09f484e835108ce16bc0408533012a01b40bc911b055e05747c04179806e025414b814f02f202743c58815085e10b44e582af13b7198c4e489db03e23e4c95089df03c2305c4e6476d86a24274233849c8e1302540ae83ab82f6272a040d2971bba0a0413e826f06a214cc214805b213a35dc10b808101060adc15782b51be62edc5dc8b1f0eda02d493d87090aea0eac35e8e0125810eae2ec90771f9a0d5c28783ab01d60e9a384c6d91dda41dc38487610a061d725dccbb922312c7e04a805b163e05fc7b380c5214d401689192410bb135de6ee826f0a66446c3b6cd770eda1f4a58fc26f163d3d9e0cf80b49aef40846bb4b1f806e35e46398d7696132c242428b1e9e5705743b54f07860a43426bbc8891aed388e16f922a8edb20543b64a27847a2f32504c23d17a10d461a88a090b2e4a5424292a894130d446ee828104fa023411e8bd1179a438a1a8cddd050209f4299805b1f8e388c7838037011a04f4504809913e20ac412e878b14760d4417588151462289c217835b03c2385a711cddd050209f42998a711c463c1e1578a089c4702346c7cc3b260d361e1e5819e8a6714cc22a805b213a3f1c6ee826f04fa0a0459380371b0e115c580929d1b4e38845c28ff49b0f36bc6f98e2b252a0584639c09d170b3c1c8104b27a5624a9479f864321c52c7e1228c729613091458f463d8c7a3d9a1a8c2d706a218f48714b01a52a115c954453388aa016c80292a708524aac15981391fce085c10a80b51fe649ec2994ae9848231c2545c16717450e761ce80f282cb05945458ae91112122c6d74ae982ca425c11e8d8e951705945454ae5a10a205c79286e70976413405f8be5030a484406d4a8ba12e348a431c55d1bf5186653890971b7903661208d8680df0794003806f01b1059630c8dc902c91b067a191ea8c37122c1c0c4911d59059658480371e5618640b2848b195105965848e230c322b9401b80990f161dfc3c38f050f1e1dc4245915f040e0e046f98167151605921c0c29714e2122c01b80990f161dfc8cc8787217e1244756915f0656045440a842f1e0a12cc0d08497092a3b1c2b784db0a1e0574911868d24b61e7c3d08f5510c6135430d86c1164e097428e8e2b070239ea572c61f14d7122c24b8ece82cb122c6f98e7b02ca1fde1a387fc8d832b9457884f115d10e060f083808b6b09742ec86db0b6918665c28e23028e2c245388037052e358404c91990f161e343c488151e4a208c21785850cc62c045358d2d02ce12d47f78565091214a435e85d904ba34cc6a18589150e1b043fb88610c3129ae7118d61161200dc04c8b010f16205421785850f0e3c148cc8131090e359c2b7815d14d61f946a14a6b834212cc065825d02e63bb40788f7714d543e601b816f257e406a545c25d0bb2272c1cd82ca950f158c364852894d72a1c5358a8b0ac6488c7ca507d8f4a046a80dc6c9203d31862438c609fbf15bc92c47e5806e02643c38f050f1e1dc490083470fc92df65bd8b7d0ca13bb612e91449c4729c46b7848b1d99375e13790209b93122c24884951d5a32be7a18ec6990f061c8f74c73847a388a5f1c23d1b912d4e3008b37a4de14a258fc23d1c592c26584848b25292c2611e8d329603187c57cc4891ae12b8e0309272908f)) (q (ReplayFast.packedGroup 6 0x282e5018c111376282c2428bf0941706cc14b80b3141637f23e8c7d12041282e3098d892016115c1388b7a940726ec0d98297168e280c1308a0b16922d345ad80b30c262d04138900a941706cc4dd8b471406098414b8a0b178602cc7b04a0b937606cc5a38a0304c208c417f830b052e08645fc81d5041a0a5c185830908ba02cc992828b1fe22e22501cb4705fe0c2c0d98297043226ec326863b0c9e0b545c88b49169a08cc4f38a0303c228442cd923b008a2d1426684bb14152e465a382ff061606cc14b821913762e8c5e1845d17422e447b0c48b16e92e8691d804517412e8e106823313cd2d2e22e8d88968f2fb40d989bb168e0bfc185829704320b5c16a8b4b07c62e8c10689eb06b627b25a5c1b311170a5c18482ff082a0b5c4454b47852e0c2417f841506160864326863b05aa2d1c5a48b4b048e0f8c5038fbb144a28f42ea859a97432e8c5e1879b171d2e4617f830b03660a5c10c89bb01220b6418682db01662e9c5fe8bc3169a092c10688fd090a2fc40338027008a04fc5c8811714d926ee5d089ba9bfb30342488b88974337f402d8c11090a2d662458b7a93773e046fe8ba116b226ea5b9c117136d26ee18682ff027e06cc5d18b8f1692045c4dd8067090a2f124ddc29706160c245ba828b04e226ea5accf8117420bfc18581b3052e08646fe830916b22d1c10684851756019c1458ff116e52e860bb8f6096b33ee418682ff027e15940d9830b052e08647c08f3d06120e5c5d08b58a0cf1eb48194ba186120c3410689ef13ee26dc1f581a3022e2e844f2856d033d289616b82d5144a28bc1b28a4296bb2d741068bd4a0c32d3c1068bc49f0306cc5db829706120bfc20a8f8117d93fc613889e89f0306cc1f18bcd03660a5c185830905fe0c347c0821913de08345ac4f819bfa0a5c185830900b60a2c7c04fbb93de07845124f81943a09c45c14afd86e20d7c57e4f7188d229a27b0c4c720c130460488c109bfb024421080471bd136f626391d281b3095c06c4c3588fe3cf47dc90651b79304601f8f2a98031b641d341b3836628e25b3c48b168128e62458b82811f1e24409808f20cd06ce5db8487036630b493182269383116c60447e580920b5416d802b098e03cc07a811502964252113c485181106ce1138be1050206cc3f289c1147212145b38bffa12e2e4a51cc9c1169a2d945c8909b17e127063fa8b4d08b62fc23fac45d1ec11f96140842301260b6416d80670096009a0d9c227090e2f845b58bf90fea0a04185830905fe0c345ac845d0aca059c242917f1f961dac3c68789091212cc2c28ec51e4a208c2948fef0d7a18040d98c0d0bb208c412e87e517d106ce35e82d500ce2704142888d030a06cc0da811507b603c416b82d502fe0e9c12e8c369383193418590fb18691fd605c82810aca1fd45a68bf716ca2ffc89881670f1a3c9495e885b0d7a1b2c6008be70c42102437b856d0ec11fd65b58281236a29c2113cbe118220a146a9914b001e089c3fa848517251fd62f086490c761fd437289c1090a2fa24e0c9c1090a30324e0c34705ae1b2c51c49bd85aa0b6c88e422797c23044142914b05020bfc18680cb027e089c79e825b05ae270408b89bd068e42824e0c2d705aa2d245a5877b85be0d1c511422785020c3417f80cb027e30446a9804d050a452c1138b4f1bfa2d32113c2d7005a045c4de89bb13822fc405f845b044e1dea4e0c11708ba11ac4e04c118c9a0c2c184830d1ee2067c608806721f53dc64418c118912121460847cd850a16cc3e64f6786160c2417f830d16b13cae16c82db08463fc2781c42305b20b6c0208ff097af016c5eb4eed863a0d6c7b888429dc3098405642d3806e090404e82d30f0e002c78292009dbf095c89c8f0321d102e624480b89837117453840b9891e02e475647818f0201ea05ccd0d00ce0a0460d8d091e8a115405c8e949c6f15fc2d547f390421fca71ac6790ca1389e0d780749c4b01143fa4e238aae45a26fec4570e1136f612d817c9b7312cc8e94d8fa0da10e22a9c54f09c6154a41cc8390f1535de94b8ce29a2f02fc841476988b63a5209ec1d5047602fc1a387690fa604f25b6c23b16d931ce3cd8cd28ef71d9c3bd90bc96db0d1c09e4b0982a6216a504c48d1d2518fe33a82f28b2f010c2348fb68503165c31f828114122db231fc2810c7e18cc6394a0985022f4401a82811bba28241378b0898e745e45fdc47f0b2a40da5dcc23d18e5165e140808117f50a06040805b213a024c2cb828117ae2ffa140c281177130ee2c28e709773165c040909d1d4d165e2cb809300b62ee45ebc421008637a25dcc08117f1094e0ad8252973b11a47e34253806a094a593c23d10d92c7e79e825b0c3305f47dc42819bba016c13e82810c312c2692690208c33010c23490e3010d165e84e86191612165c10b911909392c26021805b08d202224edcd0104ae387230cc08109123a522d7c90f03c2246a09ec1d5045d04ae0ab834703aa08ec9039050810304ac872909d0c3202042d78bd717aa389409e82172232123471a47f584b64c222d7c03d0c3202042d7909d027a081c7718fbb0fae20643e286bf847e39c230cc12b00b61fd209ed11b02550206040813d0d7e04ac30c911a827b16bc2448ecc81034274040813d1a351fd622a8fc6827b02046868081027a) (ReplayFast.packedGroup 6 0x59c66a45398a7211ea2b4c171217112b60ae8096821712b408580c889eb08dc913434d8f621f643fe430d80fe2fca16dc6dd074d089e03f80490ef506ce0338f3e801b07541a38039017e00347c84011836600445fc408185aa0b6c7d94011836630dc113834d17da02040d98c37044e0c341208011061a00dc16b8165068e409c518826f243502060d98c37044e0044186808102c900461a68bed061a115403f91b5056602040088f031e8609045c189bd17310d36186803700fe0b5c16a840704ba0e9c321834d0d7a052c04b878d1e4a48c4620434d85ae0b541a6430d8c9a18ec2cc830c869b101c12e83a4861b0c3412f8b6a861b2dac03f90b7090205c40ba907309122e7c5f7834d17a9089e2b481b3044e2f3401e8885236a01fc5b5830d090a122c50184870f1e1dc4810826f09ea2e0c5058c2c89eb01fc5ac8c0709ea2d3c640804d1489282e0ca888c94070c3404c488580fe211616a82db008a21123fac4811e8d089e11387f50616089c184828d110a01fc93f8802938305d48f948858616460c3fac48909162e2a113c569186e1fd41138b6b00fe28e40488481218a192432790030a351fd644287f5090a2ffa442c48709162e0c442807e85b3024c16c82db08464882442cfeb185915a661b8885008215a451c49bda16630b22b4c56916d60c3480b818510da2e62442c88506160bfc10d8b8300fe016c8374885986e15a403f82d505b6221409680ed02e62f8450e8b6b006e2fb41389026910b30dc2b48b6b06160bfc10d8885212e2e62442c07f08aa49a4159456980fe00fc2408c1124763d1c0538851110a12442b44885807e0c2c17f805b202e06e410d808490a32fa45e2834d172515a62b48b748fcb0a04059445b85ae0b5412d845a8ef704b44de41b3891606ca321c2d705aa097460045ed840e3f8a2b4cb77069a2dc227ad06117b506ce0d98b8308420b6416d8093004e019c113445b880e0e920d9c1b3147101be004806e836706cc0218f66836706cc0248b98836730dc0d9804716d50fc66f182a8869b0b5c16a877a8367289c0d9430d846e08f45df41b3805202643c5877f03660d341868c0917c22f3410684f4861b118c0d9802901321e3c3e2847d06190d3622a81b3005202643c787c508fa2704186c30d086e2f8451d8bcc861b003c25982ad1e8a30b2156c55721e906ce03f800f2256354c40184630c863cfa03fc30b06120bfc18681b3052e15a44428093016601fc5dd8bfd0842222c5ad82ad1bd201245e98219159604fc1068b72855b15a403f888503660a5c0598bfd11162d6c5dd8a0b009a019c606845b21361f945cd407f83660a5c2b4888501660ab403f888b178501fe0d98a0b04a20a5c2b4888501660b5416d807f10461e2404d8f391afa02640a58b45169a00a426380f480ff06cc14b82ad1416184c2b48885016601fc24484a1090a0d341f88fef17550fc6128809306120c3421180672296220c6f4826f005202648f2878f1fda3ffc2e3922505560aa432e8b5d07e2114c42885ed08f615140cf485185ae0b5451b8a2b14ba0d6c17088690fdb21443f643f185ae0b542f885f5146e28ac532835b07e101fe03f81b3052e282c12886130ad222140498455044e108c033914b1e7e37a4137802901321e3c7ff82a909122d742f88a0184ce284a312c56525150ab62428625110a06cc14b8a0122960bfc1858219141642d43c5877f0f1e3ffc01a82510c262eac8308b4f090e0ab460383eb182a15b479d89f7009a389a500c1b3052e15a444280b311162fe2312c1b3141642d4312878e9117024c5eb4885970606cc138856900fe06cc4428239046e2dba442c07f03660a5c2b4830b06120a2c1338a0087e30fc4170456983660b545018a3d16c615a4545878f1ffe221444582a91442280450d85d1143e07845e6488b84e62892442ca3d0d9b12148a58c088ad328f42d985690c3a2dec0d985bd11160d6451e8b630ad21c2c36c861d1722178c16b82d5146e28ac5108a630d4a198436688851fae455c2438a650dee2e025c8c27114412df603392808ad32edc5058a8b09161e347628a3d036631045c1856907d6059c81a903e96c706cc30a8b6318812dee184830d207e17ec37b819e96c706cc3068c3d0c0228f42d984870bf61bdc6164a8b9416280c0d9809b216a2a2a552c4570ed528f65db826f140601fc5b592270f1e1dc48108bcc947716141068e70944b09c45c5488b83662edc5f683e31115287611b823516c5280e5018a0b80fe2daa501c237036526ee22b8d8880ff06cc14b89bb140601fc7b0803f01220bfc16b82d500b639fc6f490b90152228444f8cf92646228c1ad8a0b01662f0a505d23b178101fe501803f012206cc14b830905fe0b5c16a8a0b00fe016c6f4923b1142227c20a88a306b62fb203fcbb703660a5c18583090516282c17f8b7b082a01fc1388a1d07c62fb203fc1b3052e0c2417f8a0b1376280c5528b7b082a1204608803f01221934324863b05b2193c16a82db16fa2ddc22b83e31712228c5128a3b004e175403f8fbb14792e2601f80a896f7280c5bcc03f24752a96119829706160c241868ba716f62de41458271030e2e24130819d15492e265d3829706120bfc20a8be707c628725bdcba7007e024414b830905fe016c6f4923b082a2f9c5a3c3e31145))) (q (q (ReplayFast.packedGroup 6 0x18ec5fd8bb71822302460f87b913762fe27e8c8bb17ef1c6445b430d861a2fce5c1848b183d0c361868c1f17c20a143664bdd8b7a187c0088bdc861b0c345ccc5bd1603004460f47d18fa21f82186c2970c0230dc0598b0111162fcc18690ad090e2fda580c2ff06160a5c11080b305ae0b545ab8b6b183e2fe40158d2b0d7a121460482d900921c1413387b917322c0455382df07b60e9c5f64447899a111a7e0c6c51a552fce3f2888b17e52f9e186845b17cd3d9e0ba8fb88e0b2f6c7b346478a920f6408787050c8e13821e0c3c101f21de2619c59118653efe2b185671bbd3eee39186969f5b10842138598886300dc7e884309f57109421084cc9f231aec8144f8385823eac20e4f818ed227c277dc23d0f712f8e4398be299cb0f2415c841c97c70cb434a4b1794b23bec20f4ad59c5e08f46884ad1879a1d0420e423984722c5a567c24517c529fe1e583c90ff929e653f8acf0a42147453c4a7f95a22b5428f8a7e959f2b3c53d4cd999ca33627b0c237162d3d6618b92b69e9b059c6bf4f4b82a605746714bad88da11dc2ef443f88fa10fa032c06501692c068fa823717591db6580876c878b14d41e290fc9e83413c2b54f298e2e3ca2799cfd7077d3ca63478f219f3e0efa78bc4810bad3c560af8e809e07057c73d4acf959e148c56a4eeb88de153a76fc15f1cf93ae605a828a9d470904813482980d620a273fc13119f7057c6ce816b19f5048629b81209c8346a46804e2b82be054c6ec476984f638ac3b48e8a9c7710842e7c5cf0b2538e6291852112f138ce0b28d4c9c5709ec64b4e278ada1d6a710c065017538761968fa683f313cc79f84e083eb07e40fa4db988aa36e270bc13908d2023242cc06102722162709c5570f6d1dbe0ea876f1ce1384609c806108ce4622705c5f3051938062dd847a947b28f441d4dfda262059c82941f583ea009a6f6c69713bd17a632b8690878717a438a83c30d223e7c3784de98d621c02572cdd70bf520e626391d08f7b162c41c47b7897643d2149c1f70525085e0498f20842b0564572419182723f9c10b82150f6e065c0c8927b099e221a3dbcfe702724ba40e887bd07f6021c3db88869bc70e6c3714dc7805e01d26c4c3471cdd357e32586450a3534ce9908e0290e300f47a04583804a076c32586450b0621c2410cf4d0591118641084608fd71fac3324cef9f3e466a674cf250fa9339e0f087b8990b0d1c7424219861e0c0410c4c81869a21723e3c6bf0f8e4b8a619c4212226432a612c34d107530562d990a295ff11f492e4a939f0645fa548c4b321812a3e2c58ede9073095c41c4a8b811a022402f90e2901b057c01e9085097641c21fbc1451bda08a21f7c72906be0fbc406925687e707dc54542f587ee0bd41f943778e3a2cd21b3c36706c20de41bb8a9286cf0d9c547837d15fd0d9e1b483671521303632d8c079f7e466a58bcf5919cd2b2e59e8f4b15962c5a600ce81236608fc6744bff80c21194021905d011213a493a92d897fb00bc1068f1697e3010c232806101152fbe6488bdb841a1ee25ebc58b0f711f260c487c8967b1ba459e4bd585b244120ccc61303312f4e0dd93228a9b00b42a64bd18aca38025e6d2b125652efe1198f1488b705d422d4a038902280a5ddc88b22e92ebe03f8bae976f004461241eb807a07aa1a4c2cf06912eae00190d2974f083401590b51e021e2c004922e974711fc876429d84660a725d0c13118652e7e2338fc68a6314c473e4b9b816e455416247c99fee157c0a681170f912e4682d878f0f1212cc7f6882323252e2e017820d00f12e0621788370a512d4e2b2816716a63fba5bdcd5300ce39025bbc64b0b292dd67d7828a96e317dc7d78bea96df138c8e34b638086423a572c03b15c92d561288b548027004c8124b5d82d63ca479c4b5b806a02625a7c5f307ae1c0a5a6ce0b1c252d165658f4b167f2b2c59f4b3d968a3d2c5658b3c968b1c5438e870f16312cfe3948b3e95971cbc38c8aca967b1c543868b1495971c9459e4a8b87aa49ea41cc0371072027252ec03720d610c2356c2b70d5929660bb91f2948b3fdc7828fc0947b1e448974a3b8b0a467a51cc16d1d4501de0168076946f0a147d64a338b4a40622bec0431e6610e433b857d0b2928ae2bd906c944f123c7104a2582ee357a0e4c1850391287e1df8f9f229d202e916880a943b15c47754a1b8a2e146423c86f70c3a46c42ed85f70daa4452505c56d1fa9280e13086d92361221612892270f1a3c9480947b994b2464444280670f7238ac2448e391aa602cc6848e1c8f731ee4442ce21090a38aa3dcd191141633bc0338a031b8e024c3dc88832296053c71584891c7243146a9853b0a8e151470884530aca08dc2f88a53110a275c50786150d7a05fc1cb87611c75282e7158a031b8e122471c85650f72024c86285170a322d440338bd1179a220c8a58d530a7615141ab8e1108a646b451985f10ca20d1c5298e170c2a098436d91b11c75280e7158485090e12247108e331fd638e24dec15d1d7122160ae92bd10761e44256809b00563214715848b1a660a0411b8e108ffb016c05d458183fe16042d645779e52026a254c72526390f76340857707b9041608181050169042627e918681c3042407084a88fb3158c8e647b19e760f5405a477b8c86440c671464382c6) (ReplayFast.packedGroup 6 0x37560f88f929b97372c4d9871f132d372e3958713133126be4d88713135d0f961f28e3f07d637521f2c3e507ce372a81ac725116d409e2428e8aa04b10842118e8b090a3a5280ec5ef0b51402e213842313363bcc48350098d0e1aa48144ff188ee305419c8ce50bfd3f9e235850501093f8e21384210cd616627eac50901093dc67b888b49f473e8c4ca89970e42264a7d1cfa313561cb44d74fa38e4e1c8c4d44f9592d225cc393896e9eff04c40794f759eea1c7439489b29eeb26b438989aa9ee322dc39088b89ec3009400b801f004622aa7a4cbe5218206948194f3388ea4b7a2d8c1fb0b61179645985e511753cbe23680170152029c2f092289e5711b400b80a89e3f19ec1794947926a0d944a34f1d86ba0d6c48740e581ca227a18bc68906260c5c3438f489cc711b400b80a9072e029a5bfc47708da09745bf4e338842108c3b492ba9c03108c76884851d7d35e60ab8d789b733c9c2954d7980761b9a608c00b1e0a304266cc0930a323802619c47d1865333e07d832f1f461a42666c15919a515f6238857c9823061c0a147cb982205a43e54ca584023dcc2fb4c4182d641a257ac4bb15e92bde935852a95eb45bc77f4af19c6634f2576caed141e1c6c3968af695db2bc457a871715d930e65c1847d08750a0e14187b49517010c2348a8a986f174c3a486e287ab0cfc1ea46df8d5219a439a86de983303545f94c1586720b047ed4c0d865e03446064c119af21f2c0b68ccc97d31abc37247cb8f96059c5f447cb9af233723bcc3cb079240fa170c0f9076e1de2108c66103ba0b843e58210980f1d3451d42f781f60bda601c74f1f350e0e2ea838287a30f441c74bfb873e0bb2404c38b069d0aee19c82bb08291e7e198839108290fd619483f5101217a2316cfcd0bb1084614c821089a30cbc38b80fb24921e7c3d28f5510fe13443168690905b196c38b8c0689ab19b451d42fd8d060bf441684d497f3433405d4bf38642491a1e0c68107812d265a4863514750f060f983c097db0cc41c88416840317dc10085fa97d3058c0b48cce97cf11f421c45818b0216b4213802684270ed40f7832504252f7630986c523c9289623f8a24965b3ccc41f4a8186ca2a0211ccf6104723462267c68b099d0f560fb83d496572cac596872516152f1623385a524252f0e2f7875e943b102c50e4bc18d161a242254ba784922e9a5d8c61f22792e6606b82e297270cfc1a08512971f0c14797439d873a03ba5c1d11318292e060ea82a51e392dfe5b285dc8b8f08fc2e34b6b8d9e1b548144b658da61b6c8144b6188ba2d823e8c7d105512d8601891208dcf02fc25d90851022205c78286e71e4a45ca3b9c5dd0bb61af42c28b8083f307cc2f5886481cb03943b94107820e07e25adc3b5228102b612f80ac832315bc0c84b598f1230e25a4c7410e052d161cb8418959f2b3c66c4b258f62067a58ec06b0b4e3cfa1f8c3f1177d2c061218bb0957b10243ae4ab789ba06722bfc57f0b59296e8bd80b48943180425048718c3a40ba415c2cd076e3c2443841218cb204844158690945b1cc451642fb8352034c392914105f63e5251dc33d1f5128b619481ad227e470a1eac3d5260921c6330837105c1217e28c854a90a30e847bf411f81f6047a422c73b072a105a177c66f05dd203e337833705e1044608891ae89a70e543a68416823b03ec25180d509a63dd408e438f871e203a40ccde91f4a1772002c005013920362598a3a8faf122c2448cca8d9b03641138bf888e70e6c3704227844e2c0222dc77b13b90ace1218472844f307c5f0807f003a2dac5f0807f108a116c11382b316922f045c7845d02ae1b2c42f42b397c201fc22d8bed17c201fc22d82b301b2089c8da847383aa162c3eb88711e3e20641b29204856708fc1218bc0844f11cc5808bfb17c200745b58be1003a0a04608884508b60acc5bf8491044d0ace159848517262f144068be888e703645fc422796d2304460141338d9a089c366804302663cac239906482670a040998b7e8d9b0b6414086cd02722d8c026815d1706122c5ca8d17178d1b3603f8b7f092a30647a181338922300a06ccbe105b202545f98c1f002216f43dc80d916b61e3c3b881330d9918ee2b6900885b30b6431d8b688c9b43bc6dc8fd28c77011c23f80a904b6097c324863b0dca0b5c73d8c09176d0b66326863b002216f42428b6b05b228b45ac42d980fe011c23f8f4708b60b64428464f967a2d1458e4595838202d2110c59517c2088411987b881b303645b54595973208845db8b61157a025431d864d0b2a2edc11886490c9e01fc22d8f3d14b62adc42284cd0dca08fc5e08b8f0d9612ec5924b61976e08845b2824516c12d96110823f176d2af611f8bc6956f2f0c5b2825517cd08861108489183d296e5ee87b8945b165482b4221844230f24ddc28d24fd1c160158099194a398a363c8531e5a2efa186c2d705aa2adc1b28abc84432e6461b8bfb05fe18ec110862113760c3432686490616116c36f821f0b2a0b546208bed0f721b1c4ff8a2d03c2296a110c9bb061a0c2c17f822117c21c1460f4c098d964072382c64d0c761c142ca87b913f2162c2428bf920ae30225eec58b17f126ee4dd830d0c022f745db8c110c9a18ec2ca8f710f722fe4159931e93770c345cc89ba97f701fc60f49bb8c9a)) (q (ReplayFast.packedGroup 6 0x3d4192833d082e005c01182ef072e2fb48468397064a41ac7b085210a3a2382177c32501ea3cac7f18bad05de05cc11c891920d6147448a42ef823a0c9407a8fe3175a0bbc7bb83ac85df3cac11c82ef124506fe48c8727123d03d67008017080e03d42f0836881eb380408e80f506f20fec1928b4901ea0c9423b846d084606fc15885f91ef2175c0df840704d50de64d6872713310da636486c51d0106fe2038325182e06fc0e184d5002e008c54d41bf880e047423b846d01ea17741928c1706f20d4c7d181be81eb409414b8227080e0fec192833d0d0a04740128017003e008c7f182bf05720b045d68f2b182e03d41b481bb06f2407410283190226139c54d4379924625141bc8c0086d3005c01190a7037e0d4c49188eb06fa30020dfc369070903d61928fe3080e0afc60b8f2b175a0fec0df81c3064a005c01181cb1e9e14041b480f5070b300467d88d886d30da446c836b12210da61be836911bd084e10988a2864b084c4518e01116e1c8c08e8025002e007c01188ab1c021c8c18981c1112e22ec0a082ef11410c760f9889c86273d840e2889485df0f347ce411d823a22e4700870d116d0b8619883c7070a106214dc47708ea0c4c1e38f90823b1ba470082e105360c7427c832505de0f644a19025084613b42818507131625cc469842b064226847e68f79121604744d342ef89f20b5417743d99c021c3c14d831d09f20c948128423127e13b42818507131225bc467908f06423f347bc8909134a0476039844302390c964c0870f12fd0c7618e870f0e22264a18ec9ab0e36265a14dce01063a0a6c284850309fa234c27889971eee26044c589430a5e03ec06a8321109220bc2b3907c85373f8c18e829b12e50c767f1822105c21ba47008711063a263c27c82ef0a0e3f8c49e850309f2005c01180f309f225ec46680d512d6108c2768987064a402c2218da6864b005c00f820701163db218ece010e223f8c170833d0dd211dc23a846d0842005c011831d0a12140c27e88cb09e23ddc4bc89850a9624ec07980d51b6e1bac29b8e390d8a2a7c6df88f511ca177c30f8bd2863b380438882e1063a0c9426a8978864b088417086e909f20bbc28384f91272005c00f87b903c6078448a8903057e021c10e431d8d46380438882e10cfe4094215831d12d10bbe342847708ea005c01185070cde40a435d83c7070a453407782ee863b4094215865d0a0e3ddc27688c7126e259c16684a3063a18c42c487b8863b0c84812842b0eee1e949288c1905ee244c1ac81a120a50b863748213204a38044b084f912aa3f8c281895b0856254a109d0251c020f6c10986e90e2625844d7850309f23f8c4b9898108562682109c21311710a6e7bb89a1204a10ac4c0866d0d3e3b0a109ce010e5640d4109829b1b96304c5a786350d3e0fb214dc213206a409427c8fe30536140c71f837309da0f5c2f98b4f23821c1c31a86a10d6a14b4283869f05c223cc1db8325120625f44648977063a252a192c42b120e266c4668987129a0c7619281f101f6110c16782fc85c324044b2896b118e259c4a4896d064a07c432f80fb0d06128c16783b30f2d0a6e7f18e010e524094847909c842740d481282e1063a13e42e282130a063f8c1b942139c021ca481284ed0fe247041ec86a10a0e140c7f185e3042625bc480896512d6259c4a485ef0cbe128c16783dd12d9084e84785ef053610ac4968907133623344c3821312990a6e494890312fa23244bb894b04270a6c340807301f6084a2e2d0251f9a140c1b983d90c6a1a7a1b9c975134610ac4c1431d9c021cac81284270846372c4958647076a261434183ed1f9a3ddc34f8ef3131e24ec3368991059a0c744bc81f3085625a428488cb01f6477a170d0351c021cac170892b11ea0dcc1f6c3ed1fc6263a109c2cf04250fb64828f7719ce24ea1b9c3b51c021cac812842708463f347bb869f1de6263c49d866d13220b3418e89790d0207cc21589690a120fb446542e1a06a4094213842305c2140c84d82311fc62eb427c83731eee3bcc28388f70b8a475449388f112da24dc463868103e60c740f180f9105523de4bd892d11ee266c49e88cd076a1a040f982cd063a0fb67e280f91e110dce170909b206a140c8128017003e108c2838f77011609ec1b98901124e24dc192821085c340d47008729084e10947ba893111f213e427683b512fe262434190b3133a3f3433589090a0e3d7c19281ef0536233c4a781a3059e0d7c17083eca1673804394902508564276281896ea13740d428188a509f2409444d88a7085622c42e8906e91e723dc21588f287830c9c213842305c20f040f788b31de622621ecc3d924bd4256215898ea11f2674215897ea06b40d470049638842109433d84cc92c3372c4b189610e222562846d24b01e9304e60989ab0e66265a609c7290e56264a4d9c675201126c64d88c12935f26bc3928719136541c634386a9044240a24d8c9b113321c644ca49b18e621c7c4d8459b8cf2166a837c427084219ac2cd506b8cda3eaa7d1ce01002e008c07680f5038e14047d1484788ee0f24423506188da005c73180a920a70afc20d47f18a821fc2827c017004603b427d80f493b7276c752501d884e108c80e4ec39216268467389428b2b007c2ca4e3f884e108c2f88ec28b5f16bc0ee81df1279) (ReplayFast.packedGroup 6 0x1a1c213842505f60dc637a86510ada020c0778025002e007c0118765115619b41ec42fb913a228c04188b5053e007c79d81df08ee009400b802305f60dc445580f50bf222cc2f38e5f0aae39921b8c57301dd0bee69681df084612446e64083810622e2172c0d5199d0a5619182e5233506ae2128423021e1382072c6610caa2502041c2950356039437480ef004a005c00f802301061d7c45584fd07b1020e07281ab11460ee414a808311221084211846b00da03bc38581df08ee11b43aa84eb09ee22dc45488a70caa493c17d8ccf10e6225406580d51fae227c8a492c71eca178c2ef8626852b039421384231de6088414a42eb94b63cea14ac6e908ee108400b801f084622cc4528e33010e0a5417583d50bfe22742f58a0d1d4d0bae45986e9084a007c21188971e66041c45484430a6e3ad214ac4230d1622a42218c0a8357039435186e901de1c2c21384231de6088423a8025002e007c01183390eae1d640d58e33010e22cc45b88ab0caa1a3c4398fd705c20a5444b889d07e60f54454854b0a5e30ba0d5c0ef0eb21d5c19c80e50d461c2c21384231de608840ef8421004a005c00f802308d6020c03688b3116e22ac448832f1f7621cc43e8fd70eea0b8414a8897113a0f2c1f988a90a5e047c1df81a10356228420a838711290a562f5915681cb03bc1d983c501de039445d87430232228c0d08025002e007c01188ab034e3e1c44b40838842108c0414119804a005c00f802307b9020e041846a81cb0f1445d80ef0842108c39e8743052a0394235808300da009400b801f004622dc45188ab113a22441948b5b1f760d641b8887d113e1dd419982eb01960462072c29501de1cf400b801f1c66021c45b88a3113a2d6c1ac837506e2039444a43c583be007c79d81f7078a22ea1eec8a3115606bc44843b38e8a22ea15ec2391135084e10984250846043c270856d23710abe1af913283bf38cc14081df0846109c77988b901de07c445a847708da108400b82bd055e226c05485dd0b863a9468c91d502c90af645988b508ee108400b8423113a17e42f38ea71d9e28140b28d1b0bc2107c77185bf116107c62368421002e007c2118623056e0af479d889b0152276c20f876d1162059472041ef87660fba0efc1df03de22da0efc8b903be03bc44c82970d1a1954158875d03e20f72158c899052e109c21186210b5238cc459806d1ba9077e0f781df116d07be00b801f1c663f5404441df81de103c2048899052e19540ef82b1113a07bc1eecf9300da38ca0efc89911361ee40eec1dd03be227c89188b083e3109c21181ef03e2227477b88b287b3147445343c786e20d7c49943c587ae382a1c2c14f18210df601891ce86f3199c5cc4369879a211219dc33709a50bee1ba82fa864b11a441c431f8502324208ec71d02390bbe01b842e85c31c441e242cf8746300a15cc7531bc50a6e3348c0685330f346254211844e2f62077c6bd01dd03368d0916a80df1f0c0664001800201ba102cf05179d07b62378a1a828314fc8e3411d8c022cfa089c15b05a5040e098888081eb109c2118ef281df380408980ef004a005c00f8023116e1c8c45540ef81ea141408e88bb0426040c07780f5182a108400b801f08463dea07ac0f5020738040898f7081eb084c07780f506723e0a07ac113042603bc0a08899114a40741e6868704424094012801f03da0cec2778ce51fb6081414b8319020622dc32a84fb01ea08447aa8be284233e4c22c88a9112e21ac45341eda03a22dc32a832d03da07bc1088fdb08360cc444891590d2a0a6443a8f6f06b2227c44d8bf3072e034444a4211852e456444841ed8caa07b414b82b9118224bc0f8915883db0cb432a8fdb08360cc41ac81ed124a230434a8f8d10ea24347b7839717e6034446d41ed9fb60c0c1e68e0a8227409408984f9038f3f8c28181be838316bc48388ff03c623f20dfc8b1114a10ac4534113842613547008113037e3e540778213067a04741bc8ad10d0a0f3420c9025052e089c5bf906f204a38048478727212a25e20dfc50909fa380408981bf1eee24ec393893e837f0b740778213067a380408e811306f22b4434283cd0832409414b822716fe005c01180f3038225e446580d51c721b144728b45037e41bc6c881e3131d0706393851d12fd044e10980ef023a044c0e08999149a13f428e8982838330544528421002e007c21185091ef5044e109833d1fc6115408981c11fc60884342821301de0474812847708ea0dcc4a2866d05c23e420e0c21301de38042368025002e007c0118fdb057e2eb405488ab1136159c567411388aa084c19e80ef19ca3f8c08e9025022612cc2158373125a0f347ed8c1508320afc483835912360c7c1084113842603bc08e811305ba11547f1833d204a108c33683731fb6305415f89030b5e2c12089ca3b042503d60f781f1125d03be109832501ea13e40778141022619242b787468283047445d411387f20d640e2802309f2071c0e0833d0d0a007c2768113063207b47ce88a11eee0a6c477814111b90a6e14d8141112d0a6e16788e111ae22f447183bd064203e460c86831e1103be0e28023002e071c077846d014e155467d831281eb0c9408e8475084a108c07a831106120f341e583c705360fe44cc895111f6153c33784e1128a26341b2853081eb))))) (q (q (q (ReplayFast.packedGroup 6 0x4044538673023622542368017014e337c0f9900911760e5444f835908420094212801f00461d4c3a688ab116e133419180cb105907ce0a98bae837711b400b811b014e06ec20984090387337c44a41bb852e020c8128227037619cc80488bb03f207cc16082bf052e40941138083037619cc80481c31c02005c08d8427084a008c38b88b70d0a3f8c28084e70ca2217c8eb81c101da2244077889f112a03446c641f9838622b20f9c1f9038638040f988ac83f30a5c8128227010606ec33990091175070e08d8083084210940dd8673099a475c82741ab8d0a22da08dc0830236070c0d582b91e5e3da20d5c1ab1159070e0d580830ea622b20d5c1c302363da404140e781ce06aa0f9c71b1169070e08d8083073611b400b80a903760e4c33981f303f249f40e188ba83f31cec3d1841a8387070c45a41f381061d4483041c38e36227c07788a11e4207ca0ddc101114d06ae3398faa823706ac0dd81c30342020c1cd814b0202229c1898891112e22d41c986731f5603e444f80cb0642046c3d2887f03e61c2c38d90630d5222ea0f9c0831c02466c3a688b6835706ec0e280830736052c08084750ea2229c189889720c60e4c35786a9113e3e6c45088bb0a9e226c29a83611cf900862138423004216a2080c1f30106109c0128017084a007c01181ab1c0207e434386a9079a0a6408088ab054222d4149872d0ca20ad633488b68543178c04186a90d0e109c21282210bde194445986710cd219d445888b7113e21a443d914e8203020c0fc83cd035644ec29681f30966038c29e8897115204040e38e1d116d0a4e812808305fe089c14b82a1082e0e6444d41f98356380404188bb052622d438a81f88527020c213842105260abe33885ce852712cc0d58293115a40940f982070842005c00f84231fce06fa0e3c1c720490a4e70080830e2e07e614d88b6835707cc0418025002e007c01187510e761d4c3a688b5117622ac45b832d0cb203bc1e18f29113a22841e48e6c81df06ac07741f38106109c2108025002e007c011889903e60a6415788bb06ea22d42f283790e161d4c3a688ab116e1964347887310963f5c0fc88b10ce230f461f8b6b0b2507e615788b301060a6445d801f03f2219444e82f9056a0f2414986f1035602d21bcc0831c021c547d888b686eb020c16087510c5107ce44c8083084e108c1ba82211de61d446948ff11c0222dc1bc81f320110de645d92090e2e1fa42ca88ac86eb2264010884706f20ce40418477084e007c211873b2276107489587e906e90de623b842708460b0415a837483e7020c33a86710c660b0421384231de6088414c8eef228e178c1ac8e6307360e645b28239123a243c48688d912360c8c0f983790fda2192041c083002e007c7198085011213fc45388b90a3a020c7198017003e021404485051159084e97c8cb8835714b429781ab1151077e32d829481eb021471940ef8a6a225a010c477002e008400f8023084608042c085f681cb243c7c48920810703bc07285bd1172020c0ef80f504da0eba07ac0ef01ca16f40ef846d002e099405440ef87da039445c808301de3f8c1d940ef87e60c141c58213074e03d404188b901de1d741eb876501ca16f40fb81df003e0a2c05a854107f10e2e04188b901ca16f40ef838b075f22d42e1889a85cb109c210859a84270ccc1f940e5810611dc23683af0bae0f64072833322450396236808308ee0ebc45c80ef07da175c7f1875d07b20d4c1e383d903be390c45c808308ee11b41d785d71fc603941f683ef01ea03bc3ae83d70bba08c42c283c50e1607dc2138421002e109400f8eb920920efc10986f30ca208748be867700da11541da82e50f722e0473743ef85aa0b5c00883c71cf50f6607a8083117203bc1f6847708da0ebc2eb8fe30eba0f5c3b283c50e1607dc0ef801f06b23ae482486f307b20fbc1d482d7077e22dc44f8891181a22521f7c427084a0b5471a43d98a822e3c10d42e5918a24d44af895705ca25521d7c3ed117203bc07a81f70106077c2368017003e0fbc1f9830506020d04199875d0eca3ae42a083f901520f641d743f983be0e2c13383a902ea067a1ecc14b010622e41f683f306820ccc0ef88a30842108c45a889b07b2227c15181e31caa393467b8aa51cb90fce07a81f703be086a1c5c46d002e0e2c053826687df077c13283ee878f0f1c4a343ef88da005c05483dd11350fb607a81f703be42c21eece81169a33c48dd43d9914622dc254889e878b1a14343875c877f07dc23b801f1d7241248c783d4876b26a44c488cf127e0b944bf43b3916216fc45a438781663a5a1b8c7bf23350bee29b8ede81eb020c23b80f50bf60abc45c88bb113a22d4459870f1dea223c4278f9924aa22c47f188b72336227c33c8fac81eb020c45c80ef01ea1d04077870b003e3cec44e88b5116e195417d82af1166179c0f9868f10e6212c2d184911ae10bee23b842708460dd2157c427084616c207ac8b901de020c0ef8477004a005c00f80231146227445a829f05f60dc415780f50e7e17e445988ab0bce397c2af8e64855f227445a829f076a11dc2138423116e0abc1bacef30bf10abe194865501de1c2c1e982af11410dc60ef84211146020c45a829f042203bc3438427084a0dc217dc1df084222744518083116a0a7c10888b901de) (q (ReplayFast.packedGroup 6 0x1cdc45d80e911460e8c61b88b70e16174c0128023003e22ac33a8fe501d61b9444888a70d4206ec92740e7804a008c00b801f115603a4451846d0152029c04188b50e6638048d080e7113e3f945fd80f481cf03a445188b50e663804041801708da02a405383a3020e039c3348100820f020c00b846d0152029c1d1818106b6041c73d410181d2228c0418427084210941088e430ca20d6c35788a081cb03a44518083002e11b404080a9014e0e8c14b85e10202305c37186df0cd230dc44f870b11762fa437288b50772228435080e4810303a40418427084a020414b88a302021a1433481191c021d2439a88b511761b341dc865116d63ff435086af1142039444f83371eb9048617288b0820300940118017003e22ac07488a3052e020c2138421116e1cc470080e7113e0b5433a90090ec6188c2c988b103e2195c15840e781d2228c45b83290e62020c8cd887f1efa3be4421889711420f4444a81ad06de0bd2072c35b108639ec74088050c0a1f9a040c0e9114603a40d58e0101ca4684040808301ce0e8c0808e431cf622d4083c6131d0200445b541018106020407380e90356380407291a102020684083812116d6060404183a311421abc1e88be90706225c33488b1076e0fd445b41818106228445a838d053e2272090c2d71141041e07481ab1c0203948d0808306b6041c5b582d5113d041e041808101ce0e8c13640e781d206ac70080e52342020c2138421084a09a41088ffd16d6039c33a8be90385039e0728269084a03a40d58e012342020c213842104223ff47218b6b020206840408f1d01ce19a48378be902422442073c269084a03a470091a10106109c21082111ffa390c78e8b6b0ec6402433880e70242246c08383b707e904861b683dd127e170449e410792220f4447640e792820db449040e58356380408080810106109c21187490e6e07e40728ef3030203a40418475084a007c07783d103a2153c0738107116e22ec44b88a7024222a2077c025002e007c01188ab116e22ec45080ef143e227a0c0c08307420bb2072c1e303f206ac041808101ca0e8404186751c021cdc3a48221084e10947ae81df060e2dac32882390d42248447e89231232246c0dd925281cb078c04184270842039415781c081cb020408081ab03c607741128e0101061d24072818082430ca409040e59c020d6436c823901c90896080801700463dfa0eece0101061d2407486731f56039c0658173068607720efc4271c75077645b889b113e22640ee81de83c7020c04083a31f1d03ae0758faa83770ee44398fd701de1bba0d5c0e90356228c0dd88ac8357020c3348118834f0e8c7cd410183c6040408cc22511590406080808101d2020c2138421084a380408c83a3034e46847fe821104d2228a0d3c1a70105046608081e30106109c212811905ae1abc0d586508233380408080830232069e3a488b68233069c08c81f9038609a644d82a31169070e721889b06ba22820d3c0e90842084403f8baf168e39ea08cc0e91c0246840418b6b04d104060f1808101d2020c34681011c0204645d790090ec618040d3814b0d7a109c21084250db23ff45d28ba916be2ef411b80371b75069e0f181011c0204645d78083034e226c0f181011c0204645d780e90d1a020c8048f8f0ec5069e0d38ba519b6390c5b582591ba5069e11b8b5f19ba2dac1278e0282031a3407480831362070c804872d0e62040208cc083010203a408c80e71fca22b4451870b01060ca40d388a7113e470c44b865910ea0f447b788a106b60b8c065818307461b6415e41e3810619a40f188b7115a380407487311145078e04081e301060a4e33a889e83c7020c36b81830cd222dc06580830daa1b5c38586710ca603a48cd8295064621d47b7826d05c6078c48d836d12b5078e0f1889a810303a40418421002e008c040811903a60a4c38582990ca619cc36b86710cd219d485786d50f9622f447088e711d2237406a8d7b1b06162c14a4299852603a4040811903a62ebc0418475201222b444a88bb053203bc6a88bb48533109c2128ffd19bd0a4e4568e0101d202040e98119010607e43988293056a1c7c5d78083201223ac28f8982852738040418673044907e607488a2838703a44ac808313622654804872f0442264a080c22112b9020608080e9010610840128017003e008c4518895115606b40e182251c021b640fc8221042222d45d78bb70102184c6668155172907e60128023002e007c45581c3044a380407488a3112a06b41ac808308ea109c2128ffd20121a146a888bb116e0ee40778a2d176a229c098896303f1089607488a301061ccc38f88b503e741c445d41c381d2228c04186d70cd238040ddc731116d046e0598cfe8203070c73f889481d306ec0808083004a005c00f8023114e07cc0d08225052603a47d0833106d2224406588bb02360cec20b88b70e161d443a9832f116a22ac07784d111521394452849f1e821a5a08dc1bb01060a4c19883691176089408088a70236225423a842508460c441e58553112e138417d88a8852707cc0418101114e19cc08d81f8844b07cc0418101114e19cc08d839503f3108400b842500463ecc26641f38106046c44a81bb08da005c0538cdf07120e64450889b03e607e4149841d0792089444e4293860e2d9411c41f98106) (ReplayFast.packedGroup 6 0xa1c0be90ad031e03262c18027095e03221e6c481090a11041308b8908d61da410e8aad07830f5c654407980f20f2c2428ecd077f12141588d0c80f30efc03c8485079a358c03c83cd090a330c52c83c0879b12141c38231079a02a6240804501510f5e5ed8e5a87a32f6c67a43cd890a33b41198cf285b312146864079846212142208079079a0b641e88f3d19910f468408cc685b30b6479e8d0f03771f34086868903750f361188079079612147668281090a11040868769056233fc6278c7319c101e603c83bf84620efc79e848519e50efe11884851e7a08cc6764079890a01e41df43cb890a358203cc06d00aa121422087691cb62f6c1e5802d00f21df440990850466386a1e5c2331b150efe6b08231077e34341e58cab0fca3a5a1e5c23109022e241198c82878f0c3c7b98fae878b3654723879b1b9d0f0e6d7879b1be50f0669c82351cf50efe72e8c8919e60ee62408b88876f29c465c41cf839e0f540e943b59c9602cc69e435d88aa115c1ae43b382d61fba126c24d13950ebe81e83e305eb061417a82a6874716cc30e85f687371bf443b40258ada0094287869d21b10e560c282f505550e3683686fd10bd03ae0758580871711f481b43898c3a45121bcc13916c5037605f815701b90dd614b86cd21ed0dce3048a5286e309748bb436d8d9615da152c207054a4864045436982de406a1b0c5b310e10d767db8d4c857b16f415e42e588d60d3c172435185be00e41a3820322aa3d3c09e8a23009a0bcc89586390c6a146a19dc31f18b90cde2b281c6865b05d477043299ece4992191cb8b0f710c7601f84812476029e0be80a6862727543dc43119af2085420984071d090c1e0bb8b1685ff350c15987b885f7317c62d82b318b90be622a84a085ef18842c642f584de40fa176c5f50eb90bae28c85bb03f10b961a38a3085c702cc6b742d78abe161a16ac2af1cd60f9c72142cf8e262992150c2a117150b360838ea68583175479e42bf80b60baa15ec42917ae107c2358a4883870a140e142b9a32e354215ac48b1a990ac6240825f16f50abe1f18c9c8547058c0b48d9c854344a48e6429fa31e3c6c0fc4299a1d6009a083c60d020d026e5c8809a852b187c12e86d322790a4e05f8185246909a6234813500262b9a112c78f042f3fb49714017802e3362108c0172059044600b811083eb005c0fa4203802e085a0ffc0170a7107ee00b86aa83f3005c23d40df802e037a013c017004d07ce12587d083e3098c2ed41e38976149a0efc34703aa0fda0eec6b906a907460af8205102220c421785290b0a1af478b41c7890a37aa0e1c6892599023e40e808f103d046608c8e04838329a427b919e837f43645fc41bb88fa41cc04982850f9a2e0c7b9831506060c3c07341ab8c1e1b1480a41a78c1e33aa0d1c6390a350606367908a8243145407785128233123c6f5410784e6083411983f0820319ec19982f081eb07ec7b940ef8cee1a4a075c01703fe080c01340e98cd613148fd40e7833e2fe2072cbc30ec9038e23291c681ab2f6c73040d397b6392a041c65506521a447cf92328103122c6b54023903633b2010c011178d007e60b8173101d005e00f80810046229c00b8221010619cc80481f900423f44700408189f2071a011c4b3204a008c00f80810a0e034c0df40818046007c04084ed01aa034c25981f90042409470088b106e610ac38c897081ab008400f8083084a108c3548fbc81a707e40108e0117ee005c041867103e5020601184b3003e071c288402383f2007c28184eb0a0a008c193832911a1008e0418023010219c4458408183f2005c0108e010106109c21080810e32173c4cf4081802e088404190091f5a268a011c66303f2005c00f80830046020406b80d5117a23441678695117e21d47b78e748103008c065808301022504468867501a623a41d082f2810307e40108e010e32038c0108e0103f21c6404040e3802e088404188c313662352040c0210106034c45d8895113e1aa44284023802e08840418023116e020414990088103008470081f90e3222ea011c8b70cc607e400b80211c02007c041869510ea21f47b787751cea19941ac83e706de008c47182cf122d008e00b802101060bdc7cd88be802f0084700801f01d2020c00b802301ca228c45a889f01021cbc07188b7112e13e43348507114e402444880f3061203540d1913b0ade2e32072c08305aa19d480480818042380407488a3116a1c7445d4021803e020c23b8427084a1c2c3a7873903f200842cf85f701020ca407282d50cea22d445d85e5077230fc5b586510d421bb44478f990bd20482072c01f01061ce445d80810042167c0fc801f01061ce43a7870b0772039413481810d4e22d444f85e506e10396040870b01ca227c67781f90772020419480210b3e007c04187390e9e1c2c45a85e511421bb48cd88070c5e21cc1b6884b113616841c6831c81cb07e41dc80810e16227c194835b100d020600f80830e9622da010c01f01061ce43a78021116500963428350803f020c00b846d010202a405383a301d211d40128425003e008c21188a31156039407385d3186e069c45b870b0e6e19f4075889f01de0b348cd86af07a20e34439859d112e153c44e8f55114e437c1e088a9112213cc43740eb81020394073808308da005c05380a9034e))) (q (q (ReplayFast.packedGroup 6 0x189492e441987f20df420984150502121c2338f431c9211f492e90c90966365c2b290f4882b0fe47a1841306fa0fe420a84190c81108659280b48833016c233844d09be13645e282490b7a004480b88670272060479d808d030a09bc1038f370c2a21b46e0441588260df41fc8281082a3742176c2ed207d1056140901710ce06145938d9888274b3c1fc43f180860fc2207c46703650fe6152803906fa104c20783f9216a1e34762878f0ee210540e344178aca18541ec441582ce09246eb8039207e0d840c2808f1d7d104e1be8039215a3fe2207c0391ff10fe61408e5286fb0fe41be86c11ac10fee7a18e9287f3122c1be83f79e860fd62438d6687e7119c22643ef889a2c741f743f188ca2f0461c43ef89be03221f6c061173d0f5e875845287970b5c75a43c78b0a2cda1dfc3bf1c1a08d470a43bf847608cc72143b38c3a16cc8e582d90bae1b3c1a9c3530a3612ac41441e39dfe20dc0f1439d9da243e4763418b9ac23b1c0c58dfe872b121c6a543898916331a0c0cbc1163a18742b983ff030203321bec0391d5a0cae01c82f58916355a177c03904510ab61568da6854b00e4683429f88ca41747748b1d1e2108a6243848b1aa9075e0eb8e0e8413010c23484bf17cd07b609c916c83af33cc5938d94831f00d4751410d8b6607b40fc40ff8c3a1b6450e40f58956146a075c4bb1a41039e01a80331b15033e80d880123e10316175829e811f0fac2b381b480ef0c7401f832d0902063c10140599a2e1ee201cc4910071015e0ba90b68073015c2d985bd090a110401c805908fa036472d8d610c3e06ec140806f0f72097465490750bae00d402a83b31b5e1af404b81d50f0e1e2c3c6877f1e4a14ac259807708aa10da037c61f050a44942d9918f08fa080c3e6809317060f1c07a8f7317d60c541818a3701cd01662de803900ae12142208e5b1ac23a541408ca908d61da402c8e7b02de09048b08fcb0ed61c143c7878b09721dc43bf837d0656075c90e4059890a358472d87cd050232a402a859f050a308460e85e304ba04343dc8df3011e075411e816722fe11143828add21061e3c104820f01fe1dc43ed405789220f2c2de8039052e1214220805708aa03148648d611b5e1ee402c803322ca32a41e0878b00aa1dfc0378dc6818b015c22a83cb0b7a00e42d985e3090a11043b48d611d2a016c01b87b9046e42d4067878f0f0e1e2c3c68df31ffe1f1478287991d8a3c940628ed1045236bc7ad804107da081c13780eb054e3cdc1f4861703aa39c443087eb03c903160678df302ce159c06280411b5e12ec82d422989763d22062cdf302ce016c1ca83eb0ace06d415282f480af0f2c2de8039090a11046b0805700b232a402a909f0f710166021846907162f9c25f83f080af16f401c84851d2a0f5c24285bd00723a5484b8d6107961ee411b90b523321e2c25984b9096a205417787b90b12161485a8787090a08dc1df81d5216a1e34762878f0ee212146d781350082016c60f8c23184216cc22083ef1be60fcc0b38ed107da0e24137839d045202f4062908321ba016402b831b06910fbe60f8c2307de033a1f9cdf302ce0fac2b381b5030a375c81f43f188fa16cc101888b231e329435991130a350fbe08190aa87db29dc04983ec81d729dc049848508820ebc1f1855b054e09bc2fc902f017603ac73b8dac87db17e481780bb1cee03aa1ecc167244e1e3c3c68fff1d8a0fac15590d503690f2e30e86010b7a00e414b848508820f2c22a8d611da21ee401a8249216a1e3c3c5878d1ffe1dfc7628395019e32a43b483c100aa01d4864806f1b5d033e80b9289019d0f2e30e86010b7a00e42428d611da20f2c3dc8237216a1e3c3c5878d1ffe1dfc76283950b2e2ff465443cb890a3a541e583d7995242643dc43cb890a3a5484b8daf0c3a3b4461182210c0201043dc8249216a1e3c3c3878d1ffe3b141ca8fb72156040c1dfc2051cf50e566f981670ace0fac1ca81b485b341dc16c43538a36160c257802685b3357c28d86390b31082e5ba85f8807300e41e541a39e2e01e60fd81a30dc100e6105807900720efc16c430d97de390a16cc2d914b2120410187f50b6612142208e7b07b208741e083ed20ea0c3430e8a77194a0d4c1eb85d507de175452c84410b6632941a984851cf627fc4f7835f13d90fbe3cf80f687af1bdc359861d14b212048d88aa90e721cec39a851b1556130c255835b154e401419a850e861b39ec2d9841b05aa2aac2e885d5078e2b1c18683d685ab0b5473d43ed890a0b641ec83c1043a11041f3c46b1f010f6652c848104061fd40228ddd19f2442c85c826f050e0f621ebc481040616cc049918f07ae32945c18bea87b3016c2428e7b0b66024c22081352236086c1828341033e151c29d85450a1e038407585f70c02396c3ef8df2818f031c87842d585aa3c646e74039877e01e416c8481090a00e473d83d90f720d446d743dd8b22175417980f687b31204101818f090a39ec3dc8e5b195236bc6f9820d005e01540ea82df022e3c3207bc0f713fd0f5e240919f1e2e19cc0fd86e0879b1b244ff40f793d60d944f6403981ee12041308f67171212143dc8e5b195236bc6f9820d007201540ea8117017e49dc6e340f7879a120410184850882063c2358769078203da0c7c09300b6377467c803f2172) (ReplayFast.packedGroup 6 0x3cf42e89056833b2f6c0ce41d78296106c0ce820d03ae3c7c53c41d785462f446ec8ab906de2b0a0cece4302da36620c7ca2913ee078452841158aca4ca2028c0090122120486285bd002216cc30f918f04be4ae40fd85db0ce21b8408680238a36129c16c846323a500263dc802300723ab40118d0d004600240288c1f1846038c8f58d6080a70d6c1af89eb0c7e27fa028c021004608f4654800908fa4ac40118053183e35f43c7878d0f8a3c94028802302ba396c033803500420f042d98115031e067430082911e6d067661d85d6831f1af436c901f1da104560118021043a0f042d98e7b06d23b4430e8a770229002601180091d2904561a382631e9e2aa2029c02300123a5490b8d610b66187c8c782970d9a1254028c0e31d8d00260118d0d004600846548023033a002472d8d61049242d43c7877121750026010819d043a008c1e08067028e00e460f8e5b049235f43c7878d1ffe1f147628f25001211548fb91c723b2136426f8ec700a239ec21081811da215643db8daf026205cc0f5912c80a3476476391c723ee396c60f839d03ae077c6f940099cb609246be878b102a1dfc3c38f050f1e1f147ff8067007a47a479a8b8b111212cc08a8009000e01440298daf03ca0b7419080f1031e3b1c8a58feb09b609bc6f989f5054e0f7c17e418f831e39ec0b988351be5063e79d826f031d075e2ad83ae833b485c11e8023052e1b340b28455004235848f5819d1da2136c58e861f1afa1e3479281d71cf609740ea907904de49e20ebc16f0d924b0429585550ace12cc25d8df30a1a04c46d7419d9e8a01a47f485a509b616cc2b6904b0506073428b8181033903ee24a8d3c80471ee407d80230042031e2458c628047121c06380fb0046075c2b185bd00220a84214845d09162bc46b38d73041a136c0f881cc83af03ec01082a5018e008c0eb821d05aa10a422e848b15e2359c106856f13ed075e06380fb054a008410e81d700460b562de80110543122c5c382a083af0b5422e8429091604945788d670c2a08340eb8d7285ab122c69642a58046187c06380fb05aa117415242d582ca187c152c5b3231e16f4008848b054335340718d6681f7031c011802101f6485c8a5826f191642d41248b8483e306140a040fb8046031c8a5826f01f5077e26c84df030105060ae8ae081f7075411e90791af9031e2438389004603ec06381410c7903ee22a9046818f008c1c480c7242e16f400880fb02833fac68a40fb804203ec1e8821d03bd03ee01780fb041a33d207dc0211106061405b92b11a2a08746718d010282436426d89f71e960c6c4fa850322d21e0407d8fa713f9077e23189f083af15b44fb41bb82e60d1207fc5630541038e6848463001e006461c40c78042314a037c0c7087d008e01c8021054a0cac01180e300de10a403bce53043a08341f3406f80420cac15280230b7a004401c848700de15942b181c7012616cc7458c0b1d6a3afc23e8b830c3a03fc0f8406f812616f400880390b663a2c6058e531d6a11f485a8b830f1a1e2483a8f251046369c95e90f50d7a12cc2eb82f9086d008e01a803901c6121c037845d050a187c75a80772086158c0e3912f02ce1e343b58f25150e008c1e3406f850a16f400880391d1601dc2b1861f007216cc23e81bb00de08c412e90750bae1af45ae906902de366a071c039193d01de75a83611d7d008e12e8e72804300e41be80770042120401f90b9171208c41308e7b00462f5470f40239bba09bc67c81850296077a010c1d707f201dc1be82810042038c01182d522fe1e1c3c68f051e4a3d0c1d48e2885ab01dc1fc8caf01c6075c1be807707f20b5485a878d1e4a1e1c782802305020ea61d480bd10690ea602092990966119c571813501e62c74199821a8047038c0eb83a900420fe403b837d00b60fc46c5802322fe11543c6844d1e4a136c96b8e2887e332bc85a878d1e4a4b5c6d743a980ee0df416ac2811cb5038e03b8d0c8043075c1fc807706fa024c2de80e305aa008470d83f115fe105471484b324da362a16ac0e303ae0b541fc80770752105420983fa882b119486444138492059c2ad905b09662bfc74a43a981c60b54124803503ae06841fc80770ef602743c3878d1e0a3c941d48f4300ee3b1a1d4d29909662bfc7fb8d9e85ab075c1fc807706fa0a040498be11c8e11f492e846507e212cc72c90c921c202fc6ca40e383ae06841be83f9256201dc02d8281012616cc5b48cff08fa497493884652146038c1f884e9021212fc27190f1163a400468590c903f61ae4359821b02020ce40a9855b02f60ea43af82d51529075e1fc807706fa0a040eb8dc51c1e33b480b8237030a21b44338d8a83af0fe403b837d03ae34346f98249202e06144338dfe83af0a046e79017030a219c0eb43f9807201dc75642ed80723ab203bc0770f7104965ac917e80ef16f4008837d00720bb4240803f21722e2467c8ddd221601dc130828710123d1c1fc8bd5024a071a1fcc28117aa394a092c281181639cc09283e3068e086c19c8a2e85db0df414083f90826105420c8f43152e42d4124878d1e4a121c02d8467089a137c58e92131e86068495885bd002216cc2b292bd082e2f9435e8edd1b6e187453b8ae30632067c1a0833905d91066209841503420fe47a184190492121c74e8f4b08fa)) (q (ReplayFast.packedGroup 6 0x2440fc85170c3e41cc8c78c32809f002403b80511406296403c80a92476003c94080ad1c963534754804f01fd02b60569085102a2094069848b0fb235ca069d2d11cd502b62458d22815300240288077090216cc04881f90a2e0bac13085bd00224ac498785a50ca21b6c0f285dc80f300bc24085b3012207e428b82eb1406098452c85bd0022187c02b82b120e62ec48c785850db619442d285f70a8646b4225800f08aa02b40a580791c0e37846c0856303c501e62b28773056901de0108e5100f200240288a59007201dc023832d038e3ad43e48da680ef01e400480511406008401c876908d601dc10e8e53041a27042ba8bd1159101de52c8057038e121c03b40798012014403c809f808e48ea03cc00900a227040048051140600842ba8a0317a216f4008805304c2087403c80d3155e08cc725407994062f442de801100a61204017826114b216cc22e8079041a08cc557407980f218043b98d9902c6374203ccfe109763662029c0910902431450182610b66187c14a90731762463c5b886db0b4a16643288047094e0d4c22491d280a3014402980390042327a029c0090b7a004404f80a70122014c0288021007201e402380d7181630e422a80a881af00e402880531aad02a69228e52814f12042d9809103f20bac30f825f231e03ea04fc05300a20bba03cc7691ca649146ab40779b4a1e747444053807201440108c9f013e01dc0048481040601e40ee803900a20ac41df8021043a394c1068053014e071a029c20d0fea49fc79e912b13da09bc1ee804d00a60a9c53487e308aa1dfc5c540a7801216f40088091007215946058b83068e070455f409f80a200e4739407980a2008401c8c9f00f200240288021007212041018e730562394c10681dd0902024410e83cb038e1fd47dc8f3d13da0f74029919f13de129c1c9851b03f603da03cc03900a2008464f807780a2002401c82b1004201da028c021014e031c03c9263004201440538079192216f4008800901221204862851705d64ac4010930f0b4a19442d3821d16a2476426d8455013e325c6bc8c6c813f132409383190d360ba409b850f0686282c07840798042029c03c8c63092a32c203cc00900ce024424090c500f2011c23190c707dd01e60048481004201440538079061a322c65882d718f21fd41a88c6c80f300240488481218a0b640108051043a019c05385b3013e32dc03c8f17229627dc2f881b309d6114a04fc0910902431416c81dd043a019c30e83b3233a20f4022809f03f61b5428d82f313da27ac4e484a706c627cc64684bb18cd029e02880d7014e16f400885b3062e038c06b80a9005e0ad422e848b1a86348c0af86e6819f065c37f85508153014406b80a70b7a00442d9831701c6002406780a90ba6014406b8021019e18740eb821d0916350c1e68d7281f704340f840cf8012024424090c503ba16cc8c7805101ae029c28b82eb0b7a004401084db043a20a410585a50ca2132406781f103ae03ec2c28f170cd207ac2b781310a1d03ee1188b610569033e1b08fc3039903263e287990001029e00480cf03be0084004848100a2035c0678047218e029c0d085b30b7a004404890c51abe415c2c882f3043a0324034806b041611248e984a70a361acc35c85fb05163f0c18083c903f606047d480fb01ee27fc4f289ef228627f207dcbdb01f60352064c3530d66118c2fb8201089a43ac08880c8819f035c028800901221204862819d0c3a01e416c92830462122c69e8d431ace35cc0af8347019d067614882490b66035c028800901221204862802105b23c5c41e81fb00f2146c36a84a705e6068c10e809f03c206742b989f30a3e27da148c24900a200240488481218a00842d9817d043a0b6478b80790daa0bcc71581e08493035c0288009004201140d1c091090243142d9821d05b23c5c0fd8f5306a601ac10584490346075e5ed81d1891634f20d1c9ed13e211746c440d781ae498c00480d70346077c004809109024314033804706a61acc2d982010b0603240888463238d068e86380d78012024424090c501ae07940d180d70c3a00840288009012212048628067043a01e40e8819d03ae45548a589ff1e9e17c44f681b308a60dac2758e7d1d0a15744fb41d78aea075a0e8c009090216cc04890c500ce0b6406b861d00f2177c0d1802100a2087495885bd002207441248b9b016e2724182809f019109260be89c88347035c30e802100a200240488481218a087495885bd00221fd420d81a316a2005c28b930f0b4e16942f881bf0ca20ba409b869b06850796033914b110617c496141a380121fd402280910902068a0e8c48701a9068e03380b7110610842c1821081af0084028800901221204862821d0b7a00442d981e501ae400c0e840d78122120486285b305b2068c78b883d013e07ec7a9851b0c72129c17981e1033a27b44f989eb01ae3e120f0c9cd13b207844e441e5801201143fa80510122120486285bd002200842d981a303a32d4400b8f4f03ca07440f8c5db1f2e4ae20e8c21d005e08c40f58bdb061a034c735856308ba07420f5c231083607ac2c28b6113de27b41f28c8483d73c5c370866913f627bc4f689fd0e5e32120f2c009012212042d986f70746169406286d51e2e19ac71341a380ce024424090c50b660b641d981a283bf) (ReplayFast.packedGroup 6 0x1bc6d74021890e068c23e870b0012008407d80e31cf603fc38383d31bd2130418085d7224600e499540e380121c2c01080fb015a068c2ba848701fe1c1c2608203061e0c04071821b0b2e0f0414540ff8012008407d81270dd602b40d1848708fa03d40218469087213e407f4021815a1c2c2ba81a3090e0024840802101d339ec3dc80e91a1901be02484c702e604c40378ae6845300d462040f5843a0f0456d40ad801202b407d81270dd603d2056c1270dd6002438580ad1f4a156452b40ad8346420411486eb001202b407ac55904a502b611486eb090e068c0048d0d0ab202b412e87b901ea39ea056c47d0e1620642ec80ad166a16443908a3b166508a62438009054208a452942a1890e002468882290542097473d8e2f01eb00d407a42a1834611f4385800910321764056859114762b5457642958582011c21f84f714d10a4610490f107150a2e5628ad70e4a2b62129c70b04a5098601780c8815b02b41bb8b0e83c705640ae8cd68347068c76381a304161c2c029857500120dcc76d41a384c2121c0d18e7b02d2406c4188f05104d068e105870b0aea0984243800903c6068c24980091cbe0a2c688917f0f1a3b14807428b801229645228db2834715843858e471d32182c1f586eb0345078e105870b0aea09842b084870012097414582950dd63a641488d11090245e452c81e285231bac2b0803702ce12546b28281195a44c4834878d0e260a4214ac70b03462cbc1ed8fa5247a031431682c2851709842b0848705160a54240917914b2124c0f1c2970d9a00246158cad1b66058c88081e308aa11642c28eb10b6a125426c91c71ac90a561458261090e124c00485611a2200dc0b384951aca0a04656913120d21e3439482919d8a436a145c4870012124c74c42618416121c6f94253965e13047d282030189082e10582491d26094c73e86c902be098468587f51b5a38a425d8b6d19d214aa130c253022639f2129c9c11a1600dc0048ecb1382342c0ae82531cb208dc04e878f0ee22efc71442539382342c1b8826f177238a2124c20b001230c2105c493024d04f62338524824f121c09340c985be08ec09e834702ae41443d780c90f55068e59784c11615020624384890101049e0048ece81eb1b240d140e984a63c9c1b440e38012038c2608127004203ec07a81f101fe03a451d41f1843a0f044fd40f58012130407d848501fe002407d847d147613542c884370a06118c0f88a5281c70024093802101c6002407d820301e903ee10582491cb5008623e825d080e176440c85dd0b2200842db8fa91eee0c0407d4127824e002414580e30982098407f428b824e0024101829104c203d453184d505150a467bb85d920ee19ac7d48a3b0602490a145ca4f072e148c4ee41278012097420385d920ee1c04010866b024d09861058ecf092e3582124c60b1d9d08ce2448c98823b047468542298ab23b2a105c6150c1239a2101c7070e020c0431a8fa883ff15b426b41f18ac6156475541eb8d6e202a0f2c167255d02b639480ac81df1a2c07740838e32020a0efc30b03bd0786242822881d311a407441df862a3d620ebcd331bc1068e0b7906882ab068c0aa8da68383071c6f341a382b233420cec6870d66194425584a70a2106062ba8053148d049e51d812682230444270407780c2119c7b1405380ee014c2ac85671be101e6030807908ce2c7493340e381c60604394872f14cd060652087211485034e39380d281ef2f0407b41279f9a0b2a08ec495198504362ac8e92814f029c76840ff94c229943868a6281f7101c92140f7a186443c18c40f5947e0b3c53140e394c629843928a3e8023004473d40d78216009a069c72d0e662c62062cb2b018a2cc43978b0e818b1ca43938721161902b638787271621029e754845d1979027e01b8fc880f31a2c77e407797a23b42029c56510c500e657e8b0306b62c1a011c367151a2a04541401180223242010cb3d0c9e2b2c08e87211635004622e8e6e8013002400882ec801300840088ca90f720044011807700a6002401c923b008e003c13080910902431422a844d09563d1416c851b03f64a0a03bc039013e00240088023183e00e44e08a0304c2296401083c1043a024424090c500f20b6403b928308aa07ec07a91c680f34ac400482610122120486282eb0a2e4c3c2d286510db6079495c40778aea0f141198aaf07863efc74d40398012024424090c503ba008401180110782087401c8e7a80a735849228e5a8047002414b86cd0562120412f9073176219c430f8091218a00442d9802314b2014c02b809f018a01dc2d285f70a86112c22a83c31bbe43bc6cf402380120a5c36680910902097c5d881fb20e64314053802280ef00446b0404f8f92347a01cc34713d900463dc80210072013c0088c9e80a31da469f8c948023013c004805100ee280c048803900f202b4023832d038e034c2de801108aa302c61c40d38aca3afc7298615041a0fac1198d6c815b296405689c1038d02b66d3879d1d1501e602780090b7a0044028826100ee12042d980910042187c02b907300f232940e3876908d607fc2b28a46809f0084004805100ee027c02780ad1406296491d800f00524a046458c6d197a325c25d85630c2a3f82056c2b1018d02a62b28c7e809f0144027809f813e002203cc4810b66)))) (q (q (q (ReplayFast.packedGroup 6 0x288413882731ab5010600980e30562082a009c013210e02b402080130b2e121416e40ad80823abc02081210025010600983290026421c0098597015a010424280d1891634da056ce5b008302b40098597008203447a1848b090e3312068c0ad0026165c0378040815b004c2cb804101c602b48438485091634c2056c03517b901060718611015a2802009c0410516004a020c041002603442428e8d1e86121c74f40d18026010424582e28083004c02080e3090a18547458f43090e068a037c48505f1010600987e5090e09a47a180f48027396c76680e30c220104708813900de3a1c36280131b3e03ac0ba91ff046203440e9856f141103ae36286110e16080a009c04101c61b1430880eb0026298a075c1710e1639ec371815f153101be07186110339004e01f8171014a04e41cf839901e203b415584f7002501060378041070e358a020c06f02360944075804110b20ab2075c0e301d602cc856810d1b3e1b145ae40eb9a92348494380eb0d8a36e479c42ad84a2038c30882ad016642b45048e86855b352401b8fc08237046c661406f8d820ab468680e30c221b1403740d1861a0e647d08a6f1512034456f430d94e62bcc54c80d107222c0a185cd231af208542058d42860b0d746ab42fd890a3af217cc48b198109a624282f4825b1af421a401f825a010423484c7064a09a4009801f01e50b762458d5881c7038c7a180e305ba121485682f4823b002408e42ef889a485406b411d9c220472173cd49092e3a6216ec0e31e860ac685682d4855b124475742099986124468141f188f207fc82040e381c6384416e411d9d823ab2071c08301c604740048ed109123b9a08ec4690b2e04e40048573099e08240f8811d090a330424a8d0483e3010c2348be7096611f483281f1090a0ab475a420988d204e41c58bf124ea484a0f8cc1f08fa41941c585910b1e082432890a90d9e1774118818a81c7038c16e84670106002429280091dce125c6b940e385ba020c0f88cf505ce15cc004813d1a3634543068cc70aae038a0f8c08305ba07c472582e710ce0ac473042ed890e30c20f8c08305ce15cc16e808300120bb47538e9d0c1a07c2176c00910ce122476d8e131b7d0b9e004842c85bb0b5c04142d9a09a335216bc00909390b5642a8eac859f00fc5ea428b89160ed20f6c06107e504466af8f22802b0a2c01f80910ae604e470b846916c6005402f9093022103360ba81ec8107020c24380cc8587118c0b980490262131c69d843d0a2a006c7788f3e8583102c94f805b02e602dc133821b1e760b9c8fe83a50da20f3a158c5570f6e3662155c13102e6074a152c68908a103360668e5a82df155c0b742a397b62b32027c04f038d0a860598c62853b12146ab40e384ea038a125c48b1add080e3718a628223145428984a50221033612580cd01063a540598202852b05ec22d40cd819a092e2438082845305cc69d41f18aae294a0e4c21d13cd03360668ecc8243165c2488d6281ff452c0e48882819b048407f808303e23b44194819904521ee412583c1043a118c066826d13cd03362b98c23183e102c0668203238e47dc26c8ffc83e304840f84253843a27ea090c0ff0242020a0b7c16f06d904862cb8202823f18e45bb40ff81fe11fc048808304a6118c53491d3098a3b4460f8c230406019c8e381b30212138c274857b023e0482145c47f24ba49c414f8bfe83eb11a48068fb9008e024402d904516c63c448be81f501c23882101c4951ac104be198912281ff020c12980ff1a1a09446f98ca9005604bc3c78771092a35840338f3b04de08ac0058c6a81ff343412984650086020c12880ff1be6080c91384b30f1e10f42c287b9006a0a7207fc28b0966094412984c7052a37e46bf816b1e7243d43c685551e4a14ac8b886bd1cf6417450989dd0a0203fa14ac28b0966094410180828517094c2328043087a16141288df3044b08949134253810608a62468eac8407059c2ad905a820300ac8ee405380a6294a06ac117174d022e8b18101011502b6125825119d9020e7308ed9010608747638613196203544fd40839d8e020c05684851c223ad20d1c19d1d3902b676c8ec7090a068c75a8467083e3b1c2428eb50c26020c76e8e9d185a34543dc857317ae09445478aef1db602b413686bd081603320d1cec7090a080c75a40839db2020c0d18ec6824f118c53491d3036615ec80c4083810611fc7638613090a37ec75a82031962118c87691d3024e36dc08b8a5309f62712101cbbb01e9020e76c8ec70106068e74e80b301e906765eb92fa81073b1c6188ec71a2a020c07ac48b1acd020e76380f50c26121403f8251016e3b7475a8cb108c6019c8a58883025e3cfc8e387b104de1e3c2fa927b1fda3ffc532869d1eae0aac0418a6081eb3b1c07a8c30824f15946fd40f59d8e010c14f80f4823f07ec271875b0d6206740fc40ff872e1d9207ac613038e1214682833704a203a60b38b91244d038e1478afa815b00dc128860323cd01be12885c904e2441c69540398a3a10c2010c0ad090e068c23e84290e1600242ba81a1024e1bac0108fa5007203ec07a806d008611a409c8439164629d427c84e316762ca4197811f08c21e8201cc1a3015a008414a848701d2068c38580ad00420a5435e85750aaa121c369829701b2308c3dc8d0d0452) (ReplayFast.packedGroup 6 0x1ee2035c4631a12136c2b78fe91782003c035907b0b5610ec322846f1f6a152c0cb8703226a04a46a040538246478a027c053009e029406f92631885037e17e80a5809e485c029804f01c20294004809325fe3cf452a825b069e037c60490a081c3013c07080a5090e071c19b802b02ce032c24291310f1a3c9414286cd1d7e302c75a86210f6a1bdc87992bd03e239cc35e86991579038696d84851d7a400c62140df88fe07ec064c59d1ea2467a052c485242e0292027c48b009d022e04584631781013e029804f1ae212140648d568197158c362906881931b342318bc107ea022e2318b1d0ade136c7f480cf0b4a04a41c68fde809f013c245808a8157136c2b6850a809f122c6b8804f0156331c4de878d1e4a09146968565019243cc6a140c9937a1e2441181ab0f1a3c943c787711fda0574015856525ba41a425987b91a4635cc024862108124bf48c9826f0b7e17b4164405d80ba323a027c0ab019600b40ac817b009e332c69785650f9241a44eb8d6b0d8a15b46ba404f8156032c0168159019205ec2428cc1066e013c83489d71aaa1b142b68d5c81930564065817b198e118c4e98245035635cc310849b052902ae36680ab008e480c23f8f472102122c691802d01be34d40648d4481bf0a7423f809108c629a48e98bc1023e19dc80c80ad022102ae24580aa819b118c6848a691fd201ac83d40ab9ae202ac2428d5708fe43b469140ab853a02ac69640ad88c6474c534847f01223fa41758a2a81571b343e4847f01222e1c6b384631fd20bac5348a2b23a502960048eba811735c40048d6e810b01dc8e340538912014a03bc06709be136c210406f84be12042f080ab008a05f202fce8b25023a72029c053056901761a38c2480a7121474592171d4d009e12087f68043141427791c6803f03442ba8052802b016c04984812212377485c831d051a412454281fd01bd004e0098021002a3d0c02e80271ece4bfa009c06f00421194030801f002a004c068840b008615cc03b808500121b6457f838b0116174493a805f074d021600980d1002a02b4313406f8042165c02e8027002a3d9c037401f8026007c068405d8026034400a805d0c4e1b64010847d0816010c042801300ba189c0688021002a02942b886d90816010c110813908d2133c14886f50ebe1a7407540a5893a017600a801301a202b402e8e53090a009a02ec027090a00245aa801301a2008400a8f670086180402e805b0582099c79d901702aa272c13781b914be482a02ec269004f004c068801500ba189c36c802108fa009c20580431d5a0216030846515fe431c04592710ba2163c2b98f4300ee0e9c6a7805f87a640e496c405d802603440138015015a3ab2013c0210b2e215200ac0150b2e008200fc573003e008200ac021008621640098021004e017400a838b0ba23cf497f401580ba009c00980d10ae6008423481390086189c97f809108fe29a400a80eb1e7a0bac1c186f708220f8202ec0270042004c02e838b0ba23cf4686405d8042499410480278042004c0688221012a11a409c8573099e0de400f805f00ba0ffc0bc4021814a021401380850fca008472540858042074404240a5810a00845e540858042396a020c2731ae1009e004813c8043010407680f1004200248568ea080430084076805b007e02440098139010a034431380cd0ae602dc67c8ddd04ca086c85880a50d3a05c46f2903103b6009c08580e10a1d03c601080ed008202cc004911e81db008470880ed204e0102076c01301a2008401f804101da12042b480f109160c2a078c48b060903b6010801301a2180406680fc8043008400980f1229603d400480ec81eb189c2f8840e81e3010481380210166002407680210166002402090ad100500860208021090a03c46a38f43072903c624580408043010401080f100121f5a078c0130c4e008402080132352034497f841f1e8615cc056826d19fa2bac2ab8d148043010401080e3801200e62458af88043107c009862701a21804242857300720084056c221015900e667e80fd236e3d0c3c78fed090e39f401c8ed880434c2c5aa80208083038c08e804081c7038c74a40eb810e023402f821a81c7004c0688041007e033473d8265014a05c46d7816d1d9a2f5c3658af481a318ac00486288083010400480d101d603b407140eb80120b9a068c0410012034407580eda15a04e400984672296471c0d983ed011a1ab48ae84d909be18a434e86370ae6111a075c04101a2038e85682d681a3343402082d508ce018400480d110f23592068c0090026180411b8f43236e1e3c7ff8ecf04ea0aa41038ae3031501060098627008202cc74a404185aa004c3158221015a3434009860100823a52056c06108ce113434584df163a0ffc2b984d91e7e2f1409c8ffd01ca1a7410d808c8083386473d91b70f1e3fb4766803997ae47b2010cbd714a22f5c01c85cc802700840568013008200245dd8f4301010086020801301c63d0c01040ad8082004c0718f430415010602080eb015a034424280ea8083165c02040eb815a396a020c0ad0026002407180eb008212143048e5681d7004c071820b008215bc2b18a52815b02b42cb80ea815b004c0768009015a038a076c38101d6165c6b0402180423b1a075c0130012038c10590ad008202b630a8485051e)) (q (ReplayFast.packedGroup 6 0x446a6405d8022013c018861317b61ee401790590f8d012e02e80110096400c748404b80ba00c4008804f0c2637842b2805f1cde093c025405f8022017402f8de081bf47247f7405f8f7200440278bdb0aca017403384850062184c0f9826f111a061406f8da102c6045c3c0848700bd037e02e81770022013c5ed8297043a1594018861302a629f453d848701a215b474e405d824e00c202bc297043a0a8a025c169089d010603989b4806312140188c9f090a00c475d8009090a00c475e8011009e041c3dc4031809600c402080090315012e0188cb8808300c465c80090022013c0258009002208ca018c031049600440278297006200241478bdb043a27a413880408073011c033809308c636f41774031806200e49864051852e08e41338bdb0391012e14b810a806300440278297006200240854039a4c600c60088ea50022013c00482cd0f71009e14b8bdb04a50046245805d0062037c0288031085200e4008804b004e015c631825b242e354c52a80630ed211ac0cf92c50c42060202bc05100624c0a028c031007200440138485009610a402b83371c4a01446344057806200e42448011004e121402b92170062318a02bcca318ca05c403380b51c4a06148268c6e804f1214018803900ae01740134031891600c40718b4b0f71038e02e8031052e0b8a06fc297054101760049301090a002402e84891d79031e0fb8bf880bb038c1248031052e019c004918480af015c0188e5080af00e4018804f00ae11548ec80c680af05541db8c528097012c01880f48097004401c8031009e10a4025825b00ae107c65c87b917ae08fc508404b807200c4027804b18a600240b7404b8f72013c3668031007200440258cbb092e318a025c4290126019c02e804b05de1154801803d0912078c09e405d979a101c155810316de037a013cc4d194209ec5384011802200c40b68039004e044c00480eb197203b42b2805c81db00e401880ec822700c401c816d0022062c013c485063e01bc0139217038e0cdc02e8ca0804f063c2b2848900ba32fa008c03102da00e40278027022600242148137002232e2089c1130a6645fc3c38f050912324c4138cb4804f05b40188039009e009c0be817f112610a40cb800909060bac1aa89cf02f248fc8bf878d1e4a15940048213257905e66238c7b18e22ba40bc8164804f013c018803902da065c0d18565001205f42428027033a32e40188245009e002410992c0804f15940138c4900ba3152013d16114e21e3c3c38e810ee23c1401341a38012311c63d81c716fa29c20cbc17d032d067622a91d91899065e2448c5705a6324a089cc47022631c20c7c48918f9022e2458c60802300440458c52826f04dc5388cb2831712242458c6482fb057c0a98c7082e311548ec8ca282db00c464880311ca200c40b686cd009e00e487b8cb902e2090c0bcc15f0936126422741718852122c17d416f803a32e20b6c03102ab0024980413d996a15e47114137890e3142092c627010500c60188039809e00e40048dee807302cc0e84031824a00c40278485007204dc00492171d6e295490b800908ba10a4821813d1c4a0b94740413780621b34092804f00720bb422e90f7026e05540378e7882ab071c3848e25251904de4418185229609f4958845d21ee024409b825b1c4a1224987907b1c6e456c3258155090247cc2ef85b503f20e8415b853b02da1594384818f1b2505b68268d8482ab370c3ce8e08826f220c0c2914b04de01bc78a8e81091238f411d8d26807300c4027803908ba485c15e410f80ce220c210810f07ae084201cc039024a00c402781371c4a117418981552296220c1378185209a1f3c6c94155890a071c3848daa826f117418987b905663a0a01cc6cd02de00c601c8009091635bc02780390916055422e8137001200c422e8429237a10bc40a8825034e0c2c1888d2482ab122c092804f02aa34b42b28e2500ba350a0aac04508ba480c17f413d890a071c3848da8826f34b43848d22824b013c09e8009026e306c986813d009e002409b848518363aec366804f027a04dc22e800902ca4b6c142803108524ac4446930f030a169c0ae84ad21b21dac3c3878d06363c147628f2503ae159409281b50a5207bc0a24137809e04f436683892592002468c84851a0e410c14292b116a2223498785a7037e136c0c2803108ba338c16c8f4b0aca04dc8b484b3004a34740d3905510b504f60b6813d009e1b340aa932d091205bc22e8031095a1e2c3c68789102a3c94411842f0b0a05c412e8b531c0905c622e8031095a1e2c40a842f0b0a1e3479287871e0a1e3c3b881e502e2159409285290c021af42ec82310fee3a0a0b8c0271bb505be24490f7188505b6027845d02ca05562448d1a827b013c2448c1b1a3504ee1bd81e8824f16f40934139808a303a091c2451a55048634582a4823b16142e340f194d213fc8cf404f809e03c45e5405d82a6090c02e40f181e2013c72540f1809e03c49318a96823703442f7869d246d04463388f30821b100c229408588c60212085c4630a4903c60e8804f809e03c407ac485193d03c602780f501e103f63c487a9262644ba07ad217018d03c60279300811709640b78cb080d7022c03540ed89160cea075c48b18b103862458c44809f122402740df979a04ec0dd40a5847e) (ReplayFast.packedGroup 6 0x404c834883100063c14643403f8236006413680090062024423f82eb007e186487680c900c100fe00c8c35052e03641368a25019e05bc056803e819f00640f5845508c6033a0f5c01903d62f0405641eb8032193414e40cfa1de0a72055c1fb02f205ec08b89b5138e3f6409f40a7822e0fac6fe40618922074201fc491021500660c8800903c2033c30d801904da00247a1801d00c100660c881cd019e006422a81ea803307b406780950012186c01f8bc1090609b47f48f450b4a00641758061096200dc14b8a71044e12b4328878d09923c9405580a71612046a055c699015508064e68f8b13bd07b630d83ed007d07ae3ff87b883b72cb40f141cd80120782067c191001209b406781e1039a01b403041cd839a3d0c30d41cd83ae01865eb80608357088c55b9010819f00c40f080cf04121b2c20f8bd70356188490f41ab819e2f5c20f820903d60d1c51a40cf9c4a00fe004819103c207cc136803f0c36136c41481ab0ade033c0ed9085102e3c9425d8159209a14ac0c286c5039a04520edc56f09b611545e08f45042604a486181590a261a7408a86c517ae2bd20d5c4bb1fa6046a0b2c6f70c4217ec100827f07fa1a743d341618d3a145201fc03f0c35035e14a812c80c3107c008821d13f100fe093819103c2107c01f806117ae02543dc825717bd018601f80af02ca07cc00e811b08ce484c2cf8bd708823fd40b0878f14ba3fb43e28771096e12f43dc825705a207540ec822f0b961a9410887f3035500fe0938191083e07842338b1d178a076c5eb88af03da0184018803f01ad077635b81dd03f1032610483550192302214ec491020d0a56300861101050a465eb8190851f004c0ce417382e6459a146c79921810a2e0bf8cdf13a109f60a98b091066023a03cc18701fa1eec03c427582c2092a136c495024109a685282f30cf6467a12fcbbf0f71043e049810e804f01b40134015a2f2005212ed0c70585094e0ad8d6883bf0c0c0ef401180220f02073c01101cd093e0088ccc849700447a6424980223c0a120c011184d08ce0088ed28437004476742138022307a108c0111841082e0088c288413004473d4203802234420ffc0111a1d07f60088df683f7004462741f7802233820fac0111a2507ce0088dae83df004461541e580222eca0f1c0110ad507860088ecc83af004465541d3802238b20e8c0111d5d07260088ec8838f004476a41c1802237d20ddc0111b6106e60088e5c8357004422f41a78022397a0d1c0111a15067e0088df0833b0044653419780223a5a0c8c0111d29063e0088d9e831700445fa4181802236b20bec0111b6505e60088cd282e300446da416f80222e5a0b6c0111afd05560088d94827b004474c413780223b2a099c0111cb104b60088e5a824f0044654412180223b1a08dc0111be504560088ed082270044611410b8022368a083c0111935040e0088e1e81eb004475640ef8022340a076c0111c9d03ae0088c0481d3004475940e5802231d2071c0111c3503860088e2881bf004470740cd802238c2065c0111b8902a60088d8a81370044676408b802238ba040c011178d01fe0088bc880bb004467940318022343200bcd610023122400b80090022121475e8f431885005e0088031002e1f9424583f68063121400b80110fca0bd200bc011002e00c47a18e90809f096c4264031a04e005e0188009009e005c986404f80223d0c0188009090a005c75d40398d7a039200bc04f002201fc01c8013038e005c02e407f802200e497f81f504d1017624280391ca5013e0188011053e00e6018800900220a0401c8d6f0022013c0188039001212547a18ed8809f00c4004930b0073122c01c801102660a040188009048a017484387b91a5a00d489c816701961e3c6b98771009d0176008828104d1013e2328061024211340218621009e017203cc1871dc901762be8ae50f71013e37c84df110e01e201cc04f002230d401c8010809f00440218859002204cc14084690322078200bc61304a2005a025c28103e900c6018848905f900e61408388806300e40188080802f159400b403997760042018cf430021005e008804301d1004600b80110096325a00bc04b090a327c025801700ba01fc054808a802f118c243804b002e00c40458067253500c693180a8802f118c24380390022013c00b803104a2012c30982970b7a026c0458c7700ce06cc8a583d90be2020a04dc48b002e012c9318d0918b2003c0b38011009e005c01882510c26026a054c04b16ce01aa03fc5550072118c5e0804b00fe02a408a86f71a12136c7f4863b001e217c2d2846f1b1d01762aa803908c62f0458e8011009e005c01882510096184c14b85bd24c6471c0d991f7022a32dc26f84d90e16020c11085f10bde0ffc4468ff30d3a046c3af92cb025900e602580390912121c9519263196900e6025818a802f005c242804b193d005e01c80170096022a01cc0170096038424580cd00962d045a180ac802f118c02591c7007247dc5ab8c5308fe29a48e980ef002e394201cc04b0072314a025c04b0022013c01885bd00a1012e008848500960174745405f8a2e07fa02ec04b0022013c24280310c260a5c2de8bdb06521ee40e0802f00ba16143e3405d88fe012c008804f090a00c43098a6920ea11546d3811701bd012e245804b00ba))) (q (q (ReplayFast.packedGroup 6 0x24410e801103ba27b2000c009007e01ac02581f300be0644065815700762db416f823b001a1f4c3cc87c301ba000425980b101c9017e0f9800900d6005c02f8081011602fc8a9849301be43dc070405f83e604ac035404b8342017c01fc017009601ac05687f5011a42040968481015a41d42c290c908aa002403582350f7200fc3e9825f043502b600b804b210201ac1ac8269043a00444f580c903e5023600a80e480d701ac023923b041101ae10489c114b2017c08d406180ce043201ec281002d00d632591e0800700541048127002e000c5bc87e502c9000e01e81270006080c01a81a31e86018201ac003007a124c101400382a6049c01a84b3015a01ac001808d0a4d000e418883b1e0a1e44001408d807a156c09b908901c101ae0568153007a049c01a84b31e8602340c88fcb141a3d0c247806a811b049c0a98035098e039c04b878b0f1a1e647928127006a131c7a1803d09664b74046817f02f902b6093803d01d9027e51e9298807b049c00b80090fca064401e804b0061023674781a5218100f601e8127002e00243f28191006a131c0f9403d824e00d48b2878b0f321e3479280330966430489681a51d1d005600a8126806f4ac40754015802a00f400b828101be00d404684c7006d023600b808d03221f94167809b8012040c247808a811b131c01a4037806e005a01ec015007900de0c887e5001200da01ec0170502037c1f180a902c6020403f8359034204f40c1809b13a2093400b828114fe408c11882bb151602340c8845511110056093801705020d6404f80ad002a02541314015802e068401a84c703221f94004803d02d212cc0b38203059e005450690ff026d059e00b81a1006a131c0c887e50012124c0188015024102b600b8035098e06443f283b90062005c01a84c703221f9400480ad01da05a484440ad802e00d42638191015a1f9204fc127034204f404f8030827b005c09e81658096064209ec1a10852017a04fc127002e0a0409e816906b2027c0c182631395027e01a84b3002e016c5ce8fc70322115404f413d847a091c02e405f832204f400b81f3097602fc8708167024e0594848879b00ce1e547829033030a02ec02f8009050a02ca02fc45500bd059e25d81530fca002418e816704050596093827b0f3504f62f18153032204f4093801701621f94259831d02ca156c86b8189107639143c8916102f1059609e812702ca06047a1817f891e042a0b2c13d024e06440a985e3016212cc0b281678076458474790f50f1606941464165832204f409380170fca0c74018413d832201b409e81f30a9a1e6c0aac45504f6005c8ec8120827b04f40c841358f3607ca099cc81160104762de8294803300640c64035806a005c08e80b1826a00c405880ed02ba422410d40ed802e0a040d3849302663d0c24780ec8163022c0588f43144d04f625d81f280bf476409b4037802e0a04009805f03fa04f410184f5006e1e1c782801704a63a8c0c2826f0ff9017e02f814d8926048202fcf4300be018209ac017029a1f9409a828100260054167849c829b00d40c84135806a005c08ec0090fca064204cc16b049500d600b8043026a403478784690b0a10e45f3847102aa05342fd8601002e0a0411c8585002600d406580df03a6089404d4035802e0a0411c8031006a02643c78fed023a07820aac017050208e40aa87b9006a02643c781650259055611c805d02aa026a0b2c77125d62efc1194155840607fc3638f0a81df09d4077414d80b60a041438f12826b1a1c00b888b008611a415f4107843603f624780f481f703ec00481e10c2204b2077c14d02f1005e00c8016800712b40018035219e0382037ca5900dd03a67fd85c881b302dc14282f7242e15fc3da4053816e06542b8915500a500163d787ad0ee21e34002822e819f04ac0dd40c985be1ee2061c2090ae60972058c49301c102be12a907e8033006453540ad8012086a055c16b15ed023e119848f03a101e60e9834720762db2035d089020501a602a8dc680c3123c077405f84e6454c0018ea2807f0834017877f0f86079c5c5401984da00fc00c821300d6186a01fc11b007e017c004826d0032124403081b903a2061c0a784db1d1e03f40dd87bb21da023c2378223038d0186030805f04a2489c3c787870ee209c41c2822a80c3017c248803f04da006407681871d1e055403090ed231a39aa02fc11b001209b400c849100be03d42318fe923a628cc534405f892202bc01f8dc9001209b400c81ff00ba03bc0a98d0909b6061c034827d015607d4876846f044500fe08d803f012a0064136800900be08240bf849100f202b40eb818722621e1c7828252815b02540bf8cdf0412002412c826b139501e67a181d104b2061c7479235021602f409a8ae680bf00fc00c826d0012059c02f8241030e124407e8e8f03a21e4c3dd81bb08c634247a184db1fd2012426390ed009a075c2cf843d08de02c4898858504461e3c3c3878d038e09dc0ec8f051e4a159c643920f257a01e40da80c301821b0c193834880bf09b401f80ad0922061c00c829701b203f43c980c90ada017c37b862108120ae43b086d71ffa07c40b287b509ba468c13791a7020d03260308114815b09b401f8019015e3d0c24881871d1e042c832846f08e201840748283035501860b385670d8a) (ReplayFast.packedGroup 6 0xac04a886d000a08240b980811cce05c2002c15b068e00140a240258436002c00c814c8017046c00580090052086a005c1e1006e01143dc801700ca008c0a78281024e00ac04b87871e0a00949478c6b001602f40c48ff700820644024804700ce118c14c81b2808f123407a4045802e008c0a78281024e00ac04b87871e0a00dc0128ff703e5009601281208083005c0118a710502049c01580970f1a3b143c787c5052e095c2c587bd03d23c043338073152606c42b08eec806f024c011402981fa00a40428016805300a40a6403593ae01bc4da4029802e008c0c880250a5a0a04093802b028e055408d80290ed6025c7e5878f0f0e198c3b88f050422086c3dc848f0b1203d44418185047a40840a283bb04f20d2c25a8141231618c410780c10ff100a60a78022804b005c01286210012008c140812703c2046c08a86c50ace0402012c017050a00dc14b86cd03be01ac0df80d9207e485c140839b005200942dc80410b5a0b2493085fd067a10048e2803480830cfc1a08ef324c217f401ac5492356144c836846a804b01940fc8547004900a600b8285207e485c0ef8009004602541408471004a15042a4927904d610041648091172610cc2354025802e0a142fd4023818a008c3008031006a07843dc80291c4a00941044029963e064400b858b0502049c01781d5047e171c014878510a6215c79687c320421afc137807122961d9c05f810a806b03140f080170062008c30082970d9a0a04093803500fe00941048e25080e05d49018f670152003c071821502b24a9c0ef8f3b08aa04a402040358062008c00b823f0032180401282091c4a096c0ba9203001e354c4e581590302124c0be402582be0092014c02f1f9d00961218014804703140188023004a480c10481e100523ee479e814b04621b2c1a3834d10ba20ec2e5880d0a5500a600b80c50062008c0129203041207841408127005200d400b82090d9602941028853106202bc51c80a8806b038c130818e805303140188023027208c401292030412078400b86cb02be0d1c10287fb10620dfc87983db0aaa2e82012c0170046006414b86cd001e011c0228025080e05d412d82c7059602d40c28029041606ec01a81968053081c137802900fe02a40718035839e15547224029a5fa10343ea9067031d009602282090052005c0078d53004a1272014c0cf03a5009600b914b04de220c0c28209008a011c01480a5068e08b43e987d50f861eb40a2814902ae002c054818f20be162c09d4023802e019401a8025021e01144418f0703be0a5c36680670f6249ec2108ed7242e0a0410f8e370b5618dc3228d5f05e20d5c0fc80a30142013c10482492062008a027c04f0dba0eb201ac025093a005c0128037052e1b34140828514aa354c05b8f0700c60c646c38820804b005c01b82970d9a445c03581df0632017403c82091c4a096c2008b1f05960ccc19f808b00ce220c03b90fb0c6e191401a8357004a0b6a045c01703220a04093811904f604d203cc01700ba01e404680cb0116090c247815101fe040a046c1070236005c0a8914b04de220c0c282551a4d01e600b808f0382220c0a8818500f1017600b80d9022a005c0ef8285018e082406c92170502017420f846b0ed21b8c0f086cb05222c8202ec01703be00dc14b86cd00d6445c18c8285018e354c007801b01b2485c52a8b1f08fe0e6c04690751ee6047c2fc9261208219ac17484cb00ba02c2063c0170502096c93c40218042005a062c00d0061024e04a8092817308f412281d28163031406980b10e561c8c58940b181a62c543988b38813f00ac04f40ad936a270c0d689be8127005c0f080b9043500de00b8037091e070c0f74041856e274c02089c881230cfc1a0850e80df06bc4e840658126005a02ed1c501e5016688685c880a30254036805080af118c2d380f702520582025c2451ccd006600b8019032a012c1ba8065153a49fa025c05906ea034402583750259012e00c821b06ea42b40088019032a15bc2a884db1dd642b4093805d00de13a409884f30102012c8e981e103321da402b406f829606542b781ca80bb06542b7855109ba401c28c8eeb25d20dd4856806f00b2068429680ad012208643ee805c815b182c30380cd038e012c84481f481232a8c5698a7d15b6024456c8851157602b40f181db10822b047cc838f23360c047b58ad6815b1c5c38f8ad7158a19a423940918e220b848d281e280b30164037c6cd052e0c2400c819500ca26ea02ec0c70631016602c84db0032041a02cc1950ae24ba48f181950ae2154437d92e900ca04a200cc091003200fc03740198032020402c912a80a706e402e8e6b005603ec733401980a6024423e90430bc60654296856f02620062029d043025a00c400481e1215a049c01584ad0f1e3fb41288091042641d408985852056014c08a40918012410c0598190811b167408886e481030574127401984ce08e400c406fa0860ca202cc04d006201640f9401980260684008821d15422abc53680f900de078c41f8fd70f6647e400c8ab5077a2aa41d88f9c80df1c2c07d80d1156101ae0cd92b4807b045c6fe4013807a004a02fc14d0435012e7a3800080770a3c01e819c802b0d1c099400d801a00043fa806f0259003600087f5023601ac00a806d052e0d1c03583590902)) (q (ReplayFast.packedGroup 6 0x1dfc015804f07c6082400380150db212cc25d819108fa2f6c01b807500f627fc5b9805508aa147421b89f70b0a008406a8102802b002c08a40078016045400a801b0342001c002817a802b002c0038029010600bc00a80270eaa1d0c3a7802c805f0014321801a805b002c00d804f00060f7c1f489b51bda278c4f0811710e601247eb84932291005600d8003009e0f8c00281a1002a023c4e4806d041a1a7419a82008053002c00d8003009e0f8c00281a107b6022c2b6808102f600d40368015066a1a744e489cd2662277a013c01b07b602b40d4803480470024003401b8036007e00680308037006c08d80530032048400580190012020c02e83db003e088400ec0470ae6007403c8463011a008c2598109007202aa00fc0090169006e01f811a802f00340fb4015811e0cfc036400b8e16002c00b801b0032007c00a80570016007c00b80090036009c00c870b002a2864014816b1396283c0e28a070e262d72014c0450dd6012200ac0090029009e00b801b003200140008062803f006c00c8017001200140008efb1371006e00b80050002013c38580271aee0fac077817b003627441ac804d003e0cc419e89c9139a3e344ef4027800a005c000800b000a02041d54017800e013c01481ff00a200b400b8027038100b60148051000e07fc0b5800b003207242ac8091141e272c038848d03a100a6003804f0d8a00b40178251110a021c014402d809e18440038005005a00ec0fb80330132012a01dc6c5009e18440b1856700060fac08b8059036d00b6362804f0c22001c00c8091005a15645ae808100b500b600c803b034600b409140678092124c0224063801226e2013c567014d002e005870b01420174013405b809e07fc0d1861101d2407a005c00b001b0034003400b80060104118800b0032009403982930051002e001800b0012004c0cf849303f9015e50c87170e3e1c4450a8a070536285a011c05700460272026c09700b5007e04b801e801f025c2088076800f01fc0c88007001e046a003c1e10122028c0298007000600dc0278bdb005a01fc0c88b7301e2024c2c28003009e2f6c3dc92eb01ea1e0c034400780fe0644027800317b6018c001802d009e001c22a807b0efa3f7403e92e30b0a2a448cf400782a6018c001802d009e474c25980a50efa1f8403a82a9009a001c13780db00ce1e540c28f0502850296001802d00fa4302051c0030137045c0294091814a0782039c00303ed004600c89b500222742032c06507aa01ca036c06d027d00de036803680e701cc093406580ca049a044c469024d004e00981268087010c09340418082049a00dc1a10035021e051804e804f009c0274085834209d2040c005010101ce020808680cb010404440638166013a01dc0190075014e00281f280a300140dd4049800a0602022c00502f900be0028178805300140b6401f8672016a00bc003038100568df923d0051004604b8090800b0044002807f03220054017809301e9005600880f5002a001403f80930321005600b800500fe00540c88073003e1c2c05780830be2118c0464015800a004400c802f002a03d2017c0a903c100560178005008a02d4263804908c610f42c280b10026049c00a8d7d0f1e085c0f04015805e001402280b50162004c093806302ba00540618052808b00bc0184005805e00c4027804500a20644004801101ea001402280618006046a002c06d17b600dc9428073000a08dc042878f04de13cc2758fff054e26dc4fb81af0235014600890c701e90116004803f8032017a017c00d00fe06445d1801781ea00460278051002e11fc83a84c71b7a115401f8177060e08c4030811b00060154008877d06450046030811b000601b40088051002e11fc83a8585009201543e087b9005e2eac3b7403f841208d4028801708fe0194030811b04120f8c001806d20ea00fc01b80111ea201145548ab315560d940978aa680a3064403f800d002f00c4030811b000611040278017032201fc84c809a802f018408d8003009e014402780610236005c00140a38026049c0158019014634aa05ac07f0321018600c848d0241005e02a90c90f72115484f4005800a018400b40b3800a0472029c00500a502c60028238815f001409240a9800a035a051c0050529019603281dc803f001400f4083800a020a050c00501f5027614480168023001400840978ef2005a049d263002d02460029022811f041400b408d8366005a045d117002d02160028525002d01fe00b8005016501e6958801680ef0b1400b4073a296005a038c1bd002d01be05b801680d73cec00b40678176005a031c0050371017600280d080b7001420e404f800a04b2022c00504c9010602d8016806f001410e4029a07e005a012c0b5002d008e0c98016803b019c00b401b800a106c157828a801f001401f83288017099c002c0170016009452a81851aa6006c0048023001e082c00e8245000a21b40c58209045205ba007c0170016009452a81851aa6003c00d9155052e1b3405b8281024e008c0158095173604a40148231006e05cc040809d0f0e3c1452581f2806f00a40128009004602541354029804a002401180b9005207340124029802e009405b8281050a49e400b80250c4218040059155016e0a5c3668129173629540c28d53001e006c14081270046) (ReplayFast.packedGroup 3 0x58005000e0064004800f0006004400681f502a60002008c0a3001f00240038019002d0026003801900c2001c00c811b0136001404280070032025400a800182f600044e88007011600640028011136a10140364007800e002402f4007801602bc01180310002003c003811b00a604842ad803c801f002c057806f010602d402e82210226003c00580af01060174110801f00a600740904007801602d40208083044201ac01280430006004c04481e500c900060028007000200540148007000a000401880070012019c00d80030042027c09040218036000c08b91310f16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28652 : (runProg 6 (evenMask 217) (s28652,get4 s28652 0) p28652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h21 h38 h39 h46 h52 h72 h77 h82 h85 h104 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u33 := (R u39 (R u37 Z1878 37) 39)
  have u45 := (R u39 (R u37 Z1879 37) 39)
  have u53 := (R u39 (R u37 Z1880 37) 39)
  have u5 := (R u39 (R u37 Z1881 37) 39)
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28652 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3604,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z980 91),(R (R Z4799 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1643,Z6566,Z1643,Z1643⟩,⟨Z2859,Z7482,Z2859,Z2859⟩⟩,⟨⟨Z183,Z3866,Z183,Z183⟩,⟨Z1182,Z5089,Z1182,Z1182⟩,⟨(R u101 Z1941 101),(R Z6797 u82 82),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7727 u52 52) u116 116),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4276,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1379 91),Z5611,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2265 108),(R (R Z6997 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3258⟩,⟨⟨(R (R Z722 u77 77) u110 110),Z4616,(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,⟨Z1525,Z6150,Z1525,Z1525⟩,⟨(R u121 Z2529 121),(R (R Z7198 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3656,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1040 u116 116),(R (R Z4822 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2894,(R (R (R Z7535 u52 52) u82 82) u116 116),Z2894,Z2894⟩⟩,⟨⟨Z291,(R (R Z4004 u8 8) u72 72),Z291,Z291⟩,⟨Z1214,Z5193,Z1214,Z1214⟩,⟨(R (R Z2037 u8 8) u38 38),Z6853,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z3105,Z7761,Z3105,Z3105⟩⟩,⟨⟨(R Z591 u44 44),Z4360,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u27 Z1397 27),Z5777,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u46 Z2345 46),(R Z7045 u104 104),(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3275⟩,⟨⟨Z777,Z4688,Z777,Z777⟩,⟨Z1545,Z6230,Z1545,Z1545⟩,⟨(R Z2616 u52 52),(R (R Z7253 u52 52) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1103 21),(R (R Z4856 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1765,(R (R Z6698 u52 52) u116 116),Z1765,Z1765⟩,⟨(R u121 Z2937 121),Z7634,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z4068,(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨Z1245,Z5359,Z1245,Z1245⟩,⟨(R u108 Z2147 108),Z6892,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u46 Z3168 46),Z7794,(R u46 Z3168 46),(R u46 Z3168 46)⟩⟩,⟨⟨(R u13 Z621 13),Z4460,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u91 Z1429 91),Z5958,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2418,Z7123,Z2418,Z2418⟩,Z3297⟩,⟨⟨Z813,(R (R Z4741 u8 8) u72 72),Z813,Z813⟩,⟨(R u27 Z1570 27),(R Z6358 u82 82),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2766,(R (R Z7289 u52 52) u116 116),Z2766,Z2766⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3828,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1141,(R (R Z4898 u8 8) u72 72),Z1141,Z1141⟩,⟨(R (R Z1844 u44 44) u52 52),Z6743,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z2953 57),(R (R Z7678 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z492,Z4156,Z492,Z492⟩,⟨Z1329,Z5462,Z1329,Z1329⟩,⟨Z2222,(R Z6938 u104 104),Z2222,Z2222⟩,⟨(R Z3207 u110 110),Z7847,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z682,Z4548,Z682,Z682⟩,⟨Z1505,(R Z6046 u82 82),Z1505,Z1505⟩,⟨Z2445,(R (R (R Z7148 u52 52) u104 104) u116 116),Z2445,Z2445⟩,Z3314⟩,⟨⟨Z898,(R (R Z4766 u8 8) u72 72),Z898,Z898⟩,⟨Z1617,(R (R Z6478 u52 52) u116 116),Z1617,Z1617⟩,⟨Z2805,(R (R Z7449 u52 52) u116 116),Z2805,Z2805⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3616,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z992,(R (R Z4803 u8 8) u72 72),Z992,Z992⟩,⟨Z1647,(R (R Z6586 u52 52) u116 116),Z1647,Z1647⟩,⟨Z2867,Z7486,Z2867,Z2867⟩⟩,⟨⟨(R Z190 u72 72),Z3879,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1194,Z5098,Z1194,Z1194⟩,⟨(R u39 (R u37 Z1961 37) 39),(R Z6821 u104 104),(R u39 (R u37 Z1961 37) 39),(R u39 (R u37 Z1961 37) 39)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7736,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4300,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1383 91),Z5711,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2269 108),Z7007,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3263⟩,⟨⟨(R u13 Z728 13),Z4636,(R u13 Z728 13),(R u13 Z728 13)⟩,⟨Z1530,Z6158,Z1530,Z1530⟩,⟨Z2551,(R Z7206 u82 82),Z2551,Z2551⟩,Z3373⟩⟩,⟨⟨⟨Z35,Z3696,Z35,Z35⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4831 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1712,(R Z6620 u104 104),Z1712,Z1712⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R Z7541 u82 82) u104 104),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4020 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1224 u8 8),Z5315,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u121 Z2100 121),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z3132 121),(R (R Z7765 u52 52) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4388,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1401 27),Z5834,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 (R (R Z2353 u38 38) u45 45) 46),(R Z7074 u104 104),(R u46 (R (R Z2353 u38 38) u45 45) 46),(R u46 (R (R Z2353 u38 38) u45 45) 46)⟩,Z3279⟩,⟨⟨Z789,Z4712,Z789,Z789⟩,⟨Z1549,Z6312,Z1549,Z1549⟩,⟨(R Z2641 u116 116),Z7262,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3776,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1107,(R (R Z4862 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1801,Z6720,Z1801,Z1801⟩,⟨(R u121 Z2941 121),Z7647,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z455 u77 77),Z4088,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1252 u72 72),Z5375,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2159 108),Z6898,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u46 Z3174 46),(R Z7809 u104 104),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨(R (R u13 (R Z644 u5 5) 13) u45 45),Z4476,(R (R u13 (R Z644 u5 5) 13) u45 45),(R (R u13 (R Z644 u5 5) 13) u45 45)⟩,⟨(R u21 (R u13 Z1461 13) 21),(R Z5974 u82 82),(R u21 (R u13 Z1461 13) 21),(R u21 (R u13 Z1461 13) 21)⟩,⟨Z2427,(R Z7129 u104 104),Z2427,Z2427⟩,Z3301⟩,⟨⟨(R Z824 u72 72),(R (R Z4752 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1584 91),(R (R Z6372 u82 82) u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2777 u38 38) u53 53),(R Z7408 u82 82),(R (R Z2777 u38 38) u53 53),(R (R Z2777 u38 38) u53 53)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3837,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1145 u85 85),(R (R Z4903 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u108 Z1859 108),Z6755,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2973 121),(R (R Z7683 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z501,Z4180,Z501,Z501⟩,⟨Z1349,Z5484,Z1349,Z1349⟩,⟨(R u108 Z2253 108),(R Z6948 u82 82),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3211⟩,⟨⟨(R u46 Z687 46),Z4564,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1509,(R Z6070 u104 104),Z1509,Z1509⟩,⟨Z2455,Z7164,Z2455,Z2455⟩,Z3321⟩,⟨⟨Z908,(R (R Z4785 u8 8) u72 72),Z908,Z908⟩,⟨Z1623,Z6498,Z1623,Z1623⟩,⟨Z2815,Z7456,Z2815,Z2815⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1011 u52 52),(R (R Z4807 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1651,Z6594,Z1651,Z1651⟩,⟨Z2874,(R (R (R Z7508 u52 52) u82 82) u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z3976 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1198 u85 85),Z5125,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u39 (R u37 Z1971 37) 39),(R (R Z6835 u52 52) u116 116),(R u39 (R u37 Z1971 37) 39),(R u39 (R u37 Z1971 37) 39)⟩,⟨(R Z3074 u52 52),Z7740,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u91 Z558 91),Z4324,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1388 91),Z5737,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2273 108),(R Z7014 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3267⟩,⟨⟨Z757,Z4656,Z757,Z757⟩,⟨Z1537,Z6194,Z1537,Z1537⟩,⟨Z2584,(R Z7212 u82 82),Z2584,Z2584⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3742,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,(R (R Z4839 u8 8) u72 72),Z1095,Z1095⟩,⟨(R (R Z1737 u33 33) u38 38),Z6678,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u57 Z2929 57),(R (R Z7545 u82 82) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4028 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1229,Z5323,Z1229,Z1229⟩,⟨Z2112,(R (R Z6874 u52 52) u116 116),Z2112,Z2112⟩,⟨(R u121 Z3142 121),(R Z7774 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u108 Z604 108),Z4408,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1421 91),Z5850,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2389,(R Z7086 u82 82),Z2389,Z2389⟩,Z3283⟩,⟨⟨(R Z798 u8 8),Z4728,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1553,(R Z6319 u104 104),Z1553,Z1553⟩,⟨Z2646,(R Z7269 u104 104),Z2646,Z2646⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3789,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1111,(R (R Z4883 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1815,Z6726,Z1815,Z1815⟩,⟨(R u121 Z2945 121),Z7655,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z471,Z4112,Z471,Z471⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5388,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2193 u44 44),Z6908,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3188,(R (R (R Z7814 u52 52) u104 104) u116 116),Z3188,Z3188⟩⟩,⟨⟨(R u13 Z674 13),Z4512,(R u13 Z674 13),(R u13 Z674 13)⟩,⟨(R Z1495 u85 85),Z5996,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2433 u103 103),Z7136,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3305⟩,⟨⟨(R Z828 u72 72),(R (R Z4757 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1591 91),(R (R (R Z6388 u52 52) u82 82) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2792,(R (R Z7430 u52 52) u116 116),Z2792,Z2792⟩,Z3519⟩⟩,⟨⟨⟨Z151,Z3854,Z151,Z151⟩,⟨(R u21 Z1151 21),Z5015,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1892 101),Z6782,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2977 121),Z7700,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z508,Z4216,Z508,Z508⟩,⟨(R Z1357 u82 82),Z5503,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u108 Z2257 108),(R Z6956 u82 82),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3236⟩,⟨⟨Z708,Z4580,Z708,Z708⟩,⟨Z1513,Z6102,Z1513,Z1513⟩,⟨Z2471,(R (R Z7168 u52 52) u116 116),Z2471,Z2471⟩,Z3326⟩,⟨⟨(R u27 Z945 27),(R (R Z4789 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1629,Z6534,Z1629,Z1629⟩,⟨Z2839,(R Z7463 u104 104),Z2839,Z2839⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1036 u82 82),(R (R Z4812 u8 8) u72 72),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1655,(R Z6610 u104 104),Z1655,Z1655⟩,⟨(R Z2881 u52 52),(R Z7519 u82 82),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z3988 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1202,Z5188,Z1202,Z1202⟩,⟨(R u39 Z2016 39),Z6846,(R u39 Z2016 39),(R u39 Z2016 39)⟩,⟨(R u108 Z3090 108),(R Z7746 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z587 u44 44),Z4344,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u91 Z1393 91),Z5750,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2316 101),(R (R Z7031 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3271⟩,⟨⟨Z768,Z4672,Z768,Z768⟩,⟨Z1541,(R (R Z6218 u52 52) u116 116),Z1541,Z1541⟩,⟨(R (R Z2591 u82 82) u116 116),(R (R Z7234 u52 52) u116 116),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3747,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1099 21),(R (R Z4847 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1760,(R (R Z6691 u52 52) u116 116),Z1760,Z1760⟩,⟨(R u121 Z2933 121),(R (R (R Z7562 u52 52) u82 82) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4044 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1236,Z5345,Z1236,Z1236⟩,⟨(R u46 Z2134 46),(R (R Z6878 u52 52) u116 116),(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 Z3150 121),Z7789,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4436,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1425 91),Z5869,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2411,(R Z7110 u104 104),Z2411,Z2411⟩,Z3293⟩,⟨⟨Z804,(R (R Z4736 u8 8) u72 72),Z804,Z804⟩,⟨(R u27 Z1560 27),(R (R Z6336 u52 52) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2738 101),Z7284,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3814,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1115,(R (R Z4890 u8 8) u72 72),Z1115,Z1115⟩,⟨Z1822,Z6733,Z1822,Z1822⟩,⟨(R u57 Z2949 57),(R Z7662 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z480,Z4132,Z480,Z480⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5413,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2198 108),(R Z6932 u82 82),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3199,(R (R Z7843 u52 52) u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u46 (R u13 Z678 13) 46),Z4528,(R u46 (R u13 Z678 13) 46),(R u46 (R u13 Z678 13) 46)⟩,⟨Z1500,(R (R Z6016 u52 52) u116 116),Z1500,Z1500⟩,⟨(R u46 Z2438 46),Z7142,(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3310⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4762 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1598 91),Z6454,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2801,(R (R Z7440 u52 52) u116 116),Z2801,Z2801⟩,Z3525⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3861,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 Z1161 21),Z5079,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1901 101),(R (R Z6789 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2981 121),Z7704,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4240,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1371 27),Z5545,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2261 108),Z6983,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3246⟩,⟨⟨(R Z718 u77 77),Z4596,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1518,Z6130,Z1518,Z1518⟩,⟨(R (R Z2511 u33 33) u53 53),Z7191,(R (R Z2511 u33 33) u53 53),(R (R Z2511 u33 33) u53 53)⟩,Z3341⟩,⟨⟨(R u91 Z970 91),(R (R Z4793 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1635,(R (R Z6554 u52 52) u116 116),Z1635,Z1635⟩,⟨(R Z2855 u103 103),(R Z7467 u104 104),(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z982 91),(R (R Z4800 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1644,(R Z6570 u104 104),Z1644,Z1644⟩,⟨Z2861,(R (R Z7483 u52 52) u116 116),Z2861,Z2861⟩⟩,⟨⟨Z187,Z3868,Z187,Z187⟩,⟨Z1183,Z5090,Z1183,Z1183⟩,⟨(R (R Z1957 u104 104) u110 110),(R (R Z6798 u82 82) u104 104),(R (R Z1957 u104 104) u110 110),(R (R Z1957 u104 104) u110 110)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7728 u52 52) u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4280,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1380 91),Z5648,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2266 108),(R Z7001 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3259⟩,⟨⟨(R Z723 u110 110),Z4620,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1526,(R (R Z6154 u52 52) u116 116),Z1526,Z1526⟩,⟨(R u121 Z2532 121),Z7199,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1041 u82 82) u116 116),(R (R Z4826 u8 8) u72 72),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2900,(R Z7536 u82 82),Z2900,Z2900⟩⟩,⟨⟨Z292,(R (R Z4008 u8 8) u72 72),Z292,Z292⟩,⟨Z1216,Z5204,Z1216,Z1216⟩,⟨(R u57 Z2067 57),Z6854,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z3106 57),Z7762,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z592,Z4368,Z592,Z592⟩,⟨(R u27 Z1398 27),Z5785,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u46 Z2348 46),(R (R Z7049 u52 52) u116 116),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3276⟩,⟨⟨Z783,Z4692,Z783,Z783⟩,⟨Z1546,(R Z6294 u82 82),Z1546,Z1546⟩,⟨(R Z2619 u52 52),(R Z7257 u104 104),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1104 21),(R (R Z4857 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1773,(R (R Z6700 u52 52) u116 116),Z1773,Z1773⟩,⟨(R u121 Z2938 121),(R (R Z7639 u52 52) u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z4072,(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,⟨Z1249,Z5366,Z1249,Z1249⟩,⟨Z2152,(R Z6893 u104 104),Z2152,Z2152⟩,⟨(R u46 Z3170 46),Z7795,(R u46 Z3170 46),(R u46 Z3170 46)⟩⟩,⟨⟨(R (R u13 (R Z640 u5 5) 13) u45 45),Z4464,(R (R u13 (R Z640 u5 5) 13) u45 45),(R (R u13 (R Z640 u5 5) 13) u45 45)⟩,⟨Z1446,Z5960,Z1446,Z1446⟩,⟨Z2420,(R (R Z7124 u52 52) u116 116),Z2420,Z2420⟩,Z3298⟩,⟨⟨Z815,(R (R Z4744 u8 8) u72 72),Z815,Z815⟩,⟨(R u27 Z1571 27),(R Z6362 u82 82),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2768,Z7290,Z2768,Z2768⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3829,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1142 u82 82) u85 85),(R (R Z4899 u8 8) u72 72),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u108 Z1846 108),(R (R Z6744 u52 52) u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2954 57),Z7679,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z496,Z4160,Z496,Z496⟩,⟨Z1330,Z5467,Z1330,Z1330⟩,⟨(R u108 Z2250 108),(R (R Z6942 u52 52) u116 116),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R Z3208 u110 110),(R (R Z7849 u52 52) u116 116),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u46 Z684 46),Z4552,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨Z1506,Z6058,Z1506,Z1506⟩,⟨(R u46 Z2449 46),(R Z7149 u104 104),(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3315⟩,⟨⟨Z901,(R (R Z4767 u8 8) u72 72),Z901,Z901⟩,⟨Z1620,Z6482,Z1620,Z1620⟩,⟨Z2806,Z7451,Z2806,Z2806⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3617,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z995,(R (R Z4804 u8 8) u72 72),Z995,Z995⟩,⟨Z1648,(R (R Z6588 u52 52) u116 116),Z1648,Z1648⟩,⟨Z2868,(R Z7501 u82 82),Z2868,Z2868⟩⟩,⟨⟨Z191,Z3880,Z191,Z191⟩,⟨(R Z1195 u85 85),Z5099,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u39 (R u37 Z1962 37) 39),(R (R Z6825 u52 52) u116 116),(R u39 (R u37 Z1962 37) 39),(R u39 (R u37 Z1962 37) 39)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7737 u52 52) u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4308,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1384 91),Z5734,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2270 108),(R Z7011 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3264⟩,⟨⟨(R u13 Z739 13),Z4644,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1534,Z6162,Z1534,Z1534⟩,⟨Z2560,(R (R Z7207 u82 82) u104 104),Z2560,Z2560⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R Z4834 u8 8) u72 72),(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R u21 (R Z1065 u5 5) 21) u53 53)⟩,⟨Z1726,(R Z6624 u104 104),Z1726,Z1726⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R (R (R Z7542 u52 52) u82 82) u104 104) u116 116),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4022 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1225 u8 8),Z5316,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u121 Z2102 121),(R Z6860 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z3136 121),(R Z7771 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4396,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1402 27),Z5847,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 (R (R Z2354 u38 38) u45 45) 46),Z7077,(R u46 (R (R Z2354 u38 38) u45 45) 46),(R u46 (R (R Z2354 u38 38) u45 45) 46)⟩,Z3280⟩,⟨⟨Z790,Z4716,Z790,Z790⟩,⟨Z1550,Z6314,Z1550,Z1550⟩,⟨(R Z2642 u116 116),Z7263,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3445⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3784,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1108,(R (R Z4864 u8 8) u72 72),Z1108,Z1108⟩,⟨(R Z1812 u103 103),Z6721,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u121 Z2942 121),(R (R Z7648 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z459,Z4096,Z459,Z459⟩,⟨(R Z1253 u72 72),Z5376,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2163,Z6899,Z2163,Z2163⟩,⟨(R u46 Z3178 46),(R Z7810 u104 104),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z671,Z4480,Z671,Z671⟩,⟨(R u21 (R u13 Z1467 13) 21),Z5986,(R u21 (R u13 Z1467 13) 21),(R u21 (R u13 Z1467 13) 21)⟩,⟨(R Z2429 u103 103),Z7132,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3302⟩,⟨⟨(R Z825 u72 72),(R (R Z4753 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1585 91),(R (R (R Z6385 u52 52) u82 82) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2778 u38 38) u53 53),Z7424,(R (R Z2778 u38 38) u53 53),(R (R Z2778 u38 38) u53 53)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3839,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4906,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6756 u104 104),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2974 121),(R (R Z7684 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z504,Z4188,Z504,Z504⟩,⟨(R Z1354 u82 82),Z5488,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u108 Z2254 108),(R Z6950 u82 82),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3219⟩,⟨⟨(R u46 Z689 46),Z4568,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1510,(R (R Z6086 u52 52) u116 116),Z1510,Z1510⟩,⟨(R Z2460 u44 44),Z7165,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3322⟩,⟨⟨Z909,(R (R Z4786 u8 8) u72 72),Z909,Z909⟩,⟨Z1626,Z6500,Z1626,Z1626⟩,⟨Z2824,(R (R Z7457 u52 52) u116 116),Z2824,Z2824⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1014 u52 52),(R (R Z4809 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1652,Z6596,Z1652,Z1652⟩,⟨Z2875,(R Z7509 u82 82),Z2875,Z2875⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z3978 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1199,Z5136,Z1199,Z1199⟩,⟨(R u39 (R u37 Z1972 37) 39),Z6837,(R u39 (R u37 Z1972 37) 39),(R u39 (R u37 Z1972 37) 39)⟩,⟨(R Z3075 u44 44),(R Z7743 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z560,Z4332,Z560,Z560⟩,⟨(R u91 Z1389 91),Z5747,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2274 108),(R Z7015 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3268⟩,⟨⟨Z758,Z4660,Z758,Z758⟩,⟨Z1538,Z6198,Z1538,Z1538⟩,⟨(R Z2588 u116 116),(R Z7213 u82 82),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3743,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1096 21),(R (R Z4842 u8 8) u72 72),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1749,Z6680,Z1749,Z1749⟩,⟨(R u121 Z2930 121),(R (R (R Z7557 u52 52) u82 82) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z343,(R (R Z4032 u8 8) u72 72),Z343,Z343⟩,⟨Z1231,Z5325,Z1231,Z1231⟩,⟨Z2117,Z6875,Z2117,Z2117⟩,⟨(R u121 Z3143 121),(R Z7775 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z605,Z4424,Z605,Z605⟩,⟨(R u91 Z1422 91),Z5851,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u39 Z2391 39),(R (R (R Z7091 u52 52) u82 82) u116 116),(R u39 Z2391 39),(R u39 Z2391 39)⟩,Z3284⟩,⟨⟨(R Z799 u8 8),Z4732,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1554 27),(R Z6320 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u101 Z2729 101),(R Z7270 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1112,(R (R Z4885 u8 8) u72 72),Z1112,Z1112⟩,⟨(R Z1817 u103 103),(R (R Z6727 u52 52) u116 116),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2946,(R (R Z7656 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨Z472,Z4116,Z472,Z472⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5399,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2194 u44 44),(R Z6909 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3193,(R Z7815 u104 104),Z3193,Z3193⟩⟩,⟨⟨(R u46 (R u13 Z675 13) 46),Z4516,(R u46 (R u13 Z675 13) 46),(R u46 (R u13 Z675 13) 46)⟩,⟨(R Z1496 u77 77),(R Z5998 u104 104),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R Z2434 u103 103),(R Z7137 u104 104),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3306⟩,⟨⟨(R Z829 u72 72),(R (R Z4758 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1592 91),(R Z6390 u82 82),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2794,Z7431,Z2794,Z2794⟩,Z3521⟩⟩,⟨⟨⟨Z161,Z3858,Z161,Z161⟩,⟨(R u21 Z1152 21),Z5052,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1893 101),Z6784,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2978 121),(R (R Z7701 u52 52) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z509,Z4220,Z509,Z509⟩,⟨(R Z1358 u82 82),Z5504,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u108 Z2258 108),(R Z6974 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3239⟩,⟨⟨Z709,Z4584,Z709,Z709⟩,⟨Z1515,Z6110,Z1515,Z1515⟩,⟨(R u108 Z2480 108),(R (R Z7169 u52 52) u116 116),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3331⟩,⟨⟨(R u27 Z954 27),(R (R Z4790 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1630,(R Z6538 u104 104),Z1630,Z1630⟩,⟨Z2841,(R (R (R Z7464 u52 52) u104 104) u116 116),Z2841,Z2841⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1037 u82 82) u116 116),(R (R Z4813 u8 8) u72 72),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1656,(R Z6612 u104 104),Z1656,Z1656⟩,⟨(R Z2882 u52 52),(R (R Z7523 u82 82) u104 104),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z3992 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1206,Z5189,Z1206,Z1206⟩,⟨(R u39 Z2017 39),(R Z6848 u104 104),(R u39 Z2017 39),(R u39 Z2017 39)⟩,⟨(R u108 Z3094 108),(R Z7747 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z588 u44 44),Z4348,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1394,Z5751,Z1394,Z1394⟩,⟨(R (R Z2325 u77 77) u110 110),(R (R Z7032 u52 52) u116 116),(R (R Z2325 u77 77) u110 110),(R (R Z2325 u77 77) u110 110)⟩,Z3272⟩,⟨⟨Z770,Z4676,Z770,Z770⟩,⟨Z1542,Z6222,Z1542,Z1542⟩,⟨(R Z2592 u82 82),Z7239,(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3749,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1100 21),(R (R Z4849 u8 8) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1761,(R (R Z6692 u52 52) u116 116),Z1761,Z1761⟩,⟨(R u121 Z2934 121),(R (R (R Z7563 u52 52) u82 82) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4048 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1238,Z5348,Z1238,Z1238⟩,⟨(R u46 Z2135 46),(R (R Z6879 u52 52) u116 116),(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨Z3155,(R (R Z7791 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨(R u108 Z610 108),Z4444,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1426 91),Z5870,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2412,Z7113,Z2412,Z2412⟩,Z3294⟩,⟨⟨Z806,(R (R Z4737 u8 8) u72 72),Z806,Z806⟩,⟨(R u27 Z1564 27),Z6338,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 Z2740 101),Z7285,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3816,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1135,(R (R Z4892 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1825,(R Z6734 u82 82),Z1825,Z1825⟩,⟨(R u57 Z2950 57),(R (R (R Z7663 u52 52) u104 104) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z481,Z4136,Z481,Z481⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5414,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2201 108),Z6934,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3202,(R (R Z7844 u52 52) u116 116),Z3202,Z3202⟩⟩,⟨⟨(R u13 Z679 13),Z4532,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨Z1501,Z6018,Z1501,Z1501⟩,⟨(R u46 Z2439 46),Z7143,(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3311⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R (R Z4763 u8 8) u72 72),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1606,Z6458,Z1606,Z1606⟩,⟨Z2802,Z7442,Z2802,Z2802⟩,Z3539⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3862,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1173,Z5081,Z1173,Z1173⟩,⟨(R (R u101 Z1904 101) u103 103),Z6790,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u121 Z2982 121),(R (R (R Z7708 u52 52) u104 104) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4252,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1372 27),Z5568,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2262 108),(R (R Z6988 u52 52) u116 116),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3247⟩,⟨⟨(R (R Z719 u77 77) u110 110),Z4600,(R (R Z719 u77 77) u110 110),(R (R Z719 u77 77) u110 110)⟩,⟨Z1519,Z6134,Z1519,Z1519⟩,⟨(R u121 Z2516 121),Z7192,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3351⟩,⟨⟨(R u91 Z971 91),(R (R Z4795 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1640,(R (R Z6556 u52 52) u116 116),Z1640,Z1640⟩,⟨(R Z2856 u103 103),(R (R Z7479 u52 52) u116 116),(R Z2856 u103 103),(R Z2856 u103 103)⟩,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z985,(R (R Z4801 u8 8) u72 72),Z985,Z985⟩,⟨Z1645,(R Z6572 u104 104),Z1645,Z1645⟩,⟨Z2862,(R (R Z7484 u52 52) u116 116),Z2862,Z2862⟩⟩,⟨⟨(R Z188 u72 72),Z3873,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1184,Z5091,Z1184,Z1184⟩,⟨(R u39 (R u37 Z1959 37) 39),(R (R (R Z6802 u52 52) u82 82) u116 116),(R u39 (R u37 Z1959 37) 39),(R u39 (R u37 Z1959 37) 39)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7729 u52 52) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4288,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1381 91),Z5691,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2267 108),Z7004,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3260⟩,⟨⟨Z724,Z4624,Z724,Z724⟩,⟨Z1527,(R (R Z6155 u52 52) u116 116),Z1527,Z1527⟩,⟨Z2541,Z7200,Z2541,Z2541⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1044 21),(R (R Z4827 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6618 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7537 u82 82),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4012 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1219,Z5208,Z1219,Z1219⟩,⟨(R u121 Z2093 121),Z6855,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z3112 57),(R (R Z7763 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z593,Z4372,Z593,Z593⟩,⟨(R u27 Z1399 27),Z5805,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),Z7052,(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,Z3277⟩,⟨⟨Z784,Z4696,Z784,Z784⟩,⟨Z1547,Z6304,Z1547,Z1547⟩,⟨Z2632,Z7260,Z2632,Z2632⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1105 21),(R (R Z4859 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1789 u33 33),Z6713,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u121 Z2939 121),Z7640,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4080,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1250 u72 72),Z5369,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2157 108),Z6896,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u46 Z3172 46),Z7796,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨(R (R u13 (R Z642 u5 5) 13) u45 45),Z4468,(R (R u13 (R Z642 u5 5) 13) u45 45),(R (R u13 (R Z642 u5 5) 13) u45 45)⟩,⟨Z1447,Z5962,Z1447,Z1447⟩,⟨Z2421,Z7126,Z2421,Z2421⟩,Z3299⟩,⟨⟨Z819,(R (R Z4747 u8 8) u72 72),Z819,Z819⟩,⟨(R u27 Z1572 27),(R Z6366 u82 82),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2771,(R (R Z7403 u82 82) u104 104),Z2771,Z2771⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R Z4900 u8 8) u72 72),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1848,Z6746,Z1848,Z1848⟩,⟨(R u57 Z2955 57),Z7680,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z497,Z4164,Z497,Z497⟩,⟨Z1331,Z5469,Z1331,Z1331⟩,⟨(R u108 Z2251 108),Z6943,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R Z3209 u110 110),(R (R Z7850 u52 52) u116 116),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z685,Z4556,Z685,Z685⟩,⟨Z1507,Z6062,Z1507,Z1507⟩,⟨(R u46 Z2450 46),(R Z7150 u104 104),(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3316⟩,⟨⟨Z904,(R (R Z4768 u8 8) u72 72),Z904,Z904⟩,⟨Z1621,Z6484,Z1621,Z1621⟩,⟨Z2811,Z7452,Z2811,Z2811⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3619,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1001,(R (R Z4805 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1649,Z6590,Z1649,Z1649⟩,⟨Z2869,(R Z7503 u82 82),Z2869,Z2869⟩⟩,⟨⟨(R Z192 u72 72),Z3881,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1196 u85 85),Z5100,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u39 (R u37 Z1969 37) 39),Z6829,(R u39 (R u37 Z1969 37) 39),(R u39 (R u37 Z1969 37) 39)⟩,⟨Z3052,Z7738,Z3052,Z3052⟩⟩,⟨⟨(R u91 Z555 91),Z4316,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1385 91),Z5735,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2271 108),(R (R (R Z7012 u52 52) u104 104) u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3265⟩,⟨⟨Z749,Z4648,Z749,Z749⟩,⟨Z1535,Z6174,Z1535,Z1535⟩,⟨(R Z2563 u52 52),(R Z7210 u82 82),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R Z4836 u8 8) u72 72),(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,⟨(R (R Z1734 u33 33) u38 38),(R (R Z6674 u52 52) u116 116),(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨(R u57 Z2917 57),(R (R Z7543 u82 82) u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z298,(R (R Z4024 u8 8) u72 72),Z298,Z298⟩,⟨(R Z1227 u8 8),Z5317,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u121 Z2106 121),(R Z6861 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3137 121),(R (R (R Z7772 u52 52) u104 104) u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z602,Z4400,Z602,Z602⟩,⟨(R u27 Z1403 27),Z5848,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2382,(R (R Z7078 u52 52) u116 116),Z2382,Z2382⟩,Z3281⟩,⟨⟨Z793,Z4720,Z793,Z793⟩,⟨Z1551,(R Z6317 u104 104),Z1551,Z1551⟩,⟨(R Z2644 u116 116),(R Z7267 u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3446⟩⟩,⟨⟨⟨Z88,Z3786,Z88,Z88⟩,⟨Z1109,(R (R Z4867 u8 8) u72 72),Z1109,Z1109⟩,⟨(R Z1813 u103 103),Z6722,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u121 Z2943 121),Z7649,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z462,Z4100,Z462,Z462⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5378,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2168 u110 110),Z6902,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨Z3180,(R (R (R Z7812 u52 52) u104 104) u116 116),Z3180,Z3180⟩⟩,⟨⟨(R u13 Z672 13),Z4492,(R u13 Z672 13),(R u13 Z672 13)⟩,⟨Z1477,Z5990,Z1477,Z1477⟩,⟨(R Z2430 u103 103),(R (R Z7133 u52 52) u116 116),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3303⟩,⟨⟨Z826,(R (R Z4755 u8 8) u72 72),Z826,Z826⟩,⟨(R u91 Z1586 91),(R (R (R Z6386 u52 52) u82 82) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2779 u38 38),Z7425,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3512⟩⟩,⟨⟨⟨Z141,Z3840,Z141,Z141⟩,⟨(R Z1147 u82 82),Z4937,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1890 101),(R (R Z6760 u52 52) u116 116),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2975 121),Z7686,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z506,Z4196,Z506,Z506⟩,⟨(R Z1355 u82 82),Z5490,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2255 108),(R (R Z6951 u82 82) u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3233⟩,⟨⟨(R u46 Z690 46),Z4572,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1511,(R (R Z6088 u52 52) u116 116),Z1511,Z1511⟩,⟨(R u108 Z2467 108),Z7166,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3323⟩,⟨⟨Z936,(R (R Z4787 u8 8) u72 72),Z936,Z936⟩,⟨Z1627,(R (R Z6518 u52 52) u116 116),Z1627,Z1627⟩,⟨Z2836,Z7458,Z2836,Z2836⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1021,(R (R Z4810 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1653,Z6598,Z1653,Z1653⟩,⟨Z2879,(R Z7513 u82 82),Z2879,Z2879⟩⟩,⟨⟨Z247,(R (R Z3980 u8 8) u72 72),Z247,Z247⟩,⟨(R Z1200 u85 85),Z5141,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u39 (R u37 Z1973 37) 39),Z6839,(R u39 (R u37 Z1973 37) 39),(R u39 (R u37 Z1973 37) 39)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R (R Z7744 u52 52) u104 104) u116 116),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z565,Z4336,Z565,Z565⟩,⟨(R u91 Z1390 91),Z5748,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2275 108),(R (R Z7027 u52 52) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3269⟩,⟨⟨Z759,Z4664,Z759,Z759⟩,⟨Z1539,(R Z6202 u104 104),Z1539,Z1539⟩,⟨(R (R Z2589 u82 82) u116 116),(R Z7230 u104 104),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3745,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1097 21),(R (R Z4843 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1756,Z6682,Z1756,Z1756⟩,⟨(R u121 Z2931 121),(R Z7559 u82 82),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4036 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1232,Z5326,Z1232,Z1232⟩,⟨(R u46 Z2122 46),Z6876,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z3144 121),(R (R Z7787 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4428,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1423 91),Z5852,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2392,(R Z7093 u82 82),Z2392,Z2392⟩,Z3291⟩,⟨⟨(R Z801 u8 8),(R (R Z4733 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1558 27),Z6332,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 Z2732 101),(R Z7271 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1113,(R (R Z4887 u8 8) u72 72),Z1113,Z1113⟩,⟨Z1818,Z6728,Z1818,Z1818⟩,⟨(R u57 Z2947 57),Z7657,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z475,Z4120,Z475,Z475⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5401,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2195 u44 44),(R (R Z6913 u52 52) u116 116),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3195,(R Z7816 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u13 Z676 13),Z4520,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R (R Z1498 u77 77) u85 85),(R Z6000 u104 104),(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨Z2435,Z7140,Z2435,Z2435⟩,Z3307⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4759 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1596 91),(R Z6394 u82 82),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2797,Z7434,Z2797,Z2797⟩,Z3522⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3859,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1158,Z5053,Z1158,Z1158⟩,⟨(R u101 Z1898 101),(R Z6785 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2979 121),Z7702,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z510,Z4228,Z510,Z510⟩,⟨(R u27 Z1363 27),Z5505,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2259 108),(R (R Z6978 u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3240⟩,⟨⟨Z711,Z4588,Z711,Z711⟩,⟨Z1516,(R Z6114 u82 82),Z1516,Z1516⟩,⟨(R (R Z2485 u104 104) u110 110),Z7172,(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,Z3337⟩,⟨⟨(R u91 Z964 91),(R (R Z4791 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1631,(R Z6540 u104 104),Z1631,Z1631⟩,⟨Z2850,(R Z7465 u104 104),Z2850,Z2850⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1038 u82 82) u116 116),(R (R Z4815 u8 8) u72 72),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1657,(R (R (R Z6613 u52 52) u104 104) u116 116),Z1657,Z1657⟩,⟨Z2887,(R (R (R Z7527 u52 52) u82 82) u116 116),Z2887,Z2887⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z3996 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1208,Z5191,Z1208,Z1208⟩,⟨(R u39 Z2019 39),Z6851,(R u39 Z2019 39),(R u39 Z2019 39)⟩,⟨(R u108 Z3097 108),(R (R Z7759 u52 52) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z589 u44 44),Z4352,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1395 27),Z5752,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 Z2341 46),(R (R Z7033 u52 52) u116 116),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3273⟩,⟨⟨(R Z771 u77 77),Z4680,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1543,Z6224,Z1543,Z1543⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z7244 u52 52) u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1101 21),(R (R Z4853 u8 8) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1762,(R (R Z6694 u52 52) u116 116),Z1762,Z1762⟩,⟨(R u121 Z2935 121),(R Z7564 u82 82),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z406,Z4052,Z406,Z406⟩,⟨Z1240,Z5352,Z1240,Z1240⟩,⟨Z2137,(R (R Z6880 u52 52) u116 116),Z2137,Z2137⟩,⟨Z3158,(R (R Z7792 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u108 Z611 108),Z4448,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1427 91),Z5871,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2414,(R (R Z7114 u52 52) u116 116),Z2414,Z2414⟩,Z3295⟩,⟨⟨Z807,(R (R Z4739 u8 8) u72 72),Z807,Z807⟩,⟨(R u27 Z1565 27),Z6340,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2753,(R (R Z7287 u52 52) u116 116),Z2753,Z2753⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3817,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1136,(R (R Z4894 u8 8) u72 72),Z1136,Z1136⟩,⟨Z1831,Z6737,Z1831,Z1831⟩,⟨(R u57 Z2951 57),(R Z7664 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z484,Z4140,Z484,Z484⟩,⟨Z1307,Z5421,Z1307,Z1307⟩,⟨(R u108 Z2203 108),Z6935,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R Z3205 u110 110),(R (R Z7845 u52 52) u116 116),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u46 (R u13 Z680 13) 46),Z4540,(R u46 (R u13 Z680 13) 46),(R u46 (R u13 Z680 13) 46)⟩,⟨Z1502,Z6022,Z1502,Z1502⟩,⟨Z2443,Z7144,Z2443,Z2443⟩,Z3312⟩,⟨⟨Z894,(R (R Z4764 u8 8) u72 72),Z894,Z894⟩,⟨Z1608,(R Z6462 u104 104),Z1608,Z1608⟩,⟨Z2803,Z7444,Z2803,Z2803⟩,Z3540⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3863,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1180,Z5084,Z1180,Z1180⟩,⟨(R u101 Z1937 101),Z6791,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7723 u52 52) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u27 Z524 27),Z4256,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1377 27),Z5594,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2263 108),Z6989,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3251⟩,⟨⟨(R (R Z720 u77 77) u110 110),Z4604,(R (R Z720 u77 77) u110 110),(R (R Z720 u77 77) u110 110)⟩,⟨Z1520,Z6136,Z1520,Z1520⟩,⟨(R u121 Z2519 121),Z7193,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3352⟩,⟨⟨(R u91 Z973 91),(R (R Z4796 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1641,Z6558,Z1641,Z1641⟩,⟨(R Z2857 u103 103),Z7480,(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z989,(R (R Z4802 u8 8) u72 72),Z989,Z989⟩,⟨Z1646,Z6582,Z1646,Z1646⟩,⟨Z2863,(R (R Z7485 u52 52) u116 116),Z2863,Z2863⟩⟩,⟨⟨(R Z189 u72 72),Z3875,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1193,Z5095,Z1193,Z1193⟩,⟨(R u39 (R u37 Z1960 37) 39),(R Z6805 u82 82),(R u39 (R u37 Z1960 37) 39),(R u39 (R u37 Z1960 37) 39)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7733 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4292,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1382 91),Z5703,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2268 108),(R (R Z7005 u52 52) u116 116),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3262⟩,⟨⟨(R u13 Z726 13),Z4628,(R u13 Z726 13),(R u13 Z726 13)⟩,⟨Z1529,(R (R Z6156 u52 52) u116 116),Z1529,Z1529⟩,⟨Z2547,(R Z7204 u82 82),Z2547,Z2547⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3694,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1053 21),(R (R Z4828 u8 8) u72 72),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6619 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7538 u82 82),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4016 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1222 u8 8),Z5314,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2096 121),(R Z6858 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z3118 57),(R (R Z7764 u52 52) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4384,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1400 27),Z5819,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u46 (R (R Z2351 u38 38) u45 45) 46),Z7073,(R u46 (R (R Z2351 u38 38) u45 45) 46),(R u46 (R (R Z2351 u38 38) u45 45) 46)⟩,Z3278⟩,⟨⟨Z787,Z4704,Z787,Z787⟩,⟨Z1548,Z6310,Z1548,Z1548⟩,⟨Z2639,(R (R Z7261 u52 52) u116 116),Z2639,Z2639⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1106,(R (R Z4861 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1799,Z6716,Z1799,Z1799⟩,⟨(R u121 Z2940 121),(R Z7644 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4084,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1251 u72 72),Z5371,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2158 108),(R (R Z6897 u52 52) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z3173,(R (R (R Z7808 u52 52) u104 104) u116 116),Z3173,Z3173⟩⟩,⟨⟨(R (R u13 (R Z643 u5 5) 13) u45 45),Z4472,(R (R u13 (R Z643 u5 5) 13) u45 45),(R (R u13 (R Z643 u5 5) 13) u45 45)⟩,⟨(R u21 (R u13 Z1455 13) 21),Z5970,(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨Z2424,Z7128,Z2424,Z2424⟩,Z3300⟩,⟨⟨Z822,(R (R Z4751 u8 8) u72 72),Z822,Z822⟩,⟨(R u91 Z1580 91),(R (R Z6370 u82 82) u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2776 u38 38) u53 53),(R (R (R Z7407 u52 52) u82 82) u116 116),(R (R Z2776 u38 38) u53 53),(R (R Z2776 u38 38) u53 53)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3835,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R Z4901 u8 8) u72 72),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u108 Z1853 108),Z6753,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2956 57),(R (R Z7682 u52 52) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z498,Z4168,Z498,Z498⟩,⟨Z1345,Z5471,Z1345,Z1345⟩,⟨(R u108 Z2252 108),(R Z6947 u82 82),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z3210 u110 110),(R (R Z7851 u52 52) u116 116),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R u46 Z686 46),Z4560,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨Z1508,Z6066,Z1508,Z1508⟩,⟨(R u46 Z2451 46),(R (R Z7163 u52 52) u116 116),(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3317⟩,⟨⟨Z906,(R (R Z4784 u8 8) u72 72),Z906,Z906⟩,⟨Z1622,Z6494,Z1622,Z1622⟩,⟨Z2813,(R Z7453 u104 104),Z2813,Z2813⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1003,(R (R Z4806 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1650,Z6592,Z1650,Z1650⟩,⟨Z2873,(R (R Z7504 u82 82) u104 104),Z2873,Z2873⟩⟩,⟨⟨(R Z193 u72 72),Z3883,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1197 u85 85),Z5115,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u39 (R u37 Z1970 37) 39),Z6830,(R u39 (R u37 Z1970 37) 39),(R u39 (R u37 Z1970 37) 39)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7739,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u91 Z557 91),Z4320,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1387 91),Z5736,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2272 108),(R Z7013 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3266⟩,⟨⟨Z755,Z4652,Z755,Z755⟩,⟨Z1536,(R Z6178 u82 82),Z1536,Z1536⟩,⟨Z2573,(R (R (R Z7211 u52 52) u82 82) u116 116),Z2573,Z2573⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3724,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R Z4838 u8 8) u72 72),(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R u21 (R Z1067 u5 5) 21) u53 53)⟩,⟨(R (R Z1735 u33 33) u38 38),(R (R Z6676 u52 52) u116 116),(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R u57 Z2923 57),(R (R Z7544 u82 82) u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z300,(R (R Z4026 u8 8) u72 72),Z300,Z300⟩,⟨Z1228,Z5320,Z1228,Z1228⟩,⟨(R u121 Z2109 121),(R Z6862 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z3138 121),(R Z7773 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z603,Z4404,Z603,Z603⟩,⟨(R u27 Z1404 27),Z5849,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2388,Z7080,Z2388,Z2388⟩,Z3282⟩,⟨⟨Z796,Z4724,Z796,Z796⟩,⟨Z1552,(R Z6318 u104 104),Z1552,Z1552⟩,⟨(R Z2645 u116 116),(R (R (R Z7268 u52 52) u104 104) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3787,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1110,(R (R Z4872 u8 8) u72 72),Z1110,Z1110⟩,⟨(R Z1814 u103 103),(R Z6723 u104 104),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 Z2944 121),(R Z7652 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z463,Z4108,Z463,Z463⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5383,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2191 u44 44),Z6906,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z3186,(R (R (R Z7813 u52 52) u104 104) u116 116),Z3186,Z3186⟩⟩,⟨⟨(R u13 Z673 13),Z4500,(R u13 Z673 13),(R u13 Z673 13)⟩,⟨(R (R Z1494 u77 77) u85 85),Z5994,(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨(R Z2432 u103 103),Z7135,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3304⟩,⟨⟨(R Z827 u72 72),(R (R Z4756 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1590 91),(R (R (R Z6387 u52 52) u82 82) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2790,(R Z7426 u104 104),Z2790,Z2790⟩,Z3517⟩⟩,⟨⟨⟨Z149,Z3841,Z149,Z149⟩,⟨Z1148,Z4962,Z1148,Z1148⟩,⟨(R u101 Z1891 101),Z6762,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2976 121),(R (R Z7693 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z507,Z4204,Z507,Z507⟩,⟨Z1356,Z5495,Z1356,Z1356⟩,⟨(R u108 Z2256 108),(R (R (R Z6955 u52 52) u82 82) u116 116),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3234⟩,⟨⟨(R u46 Z691 46),Z4576,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1512,Z6090,Z1512,Z1512⟩,⟨(R u108 Z2468 108),(R (R Z7167 u52 52) u116 116),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3325⟩,⟨⟨(R u27 Z941 27),(R (R Z4788 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1628,Z6526,Z1628,Z1628⟩,⟨Z2837,Z7459,Z2837,Z2837⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,(R (R Z4811 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1654,Z6599,Z1654,Z1654⟩,⟨(R Z2880 u52 52),(R (R (R Z7518 u52 52) u82 82) u116 116),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z3984 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1201,Z5165,Z1201,Z1201⟩,⟨(R u39 (R u37 Z1974 37) 39),(R (R Z6844 u52 52) u116 116),(R u39 (R u37 Z1974 37) 39),(R u39 (R u37 Z1974 37) 39)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7745 u104 104),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z576,Z4340,Z576,Z576⟩,⟨(R u91 Z1391 91),Z5749,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2313 101),Z7029,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3270⟩,⟨⟨Z760,Z4668,Z760,Z760⟩,⟨Z1540,(R Z6204 u104 104),Z1540,Z1540⟩,⟨(R (R Z2590 u82 82) u116 116),Z7233,(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3746,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1098 21),(R (R Z4845 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1759,(R (R Z6690 u52 52) u116 116),Z1759,Z1759⟩,⟨(R u121 Z2932 121),(R (R (R Z7561 u52 52) u82 82) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4040 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1234,Z5341,Z1234,Z1234⟩,⟨Z2126,Z6877,Z2126,Z2126⟩,⟨(R u121 Z3149 121),Z7788,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4432,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1424 91),Z5859,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2401,Z7109,Z2401,Z2401⟩,Z3292⟩,⟨⟨(R Z803 u8 8),(R (R Z4735 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1559 27),(R (R Z6334 u52 52) u116 116),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2734 101),(R (R Z7283 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3813,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1114,(R (R Z4888 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1819,Z6729,Z1819,Z1819⟩,⟨(R u57 Z2948 57),Z7658,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z478,Z4124,Z478,Z478⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5412,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2197 108),Z6915,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3197,(R Z7817 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u13 Z677 13),Z4524,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R (R Z1499 u77 77) u85 85),(R (R Z6014 u52 52) u116 116),(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨(R u46 Z2437 46),(R (R Z7141 u52 52) u116 116),(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3308⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4761 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1597 91),(R Z6396 u82 82),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2800,Z7435,Z2800,Z2800⟩,Z3524⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3860,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 Z1160 21),Z5058,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1899 101),Z6788,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2980 121),Z7703,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z511,Z4232,Z511,Z511⟩,⟨(R u27 Z1365 27),Z5507,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2260 108),Z6979,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3245⟩,⟨⟨Z714,Z4592,Z714,Z714⟩,⟨Z1517,Z6126,Z1517,Z1517⟩,⟨(R u57 Z2490 57),(R Z7188 u82 82),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3339⟩,⟨⟨(R u91 Z967 91),(R (R Z4792 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1632,Z6550,Z1632,Z1632⟩,⟨(R Z2853 u103 103),(R Z7466 u104 104),(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1039 u82 82) u116 116),(R (R Z4820 u8 8) u72 72),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1658,(R (R (R Z6614 u52 52) u104 104) u116 116),Z1658,Z1658⟩,⟨Z2889,(R (R Z7531 u82 82) u104 104),Z2889,Z2889⟩⟩,⟨⟨Z290,(R (R Z4000 u8 8) u72 72),Z290,Z290⟩,⟨Z1210,Z5192,Z1210,Z1210⟩,⟨Z2028,(R (R Z6852 u52 52) u116 116),Z2028,Z2028⟩,⟨(R Z3100 u116 116),Z7760,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z590 u44 44),Z4356,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1396 27),Z5776,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u46 Z2342 46),Z7044,(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3274⟩,⟨⟨(R Z773 u77 77),Z4684,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1544,Z6226,Z1544,Z1544⟩,⟨Z2594,(R Z7249 u104 104),Z2594,Z2594⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1102 21),(R (R Z4855 u8 8) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1763,(R (R Z6696 u52 52) u116 116),Z1763,Z1763⟩,⟨(R u121 Z2936 121),Z7633,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z4064,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨Z1242,Z5356,Z1242,Z1242⟩,⟨(R u108 Z2145 108),Z6881,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u46 Z3166 46),(R (R Z7793 u52 52) u116 116),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z612,Z4456,Z612,Z612⟩,⟨(R u91 Z1428 91),Z5872,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2415,Z7119,Z2415,Z2415⟩,Z3296⟩,⟨⟨Z809,(R (R Z4740 u8 8) u72 72),Z809,Z809⟩,⟨(R u27 Z1566 27),(R Z6354 u82 82),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2764,(R (R Z7288 u52 52) u116 116),Z2764,Z2764⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1137,(R (R Z4896 u8 8) u72 72),Z1137,Z1137⟩,⟨(R (R Z1843 u44 44) u52 52),Z6738,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u57 Z2952 57),(R Z7665 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z486,Z4144,Z486,Z486⟩,⟨Z1324,Z5439,Z1324,Z1324⟩,⟨(R u108 Z2205 108),Z6937,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3206,Z7846,Z3206,Z3206⟩⟩,⟨⟨(R u46 (R u13 Z681 13) 46),Z4544,(R u46 (R u13 Z681 13) 46),(R u46 (R u13 Z681 13) 46)⟩,⟨Z1504,Z6044,Z1504,Z1504⟩,⟨Z2444,(R Z7147 u104 104),Z2444,Z2444⟩,Z3313⟩,⟨⟨Z896,(R (R Z4765 u8 8) u72 72),Z896,Z896⟩,⟨Z1614,(R Z6464 u104 104),Z1614,Z1614⟩,⟨Z2804,(R Z7445 u104 104),Z2804,Z2804⟩,Z3545⟩⟩,⟨⟨⟨Z177,Z3864,Z177,Z177⟩,⟨Z1181,Z5086,Z1181,Z1181⟩,⟨(R u101 Z1938 101),Z6792,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7725,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u27 Z528 27),Z4264,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1378 91),Z5596,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2264 108),(R Z6993 u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3257⟩,⟨⟨(R (R Z721 u77 77) u110 110),Z4608,(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨Z1524,(R Z6138 u104 104),Z1524,Z1524⟩,⟨(R u121 Z2525 121),(R Z7194 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3353⟩,⟨⟨(R u91 Z977 91),(R (R Z4797 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1642,Z6562,Z1642,Z1642⟩,⟨(R Z2858 u103 103),Z7481,(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3603⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28652 ok28652)
