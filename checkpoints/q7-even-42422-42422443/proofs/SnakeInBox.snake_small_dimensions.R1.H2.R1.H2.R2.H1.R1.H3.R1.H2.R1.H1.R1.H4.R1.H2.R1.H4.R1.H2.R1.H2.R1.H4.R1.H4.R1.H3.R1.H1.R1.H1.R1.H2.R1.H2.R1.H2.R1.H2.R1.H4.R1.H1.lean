import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s42441 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3227913) (lf 7231862348601457147924) (lf 90119)) (node (lf 55528357437477) (lf 1026927928028200990) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557138589) (lf 9298023803242437673012) (lf 106115557138589) (lf 106115557138589)) (node (lf 59930162274341) (lf 122052099489843) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 221195) (lf 3522871) (lf 8781496940485470027802) (lf 221195)) (node (lf 59927477755949) (lf 1080971125033140276) (lf 59927477755949) (lf 59927477755949)) (node (lf 1459221259681833026) (lf 806229005090111500) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 62129722712109) (lf 90169080578056) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 99516339626131) (lf 3490145) (lf 13959299142) (lf 99516339626131)) (node (lf 132503030833321) (lf 1144039659006836836) (lf 132503030833321) (lf 132503030833321)) (node (lf 6375989319) (lf 846758097833058324) (lf 6375989319) (lf 6375989319)) (node (lf 16175194321) (lf 8707529812508821061644) (lf 16175194321) (lf 16175194321))) (node (node (lf 33537051025421) (lf 107215269134347) (lf 33537051025421) (lf 33537051025421)) (node (lf 3825639449) (lf 756691606870229022) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 16577429564) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 6493947546356924235790) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335431) (lf 3178773) (lf 7674638249566820237332) (lf 1335431)) (node (lf 6641602578041397330052) (lf 1026913083346157608) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523358271) (lf 109959216627784) (lf 8523358271) (lf 8523358271)) (node (lf 16443547813) (lf 1112519963803762768) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961593105863866925062) (lf 3506497) (lf 107763145932836) (lf 9961593105863866925062)) (node (lf 1062952877965025444) (lf 900827140743299136) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 98531217821735768159698950) (lf 76973800472588) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507057627309) (lf 130851011411976) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 2080563219) (lf 3441003) (lf 8707746005082144538672) (lf 2080563219)) (node (lf 1482805) (lf 6641539518842936737816) (lf 1482805) (lf 1482805)) (node (lf 1513271052884099144) (lf 738675009270349850) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 1007699) (lf 8191093036038052151308) (lf 1007699) (lf 1007699))) (node (node (lf 846763051944411276) (lf 1026927927625547800) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1531963) (lf 1026907584512950302) (lf 1531963) (lf 1531963)) (node (lf 8389353557) (lf 15839158380) (lf 8389353557) (lf 8389353557)) (node (lf 9372081034554964132026) (lf 8781388847497343172622) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 13221798021) (lf 3490079) (lf 8191291198819703324692) (lf 13221798021)) (node (lf 15503515811) (lf 954870334929666092) (lf 15503515811) (lf 15503515811)) (node (lf 17114325151) (lf 738665113665699848) (lf 17114325151) (lf 17114325151)) (node (lf 1108016365720846502) (lf 5460875831733246869512) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1450125) (lf 3162443) (lf 882795691616272420) (lf 1450125)) (node (lf 131403519221903) (lf 1026930679290298440) (lf 131403519221903) (lf 131403519221903)) (node (lf 745551) (lf 806234502782550030) (lf 745551) (lf 745551)) (node (lf 69826438324271) (lf 8707745983091911983112) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1261038683667202056) (lf 3539313) (lf 1071960072789737532) (lf 1261038683667202056)) (node (lf 9002857885867424759972) (lf 83570937561112) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 1071941381696372762) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 8781442889593360089100) (lf 1728691) (lf 1728691))) (node (node (lf 10671546511) (lf 837755301926486044) (lf 10671546511) (lf 10671546511)) (node (lf 35738222026797) (lf 7084387486198430908456) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825498701855) (lf 999895882286219312) (lf 69825498701855) (lf 69825498701855)) (node (lf 14093884496544902398014) (lf 7231970431693979353102) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11208351879) (lf 3408175) (lf 107762474844186) (lf 11208351879)) (node (lf 11879653543) (lf 107214061436974) (lf 11879653543) (lf 11879653543)) (node (lf 1581245) (lf 135798813409288) (lf 1581245) (lf 1581245)) (node (lf 131956697792680) (lf 6936642379230459625480) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 10403111059) (lf 3408215) (lf 11811733552) (lf 10403111059)) (node (lf 35737416605737) (lf 1144031966183538774) (lf 35737416605737) (lf 35737416605737)) (node (lf 1925315) (lf 1112503466699915278) (lf 1925315) (lf 1925315)) (node (lf 1974385) (lf 6493893502061884063756) (lf 1974385) (lf 1974385))) (node (node (lf 17044376608787) (lf 3187075) (lf 1071978764487606342) (lf 17044376608787)) (node (lf 1564857) (lf 7084324429206577840156) (lf 1564857) (lf 1564857)) (node (lf 52232641372183) (lf 90167940005924) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549813) (lf 8781587004781436207116) (lf 16980549813) (lf 16980549813))) (node (node (lf 1581213) (lf 107212853674012) (lf 1581213) (lf 1581213)) (node (lf 68723570810909) (lf 7084360466799689891884) (lf 68723570810909) (lf 68723570810909)) (node (lf 1859683) (lf 1062952874139287612) (lf 1859683) (lf 1859683)) (node (lf 139654890127552) (lf 8781587005880947834894) (lf 139654890127552) (lf 139654890127552))))) (node (node (node (node (lf 286731) (lf 3244301) (lf 8707601874500905631764) (lf 286731)) (node (lf 10773348923201055662114) (lf 1135014319085289502) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 103915996946589) (lf 9298239976024551850036) (lf 103915996946589) (lf 103915996946589)) (node (lf 13134604253569890156580) (lf 129754385449030) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1155085) (lf 3440955) (lf 8707745992987516633114) (lf 1155085)) (node (lf 59926403915789) (lf 878307492936286266) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670172896167502018) (lf 9396215820) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 68727060930661) (lf 738665110377365512) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117110136316053) (lf 3391845) (lf 122059750096976) (lf 117110136316053)) (node (lf 16174686377) (lf 1135033563021803622) (lf 16174686377) (lf 16174686377)) (node (lf 6375989263) (lf 1112496870032703508) (lf 6375989263) (lf 6375989263)) (node (lf 16175177937) (lf 6936669403027247153164) (lf 16175177937) (lf 16175177937))) (node (node (lf 1946329101) (lf 878287699444989976) (lf 1946329101) (lf 1946329101)) (node (lf 8120705081) (lf 774706005379743774) (lf 8120705081) (lf 8120705081)) (node (lf 745499) (lf 16577495108) (lf 745499) (lf 745499)) (node (lf 8389615675) (lf 7674539167076483022862) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1335443) (lf 3375385) (lf 7231970434992514236436) (lf 1335443)) (node (lf 8412526040113556504708) (lf 92367030124555) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 12013461574) (lf 4228243487) (lf 4228243487)) (node (lf 134705543946405) (lf 5239505895649074839560) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7600842271574514024582) (lf 3195205) (lf 129753378816036) (lf 7600842271574514024582)) (node (lf 8707709976289488437388) (lf 1026926277485690944) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120453641) (lf 936825696293617676) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298240007368016167084) (lf 7674638242969750470664) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10671546515) (lf 3244397) (lf 1062946276331012144) (lf 10671546515)) (node (lf 93091568025198314593337380) (lf 711652312061558808) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1080978823360118984) (lf 792718204798894106) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 111830139851395718072385586) (lf 107761535320076) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52228882915343) (lf 107212585238552) (lf 52228882915343) (lf 52228882915343)) (node (lf 11585104751533025091634) (lf 9371720700947792756776) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6510256157) (lf 15973376110) (lf 6510256157) (lf 6510256157)) (node (lf 8389500989) (lf 9530032142) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1543577607) (lf 3457315) (lf 8781650059574266019860) (lf 1543577607)) (node (lf 8486285992611741450374) (lf 1026927928967725100) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11806208975238779568176) (lf 9127780360) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16175128777) (lf 6493893499862860808200) (lf 16175128777) (lf 16175128777))) (node (node (lf 1712265) (lf 3342667) (lf 936838887815823396) (lf 1712265)) (node (lf 1071961176731410598) (lf 1135017070347386952) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 876635) (lf 1112485874513608718) (lf 876635) (lf 876635)) (node (lf 110620845065368920025317422) (lf 1062924286098456584) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10268893321) (lf 3473779) (lf 1062957271447289924) (lf 10268893321)) (node (lf 516153) (lf 8855148809891132719132) (lf 516153) (lf 516153)) (node (lf 5704818709) (lf 16577232932) (lf 5704818709) (lf 5704818709)) (node (lf 8121131109) (lf 8781496932788888633356) (lf 8121131109) (lf 8121131109))) (node (node (lf 14966841503) (lf 900805696709787676) (lf 14966841503) (lf 14966841503)) (node (lf 33539064504349) (lf 9371783751342576058408) (lf 33539064504349) (lf 33539064504349)) (node (lf 105785658228184424664186958) (lf 1062946277069520944) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114816703) (lf 8781496933888400261134) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 40134926082057) (lf 3178801) (lf 129752707727386) (lf 40134926082057)) (node (lf 11879653541) (lf 1080971124630487086) (lf 11879653541) (lf 11879653541)) (node (lf 1597507) (lf 1112503466297262088) (lf 1597507) (lf 1597507)) (node (lf 8255283307) (lf 8191020976244990836744) (lf 8255283307) (lf 8255283307))) (node (node (lf 15944596496403) (lf 3539287) (lf 130853695766576) (lf 15944596496403)) (node (lf 11215908654132681343016) (lf 131954482479200) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8634058124478226382986) (lf 1062947927880466446) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 62129722499121) (lf 7674485122781442850828) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 85232590957989897477251082) (lf 3416479) (lf 8781713142954398154832) (lf 85232590957989897477251082)) (node (lf 1564851) (lf 774704905868115996) (lf 1564851) (lf 1564851)) (node (lf 14967038103) (lf 1112511164757819428) (lf 14967038103) (lf 14967038103)) (node (lf 1135041811574325428) (lf 5682263785514463297550) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 2617548835) (lf 1144021518205829148) (lf 2617548835) (lf 2617548835)) (node (lf 95509714816837451367415836) (lf 9297996777246626889772) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7181492323) (lf 135802839941188) (lf 7181492323) (lf 7181492323)) (node (lf 16913400000) (lf 6051225691885624573972) (lf 16913400000) (lf 16913400000))))) (node (node (node (node (lf 9518817198302440800262) (lf 3162383) (lf 107762072190996) (lf 9518817198302440800262)) (node (lf 125906229436579) (lf 878300894658461736) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298023808194401697964) (lf 102262635233338) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15369789605) (lf 130849870561350) (lf 15369789605) (lf 15369789605))) (node (node (lf 1206988891270258698) (lf 3195197) (lf 1062934181703106586) (lf 1206988891270258698)) (node (lf 130304007577765) (lf 107214866743354) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412670172895966150788) (lf 792710508217499660) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13429734148749317144620) (lf 8781388844198808289288) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7822230220957885309074) (lf 3359079) (lf 130856782774366) (lf 7822230220957885309074)) (node (lf 434227) (lf 1135039060579942512) (lf 434227) (lf 434227)) (node (lf 14027448463) (lf 936830091722645524) (lf 14027448463) (lf 14027448463)) (node (lf 1974481) (lf 8191048000041778364428) (lf 1974481) (lf 1974481))) (node (node (lf 10537361549) (lf 878300893584719896) (lf 10537361549) (lf 10537361549)) (node (lf 94300641436780481642561560) (lf 837756400163045406) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 16846151899) (lf 2023494) (lf 16846151899) (lf 16846151899)) (node (lf 17114833147) (lf 90169483231246) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 10000343173) (lf 3490073) (lf 7674728321559367811092) (lf 10000343173)) (node (lf 3154452519) (lf 1144021519011135528) (lf 3154452519) (lf 3154452519)) (node (lf 12953575599) (lf 1112467182413004808) (lf 12953575599) (lf 12953575599)) (node (lf 61029808136231) (lf 76974940848136) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14026924173) (lf 3342661) (lf 7674638258362913259556) (lf 14026924173)) (node (lf 34637904994319) (lf 1080971125838446656) (lf 34637904994319) (lf 34637904994319)) (node (lf 1477224663142137864) (lf 1112511163147206668) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 9298240007367613317292) (lf 7231970428395444469768) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7895918115861830975622) (lf 3162479) (lf 8781587024572645507120) (lf 7895918115861830975622)) (node (lf 103916265447589) (lf 774702706844860440) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107619411) (lf 882803943590625306) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 129751768203276) (lf 2007251) (lf 2007251))) (node (node (lf 10551960965571011592206) (lf 878288799225069596) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 138001394393243) (lf 9297942731852075089960) (lf 138001394393243) (lf 138001394393243)) (node (lf 1567305452923551772) (lf 96761721282608) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 16980549869) (lf 130851414065166) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 2617368583) (lf 3309861) (lf 7231862351899992031258) (lf 2617368583)) (node (lf 31339370061861) (lf 1135001672419401772) (lf 31339370061861) (lf 31339370061861)) (node (lf 1441187618913452080) (lf 846775145363636232) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16175112361) (lf 7674485120582419595272) (lf 16175112361) (lf 16175112361))) (node (node (lf 1543675923) (lf 3260753) (lf 8191291207615796346916) (lf 1543675923)) (node (lf 1071961176664227982) (lf 1080980471888609364) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794253) (lf 882803942785318926) (lf 1794253) (lf 1794253)) (node (lf 140203907735727) (lf 8781587002582412951560) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12416393365) (lf 3252619) (lf 8781587035567761784900) (lf 12416393365)) (node (lf 516147) (lf 6862945485923151052828) (lf 516147) (lf 516147)) (node (lf 14295916741) (lf 1112485875990003748) (lf 14295916741) (lf 14295916741)) (node (lf 8389566549) (lf 8707745985290935238668) (lf 8389566549) (lf 8389566549))) (node (node (lf 122606218043535) (lf 85771235885084) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570860061) (lf 954855486422417448) (lf 68723570860061) (lf 68723570860061)) (node (lf 1144036915530088654) (lf 1112519961656279088) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 140204578824415) (lf 8707745986390446866446) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1188989886728962057) (lf 3391797) (lf 792718201510559770) (lf 1188989886728962057)) (node (lf 11879653513) (lf 878304193998700596) (lf 11879653513) (lf 11879653513)) (node (lf 811075) (lf 1112518859460280328) (lf 811075) (lf 811075)) (node (lf 16040960235) (lf 6493947543058389352456) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004497941) (lf 3277149) (lf 122058407919676) (lf 29139004497941)) (node (lf 11879702701) (lf 1035953267949748324) (lf 11879702701) (lf 11879702701)) (node (lf 15906480325) (lf 806234503185203220) (lf 15906480325) (lf 15906480325)) (node (lf 1657386792527724592) (lf 5682263784414951669772) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 8043492070650799079562) (lf 3383707) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564823) (lf 8855220867485170778140) (lf 1564823) (lf 1564823)) (node (lf 14430052505) (lf 1071955128611618852) (lf 14430052505) (lf 14430052505)) (node (lf 974935) (lf 6936642382528994508814) (lf 974935) (lf 974935))) (node (node (lf 15235063971) (lf 878300893987373086) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472891) (lf 94566053838892) (lf 139101174472891) (lf 139101174472891)) (node (lf 15369789603) (lf 1112518863486812228) (lf 15369789603) (lf 15369789603)) (node (lf 3252619) (lf 7231817312605183361044) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 129752305074196) (lf 1335429)) (node (lf 125906229469349) (lf 878307491728326696) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564735) (lf 105561170116672) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 1062963873282097232) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3375425) (lf 8707863086577828479002) (lf 1171471)) (node (lf 130304812884133) (lf 1080971125435793466) (lf 130304812884133) (lf 130304812884133)) (node (lf 98531217821735768226848834) (lf 882782500765073420) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 132507057873069) (lf 9127378952) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1237015) (lf 3506535) (lf 8781496952580097933360) (lf 1237015)) (node (lf 1482931) (lf 1144052856904466556) (lf 1482931) (lf 1482931)) (node (lf 1712209) (lf 999897533499818004) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 6493992581253686394892) (lf 958547) (lf 958547))) (node (node (lf 10537312397) (lf 954870333587488792) (lf 10537312397) (lf 10537312397)) (node (lf 12953526441) (lf 900806794946347038) (lf 12953526441) (lf 12953526441)) (node (lf 1126021967331868826) (lf 16577593424) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17114816747) (lf 738668408912248846) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11074117765) (lf 3277083) (lf 936830091722801172) (lf 11074117765)) (node (lf 6912532487) (lf 878304193461829676) (lf 6912532487) (lf 6912532487)) (node (lf 12819325087) (lf 693629112828510216) (lf 12819325087) (lf 12819325087)) (node (lf 13208400242012120989734) (lf 7674476113383164837896) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1450127) (lf 3342663) (lf 7231970443788607258660) (lf 1450127)) (node (lf 61027123585039) (lf 954873085252239432) (lf 61027123585039) (lf 61027123585039)) (node (lf 13490495625) (lf 1071933685114978316) (lf 13490495625) (lf 13490495625)) (node (lf 69826572574823) (lf 8781496930589865377800) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1261021641035644936) (lf 3342703) (lf 882808885755805756) (lf 1261021641035644936)) (node (lf 134702859460773) (lf 864774697781821464) (lf 134702859460773) (lf 134702859460773)) (node (lf 14698586323) (lf 936833390257528858) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 792710504929165324) (lf 2056403) (lf 2056403))) (node (node (lf 10671579287) (lf 878296495806578716) (lf 10671579287) (lf 10671579287)) (node (lf 1126003273486450842) (lf 810740298346299432) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1826911) (lf 936845484885434416) (lf 1826911) (lf 1826911)) (node (lf 1139548161054703804) (lf 7674638246268285353998) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 9597689991) (lf 3424553) (lf 8707601877799440515098) (lf 9597689991)) (node (lf 10920724719606218145828) (lf 878304193596047406) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1581247) (lf 1112496869227397128) (lf 1581247) (lf 1581247)) (node (lf 131956832239784) (lf 5682263782215928414216) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 82814444134824463330082835) (lf 3227987) (lf 8781650068370359042084) (lf 82814444134824463330082835)) (node (lf 62125695688749) (lf 1026938372113596502) (lf 62125695688749) (lf 62125695688749)) (node (lf 1794255) (lf 135799216062478) (lf 1794255) (lf 1794255)) (node (lf 8855513644349823500462) (lf 5460875833932270125068) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12416393353) (lf 3449251) (lf 999913472794427462) (lf 12416393353)) (node (lf 974887) (lf 9297915703657241051164) (lf 974887) (lf 974887)) (node (lf 16443416725) (lf 882803944261713956) (lf 16443416725) (lf 16443416725)) (node (lf 7852433461) (lf 1062926485121712140) (lf 7852433461) (lf 7852433461))) (node (node (lf 12953313437) (lf 1035913685531148316) (lf 12953313437) (lf 12953313437)) (node (lf 35738221912093) (lf 1144006672785539112) (lf 35738221912093) (lf 35738221912093)) (node (lf 1144036915261587614) (lf 1112496872717058108) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 17114833089) (lf 1062927584633339918) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 13490266249) (lf 3408183) (lf 8781442897289941483546) (lf 13490266249)) (node (lf 33538393350181) (lf 107214464090164) (lf 33538393350181) (lf 33538393350181)) (node (lf 1613893) (lf 806222408020246540) (lf 1613893) (lf 1613893)) (node (lf 16846282987) (lf 7674539163777948139528) (lf 16846282987) (lf 16846282987))) (node (node (lf 10182836931263069331474) (lf 3211615) (lf 114362363281476) (lf 10182836931263069331474)) (node (lf 132504104607919) (lf 125353654681700) (lf 132504104607919) (lf 132504104607919)) (node (lf 5436465223) (lf 792714901700608020) (lf 5436465223) (lf 5436465223)) (node (lf 132507192107185) (lf 7231790286609372577804) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1286173) (lf 3506559) (lf 1286173) (lf 1286173)) (node (lf 2023575) (lf 1080949679992864796) (lf 2023575) (lf 2023575)) (node (lf 14363033752) (lf 16577331248) (lf 14363033752) (lf 14363033752)) (node (lf 206716307161204) (lf 8707529813608332689422) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 55528088969251) (lf 954870333990141982) (lf 55528088969251) (lf 55528088969251)) (node (lf 103916399599773) (lf 1080959575597514798) (lf 103916399599773) (lf 103916399599773)) (node (lf 59930162520133) (lf 114354578571315) (lf 59930162520133) (lf 59930162520133)) (node (lf 3547567) (lf 8781343814799604269076) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155655) (lf 3326217) (lf 738671707447132180) (lf 155655)) (node (lf 55528894308389) (lf 1035935127282958366) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472885) (lf 8855337974269622157364) (lf 139101174472885) (lf 139101174472885)) (node (lf 64328208785445) (lf 122057803939910) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1155211) (lf 3227961) (lf 882790194058133530) (lf 1155211)) (node (lf 59926672416781) (lf 107214464286772) (lf 59926672416781) (lf 59926672416781)) (node (lf 1459221260487139394) (lf 806234502648332300) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 68726792478821) (lf 6493992579054663139336) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 117110136283283) (lf 3514795) (lf 14898937926) (lf 117110136283283)) (node (lf 12953460909) (lf 1144039662764933220) (lf 12953460909) (lf 12953460909)) (node (lf 7449731143) (lf 846775146168942612) (lf 7449731143) (lf 7449731143)) (node (lf 16175194289) (lf 8781316788803793485836) (lf 16175194289) (lf 16175194289))) (node (node (lf 1946378253) (lf 13087014923) (lf 1946378253) (lf 1946378253)) (node (lf 8120639541) (lf 9297915704756752678942) (lf 8120639541) (lf 8120639541)) (node (lf 778331) (lf 13153894451) (lf 778331) (lf 778331)) (node (lf 8523849851) (lf 6936669404126758780942) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1597575) (lf 3195157) (lf 8191147083631627206676) (lf 1597575)) (node (lf 8412526040113757855906) (lf 1026927928699289640) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228341807) (lf 1035945570093285462) (lf 4228341807) (lf 4228341807)) (node (lf 15369543845) (lf 1071978769118249054) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961593105864873598986) (lf 3522881) (lf 11006427172) (lf 9961593105864873598986)) (node (lf 1062946280693858444) (lf 954870336271843392) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1646665) (lf 135799081844748) (lf 1646665) (lf 1646665)) (node (lf 139104127590573) (lf 6936768480020026228744) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2080563207) (lf 3539307) (lf 8781532981377116962864) (lf 2080563207)) (node (lf 31339638464533) (lf 7084261376612771282968) (lf 31339638464533) (lf 31339638464533)) (node (lf 1513271053890756686) (lf 1112479278249050138) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1007667) (lf 8707601870102859120652) (lf 1007667) (lf 1007667))) (node (node (lf 1302559) (lf 1035935126880305176) (lf 1302559) (lf 1302559)) (node (lf 34638710399003) (lf 6420241649148895789096) (lf 34638710399003) (lf 34638710399003)) (node (lf 6107602973) (lf 15838666860) (lf 6107602973) (lf 6107602973)) (node (lf 2072701) (lf 96766553096206) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7231862348606289805445) (lf 3522847) (lf 8707800032884510294036) (lf 7231862348606289805445)) (node (lf 11745419399) (lf 963877534184423468) (lf 11745419399) (lf 11745419399)) (node (lf 1581121) (lf 1112479277041090568) (lf 1581121) (lf 1581121)) (node (lf 16175128805) (lf 5682236760618164142088) (lf 16175128805) (lf 16175128805))) (node (node (lf 1712269) (lf 3195211) (lf 7674728330355460833316) (lf 1712269)) (node (lf 131403384938639) (lf 1035937878545055816) (lf 131403384938639) (lf 131403384938639)) (node (lf 876623) (lf 9529876494) (lf 876623) (lf 876623)) (node (lf 69826438291503) (lf 8781532959386884407304) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893333) (lf 3359091) (lf 8707863105269526151228) (lf 10268893333)) (node (lf 9002857885867424759956) (lf 1080947481506611224) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704933445) (lf 11006271524) (lf 5704933445) (lf 5704933445)) (node (lf 9224480056518695862450) (lf 7231970430594467725324) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14966579351) (lf 878304192388087836) (lf 14966579351) (lf 14966579351)) (node (lf 35738222026781) (lf 837761896110571560) (lf 35738222026781) (lf 35738222026781)) (node (lf 52232909938719) (lf 1112511165563125808) (lf 52232909938719) (lf 52232909938719)) (node (lf 14093884494345342271550) (lf 846754799969337358) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 747680011046158471) (lf 3440943) (lf 10335338522) (lf 747680011046158471)) (node (lf 11342766217) (lf 1026916381881040942) (lf 11342766217) (lf 11342766217)) (node (lf 12953526449) (lf 936823494652878856) (lf 12953526449) (lf 12953526449)) (node (lf 1925227) (lf 7231790284410349322248) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 3424599) (lf 114361021104176) (lf 14161207443)) (node (lf 62125695672361) (lf 125353654517856) (lf 62125695672361) (lf 62125695672361)) (node (lf 1925339) (lf 999897533097164814) (lf 1925339) (lf 1925339)) (node (lf 62129856946257) (lf 6936615359831718608908) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 32437673631771) (lf 3219847) (lf 1071986461069115462) (lf 32437673631771)) (node (lf 1515687) (lf 774704904257503260) (lf 1515687) (lf 1515687)) (node (lf 12618104422856248672278) (lf 936838887815667748) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443547861) (lf 8707863078881247084556) (lf 16443547861) (lf 16443547861))) (node (node (lf 1581209) (lf 1134992877333479452) (lf 1581209) (lf 1581209)) (node (lf 68723570745373) (lf 810742497369554988) (lf 68723570745373) (lf 68723570745373)) (node (lf 6913040483) (lf 1071960077420576828) (lf 6913040483) (lf 6913040483)) (node (lf 17047716032) (lf 8707863079980758712334) (lf 17047716032) (lf 17047716032))))) (node (node (node (node (lf 286739) (lf 3260685) (lf 8781388850795878055956) (lf 286739)) (node (lf 10773348927599370608674) (lf 1144021518340046878) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 139100905971885) (lf 864793389479493690) (lf 139100905971885) (lf 139100905971885)) (node (lf 13134604257418382180388) (lf 129750358917190) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 147336437276682) (lf 3506491) (lf 8781532969282489057306) (lf 147336437276682)) (node (lf 59927477723149) (lf 900827140340645946) (lf 59927477723149) (lf 59927477723149)) (node (lf 7822338331541218279556) (lf 16577036300) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129722662957) (lf 7674584199774221926408) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 117110136348821) (lf 3424613) (lf 129756331606096) (lf 117110136348821)) (node (lf 16174817457) (lf 1144040762276560998) (lf 16174817457) (lf 16174817457)) (node (lf 7449731087) (lf 81368558493716) (lf 7449731087) (lf 7449731087)) (node (lf 16175177905) (lf 7231817308207136849932) (lf 16175177905) (lf 16175177905))) (node (node (lf 4093878293) (lf 878288798956634136) (lf 4093878293) (lf 4093878293)) (node (lf 3825541145) (lf 810734800788160542) (lf 3825541145) (lf 3825541145)) (node (lf 8255168603) (lf 573491) (lf 8255168603) (lf 8255168603)) (node (lf 8523833435) (lf 8191048001141289992206) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 1597587) (lf 3408153) (lf 846758098504220692) (lf 1597587)) (node (lf 8412526040113757855876) (lf 92367030345768) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8523341871) (lf 806221308240166920) (lf 8523341871) (lf 8523341871)) (node (lf 9003074083391570215076) (lf 5460866824533992112136) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9597722761) (lf 3227973) (lf 130852890460196) (lf 9597722761)) (node (lf 1433647) (lf 1026927930309902400) (lf 1433647) (lf 1433647)) (node (lf 44535120437257) (lf 1112503466565697548) (lf 44535120437257) (lf 44535120437257)) (node (lf 8855504637150434525356) (lf 8191147077034557440008) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14429642899) (lf 3260781) (lf 1071953475719970864) (lf 14429642899)) (node (lf 93091568025198314593337364) (lf 9297870665461944008728) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 1112485875318915098) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 9395814412) (lf 2023669) (lf 2023669))) (node (node (lf 52228882882575) (lf 1135014318682636312) (lf 52228882882575) (lf 52228882882575)) (node (lf 94905178124558541550665754) (lf 6641611585233067819048) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389402653) (lf 15972884590) (lf 8389402653) (lf 8389402653)) (node (lf 14020088513050675347516) (lf 114358739402766) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2617319431) (lf 3522851) (lf 8781713109969049321492) (lf 2617319431)) (node (lf 1384489) (lf 1035935128222482476) (lf 1384489) (lf 1384489)) (node (lf 1441187619047702584) (lf 16577003528) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16175128745) (lf 6936615357632695353352) (lf 16175128745) (lf 16175128745))) (node (node (lf 1712305) (lf 3178833) (lf 999889283538534436) (lf 1712305)) (node (lf 1071953480082833550) (lf 1144024269602144328) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12175328519692063621130) (lf 846775145766289422) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 110621361578709332567638062) (lf 1071931485487415304) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1253527) (lf 3506547) (lf 1071964470836248644) (lf 1253527)) (node (lf 466983) (lf 6346436651858344083484) (lf 466983) (lf 466983)) (node (lf 7852433429) (lf 792723697793630244) (lf 7852433429) (lf 7852433429)) (node (lf 8121131093) (lf 882782497476739084) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606218076311) (lf 900827138327379996) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723570860085) (lf 864783495485456424) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612375) (lf 1112518862144634928) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114718431) (lf 882783596988366862) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1188972293469052934) (lf 3211569) (lf 130852219371546) (lf 1188972293469052934)) (node (lf 12416524453) (lf 107214061633582) (lf 12416524453) (lf 12416524453)) (node (lf 565315) (lf 999873890375589896) (lf 565315) (lf 565315)) (node (lf 7449960547) (lf 8707529810309797806088) (lf 7449960547) (lf 7449960547))) (node (node (lf 29138736029715) (lf 3178845) (lf 107764756545596) (lf 29138736029715)) (node (lf 11216124826914795126824) (lf 13087211616) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14027432133) (lf 1112518859862933518) (lf 14027432133) (lf 14027432133)) (node (lf 1657386792662171728) (lf 8190993956846249820172) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 85232590957988797898440714) (lf 3441021) (lf 8781713150650979549278) (lf 85232590957988797898440714)) (node (lf 1466535) (lf 9297933718055750565916) (lf 1466535) (lf 1466535)) (node (lf 1108007568553951382) (lf 1062939679261089828) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 991351) (lf 6051198666989325418510) (lf 991351) (lf 991351))) (node (node (lf 6644080675) (lf 878294296917508126) (lf 6644080675) (lf 6644080675)) (node (lf 95509714830349899516968988) (lf 9298023798844391161900) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6913024035) (lf 936856486645727300) (lf 6913024035) (lf 6913024035)) (node (lf 3162371) (lf 84672327663636) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3211535) (lf 9932685332) (lf 1106053)) (node (lf 99517413531813) (lf 878304193193394216) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401697948) (lf 9298239979323086733370) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307497681093) (lf 135805658841158) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 10537246853) (lf 3277117) (lf 1071941381092065306) (lf 10537246853)) (node (lf 130304812916909) (lf 1026922978950807610) (lf 130304812916909) (lf 130304812916909)) (node (lf 56630151028807) (lf 846775145632071692) (lf 56630151028807) (lf 56630151028807)) (node (lf 13429788193594314407980) (lf 96766150443016) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7822230218758660702340) (lf 3408231) (lf 130857722298476) (lf 7822230218758660702340)) (node (lf 483379) (lf 1144046259834699888) (lf 483379) (lf 483379)) (node (lf 16040845519) (lf 936847138716516372) (lf 16040845519) (lf 16040845519)) (node (lf 1974449) (lf 8707556834106585333772) (lf 1974449) (lf 1974449))) (node (node (lf 12684861595) (lf 878304192119652376) (lf 12684861595) (lf 12684861595)) (node (lf 12953526453) (lf 864777996316704798) (lf 12953526453) (lf 12953526453)) (node (lf 14967070875) (lf 13959299123) (lf 14967070875) (lf 14967070875)) (node (lf 16980599019) (lf 6493992582353198022670) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11074084997) (lf 3522841) (lf 8191237155624174780436) (lf 11074084997)) (node (lf 6912548903) (lf 878297596391964716) (lf 6912548903) (lf 6912548903)) (node (lf 12953575583) (lf 666607515064238088) (lf 12953575583) (lf 12953575583)) (node (lf 13208400242012121219142) (lf 6493884492663606050824) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1171593) (lf 3162439) (lf 8191147092427720228900) (lf 1171593)) (node (lf 61027123601455) (lf 107215269593152) (lf 61027123601455) (lf 61027123601455)) (node (lf 14027399365) (lf 1112518859728715788) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 846751501434454024) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 3211631) (lf 8707863098672456384560) (lf 1253401)) (node (lf 103916265447573) (lf 8855220865286147522584) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839151123) (lf 84667093377050) (lf 5839151123) (lf 5839151123)) (node (lf 2007219) (lf 130851279847436) (lf 2007219) (lf 2007219))) (node (node (lf 10551960982613777399830) (lf 756690508633669660) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 855787295844221082) (lf 6862999535715749363752) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1567320846489042972) (lf 98418102419504) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 16980549821) (lf 6936768483318561112078) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 4764852231) (lf 3326245) (lf 738675005982015514) (lf 4764852231)) (node (lf 26940786647049) (lf 1135014320024813612) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575613) (lf 882780298319126536) (lf 12953575613) (lf 12953575613)) (node (lf 15369576617) (lf 8190993954647226564616) (lf 15369576617) (lf 15369576617))) (node (node (lf 1812111379) (lf 3293521) (lf 8707800041680603316260) (lf 1812111379)) (node (lf 1450033) (lf 116561319755860) (lf 1450033) (lf 1450033)) (node (lf 1925325) (lf 1112496869630050318) (lf 1925325) (lf 1925325)) (node (lf 140203773452463) (lf 8707863076682223829000) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1253525) (lf 3375481) (lf 8707863109667572662340) (lf 1253525)) (node (lf 417831) (lf 7084306414808068325404) (lf 417831) (lf 417831)) (node (lf 14295916693) (lf 846775147242684452) (lf 14295916693) (lf 14295916693)) (node (lf 8389566517) (lf 8781532961585907662860) (lf 8389566517) (lf 8389566517))) (node (node (lf 122608365592719) (lf 107212853477404) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738221977645) (lf 92367030583336) (lf 35738221977645) (lf 35738221977645)) (node (lf 1004422578034032798) (lf 882808885621522483) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 140203773386943) (lf 8781532962685419290638) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 11342520455) (lf 3424565) (lf 7674638252865355120666) (lf 11342520455)) (node (lf 12416524425) (lf 878307492533633076) (lf 12416524425) (lf 12416524425)) (node (lf 1614019) (lf 1071955126732570632) (lf 1614019) (lf 1614019)) (node (lf 15906726115) (lf 6936669400828223897608) (lf 15906726115) (lf 15906726115))) (node (node (lf 46731190542357) (lf 3293533) (lf 129754989428796) (lf 46731190542357)) (node (lf 106114751783081) (lf 1035953271707844708) (lf 106114751783081) (lf 106114751783081)) (node (lf 13758931085) (lf 1112479277846396948) (lf 13758931085) (lf 13758931085)) (node (lf 16175194349) (lf 81373255860236) (lf 16175194349) (lf 16175194349))) (node (node (lf 8043618172539944263818) (lf 3408255) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2023615) (lf 8855301932278463594524) (lf 2023615) (lf 2023615)) (node (lf 14295834777) (lf 11811577904) (lf 14295834777) (lf 14295834777)) (node (lf 2089207) (lf 7231790287708884205582) (lf 2089207) (lf 2089207))) (node (node (lf 1017911383462019235) (lf 878304192522305566) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 103916399665325) (lf 1080958476622889004) (lf 103916399665325) (lf 103916399665325)) (node (lf 15504007331) (lf 1071964470836232243) (lf 15504007331) (lf 15504007331)) (node (lf 3260675) (lf 693635711173345300) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3358995) (lf 130851816718356) (lf 1597573)) (node (lf 99517413499013) (lf 900827139132686376) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592315) (lf 1144019866924875840) (lf 4362592315) (lf 4362592315)) (node (lf 15906676933) (lf 1062963869255565392) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603750407) (lf 3408193) (lf 8781713113267584204826) (lf 25840603750407)) (node (lf 130303739076749) (lf 107214866939962) (lf 130303739076749) (lf 130303739076749)) (node (lf 98530627489893313900199942) (lf 1112496869495832588) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104396091621) (lf 114358336749576) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1677910035) (lf 3539303) (lf 882802288686039088) (lf 1677910035)) (node (lf 1532083) (lf 6346382606463792283672) (lf 1532083) (lf 1532083)) (node (lf 62128917192777) (lf 1112518860265586708) (lf 62128917192777) (lf 62128917192777)) (node (lf 958515) (lf 7231862344203410636812) (lf 958515) (lf 958515))) (node (node (lf 12684861589) (lf 963877532842246168) (lf 12684861589) (lf 12684861589)) (node (lf 12953526425) (lf 1026907583170740254) (lf 12953526425) (lf 12953526425)) (node (lf 6510305365) (lf 14898937907) (lf 6510305365) (lf 6510305365)) (node (lf 17114816699) (lf 7674584203072756809742) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221601413) (lf 3359007) (lf 999880487445512212) (lf 13221601413)) (node (lf 11745435815) (lf 864785690951942188) (lf 11745435815) (lf 11745435815)) (node (lf 17114325179) (lf 806229004821676040) (lf 17114325179) (lf 17114325179)) (node (lf 16040911075) (lf 8190984947447971807240) (lf 16040911075) (lf 16040911075))) (node (node (lf 1712271) (lf 3375433) (lf 846766894597242916) (lf 1712271)) (node (lf 11142328850567662002214) (lf 963880284506996808) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 13490495625) (lf 806225706689396750) (lf 13490495625) (lf 13490495625)) (node (lf 62129856897071) (lf 882780298453483528) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1261038683667218452) (lf 3441009) (lf 8707746011679214305340) (lf 1261038683667218452)) (node (lf 134702859460757) (lf 864774699392434200) (lf 134702859460757) (lf 134702859460757)) (node (lf 14698602707) (lf 1112503467505221658) (lf 14698602707) (lf 14698602707)) (node (lf 2056371) (lf 7674638245168773726220) (lf 2056371) (lf 2056371))) (node (node (lf 10671579279) (lf 783712106397941788) (lf 10671579279) (lf 10671579279)) (node (lf 1126004372998078618) (lf 8855247895680004816936) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690034775) (lf 936845487502917680) (lf 53332690034775) (lf 53332690034775)) (node (lf 2089087) (lf 8191147080333092323342) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134560903) (lf 3457321) (lf 8781388854094412939290) (lf 10134560903)) (node (lf 10920724719606218145800) (lf 878307492130979886) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12953559225) (lf 74771488727048) (lf 12953559225) (lf 12953559225)) (node (lf 1080990369708572840) (lf 6051198663690790535176) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 10134659219) (lf 3342675) (lf 8781713118765142343716) (lf 10134659219)) (node (lf 35737416622121) (lf 1035945575126450262) (lf 35737416622121) (lf 35737416622121)) (node (lf 1925327) (lf 936826793187762190) (lf 1925327) (lf 1925327)) (node (lf 9372026984762365821102) (lf 5682236762817187397644) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1253513) (lf 3473785) (lf 1062963868517138502) (lf 1253513)) (node (lf 974871) (lf 6420241642551826022428) (lf 974871) (lf 974871)) (node (lf 1098995421161226388) (lf 1112496871106445348) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 112434676557187076642734132) (lf 1071933684510670860) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1302681) (lf 1035935127148740636) (lf 1302681) (lf 1302681)) (node (lf 68723839311917) (lf 9372080988917983051816) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371950412022486253726) (lf 103358791122995) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 17114734785) (lf 1071934784022298638) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 7379454317793297612932) (lf 3424567) (lf 7231970438291049119770) (lf 7379454317793297612932)) (node (lf 26941055082509) (lf 1026919680415924276) (lf 26941055082509) (lf 26941055082509)) (node (lf 55531042054213) (lf 639588120886624268) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941613) (lf 8191047997842755108872) (lf 1941613) (lf 1941613))) (node (node (lf 10182981046451145187346) (lf 3318163) (lf 122058944790596) (lf 10182981046451145187346)) (node (lf 16174686383) (lf 125357412778084) (lf 16174686383) (lf 16174686383)) (node (lf 6376005711) (lf 806241100255068180) (lf 6376005711) (lf 6376005711)) (node (lf 1974511) (lf 666609715362562060) (lf 1974511) (lf 1974511))) (node (node (lf 15944730714125) (lf 3539327) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653869361316282518) (lf 9298239962830412316700) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 117661972889752) (lf 12616958003) (lf 117661972889752) (lf 117661972889752)) (node (lf 1693419988264583224) (lf 8781316789903305113614) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 55528357404707) (lf 963877533244899358) (lf 55528357404707) (lf 55528357404707)) (node (lf 139100906021037) (lf 95665565466670) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930162520101) (lf 114361222430790) (lf 59930162520101) (lf 59930162520101)) (node (lf 3383707) (lf 90169885884436) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286727) (lf 3178765) (lf 7674584206371291693076) (lf 286727)) (node (lf 55528894341157) (lf 1080971123556745246) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557073053) (lf 98964100350004) (lf 106115557073053) (lf 106115557073053)) (node (lf 13134604257418382426180) (lf 122053777408070) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1171595) (lf 3359035) (lf 7674728324857902694426) (lf 1171595)) (node (lf 33538124849165) (lf 1135014320561684532) (lf 33538124849165) (lf 33538124849165)) (node (lf 125908377247941) (lf 1112479277309526028) (lf 125908377247941) (lf 125908377247941)) (node (lf 59930565189677) (lf 6936714436824497684488) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 99516339658901) (lf 3539297) (lf 15838576710) (lf 99516339658901)) (node (lf 16174686381) (lf 1080990367493259366) (lf 16174686381) (lf 16174686381)) (node (lf 5302181903) (lf 846758101792555028) (lf 5302181903) (lf 5302181903)) (node (lf 132507191877809) (lf 84671790792716) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 4093878299) (lf 125357412614155) (lf 4093878299) (lf 4093878299)) (node (lf 4362543145) (lf 6420241643651337650206) (lf 4362543145) (lf 4362543145)) (node (lf 745555) (lf 13154803780) (lf 745555) (lf 745555)) (node (lf 8389615723) (lf 7231817309306648477710) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1204363) (lf 3227925) (lf 8707655917696434176020) (lf 1204363)) (node (lf 8412490009117514285188) (lf 1035935127954047016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228341791) (lf 126451891093600) (lf 4228341791) (lf 4228341791)) (node (lf 134706081079461) (lf 1112519964743286878) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 81605370723245044522893318) (lf 3547567) (lf 114360215797796) (lf 81605370723245044522893318)) (node (lf 1062952877965025420) (lf 963877535526600768) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 44535120453701) (lf 936825693676134412) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127393965) (lf 7231916385199915925512) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5838725143) (lf 3178861) (lf 936845484885590064) (lf 5838725143)) (node (lf 33538661720085) (lf 711652310450946072) (lf 33538661720085) (lf 33538661720085)) (node (lf 1513271053890756680) (lf 10335182874) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 811091) (lf 96766418878476) (lf 811091) (lf 811091))) (node (node (lf 17044242358287) (lf 1080947480969371672) (lf 17044242358287) (lf 17044242358287)) (node (lf 67624193466427) (lf 7084324435803647606824) (lf 67624193466427) (lf 67624193466427)) (node (lf 8389353501) (lf 16577822828) (lf 8389353501) (lf 8389353501)) (node (lf 8389615725) (lf 103363622961166) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 1105927) (lf 3359011) (lf 8781587009179482718228) (lf 1105927)) (node (lf 15503581351) (lf 107213927219244) (lf 15503581351) (lf 15503581351)) (node (lf 35738356260913) (lf 9127223304) (lf 35738356260913) (lf 35738356260913)) (node (lf 15504023753) (lf 6051171642093026263048) (lf 15504023753) (lf 15504023753))) (node (node (lf 14027202701) (lf 3244363) (lf 8707745998485074772004) (lf 14027202701)) (node (lf 131404458745999) (lf 1080973874818842696) (lf 131404458745999) (lf 131404458745999)) (node (lf 647179) (lf 12013649934) (lf 647179) (lf 647179)) (node (lf 61029808201775) (lf 936823494653034504) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 84122774184073) (lf 3391859) (lf 936856480001867844) (lf 84122774184073)) (node (lf 9002839869819446395028) (lf 6346391615862070296604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704933397) (lf 12013830180) (lf 5704933397) (lf 5704933397)) (node (lf 2007157) (lf 846753700457709580) (lf 2007157) (lf 2007157))) (node (node (lf 12819095695) (lf 864776894858919964) (lf 12819095695) (lf 12819095695)) (node (lf 68723839311931) (lf 837761897721184296) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364451359) (lf 1062946276330856496) (lf 69825364451359) (lf 69825364451359)) (node (lf 17114816751) (lf 8191201123528620867598) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 1122313) (lf 3457327) (lf 114359544709146) (lf 1122313)) (node (lf 101716705222821) (lf 1026927929101942830) (lf 101716705222821) (lf 101716705222821)) (node (lf 1581241) (lf 936847137911209992) (lf 1581241) (lf 1581241)) (node (lf 7449976939) (lf 666607516339306504) (lf 7449976939) (lf 7449976939))) (node (node (lf 7748434236364146507923) (lf 3473751) (lf 122057602613296) (lf 7748434236364146507923)) (node (lf 62126769446957) (lf 125357412614240) (lf 62126769446957) (lf 62126769446957)) (node (lf 1794187) (lf 999877190588547086) (lf 1794187) (lf 1794187)) (node (lf 62129856946225) (lf 7231763265011608305676) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 50029859659795) (lf 3375485) (lf 8707863116264642429008) (lf 50029859659795)) (node (lf 1515671) (lf 8412490002516081475612) (lf 1515671) (lf 1515671)) (node (lf 14967038163) (lf 1112503468176310308) (lf 14967038163) (lf 14967038163)) (node (lf 16443547829) (lf 8781650055176219508748) (lf 16443547829) (lf 16443547829))) (node (node (lf 105563720745112) (lf 1135014318951071772) (lf 105563720745112) (lf 105563720745112)) (node (lf 95507501207548606221221916) (lf 9297969755648862617644) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7181475939) (lf 1071960073394044988) (lf 7181475939) (lf 7181475939)) (node (lf 139654890127552) (lf 8781650056275731136526) (lf 139654890127552) (lf 139654890127552))))) (node (node (node (node (lf 548883) (lf 3293453) (lf 96766955749396) (lf 548883)) (node (lf 10773348927599370633253) (lf 878296496611885096) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 139100905971869) (lf 864793391090106426) (lf 139100905971869) (lf 139100905971869)) (node (lf 15906676963) (lf 135805524607046) (lf 15906676963) (lf 15906676963))) (node (node (lf 147337511018506) (lf 3522875) (lf 936833390257684506) (lf 147337511018506)) (node (lf 11068532865974057410596) (lf 954870335869190202) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 8412634141899923931268) (lf 792710503654096908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68727060930605) (lf 8191093033839028895752) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6641530511650192507012) (lf 3457381) (lf 130855843250256) (lf 6641530511650192507012)) (node (lf 8855301943827497320616) (lf 131950724448368) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14966989007) (lf 98416223371284) (lf 14966989007) (lf 14966989007)) (node (lf 16175177937) (lf 693631313126834188) (lf 16175177937) (lf 16175177937))) (node (node (lf 4093878285) (lf 878296495538143256) (lf 4093878285) (lf 4093878285)) (node (lf 8120639529) (lf 810734802398773278) (lf 8120639529) (lf 8120639529)) (node (lf 6376087579) (lf 1466438) (lf 6376087579) (lf 6376087579)) (node (lf 8523833403) (lf 8707556835206096961550) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1597603) (lf 3424537) (lf 8781496937186935144468) (lf 1597603)) (node (lf 1368103) (lf 107213658980392) (lf 1368103) (lf 1368103)) (node (lf 8523341855) (lf 1112466082901360648) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 5682227753418909384712) (lf 1892455) (lf 1892455))) (node (node (lf 1171597) (lf 3260741) (lf 7231916400593078714404) (lf 1171597)) (node (lf 26941189316623) (lf 1035935129564659776) (lf 26941189316623) (lf 26941189316623)) (node (lf 1477224663142154308) (lf 999876089398845452) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 9298240007368015970476) (lf 8707655911099364409352) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14429708439) (lf 3309933) (lf 8191291214212866113584) (lf 14429708439)) (node (lf 93091568007182266614972436) (lf 756688306724732952) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5839167571) (lf 846761396367941658) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 114358605185036) (lf 2056437) (lf 2056437))) (node (node (lf 52231030431759) (lf 1144021517937393688) (lf 52231030431759) (lf 52231030431759)) (node (lf 11585104750433446281242) (lf 6862972514117985091624) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 8389304349) (lf 882803945067020336) (lf 8389304349) (lf 8389304349)) (node (lf 16980599021) (lf 122055320911886) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 4764803079) (lf 3195173) (lf 6493992588950267789338) (lf 4764803079)) (node (lf 22542605918217) (lf 1080971124496269356) (lf 22542605918217) (lf 22542605918217)) (node (lf 1441187619047702576) (lf 806241099449761800) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15503794345) (lf 7231763262812585050120) (lf 15503794345) (lf 15503794345))) (node (node (lf 936845489046913160) (lf 3211601) (lf 1062939679261245476) (lf 936845489046913160)) (node (lf 1071961176731410574) (lf 116561319559252) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1695949) (lf 1112492471583473678) (lf 1695949) (lf 1695949)) (node (lf 110621361578709332299202606) (lf 8191291192222633558024) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10268893321) (lf 3539315) (lf 8191291225207982391364) (lf 10268893321)) (node (lf 466967) (lf 6420223628153316507676) (lf 466967) (lf 466967)) (node (lf 64327135043605) (lf 806241101328810020) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131061) (lf 7674728317161321299980) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606218076303) (lf 954870333855924252) (lf 122606218076303) (lf 122606218076303)) (node (lf 33539064438813) (lf 9298023796645367906344) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202699579599) (lf 1071953475719815216) (lf 140202699579599) (lf 140202699579599)) (node (lf 17114718399) (lf 7674728318260832927758) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1188989885655097350) (lf 3309873) (lf 6936768489915630878746) (lf 1188989885655097350)) (node (lf 11342749833) (lf 1135014320159031342) (lf 11342749833) (lf 11342749833)) (node (lf 581699) (lf 999897532694511624) (lf 581699) (lf 581699)) (node (lf 8255299691) (lf 8781316786604770230280) (lf 8255299691) (lf 8255299691))) (node (node (lf 46730922074131) (lf 3195229) (lf 12617039932) (lf 46730922074131)) (node (lf 11216124835161333678124) (lf 138551552344160) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15906513101) (lf 1071955127135223822) (lf 15906513101) (lf 15906513101)) (node (lf 1657386792662171696) (lf 8707502790911056789516) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 102815008792731) (lf 3539325) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466519) (lf 9371720694350722990108) (lf 1466519) (lf 1466519)) (node (lf 14430150857) (lf 1062939679999754276) (lf 14430150857) (lf 14430150857)) (node (lf 1040503) (lf 81373390077966) (lf 1040503) (lf 1040503))) (node (node (lf 10699552943005363372067) (lf 878296495940796446) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 106115557187757) (lf 900814491527741484) (lf 106115557187757) (lf 106115557187757)) (node (lf 7181459491) (lf 1112503470323793988) (lf 7181459491) (lf 7181459491)) (node (lf 3195139) (lf 6493947549655459119124) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138821) (lf 3244303) (lf 114359142055956) (lf 1138821)) (node (lf 95119098552453) (lf 864783491727163403) (lf 95119098552453) (lf 95119098552453)) (node (lf 9298010295745849426076) (lf 900825485033406528) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 130307497681061) (lf 1112511167710609488) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 11611119757) (lf 3309885) (lf 8191291202118238208026) (lf 11611119757)) (node (lf 130304007577741) (lf 1026927929907249210) (lf 130304007577741) (lf 130304007577741)) (node (lf 56630687899719) (lf 882782497342382092) (lf 56630687899719) (lf 56630687899719)) (node (lf 13429788191944845590572) (lf 103363220307976) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7822230220957683957892) (lf 3424615) (lf 7231970450385677025328) (lf 7822230220957683957892)) (node (lf 417827) (lf 138551552344184) (lf 417827) (lf 417827)) (node (lf 14966972559) (lf 936830094340128788) (lf 14966972559) (lf 14966972559)) (node (lf 1007733) (lf 8781343810401557757964) (lf 1007733) (lf 1007733))) (node (node (lf 86322065875085) (lf 878307490654584856) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416622761) (lf 864777997927317534) (lf 12416622761) (lf 12416622761)) (node (lf 14698569883) (lf 13960110160) (lf 14698569883) (lf 14698569883)) (node (lf 16980599003) (lf 6936714440123032567822) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13221568645) (lf 3162395) (lf 8707745989688981749780) (lf 13221568645)) (node (lf 6912532515) (lf 810742500255236140) (lf 6912532515) (lf 6912532515)) (node (lf 17114341567) (lf 806225706286743560) (lf 17114341567) (lf 17114341567)) (node (lf 13208400242012121219110) (lf 7231754255613330292744) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 11879440521) (lf 3211591) (lf 8707655926492527198244) (lf 11879440521)) (node (lf 61026184060943) (lf 1135014321366990912) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027399365) (lf 1071933684510515212) (lf 14027399365) (lf 14027399365)) (node (lf 62129856929895) (lf 8191201120230085984264) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 13745439023113) (lf 3285391) (lf 8781650074967428808752) (lf 13745439023113)) (node (lf 101716973625493) (lf 783709906099617816) (lf 101716973625493) (lf 101716973625493)) (node (lf 102157552558725185994768402) (lf 98416626024474) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056439) (lf 6936768482219049484300) (lf 2056439) (lf 2056439))) (node (node (lf 10551960982613777399822) (lf 878294296783290396) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1126004373065261234) (lf 7084360464600666636328) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1567320846086340636) (lf 96765009772592) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 16980484285) (lf 7231916388498450808846) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 4764917767) (lf 3375401) (lf 7674584209669826576410) (lf 4764917767)) (node (lf 31338833158153) (lf 1144021519279570988) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575613) (lf 882803942382665736) (lf 12953575613) (lf 12953575613)) (node (lf 16174882985) (lf 8707502788712033533960) (lf 16174882985) (lf 16174882985))) (node (node (lf 5570207763) (lf 3342673) (lf 8781587017975575740452) (lf 5570207763)) (node (lf 26941189365801) (lf 1135023667417153620) (lf 26941189365801) (lf 26941189365801)) (node (lf 1679499) (lf 98415820718094) (lf 1679499) (lf 1679499)) (node (lf 9372026984762366017742) (lf 8781650052977196253192) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 101715094446217) (lf 3408249) (lf 8781650085962545086532) (lf 101715094446217)) (node (lf 516135) (lf 8855193845887406506012) (lf 516135) (lf 516135)) (node (lf 16443416773) (lf 846766897885577252) (lf 16443416773) (lf 16443416773)) (node (lf 7852564565) (lf 936825693676290060) (lf 7852564565) (lf 7852564565))) (node (node (lf 8191210140077751713934) (lf 1026906486276390940) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738221977629) (lf 1134999473396383784) (lf 35738221977629) (lf 35738221977629)) (node (lf 1144036915530088606) (lf 882808893070671932) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9408965512754617893054) (lf 936826793187917838) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13490004103) (lf 3522869) (lf 8191147086930162090010) (lf 13490004103)) (node (lf 6789194545579406164104) (lf 900827139937992756) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1728707) (lf 1071931486091722760) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 7231817306008113594376) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801155093) (lf 3342685) (lf 130854501072956) (lf 46732801155093)) (node (lf 11879702697) (lf 1080989264223535204) (lf 11879702697) (lf 11879702697)) (node (lf 15906480269) (lf 9932529684) (lf 15906480269) (lf 15906480269)) (node (lf 16175194349) (lf 6493920523659648335884) (lf 16175194349) (lf 16175194349))) (node (node (lf 8043618171440365453450) (lf 3441023) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1368215) (lf 8855392004271011168284) (lf 1368215) (lf 1368215)) (node (lf 14363033800) (lf 12013928496) (lf 14363033800) (lf 14363033800)) (node (lf 2023655) (lf 666610814874189838) (lf 2023655) (lf 2023655))) (node (node (lf 1351717) (lf 878307491057238046) (lf 1351717) (lf 1351717)) (node (lf 103916399665309) (lf 8855301942174068244526) (lf 103916399665309) (lf 103916399665309)) (node (lf 8634112179769926238370) (lf 1071964475467087940) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326211) (lf 7674539170375017906196) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138823) (lf 3391763) (lf 7231916391796985692180) (lf 1138823)) (node (lf 125906229502117) (lf 954870334661230632) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 9298239982621621616704) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 1112518864292118608) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961448981879698046982) (lf 3440961) (lf 96768029491236) (lf 9961448981879698046982)) (node (lf 130304812884109) (lf 1135014320964337722) (lf 130304812884109) (lf 130304812884109)) (node (lf 98531217785703672605851654) (lf 76970511982604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507057823917) (lf 122054918258696) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2080579607) (lf 3359083) (lf 7674728336952530599984) (lf 2080579607)) (node (lf 1466531) (lf 8855139800492854706200) (lf 1466531) (lf 1466531)) (node (lf 12396716473473078771784) (lf 738675004706947098) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 974947) (lf 738667309400621068) (lf 974947) (lf 974947))) (node (node (lf 12684861581) (lf 107212585041944) (lf 12684861581) (lf 12684861581)) (node (lf 12416524441) (lf 1080950779504492574) (lf 12416524441) (lf 12416524441)) (node (lf 8389402715) (lf 14899634270) (lf 8389402715) (lf 8389402715)) (node (lf 16846250171) (lf 8191093037137563779086) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11074183301) (lf 3408159) (lf 1062930883168223252) (lf 11074183301)) (node (lf 15503532199) (lf 878307491996762156) (lf 15503532199) (lf 15503532199)) (node (lf 12819226783) (lf 738665109102297096) (lf 12819226783) (lf 12819226783)) (node (lf 15504007335) (lf 8707493781512778776584) (lf 15504007335) (lf 15504007335))) (node (node (lf 1155209) (lf 3424585) (lf 8707709969688055742500) (lf 1155209)) (node (lf 131403519221927) (lf 109957605818379) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712329) (lf 806229005224329230) (lf 1712329) (lf 1712329)) (node (lf 69826572574767) (lf 7674728314962298044424) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10330428896601853558792) (lf 3457393) (lf 8781532987974186729532) (lf 10330428896601853558792)) (node (lf 134702322458773) (lf 900803496411463704) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 1112518860668239898) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 8191147079233580695564) (lf 1859795) (lf 1859795))) (node (node (lf 12819095707) (lf 878297595318222876) (lf 12819095707) (lf 12819095707)) (node (lf 1548349) (lf 810740299956912168) (lf 1548349) (lf 1548349)) (node (lf 69825498701911) (lf 1112503468981616688) (lf 69825498701911) (lf 69825498701911)) (node (lf 14093884496544902529118) (lf 8707655914397899292686) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11208302727) (lf 3522857) (lf 96767358402586) (lf 11208302727)) (node (lf 92919941079177) (lf 900827139535339566) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953559217) (lf 98415418064904) (lf 12953559217) (lf 12953559217)) (node (lf 126459139653800) (lf 81372987424776) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 10403094675) (lf 3391829) (lf 103365904662576) (lf 10403094675)) (node (lf 62125695688745) (lf 1080981571400237142) (lf 62125695688745) (lf 62125695688745)) (node (lf 1695883) (lf 936847138313863182) (lf 1695883) (lf 1695883)) (node (lf 9372026984762097385646) (lf 6051171644292049518604) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1515673) (lf 3506553) (lf 1071971067906097222) (lf 1515673)) (node (lf 93696104730989123072213014) (lf 6641602571436743295004) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1761367) (lf 90164651515940) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 8191291194421656813580) (lf 16980549861) (lf 16980549861))) (node (node (lf 1581215) (lf 1080971123422527516) (lf 1581215) (lf 1581215)) (node (lf 68723839311901) (lf 6641611587432091074604) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510338129) (lf 103366106071100) (lf 6510338129) (lf 6510338129)) (node (lf 16980517057) (lf 8191291195521168441358) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 106507) (lf 3473719) (lf 846761397039104026) (lf 106507)) (node (lf 59926672416805) (lf 1026927929504596020) (lf 59926672416805) (lf 59926672416805)) (node (lf 11953940565910847266882) (lf 1112467182681440268) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 62129722712165) (lf 8707556831907562078216) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 10182981059645553156114) (lf 3375457) (lf 129755526299716) (lf 10182981059645553156114)) (node (lf 106114751766697) (lf 1135032459752079460) (lf 106114751766697) (lf 106114751766697)) (node (lf 7449747535) (lf 792714906264010772) (lf 7449747535) (lf 7449747535)) (node (lf 16175194321) (lf 7674512144379207122956) (lf 16175194321) (lf 16175194321))) (node (node (lf 33537051025429) (lf 107213926793227) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515577) (lf 9372026939125384740892) (lf 1515577) (lf 1515577)) (node (lf 14362935448) (lf 12617932860) (lf 14362935448) (lf 14362935448)) (node (lf 1693419988264583224) (lf 6051225688587089690638) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 55528894275619) (lf 107212987695134) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100906021021) (lf 7084387492795500675124) (lf 139100906021021) (lf 139100906021021)) (node (lf 55531981545509) (lf 114357195898950) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178761) (lf 6493992585651732906004) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 548871) (lf 3195149) (lf 8191093040436098662420) (lf 548871)) (node (lf 10773132750418941878306) (lf 107212987891742) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 139101174472877) (lf 1035926878395613236) (lf 139101174472877) (lf 139101174472877)) (node (lf 13134604257418382426148) (lf 135804584968262) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1269899) (lf 3391803) (lf 8191237158922709663770) (lf 1269899)) (node (lf 59927477723173) (lf 1144021519816441908) (lf 59927477723173) (lf 59927477723173)) (node (lf 125908377182341) (lf 12013633548) (lf 125908377182341) (lf 125908377182341)) (node (lf 68726792478765) (lf 7231862342004387381256) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117108525703317) (lf 3375461) (lf 15972810822) (lf 117108525703317)) (node (lf 12953460905) (lf 126456924405862) (lf 12953460905) (lf 12953460905)) (node (lf 7449862223) (lf 882803943187972116) (lf 7449862223) (lf 7449862223)) (node (lf 1974509) (lf 6493947545257412608012) (lf 1974509) (lf 1974509))) (node (node (lf 33537050976269) (lf 702645114081869848) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362543129) (lf 774706003769131038) (lf 4362543129) (lf 4362543129)) (node (lf 1007707) (lf 13154312260) (lf 1007707) (lf 1007707)) (node (lf 8389615707) (lf 693632412638461966) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1335435) (lf 3277077) (lf 8781442893991406600212) (lf 1335435)) (node (lf 8412526037914533249156) (lf 1080971124227833896) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341883) (lf 131949449314400) (lf 8523341883) (lf 8523341883)) (node (lf 130307497435301) (lf 1071986461673111660) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11745353871) (lf 3178821) (lf 122056797306916) (lf 11745353871)) (node (lf 1062952877763625100) (lf 107215269396544) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 40136939708425) (lf 936847138179645452) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007368016167116) (lf 792708305905909768) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14429659287) (lf 3195245) (lf 999895880608301104) (lf 14429659287)) (node (lf 64324987297813) (lf 8412426949922274918424) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948553) (lf 792718200235491354) (lf 16174948553) (lf 16174948553)) (node (lf 811059) (lf 103363488743436) (lf 811059) (lf 811059))) (node (node (lf 34636696870927) (lf 1080971123154092056) (lf 34636696870927) (lf 34636696870927)) (node (lf 67624059232283) (lf 774711502937882664) (lf 67624059232283) (lf 67624059232283)) (node (lf 8389402709) (lf 15972810803) (lf 8389402709) (lf 8389402709)) (node (lf 8389566573) (lf 107761669537806) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1006706695) (lf 3391779) (lf 8707863083279293595668) (lf 1006706695)) (node (lf 15503515783) (lf 1026915282369413164) (lf 15503515783) (lf 15503515783)) (node (lf 35738222010417) (lf 12013600776) (lf 35738222010417) (lf 35738222010417)) (node (lf 15504023721) (lf 78074452492296) (lf 15504023721) (lf 15504023721))) (node (node (lf 1450121) (lf 3293515) (lf 8781532974780047196196) (lf 1450121)) (node (lf 855780697969049742) (lf 109964249989192) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 876611) (lf 16577052686) (lf 876611) (lf 876611)) (node (lf 110621361578709332567834702) (lf 999873890375745544) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10268893333) (lf 3424627) (lf 999906875724578884) (lf 10268893333)) (node (lf 9002857884217955877012) (lf 6420178592157042720796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7852433477) (lf 11006828580) (lf 7852433477) (lf 7852433477)) (node (lf 8389599349) (lf 8191201122429109239820) (lf 8389599349) (lf 8389599349))) (node (node (lf 14966579343) (lf 878307490923020316) (lf 14966579343) (lf 14966579343)) (node (lf 33539064504365) (lf 9297996775047603634216) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418591) (lf 1062947930162167856) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816735) (lf 8707709957593427836942) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 40134925950983) (lf 3522863) (lf 122056126218266) (lf 40134925950983)) (node (lf 97318121808009) (lf 1035935128356700206) (lf 97318121808009) (lf 97318121808009)) (node (lf 1581233) (lf 936823497270362120) (lf 1581233) (lf 1581233)) (node (lf 7315742819) (lf 7674512142180183867400) (lf 7315742819) (lf 7315742819))) (node (node (lf 1220629) (lf 3490135) (lf 129754184122416) (lf 1220629)) (node (lf 62126769446953) (lf 126456924258400) (lf 62126769446953) (lf 62126769446953)) (node (lf 1925259) (lf 1112511163281424398) (lf 1925259) (lf 1925259)) (node (lf 62129856716849) (lf 639588117598289932) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85232590831888008332066826) (lf 3391869) (lf 8781650092559614853200) (lf 85232590831888008332066826)) (node (lf 2023609) (lf 8855211860285916020764) (lf 2023609) (lf 2023609)) (node (lf 14430134423) (lf 999897534573559844) (lf 14430134423) (lf 14430134423)) (node (lf 16443416757) (lf 8781713105571002810380) (lf 16443416757) (lf 16443416757))) (node (node (lf 1335331) (lf 1144000076588236828) (lf 1335331) (lf 1335331)) (node (lf 95509714830349899919622172) (lf 7084387488397454164012) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6778806307) (lf 107764152582212) (lf 6778806307) (lf 6778806307)) (node (lf 17047617728) (lf 8781713106670514438158) (lf 17047617728) (lf 17047617728))))) (node (node (node (node (lf 548899) (lf 3326221) (lf 103364025614356) (lf 548899)) (node (lf 95119098552483) (lf 878297596123529256) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100905906333) (lf 9298023806540972556346) (lf 139100905906333) (lf 139100905906333)) (node (lf 15369789637) (lf 130853897093190) (lf 15369789637) (lf 15369789637))) (node (node (lf 1206988891270258698) (lf 3178813) (lf 999883785980395546) (lf 1206988891270258698)) (node (lf 103915728511141) (lf 963877535123947578) (lf 103915728511141) (lf 103915728511141)) (node (lf 8412670170696942895236) (lf 806241099718197260) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68726792429613) (lf 8707601867903835865096) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7822122132367603810436) (lf 3539301) (lf 129757271130206) (lf 7822122132367603810436)) (node (lf 1466419) (lf 131954482544752) (lf 1466419) (lf 1466419)) (node (lf 16040730831) (lf 81371846983700) (lf 16040730831) (lf 16040730831)) (node (lf 16175177905) (lf 7674539165976971395084) (lf 16175177905) (lf 16175177905))) (node (node (lf 10537361557) (lf 878297595049787416) (lf 10537361557) (lf 10537361557)) (node (lf 8120639513) (lf 837756398552432670) (lf 8120639513) (lf 8120639513)) (node (lf 14967070931) (lf 974918) (lf 14967070931) (lf 14967070931)) (node (lf 8255266875) (lf 8781343811501069385742) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 7158066364012550996100) (lf 3473689) (lf 882786895523250196) (lf 7158066364012550996100)) (node (lf 2751782947) (lf 1135014319756378152) (lf 2751782947) (lf 2751782947)) (node (lf 12953575611) (lf 806222407751811080) (lf 12953575611) (lf 12953575611)) (node (lf 61029808365639) (lf 6051162634893771505672) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 11879440525) (lf 3293509) (lf 792723699068698660) (lf 11879440525)) (node (lf 61026184060967) (lf 1080969471201927232) (lf 61026184060967) (lf 61026184060967)) (node (lf 1477224663142154248) (lf 999876091076919308) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 9298226494919463764140) (lf 8781442887394336833544) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429642887) (lf 3342701) (lf 8707800048277673082928) (lf 14429642887)) (node (lf 93091568025196665124454420) (lf 774702705234247704) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5704933395) (lf 846775146571595802) (lf 5704933395) (lf 5704933395)) (node (lf 2007267) (lf 122055186694156) (lf 2007267) (lf 2007267))) (node (node (lf 10551816850382935736334) (lf 711654512359882780) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 105016045559963) (lf 7084333443002902364200) (lf 105016045559963) (lf 105016045559963)) (node (lf 1567320846489043028) (lf 1112496871911751728) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 16980598973) (lf 129751902421006) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1543626759) (lf 3227941) (lf 6936714446720102334490) (lf 1543626759)) (node (lf 26940786663433) (lf 107213927415852) (lf 26940786663433) (lf 26940786663433)) (node (lf 1441187619047669808) (lf 1112485874110955528) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16175112393) (lf 639585918575034376) (lf 16175112393) (lf 16175112393))) (node (node (lf 1204243) (lf 3244369) (lf 1071946878650204196) (lf 1204243)) (node (lf 8781505959783715618958) (lf 1026937272601968724) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679555) (lf 882783596854009870) (lf 1679555) (lf 1679555)) (node (lf 132507192058031) (lf 8707800026287440527368) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10268876937) (lf 3309941) (lf 8707800059272789360708) (lf 10268876937)) (node (lf 974905) (lf 6641584557038233780252) (lf 974905) (lf 974905)) (node (lf 12544308434414017740820) (lf 792723702357032996) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566565) (lf 8191237151226128269324) (lf 8389566565) (lf 8389566565))) (node (node (lf 122608365592731) (lf 963877533110681628) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570860077) (lf 9371810772940340330536) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699579551) (lf 1071953476324278320) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114587327) (lf 8191237152325639897102) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 1188989886728839174) (lf 3326257) (lf 7231916395095520575514) (lf 1188989886728839174)) (node (lf 12416589993) (lf 1144021519413788718) (lf 12416589993) (lf 12416589993)) (node (lf 680003) (lf 1112511162878771208) (lf 680003) (lf 680003)) (node (lf 13355992209000642732130) (lf 84671522357256) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 46731190509587) (lf 3244381) (lf 114361826410556) (lf 46731190509587)) (node (lf 11216124835161333661736) (lf 139651063988320) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14027432077) (lf 806229005626982420) (lf 14027432077) (lf 14027432077)) (node (lf 1657386792661942320) (lf 8781289767206029213708) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 6862900449933387776138) (lf 3359103) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564839) (lf 7084333436405832597532) (lf 1564839) (lf 1564839)) (node (lf 14430150809) (lf 1112518861339328548) (lf 14430150809) (lf 14430150809)) (node (lf 974951) (lf 6493920524759159963662) (lf 974951) (lf 974951))) (node (node (lf 11208532131) (lf 878297595452440606) (lf 11208532131) (lf 11208532131)) (node (lf 106115557187741) (lf 1080958476085887020) (lf 106115557187741) (lf 106115557187741)) (node (lf 15504023779) (lf 1112511166905303108) (lf 15504023779) (lf 15504023779)) (node (lf 3227907) (lf 6936669407425293664276) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 122055723565076) (lf 1204357)) (node (lf 125905692598437) (lf 864783491928686632) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808193998979228) (lf 900825486644019264) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 125909316706469) (lf 1062963868517138483) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7527046286980775231620) (lf 3350935) (lf 8781587012478017601562) (lf 7527046286980775231620)) (node (lf 103915460010125) (lf 1035935129162006586) (lf 103915460010125) (lf 103915460010125)) (node (lf 56629748359175) (lf 882803942651101196) (lf 56629748359175) (lf 56629748359175)) (node (lf 13429788193594314358828) (lf 107761266884616) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 7822230220957885309060) (lf 3457383) (lf 846773491667009584) (lf 7822230220957885309060)) (node (lf 417811) (lf 139651063988344) (lf 417811) (lf 417811)) (node (lf 16040714383) (lf 1112503467102568468) (lf 16040714383) (lf 16040714383)) (node (lf 958563) (lf 90169349013516) (lf 958563) (lf 958563))) (node (node (lf 103914386186389) (lf 900827138058944536) (lf 103914386186389) (lf 103914386186389)) (node (lf 12416622745) (lf 900806793335734302) (lf 12416622745) (lf 12416622745)) (node (lf 16846119067) (lf 13959618640) (lf 16846119067) (lf 16846119067)) (node (lf 16980598971) (lf 7231862345302922264590) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10000375941) (lf 3195163) (lf 8781532965983954173972) (lf 10000375941)) (node (lf 6912598055) (lf 878300894926897196) (lf 6912598055) (lf 6912598055)) (node (lf 12819325103) (lf 1112470480947937288) (lf 12819325103) (lf 12819325103)) (node (lf 13208400238163494748198) (lf 630578719320277000) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 14026924169) (lf 3227975) (lf 8781442902787499622436) (lf 14026924169)) (node (lf 61026049777679) (lf 1144021520621748288) (lf 61026049777679) (lf 61026049777679)) (node (lf 1646789) (lf 1071955127001006092) (lf 1646789) (lf 1646789)) (node (lf 62129856929839) (lf 8707709954294892953608) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 31337759285257) (lf 3309935) (lf 8781713125362212110384) (lf 31337759285257)) (node (lf 103915996881045) (lf 810731503863889944) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150867) (lf 84670381867034) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 7231916387398939181068) (lf 2056419) (lf 2056419))) (node (node (lf 10551960982613777367054) (lf 774704902311346204) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9224227824150620029082) (lf 7822230227550390878248) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1567320846488993820) (lf 135801497763888) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 139104664527037) (lf 792711604440793102) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4765048839) (lf 3408169) (lf 8191093043734633545754) (lf 4765048839)) (node (lf 31339370061833) (lf 878300895061114926) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953575601) (lf 882780301741817864) (lf 12953575601) (lf 12953575601)) (node (lf 131956832239816) (lf 8781289765007005958152) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 1812127763) (lf 3162451) (lf 8707863092075386617892) (lf 1812127763)) (node (lf 35737416622125) (lf 117660831187030) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695939) (lf 78073312100366) (lf 1695939) (lf 1695939)) (node (lf 9372026984762366017710) (lf 8781713103371979554824) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10268876937) (lf 3424633) (lf 8781713136357328388164) (lf 10268876937)) (node (lf 516119) (lf 756690507358601244) (lf 516119) (lf 516119)) (node (lf 14295802005) (lf 882795691481915428) (lf 14295802005) (lf 14295802005)) (node (lf 7852564533) (lf 999876089399001100) (lf 7852564533) (lf 7852564533))) (node (node (lf 1302685) (lf 1026927927893983260) (lf 1302685) (lf 1302685)) (node (lf 68723839311925) (lf 1134999473396580392) (lf 68723839311925) (lf 68723839311925)) (node (lf 1144036915530023070) (lf 882808889044140092) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 17114833137) (lf 999877188910628878) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 11342651529) (lf 3359031) (lf 8707655920994969059354) (lf 11342651529)) (node (lf 1417261) (lf 954870335466537012) (lf 1417261) (lf 1417261)) (node (lf 1859779) (lf 639588116323221516) (lf 1859779) (lf 1859779)) (node (lf 16040943843) (lf 693629114103578632) (lf 16040943843) (lf 16040943843))) (node (node (lf 46732801187861) (lf 3162463) (lf 13153910852) (lf 46732801187861)) (node (lf 12953460911) (lf 1080989267981631588) (lf 12953460911) (lf 12953460911)) (node (lf 1695823) (lf 12013699092) (lf 1695823) (lf 1695823)) (node (lf 132507192107217) (lf 6936642381429482881036) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 8043618172539877081226) (lf 3473791) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2023591) (lf 8855401011470265925660) (lf 2023591) (lf 2023591)) (node (lf 117661972889752) (lf 11812134960) (lf 117661972889752) (lf 117661972889752)) (node (lf 2023639) (lf 7674512145478718750734) (lf 2023639) (lf 2023639))) (node (node (lf 29139809902627) (lf 900827138461597726) (lf 29139809902627) (lf 29139809902627)) (node (lf 139100906021045) (lf 864786794020339758) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876069) (lf 1112519962998456388) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 8707556838504631844884) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3522835) (lf 792714902975676436) (lf 1204359)) (node (lf 125906229436549) (lf 107213658783784) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592287) (lf 1080973869248675912) (lf 4362592287) (lf 4362592287)) (node (lf 16443547845) (lf 1071971072536854608) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961593097067773902854) (lf 3473729) (lf 103365099356196) (lf 9961593097067773902854)) (node (lf 846773498580074636) (lf 1144021520219095098) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 98531217821732469624815622) (lf 98415686500364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091565) (lf 129751499767816) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5838675991) (lf 3391851) (lf 8191237171017337569328) (lf 5838675991)) (node (lf 1466515) (lf 6198817661073102192664) (lf 1466515) (lf 1466515)) (node (lf 1513262256791076936) (lf 806234503587856410) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1007715) (lf 7674584201973245181964) (lf 1007715) (lf 1007715))) (node (node (lf 103914386137229) (lf 1026904287253135384) (lf 103914386137229) (lf 103914386137229)) (node (lf 864792845361676440) (lf 86869472444446) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510305309) (lf 15838576691) (lf 6510305309) (lf 6510305309)) (node (lf 16846119099) (lf 8707601871202370748430) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13221666949) (lf 3440927) (lf 1071938082557181972) (lf 13221666949)) (node (lf 11745419427) (lf 900827139401121836) (lf 11745419427) (lf 11745419427)) (node (lf 17114325167) (lf 806234502379896840) (lf 17114325167) (lf 17114325167)) (node (lf 16040911015) (lf 8781280757807751200776) (lf 16040911015) (lf 16040911015))) (node (node (lf 11879424137) (lf 3457353) (lf 8781496945983028166692) (lf 11879424137)) (node (lf 131404458762415) (lf 109964249792584) (lf 131404458762415) (lf 131404458762415)) (node (lf 1646729) (lf 738668407637180430) (lf 1646729) (lf 1646729)) (node (lf 61030076833839) (lf 8191237149027105013768) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1261038683667218440) (lf 3482023) (lf 1062952873400778812) (lf 1261038683667218440)) (node (lf 6936804533563976614036) (lf 1080947480969609240) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8043744303020015894674) (lf 1071955127940530202) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859763) (lf 8707655913298387664908) (lf 1859763) (lf 1859763))) (node (node (lf 14966579355) (lf 878300893853155356) (lf 14966579355) (lf 14966579355)) (node (lf 35738222026805) (lf 9297969753449839362088) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690001951) (lf 999895880608145456) (lf 53332690001951) (lf 53332690001951)) (node (lf 14093884496544902529086) (lf 8781442890692871716878) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 10134610055) (lf 3391789) (lf 103364428267546) (lf 10134610055)) (node (lf 11342766245) (lf 954870335063883822) (lf 11342766245) (lf 11342766245)) (node (lf 12953559217) (lf 74774777217032) (lf 12953559217) (lf 12953559217)) (node (lf 131956832010408) (lf 6493920521460625080328) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 14161191059) (lf 3359063) (lf 107763951239216) (lf 14161191059)) (node (lf 62126769446959) (lf 1135024766928781398) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794243) (lf 936826795805245454) (lf 1794243) (lf 1794243)) (node (lf 9372022478413690945710) (lf 78074720927756) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1269787) (lf 3539321) (lf 1062971565098647622) (lf 1269787)) (node (lf 1515699) (lf 6862963500321660567580) (lf 1515699) (lf 1515699)) (node (lf 52232641470535) (lf 98417297113124) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980549845) (lf 8707800028486463782924) (lf 16980549845) (lf 16980549845))) (node (node (lf 1286297) (lf 85771236081692) (lf 1286297) (lf 1286297)) (node (lf 68723570810925) (lf 6862999537914772619308) (lf 68723570810925) (lf 68723570810925)) (node (lf 193520556818512) (lf 103362079539260) (lf 193520556818512) (lf 193520556818512)) (node (lf 17047716080) (lf 8707800029585975410702) (lf 17047716080) (lf 17047716080)))) (node (node (node (lf 122891) (lf 3506487) (lf 8707709964190497603610) (lf 122891)) (node (lf 33538393350157) (lf 1035935128759353396) (lf 33538393350157) (lf 33538393350157)) (node (lf 1459212463588810818) (lf 806225706555179020) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 68727060930667) (lf 8781343808202534502408) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10182981059645553180693) (lf 3440993) (lf 130855037943876) (lf 10182981059645553180693)) (node (lf 11879686313) (lf 1135032463510175844) (lf 11879686313) (lf 11879686313)) (node (lf 5436465167) (lf 1112485874916261908) (lf 5436465167) (lf 5436465167)) (node (lf 16175194289) (lf 8191020978444014092300) (lf 16175194289) (lf 16175194289))) (node (node (lf 1946378261) (lf 107214866432011) (lf 1946378261) (lf 1946378261)) (node (lf 4362543157) (lf 756691605259616286) (lf 4362543157) (lf 4362543157)) (node (lf 14228717720) (lf 12617441340) (lf 14228717720) (lf 14228717720)) (node (lf 206716307161144) (lf 84671925010446) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 29140078370853) (lf 1026907585788018718) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557138605) (lf 9297996781644673400884) (lf 106115557138605) (lf 106115557138605)) (node (lf 64328745918533) (lf 135803645329478) (lf 64328745918533) (lf 64328745918533)) (node (lf 3211529) (lf 6936714443421567451156) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p42441 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b2e38092c98f961f9a963c79707694b1623b8742a58704cc035489192c62242960cbc7077e2efa95fc32104194af62a085b4a57724d444952b9850209fc7ac480f912e203a957d2af09fe3ea2957d2af09f6071c88152b58df61f1436d48ed92c623b2958c01300424aaa957c4ff09fa4abc27d84f709864ad47ed8fd91fae1f2c349892712c621ac2eb84e309ee4ac41768443256f1bec3f352b5a55e02b4959d105254e3caa958c2ab0df61b6a957d0ed05024412956c47309e600ec311848ca5570fac19082a504414aa606e859302e14a9e2619298a54b1ddc3b985daa5471ddc3b985d0907324d441c52a18e061b6a94fc7cb0bad4a7601a807aa5371ebc3d98742a5334a1404652978aae043a948c7a925214a562ab80dd007e043a949c6fb0fd14a46145818d251f1a4c8cb808ea51b279c479528b88b211941bd5289899e1354943c31f063a00ba942d1970d254a0e1298206a5031fa436887e2a4ff23ec436527d838e174a93dc025002e13d404b415584e6055403d41c5838207141bd506d846645ba79ac091232e1a424f3c8fb1259278e27980968bb3010424745d58bb213642ea49df89b6138c2e949d9806a12e424749d18f061db435e87be93830c640828397068526ee0a981e4936701b4408c81112c21ff24d7c36506c20752464c8c90995261e45488cc90ef0234418c51f0ef7203c44b88d48767020c23083b30ef606140c18f348ef7021c041906c876711841d981dd03c6078426a808309ba02144f18987135e270408e8313084a11644e887db13be1dac3a3838f0ef6254c4ae8971120621dc418835d027e08b403282c7019a26ec2948231046e26cc32689d893a326bc4e884e509ba175c4f385c121c949e60429246a4ef0234404806f10032544400506da0da063478352758e0e1a9a939c2c7048a1b5291bd23712dd49c6409926f92c6249a936c1ff21390eae1898163075549ae18983aaa4d32264933c97112dd49962c681a902cd498e92b808ca4c3204c454c9631151497e37e8528a4bb059c92dd19b10094966045847f24af203c44b88b0a4ab22dc4a88814910b22644b88885075121ce4ac8872a4a703d4195525192e222123bfc76b0efd493e21e82c6a49b060c7f843f7810e0fdc1dc52478862491a1a0c75d07320c6420182190681492e3068742a427484c19552498c761d0a923c23b05e60b1a922c4dd09aa490e25e8528a43b0c443a6921ca483056c0f2521d8ed60e0c90e523f804a005491ec15302190b4621f86d104760b4291dc43f0db148860419220a34709641ae91a310a948ce3b08344a3a706cc1ae91d3107d21d621d92328ff31fe443a432b86220caa46ec96911b948e618c840307261d841a147f78ed620c43fb895d0ef948de4b88952a44f1dac9135235a44a096a42dc93f10b548ce043923186361e6c1dd522f913a255e4ac8956a45b04fc915d20912b90d1e18c8346a4531b4416543b3810e0c6c1d9522784b61df4912c85b127e256a911c31907260d0a910c69f0549487e1c6876b06221d340ff921d8efa0ca4909c87112a93fbe0c18fee91471fe44514943a42604fa416c95910590ece21783b291cb239448bc93f122d1fee3fd89430e51486e415887192d221c290cc7fb10ee0d7290bc89d10b3256442c491192e2244290ac13b06ba468c4145213905a256444e493d927e24f2908c73b06f547ce3c88742803b007400a91f2a41f12fc0ad807aa41b129462e520b8ee21aec24a8638a4131fdc418518986364622903c4ab2405481618d87730f361d0a901c4a7220148062528e98946b28d410081ff14f528d6523820314690b363b785e3059947fe18c8340868b0c641a251fd82ae01ea8fdc08323f3427487382891e4947de14590dca3eb1e241d4c313075146263cd9188a3e712fc03d51f1922225c441451ef840209628f6c91112e221528f5c85511bf25c446f51e99c7238d42528e36859b125431b42cb85960dbc16651e783de0922413c935104d0cfe18c833ea3cb2d4c5da83c917810ee618d87970771478e18d83b2a3c31d7c3dc51df883a4776227835d234622628edceeb031a3f128ecc46308ae0dea8ebc929115725444555185807646128eac35d10c6474e4ac887aa3a325dc432c93f10c904a618f81292315473e13d808d239b0bac403896310d5472e1ce918a8fe3023440487f1115612028e4c0f507d5471e2d991c59016470e49a88f0a38311ac3008480a37f19c427451bd829e04328ddc8af10a323ec42851b98b1e1d0a8dbc2b5235546d62c984e8a32b4654046c07d011946ce38486aaa363094c8d7c4a7235b013403751ab80fe02828d4c5630e5223848d3c969128922ce4b088b2a34b1b9434851a392e221da8d0c0530141467e402919d92c220420a4c14906f5466e4b08834a33320dc4b18812a32f24b447d880ca32b08248c9c809109f25444275191869a0d5c2254901920624028c7c41b06260f041d4518d8a5a158a8c5c775047a0dea8c4c43b0775461e21d879b076d4616279848ca307107c22751818ee61b4c8bfc2450c8145f635d8237057545ee2b581270afd45e62f18606a2ef0bfc8bac095055145ce1bf8311040a0f4c194426184de09841bd4c238ede1dc4611517186fe0efc224516f8bc618d28b6c20f042a00ba3bcc76b0ef12cde1bf8387166d) (q (ReplayFast.packedGroup 6 0x4abc452c4f92565207e452881e903b229440e488d914a2232433c8a510cd2176452885c908722944214833914a20ca46bc95911ad21264ac8848912f256448547f5912e1fd2429c89710a5206644b881890fb258c43e47ed92c61fb2426c9631099239e48188e683db24fc0f6490d927e243245fc93f117d24764b48944918325a4460481b92d2206a3f9c9690fe524264b4896691f725a4484488792d2221a42fc96910bd23164b888c4908b25c442240d992e2036241dc97110751d6e47d875a912b23ec44a488392a2220a1c8c95107211fbe4a887ee916f254445b487f92c221fa43cc96110f11fae4b087ea91ef258449848db92c223da3adc94f0eb51ca64a6872891b3252c39448d7928e1ca2463c9490e5119be491866e918b247433748c3924219ba460c91f0cdd14d646d85349107236429a487f91ae14d2265c8c5099521f646184ca90f7231c26548799182132a1c8c88307210d7643f835c909721f41ae484990f60d72423c87906b907b642481ec908b21140f6481f909607b240dc84703d9036640d80d8903b207c06c47f3903a0362008c7f300211fb63f680108feb1fd400847ef8fde00423f5c7eb00214686282807f23414c7e01a848c93b311cc4ec49e38106278a4e8c42b13a1176623985d882e7021c0b9416f810e05ba0bac08702e905de0438176815302140544b3787122cda1ddc31b07751f563b987d482e3021c0b8453f88ea14fa04bc083012d122e239848a81cb0c7c072434386320d0a8bfc77522fd19063ba8640a2e71d5c8b945f588ee17d2244c473091112462398490891f11cc247448d88e612320f9c31d03e515ae3bb856a98471dac611518588e6461292ec07d02f6034c92e8090a63b0dec0a8833502194c6e45487fe926f23ec49b527d8a2a49f298cc60f0c3e1d0a98bc1f701f10286029807f08da1ffc40988b500da01bc04f80a10936047c21493158462468a989c2890c021fc2988c05b26214c1603e9304a62301741bd530f8cca1b2a8d1c06f00da0e2c8d1530d8bee1a5a8f6d1ed04b14c2e8eb8690a5f3129497c85209007225c4015305a5ea4be6466880701154bd62548520a34f12f42be486f8ad24a2a262c86f098a43ba89fc35d0e52469c43c44c5898a13e4374913e845709ac1bd42238456006411152d98eba1ee28b2c393073604325b6c7a922c921be262886f16da4be4262886f16da4402957d2d90a02140c8b34b6d89f213ec374915e968b09cc1bd497985560ba2440c35d114a2202437c0ad038e16e404c8085098a1b8416984f7255e21bc880850325ea1f2c94f930509c6164c15292a923c61f9c0f081e3168a2db458d8b5f023a10943b68978a55f131427c92ae906f258c41b530792ea4bfe4ab8778a5fb154c2ac8742a39715fc33091cb0cad4bee330865f0bde190297ac50322194b2e019826d04554abe3749104a55711cc275848a898b1314957850525563e92947c2831e4d476e3ff880792c6201a8c3c28321e52d26099896f8a8215fa496c47300821232262c08f255e141428092ab12de3f8c26280c323b5131614085010a0a1ea426280c31dd513162618693125a23ec40684c5012125be04780c312de05e495592af0a0a06340c2818b1db64bd476c4b1d8636461a49ac1dd0fcd23c64788935115925be04792af0a0a140c955928f0a0213e43e58701163a07740eb8b7316fa2de4222876d0f8625bc4b888fd0bbd2c7638087cb259607840f18b7d16922c743b6842d023a25e63e18979036d4a3e94780c31ddd4a3e7f38281098a130c3d4928e876b0c6c2cb83b4a56306340c28f10a55702ec04752a98f9a0b1436d43b7863610e41db4e1d941a28f416d8a329c330c6c1db492b84fe3cc2047d2af09f2023c87749278c46089a047d2af25f602b404749158f521a4a449c9591229023e957850109f2023c0e39108811f4abc042850109f2023c437818d1eb921be0bc818d030a062c78792a91df921b644b886e811f02cc95784f9098a130c0478e3925223b3a047d2af09f24c14280808f1eba45943d492a6811f4abc97f84f925fa4c1404282d309ee13144498e191c3a3d7c047880d11f621b444a82ed05de0aac12582530152434c009802100c2017c955928b260d224e95792ff09f24c1404282d309ee130c3d492a70d26249c4958963126a21ac44982ed05de0aac125825301524ac478f52ffa55e13e428084c509864bfc95792fd2613110c95bc7cb256d4c1e3d187cb0df61f92982c28122154bf628184f9098a130c97e9168a60714dc3a14945928a1ca2980c02104494bfe7ae929122c925e64bc88419206210297ed2911ec14bee27c85051f554be62809108a5ef128c33052afa55e43b2973c92712c62332957d2e7255d4bd604381bf2551208e4b18822a5e71c4427584b30a51490e3889242917b256445e52f181fa20964a88824906b20d44b088a691c7256447152ef84760b22976c31b07694bae3e592e98df61f7a973c7a922094b9633c86770e854b8e0e3929ea5c34a2c3f452df802600841528224a5bb11cc01a84b909194b6e113833506f54b66959915d0a0e4562959c4fd09f64582957d0ed255e4acc14092b90186456a959d2b301864abc88052d78266043a96ac7d30bad4b4e39787370f714b4638092cf8f961b6a4d8c9b103ba271a966c2a516cd) (ReplayFast.packedGroup 6 0x445c05c8fc2a6ff071c9bf5481a33a21a2a3fc01f00f551f633886daa8f7229c96b547990322322930d261090151663b29458a89b4674a26547781b60deaa3ac481115e22c44288803041251ce002806ea8d3129ca3454718bee1e8c357546f8f2e3862a36c27d28d9508e01b84b7284551b6332887b288546ee8dd8208a8d7200c0375469a36218049a354678bde1d0aa32c03709e6508243dc9e710f5518e2c884e8a8c31804241545f80a6141404f545d916e132a96bc47f25ae01b2a2dc5870b0a129c24d806d023e516a96bc54125ad516e23f8481093612742a385e32351516610e91fea75b12ec9d654578f961b52a10c4b72841515615a80a2a82705d4a098170a36f142c8db545387061df2a28c3750591513e07d800300d951360d192d4a8974c6c9d5544992121eaaa23c6c9126e205aa22c2410be607caa21c601234b19948d24b4584c62d12a20c50710f150fe1cb8342a7ff4ffc048543d88f62aaaa1dc2c3058a0dea0e9c1d103a60deaa1cc4e902ea1e749765367a6ce1ffaa1bc80f011950d6245848d2867183c9bc543192ca1eaa108c211005d50be31185d8a62f4c5c3f5542d893a127c2808562a857017c030837aa70f13c49c35429808213442cb85950c2e12428f6c23323da24c2a13c4f12695509601f942389e250862ab848aa83f033c07d541d8042089a954c157255147f601891fca8371c2c355453f8aca14faa0cc09f282f467c04554158ce246d604391b4a82710e448553878c4e4e1aa08c04700d9503e9ff808aa81b186c8c2540b89ea0a6c01c8096a813495c2a252b3a56603f2a03c1a924b94eb627893aca7fb4ff48d054058a1206a40515403821a1d9c08754018f2e0eda9ffd25709014ff69e08812a7f719d49fcc6730e854fde086810f27eb1d9c8ff53f3837e05c29f8c0d302f624fa9f7c49d27db0aac31686d8a7d71e8c2d752bf8a8211ec95f8110a7d3203c46453e788e613c427453e58a124aba9f1c24b00dd4a5e01f9296a7bb13c49ee53e1a686204403553b78a124eda9efc02904494f76313892ca78709ec12993c32359045e24e92552341044608b801702214f6e13d825324ed4f6613b808ca7af09ec04653d58b2a1d0a9e9c04d100a20244598801115612749e8d1ad090211fc9e7c5e3046618d43aa891311f6181a9e6c1bb26714f2e1488269279300f41128029021d4f1e21b890aa70f19c41489386a78b09ec8d893c3a3b602329e0c80701194efe0c4854912e14ef64098815100e4eee454880126db4db404653b99066243a9dbc1a9013d4ed610180fca767152407d48d78f0a235c46153b1a33e46829d7c7b10e854eb630d931ea757152423f53a99026201c04853a78c364e9625b9184a747004c24653a1900a02429cfc7e90fce1e443ea539d8f2a1d0a9cdc1d701514e6621d879b0fa9492e30c924aa72f181c48688c6a72b13349c9c4db0d554e4648b884aa71f00fc30d938d8aae12429c5c4b709194e2633893878df21aaa9a1c50b26854e16235804d094e1fd4458847ea70719c437986aaa7034c6c23f537f8a2a175a9bed36326f719d433993798aa215543a141598b1205aa0a4c15902914dde4589375901e022a9b9c49b26e311fc9b7c8b3114d4db625391ad26d70804240534b806a155c9a55369916a4d9e403808aa6cb22cc3fe536389e21c2c30d86aaa6831bec4a487cb26814d863e585d0a6bf054c2bf535d81a605fc0b3535ba33a027a9acc24b05d54d5e3b1855aa6ab17e493253538ec618aa9a8c6830b694d3e453858910f146d628991b4a69b0aac8d5534b8972122a9a4c67f0b694d1e98d8480a68b129c23f5343808e46da9a0c4e30da94ad60f892b4a67f12fc2bf533d923a244a99dc23105754ce60c792e2a66f160c95e5335910e226a999c6df0baa4cc6316932f8aba12824bdc583119105a62c48168911b22344bd532d83120242314c18f2551185e30b86290e854cae2c98948a65306ac44045458a92120a29ac5450abe035429a5327826e01aa992c7cb0fc94c8e3168656a63b00f498e400da33616240068166a643466c2c4816b001b003443c53138b12034c0b553058f761b1a97ac729111a0ea2971c0dd02e14b56023809ea5a30a0c04652c7828605441bd52b58c2218ec2fa52b383fa1faa957c04723554aa606e810ea53f18fc945528f84da01ea932c1ed109549663cd843b25d9463615a91a0a2f706a449f8003013d45c6014810ca2df199415a86caa0db011c402919d23553cd60f688c692e301f492c496980fa3cd24b3c77722f5258e27c930492c313e497a495985024a3a4a8c46b2625253e28b92a8929b19e495a4155806205524a5c51325a12526289929e928f145c97149458a264b5249fc08124c924c63b7906c92471dbc8b746378ede18da31cc76f0c7118ce3b786328c6b1dbc31a447f88d611fa241c46b090511f6235847c890311ac24045638ee2158a490c77123191df63b5877c8f831db43e047c38eda1f0a3dec76d0f791efe3b687be894311b425043ad86260eb20b5c08102d505a60408168893311b424c449f88da127a24ec46d0939059e0408166814701fc051432f86220cba194c31106510cb6188832c813b01fc04e40a580fe029204fc07f013d126e236849a923f106c8b8408b80fa022a048c07d0121242e18d92c69207))) (q (ReplayFast.packedGroup 6 0x574627e8520ab9f19943369396ab9b25d43e055cb8c3a13d414d9382a7df014c8ce88b327de46aaae4c32107421e8c20a55c7a5ce1a42ae2c4ab08fd570e2f18669267a248aae0c8b3233a014ca83809f2b7f1574a8a55bd808e4c54100806eab77013424e55b985064a9aadbc47f11e216ba397c72f0ab556d630e86a8a6eb16cc9ba88f4ab671ed4354550faa1e0242a67c381299d05060928920827305041a68138ab631e0c3de55af89e6122aad6c08b0ef654f2ad5d17b100956a62ae81330af1569e255804709fe2014404919d100246ac04f806f2ada047421482312b4b0e2c90a55a3830245eaad0c03b0921567e02384ff295b52b4036559d82ae15faacdc9670ae9566602684a700d9012e0259218ab2f140c24d559580520064089559384b248943be5591812a0a92a6ec32d10e22554a6e558f83fe4312ac6c8d10a3d4f6640393d8906320c4045558b860e1982a8fc5052a3d562611382a0ab0f23ec4aa55858402080c1f555838956147aac0c013283955fe27e86e70a4155f6a468520aaf700f408995798052089aabbc5052a0d55d627f851eaae706a496a54a9850a02425f4c74b0ef92f7e30b804109212dae02394a900dd05ae069883902d52d7618c8bdf16d62f941e88b5c96d72f7c1e583c916d52f7e18d831917d22f7c1f08b5e97d709fc8fb90e697cf2f9c5f58be5077e2fa25f3d57317ce0f2c5f05573878a0f5c5ef5571850209f484f556fa68e55b2aacc1092ab1219e433891aaadb12ac036556b89fe46aaab4c4ff1367011c4d991aaaacf011c0268cd4aacb1bec330517ba3364674284917aaac7201c4668520aac31bd4a6147f7871e03d43fb555f808e014c71b555d825600ba41cc83910160242aadc4e309b21dd43b986deaab31d9c1a25557808e0272aaad2670eda10aca7187232431485e20e82db0462485aaa9c2db0462477aaa8c4ff0145553e01880370199029602985050149553627f8520aa97261c290554996ce2d943448b6aaa8f138c26886f50d4d55163a69452aa87255c49d4965a4a22592aa0c4bf0af954fe931847eaa7b13e4290553b89fe3edaa9cc4e309b254de3ba87730da954d602980471d4d54ce023806eaa630604048552f807a0432a96c0db02191fc623587f089cb137c272836d00c64a1aa95c04d2989522e176808f24fe522aa94d19d2341549ea029525a33224faa3bc03d0222043c18c9476aa474c4403d5521802e004c098551f8a023f8a92fc50f24bd547633284fd10f1546e3748522a6b7011c9ad8804a5431f2c950551987e605d2a8bc2830dca1a4aa8ac1a30ba5544e0cd846103c9507e099941eaa230624a7b950fa38a16c2a86c8a92755542e2c184fb10f95426029849ca50b4a14048550780a6126aa82c593037e174aa81d31301fa0f2c2da55018f5216d29aec58926b953fe47885b4a9fb19f424054fb88fe23c42d854f98ef6148a98ac047255e027c037806d0852047416a9314a9ef062404554f5809a126a423c46b0b12020446688cb119e22a443e919d100211fc3338669013e01b403785470a8624740d281a7071608c442354f3930e11faa78c183011553be23585490312022c4028809101621e445591c326a2120a90bc385242d53b633d82a28d631d243bc46a98d52134c35854eb827e177ca74c8331209539e2c98172a9cb00bc943823f06f5485e12d9217089d1e5608e813e8f271e4c3ca84e8a9c710ac3df54e1894a147aa6fc46b09561fc2a6ec74d0ef9536e3c6926a9c3310bc70c54d98f061efaa6bc751070e0f5c92947f78e961fdc09d54d58842112aa69c41f0895270620689c0a9a31d844e054cf81ea04ea1dbc16d076d533620f94cb87121df4917844aa993130c4678520a98f1ba44b054c589fe1484a4d91aaa98719c435654798e1247b6276852890bf01fc0d4858d28f2027a42bc809100e22ac8e091ed09010a3612c828d10be215aa60c289011952fe2ee851ca973147c126811f2971527ea468960875b43bca4f83ad1d2952f699e8634a91f014c04f43ada91e0eb2a5dc6630f461ab2a5cc5dd296552de31e82c8a96b21e44928692a9671bb449d94af9126238ca2dc6350e4a158aa0dc9130c6947b602687ff116a01b4037849d071647b27a3d33d12613c9e026858328b535ee12c94af0c0d30362ae8578875b437488b90ed09463d1c79380e700fa11ac1d688071152022c046848108fe09dc2fb85a310fa198c342941b21e50eb66bf8d7b009a11ac3ff88b5119a01b4037849d0936147c4b0811f071604ec11985dd0dc220a4904925111be48644ae88a108ce24842b184190efe11443f489710e42242c606818307593d1e02694b31dee4eac45388ab233a22cc467849d0a3e25842ee86e11e8e119c3f387cb1e921aec8d080b91dc552ce23593bf201d47c609d91f112614ee69dc8606a963138c35554af91f6215aa56d4950a3d52ae0ae814b06f54d862899360a9534d6c3fe54a7831e06fc97153cb8c3a4f2aa52c1e70fd94fe635886ab0f264fe29f9c59327e5528e3f78808a943186c9c1549f896e43aaa4ed35b1195526e40c88d4a93321e4465549790a624baa4ac80311a9524e3f687f3108d52463e585d4a91f030486e511789fe445aa46c8b7119d522e4698520a9131a44a43d197011952163bd808ca907162443e511789f2) (q (ReplayFast.packedGroup 6 0x4bc2af5c03d2bd55916a0494f684170c54188820aa5e306249788808ac5b11ac4b8562b89fe11ac03f8317062a011c25585210fea2352008c8270021278e01d89e2a5070c541889282ac470c4c188818d0f520fa2b0fc3150622081ab0cc04d2ad9585e27c84a92b75510e13e9442875f064c1d781bd02dd571e0df8593032605c2ac6c5832a21541e47a880f29ed5346316932f0ba5529e15a91cea8d7495c99654418cfa21e29e3c4a523814e3615592aea677476c03852ff885208c408e91a2a58b13ec2ee851ea4f311d4962527381ba4b5a910c4b7255947eeae38960a377094cafa48c7918e24343044b01a7de1ff257ec00504112be627e86e30a412bd625a862312592bc623685830a0221e2571c03f27192b662c994a6959f160c2da4aa98b6213ec8e1958c9527186c2444a7b914e22c4455919d1006233c8d5806f05ba1482531d1bb0901291e9d5813a946b129ca834a218a12027a4ffc037012d2756a3588b093a3160ca20488d87f64f1a36ec4270f1a0ea444687be8daf1b7426d86d6933f13d404b497381ba05ba442c5690ba51d5e3ab832a83ab1d3c0ea48758b7e0502432c767021250fa26ec2370d76248a1d9c74906030e343be42fd87be081419441d58d1e1e241e787aa804f021c0ea8afd004e0ef41dc8a930602291c1e083c7079a2aa453d89d505fa488ca688af912ea2b3c4cf8957071e2fa2180c027077a0ecc5548af905fa25d44ab83f714420c04b2243f7871a1dfa17ec08703aa2bf401383bd07722a4c23382fc8767075457e8027077a0ecc18292208767075457e8027077a021c1dc8a93077e29ec1e189d529a2267c1c3830114420ecc580842715ea0b9c227889924ce58aa1d9c08703aa2bf401383bd07722a4c3ec87d715522be457a83c108360efc26e8389148e29ec4af830111462884173844e804f0ecc5548027160221d443242f9913a255c3bf4027804e075457e83b30f760be4549962307ee28d418487e685f31e341d98aa90842221417c402787662aa401388659526106c26e8af912be0e24b1c44e78f1a0ea226ecaf907db0e243bf43b388ce075457e87d916020ecc549842705fa25cc44394db03ba0784b1689fe8767021c1f883b885fb075457e87d916021f7457a84270f1a11643df82fd0d7a298a17cc41b05f2112a013c1d515fa021c01380152c460fdc1dc87970776291c11487b5086e47ec16b8a62865f109cb0b41d595f21d1c0ea83ed25fe25aa0eac4e70f4613540ea832f15521f6c35388751526020c1de83cf0766291a1f6c1d5065e2aa457c874709ce1e8c26a87db0d4e2bd4571887515261e2404187ab0b561a344ea8a47080a0ece23382a4865f075443a8a9308360f14a658af885f30e2457c41d583aa1e8c3f141d585f2075453142f996021e0c043808524f210c4510832f05f22be416582c70e8e0e3435983750efa254c93387bf0f7a10b42dc961e865f10c417b82fd89ce137404292730595075658087830f46139c26a808309ba0aac21581d515ea1b6c35386bd13a225cc4bb8871110e219456c82fd07660b6452383ed2c320a9420282a3152629ec1de89d503ea1d4c935817f065d0bf617e8a470d1a444a56cca2105ba4cea0eac42b0f06021c0428ae315f21d1c5788a21071a1df44a992670f8216e42e085bd13fe2b64219812d03a92bc657c8af1260e538a578c6c30c962bc2b22d54514f5250e08e83871286534ab21c11f0275514e3a69452ac8301a412d43ed90ea2c04b118afd01060a9415183bd07da0fcc0fa8aa914f610841bf963f8ea60ca4438889b089528d61698aa910ea2c042108a7b06fe112444e8873144228d457c561981060c0cb0c563d8e8e1df2b1dc753065558ae3c6841b010a58ac3df8a630d660bc416556399146112a51ac38d14f628d4b1bc74d065158d61c996338ec247fab18c8a3128158be14490a4ac5b058c4ea562b8d7a1e34a7156298f061f02b13c4370775589621b86daa8a748bca29435d86ba48243ca535ba6b6022ab11c08707f60ee2b10c89924ce1efab0fc1d513fd57ee28595faac3b526ca0255e9a982495ca305193a326082aa65c747299520e62c488392bd1586e3c687c0a6cf011c9b3806e868b0e543b28219068958661ff82a4ac2f1e342e087c080a3013c0288848a7df14149f752bb81220fa495d880aac2b212443182ba8603139c26a8083072a084c14f82a723fe0c043b287610d4d488e3b3810b2445584e38787b50d595846400806aac1f1f3c0e485d6ac1b574c465560b85d60e14176513ba27609fc7a8560984fe0634048560784a609ec17740d781ae04740b3404b8092012ab02d343056a52029acc27726b155ce2849572a9035204175560380720a5c04b5601873a09d2affc37504e957eeafd91aaab4b4abc1188047013e01b408e84292b495266a4c851cabfb068c09981e4a603004c98055fb902e57e649b86caabef13fc0238521292a01baafac4a912c252548d655f3856a473404855f1902657be40394f6abdb03840dc8170abd70cdc11044178336118420b55e98306059aaf3c6250c2a1d0aaf2d4f929ed578e2ee84fb0a4552c626894b0abc30e0c19655df8f52199494255dd8626109444055db8466575aaecc1ef26391f0e21687c2abaf178c31b55d589fa1b8c29155d38a0a5702496c4eb1259) (ReplayFast.packedGroup 6 0xbab4dc319063a089ab4cc4f909f6449ab4bc66521d10cfe109839508120cfab4ac4fd09f2458ab49d2250efd5a46316865cad1f12fc8fe568d832e05d2b45c225044e532619b82a4828b051406d8130a6174704300827d11565324985447d8a8211f221bc43705915a262e787e2ad0f5a1c63484a71bfd5a1e25584a518c124561408914ad0b31942538dfaa96b199437294b4ad07036c06f856aad03002c07e567f894e3a6aa36c46b28d959f6131863f0cbd59eea8e88caacf30a5caf5422b84be08aab3bc4ab1d3159d633289330d961eec2eb51e78c7e479ab39c84f00120822b38c0dd032a043ab37c0dd032e54ba2c6c0810b19087e300827d0d21084610f8210a7bf005c9ef566d86320c74114426584ca0cd4111566b850a4292b34c589030616ca2edc7730eee071c2ed566789a2138c3565665837605ca840c18d0306420292bc09124ae11fab31c5890b0639ea41ad3ab106a4d72b30c4f909f63b1aa35d46b2755593ea42852083a3173c2bc414780be07442b480db028e04c2a18c4cd28614bc628194f4a4b713ec2c6c58d10f14256099824b00e1366e38595b49a8716242c190949a7316cc2db84c108f6147a692c4fd2035330e252852086270d441898cc287cb1294a9e43138176082c13b83130622023440688951a863494877925b25e2063469c8d1107ca054c0dd818f08860792692c20b04ee3494978808d100e23340598cf5188a2b646cd4d43841609dcb278299011a203442880b31a864a0c622564f817235ca6cdc4ab1b35082e1a8820b19854f5606e8197007a0cdc08a4d018b2e4f52105cd010bee082cb274d25a4b634926cdd2c51b35593eb278d728417082c30e8d429a031c1c68052bb82a654ba696c8cd2bc53406b2794b10d521e8cad9925b25e2598495d8d01279a34b295dc31306224aeab30cd27279a33e295dc27f031a4aeab27c0b92c9d597e00d802d044159763b291feacb7233c96256598eee04b41bd56578eea1962201c4030445595636d87d90619594e3f587fc98d71294635953caca32bc446549878902261c962564f86a2330ab25c7a30d51592619b8222abbf0a2caef5553870a554a42fc50910bd50d625b9434a6430204990400d81020032008c07d002120e60c18838aadf12acab754078b1a501a0b5c17b02d553363a394cca683144c9a0453588da14d28b7c6e522dd4a4603e9290ac470a2cb114a358a0a28d217ec74f05f958de3a4877caa630a2ca984beb877a2faab1ac28323ed13961b584e4a77f11ac9df40d9862e036240ec3171039207e18a881e83db0c540f64845862a211240dc31510351fce18b87f290ff11bc43f488388de220a905c2372415586e1c19636abc31084b1455098a0a5422ad7c4272c3556863a695e0aab31434a3c5421807e5082a6dc42729b514fe2c7853ea65706fc995531382fe4c4a985d30b0901488e2009222a91f100cb1a547b807656ba95ac4f32b410e5e1cb955893831d844e046778cee4ad2a18c4db0d594aa62908c6b930e120261cc61d186712fc330471b8bee1982105d3d704f62034428820a86a30d440648c3286a30d449788cf486a31c6c61983511b4e11ac03f8317062a37e402987ef102a46dc0638db88e3730cc38d925b06a2369c285846b00fe0c5c18a8d3315b212fc0638e011b6217743738523119a201c3f693d7008a357413691fc98674aa41a88da708d601fc18b8315188a011c3f788152686032c6b947278a8259321a9c1832c950d461a980c906a10d4e92d92f106a21acc235807f062e0c546c580530a0a1fac3f794a3100a2054046948f03460d4c25184a7187230cc99c84d124bd0d4e18a846b062e1fb445a87eb114e1fd439183530e4e11fc240849d0b4618d446489130d0a2302462c18f037a25cc21781e490c31ff4a3d4351a4b6364c38d8d331b261c6c97883511a151c6e27f846b00fe0c5c18a8053094a1faca5188a7119611fc2d4851e86a34aa46c984ff18d61acc235807f0e461c6c393814f2c9a2b642a08351008a014c06388611012202c403880f1156470c46684831c0217742c195e30b5e23242d8867d118a0634a184861806201ec6d893d704da35721a8c4ff08d601fc18b872306a60d4438d8727062a1fac3f78805114e205404684832356027c0d193390b02132c34288c51182241c430860727ae0aea954cd932c92496c9788c33255230e2b24c4ff08d601fc18b8315008e1faca5188a7119657142d49582a553364cb248ad909fe11ac03f8317062a1fac4658c451b361774ac1525b830653c492d964a98d731acb27818d030606240bc84a308d601fc18b83151b26594423f85410b5255d446687ed00a6342c699803125515946251807f062e0c5445388ab0fd6233c02992c51a1634cc06e8ddb2b8e3802b27c183031205e4251846b00fe0c5c18a96490fd620143fe88a71196023423f84810b5255d46888d3918c6037496b806f007a08046b1564980a6011c62d4c6b894611ac03f96492946022c9788047100a201c6318c3323362334962964b18d62b6461c5649ac92128c235897101164bc42a088052336592c6998d0b2c9b00c40a78628ac970c5c1898158ac9311ac03f805329470c5c18a94a3011548ee91d86d480230c5c18a83110312004407e5647862e0c440c480fca5e30c5c18894f70a92)))) (q (q (ReplayFast.packedGroup 6 0x11c4048801100a46746fc8dfd22ba142c04f92af2347047421482b723455ce67ea8fdd0a02215ab9bd7170fcd027615581a301395cd63b6876f0d8d5cce3888660ae631524736566f866e59ba22ac4552e5f1f3c3f357258e224252b8ac33d0ab21da2aa5c6e309fa552ab7dc6e309fa593ab7cc17b0b1a4e8299dc25326764f5ab45c1c7268147c60ab928e8a4b14948f890e2aaf715242c19500a40711840c981e487e310bc1f8890aa3e3149488096fb2df20a0cb8a84a72a7e47c4235920325a2201440689e700fa1994b7285a12a2d3cd618a8f34a407149488651f1adf647c42929715220251a485251f1adf65c5490181530d66149488096f925a220244008805116600f40738283011201f423584a7009a46bc3f8953f00da092c12b85f70a8255ecb45833703ce13143f5849d023647c2b84c6fb2e11480e292971524061494b929014ae5b1574098572b880e0792b92d6f92df60a0ca3556abad5601b2b8ac52501663a6a706ce0d2c895c4e2b49540ae1f1804b22458b8cda162c43c56fb8a4a442aa90c5692a415b363ae862aad8b1dfc91b87bea9bf14dc2b553d386620e7a292c525094a02ccb3b51cda39a4b428f5c4fd2e2938362fb95648a4b5be40598e0d21ce14943718e9323d643a284ac57f212a19828f5c95100fa11aca6f93d30d161a0424088a7116222ac87088b310f2200c4679617235a5864a7a958304660e2c08f85bb0a6209648f58562a9bf1b8427c8db71b665c24b4c53d3aa7e023440294df0cfa01f423593d28a4b5be470690e72df61494b6652a783b615fa292c6b30a4a438403e84f9009a31aca9e96c50d0a5942292d64f011a54fc9538807119a169c29256fb8166383474956dba90a54f2b5fc08d2a7e201440485412d7d4f3e3169616a777233446793bb279d5b3603e846b2db61484b2788cd100e22a4045847f09021a142d1887cad2b13e442b53d390ee4ee62cd88789c1b5be470686e92e493836b7c80b327a63834b4a972d2d9a593c9dc96b984f64332706c6b32df61b8474f972b100a202440388b3100222ac466847f09021d54b5c93c51c1a4b148af56fbad9a5c3c866825327ae09ec8e788092c9e0aac40084fb00de457c0229718ad9b3b24747953d0ef64f5a9e9c1f52df202ccb7d96952e261b9c8b18ed72d9a01349e9808d01160b8c03787ff115216a423f5713ad2a3a7c88293b9a7721482b7dc0b32e261b8474f8da1220a369427c97092df6443ab89c6b32e263a7ab96c6e721b6458c9e28ed6ae574f5c854572987260deab93c28921395c9614192d12a7e201c46685210a4a169cadc53d998d654f42fb88cd27b20892b91c6e10cc15c8613d90a8ae3f54e4952458d8a0e1632b7cc0ad2df15c760a9971b83320432b8cc515038e02a2089c559067a044ab7cd6f91e595c5e36886d30cb15c5633286c8a51b4a3434b56c592c2233446588cf115222cc40095c52d8a1202706ce091c1a5c22b89d70f22095c4619a8110ae1f57d44b08253279d5be605696f8ae1b1ddc3b985d4ae170a043d48696adf35be42558479016647a2b7dd6fb25895c260e387cb268217543f3863f10dd55f6abe94f4adf33c94b7c84fd09f23d6c27d84f91eae1314b83c461256d5c0e0a9970183360cdc08856f9ade23cc498586e908d6148446688cb24de22a4ae285412df25c04b818f330cca16349d589151e3a3c3477d93d51e895c163d481850b655c0e37496fb0a415c06b7c8f2b0d661ba429088cd115212044678801119622cc02695f529ea1274b0c82570ac25b22b7cc6e90a425c04b7c8f5b119a22a4465846b1eae4eacb4f8efb15b23c32b7cc521119a22a4ae288cf1002232c45995f529ea5864b7c8257023e23a64748833148d5c063748521119a22a424095c5119e200446588b30d663cacb7fc04d2d894ee646793b9100246c2b7ec62d26814ee646688a9090257143aa88cf1002232c459804d29ea1274b0c806f023e178c12b93b9148d5b16b62806ead7f2004b5f56fb919a22a4ae28541119e200446596bf91665afab7cd4f52c32047c49056c5a9ea1274b0c811f2d895bde8d896f58ffe1ff445488b32b8a53d42a08c0cab9f19acae754bf89f652fab79c33105495bc60598e30addf098c25f96590af95bb633289d0add7210c48256e988d622cc7938878acf3067c19b96792dcf00a4a9756e58cca140c43c56e38cca140c43e5473a382180413e82531162298c4019472a353151c2a191a8adc3239c2b156df80da01bc099824b2af5037e2a980deadbb08ac32c56db89fa13e489556d9aa964702b6bc6e322695b562ae94f4ada71b8c87456d185561b5ab67c5f70a7d5b3627c9583279f013427c88cd1196233c45488b31002571424095bb279e01bab65c3e124395b2649889192412291a29fc24b0c5a5b1a06fc0df0a7d5b1e37d8658ad8b24844728930ad735ae486656c3849657d2b60c1f10be95afea7a95a92c315af63aa96b6ad7715949b056b989f20134add806f2d6f093c8bc569f81025a7ab5ac2810f525ace3328692ad6325343a156af844e00a408a56ad822a00a411456ab81da1faab54c3b32d4f245c4ad530b8dd24c2ab52c75522f345e44918911120d5a8e332910cad431024113528f806612fc947569f8b12547228ed67b0a3951461b89450ad3b0f5c90e40e181c2) (q (ReplayFast.packedGroup 6 0xf413b861d044a07c4ba096572f06054c9e4855321793f16134827721de3adc38584ff1f8a3f1c0bc808b100a467495782ab03c20c327e3c277041607d4877977f09fe22a46bf975a9f8b04cc0f1973f2ad13ade66390f2999b09dc01e82692f06331c6668fc70c3a366c112974103e23adc0bc808b100e23349628fc52287037c85ec7ad0e853ade6638fc7257615040a993ca9aab26ec8778fa51d6e3a5413b870b09fe355424088a71162467440192af2a660aac12595569aab09dc10584ff217a05e40459367100e08046aa975aa17b1c2c13b85f72962082c27f90bd04024d9c5b5818303464b8c82f50bd808e13fc6aa975b100e22a404594f108fe413c2d4979d25c53ade27f8277198e42f475b91430902229c45888ab233a200c46792af2a665534155824b0dc2555e233830ca28713fc235807d03f608049b395332ca6200483f88cf15b24b148a152bb88d611fc4b888ab0306233c7c192c52ea126ee4dd8277066e09a401e82210052066c95d4d6ba82213fcafe809e937735ac24088b11006229c8ce8277281e066c22e965b2aae1c2c4dd818320ca3a6c56c9744937722ac46788b11006229c13b846b00fa13fcaba954d13760aac186824b2a66060c962859f10f21adc7378e9d26563a824ddc4ff114e467405181a31375555e13b8cc7221611740cd88ab119e22c440188a7233a331caa686e11d3e5044afe9556acb7503c24088ab119e3eac0c192c51efe2b647d64d6b84ee17dcbc8965b2f1e331cbcd84ff0116201cbc98d6aacb75e442fb82772f1e596abced57503465272b2dccc72cb535ae6b68d6b2eb63a3abcdd0d31d9e08049b357998e164e52bcbccc71f5d5d9e6a39766af2b142c459919d1d9e1484bbe8ec8af2708049b38e9eaaaf011caab806f0556092c186565ba15208048858e9f0306011c834806f15b22004b2d910eaf2317dc13b8cc71f5e5e3e38595b2aca7011c5b5806f02c2594abc6d5090c5a5e2e25f865a839f073c4a256d18c5a5b42472d5092aee517c8d082371246239443a5789af02017497d5787886a1b6abbfc48108fe17dc2a093c8857b0af4bbf4197832e4b8abc2c6e118655e0e18c831d04415e063ba865eaeff0afc1bd577da3421aeca84577b8bee5cce25e9732a5b700f4b4d802100be4b6abbcc2610cc15c960468809100212f4a9f85410fe217dcb92572986325ca2bbbc8b310095dd63898658a3cf01848f357738e261982bb8c66515f2233446588cf11522004b74576f8ad24d82663c0b9198d5d5e0c7975688231e8c2085593871a564aafcc2ab2bf15026a04932ca7d319949f45487a90e1a5abb6c50910f15dae456882701fd5da60638e80a69f4d3c9d55767a346022abb2c7730dad5d8e2c185aeacf759ec57c576190024c52b73c3372dcd5d7e45488cb119e12048ce88012b795d76014801902295d6e3ff881326295d6626485aeaeaf037498e56e7adce57aabaac56903861752ba9c5f727be571aba8cad91f895d3e0c38090ae9b02348ed9410ad47279cb518692ae970a3cb2457498ee61f9aba3c4ff2c9d468e2858047100a20248ce8801013e46ac8d1806cae8b011c037824b061a0aac8d5850922110e862da83a101fa1e8c1908410a7731fec44c844ea40300f43144cc7818e331c90093b88b4b01f445788a71162279c43c880f0d2a169404853b981963a6a900ccc724024ee2ba1c6650dc61a4ab9dc6650dc61a429dcd3b9198e5ceab9fc2ab06195cee4a88e80a773031c9dc57399a0205daaefc5970e854ee69dc8cc70196480474d54f3a9e614829dcc269198e4ee413b828b018e4efc74a8e5d007a57ac0cd833702a645c29dcd5df198e032c0638e9b00fa11ac27f808d10ee593c3f8953f100a19f49dc55df998e51060638e46a5ff031c7285261831a577a663c0cb240e331a6fcc5ef0eba19822d0c5a110f1331e065871308ce331c6fc89512e762544023846b011a1fc4a9f88051012201c4598801119a01b409992610a8215e42ae957721914986aba859b24c137e66638df905123e426fcccc70196119c4a8808d1f36201cb7d88cd1f424b1495b8f9c998f032c389846704d237e4663944104ee0a2c97f830d1b2a366487782bd057e4efcb9c9014a883011c134871308ce19ec044846b011a1fc4a9f88051012201c2fb854111662004466806d02664a4c95b96c70af21f9cb9b862d0f220c34a84828f0f72496439887610ad65b7c095812d03ca06840bb858124c251ac81c526180fa13fca20954c998f37e4134871308ce498413b828b061a331c6628fa5057a0afc9df8f6d2e734b1caf5969583360cdcb7352619bf21acc065846705a6023440388cd24c25a5495b92c51fad498635992b72e7137e613480cb0e26119cb9f8df904ee4bfc18682ab0fce1eec88680470cca142c93095fa9bf35cfc02381f501961c4c169808d0fe254fc40485f70a8220040368df900dd5cfe065973f1f555d06310876104455cfe7d8807d08d62be433284fd119a232c43c880711525cf604585a308fd5cee85292ff808e09dc97f82ab061a092cafb806f0d164d1a97fc04709fe5314930d2af0d1649822f7c6610cbe17bc3154e11834607926fcc24b0266011c40288b30af219642ae862d093e011c40388cd10122004402919d1bf213fc57c809f255e369c70892fe9bf3) (ReplayFast.packedGroup 6 0x4e3aaf5c62709e22b8a8b8c337007a01348d6806d049604cc8b895eaae9709a4311974aaebf552c798575b92aa1de2ba8c4a509523a5aba2c76f2b754e369c68808ae7f09a4b92c4b72ee55ba64678960ad7f09a4b56c7132cd7188c25b8660acb7013425288cd1196233c45488b310021204b0b806f0bee4fe6316824b0cb14df69be8a928cb712dc32d4da389e212dc30d870b152615442aa8da327f1594e30d8970a28713c430d870b152615448a14a9389e212dc549564baed64eaaafec62d0496197aae0c38d04b156f6492973aa92f525c348556988e600d49435559a1420a247945557946e080c5245193830e0c948c98090a5cf4b9cb9d554baa964702a16cc8b190e0dea9c6c8ab09054e263bb85789fdf06347f752fb8dc2593a90ac17702e2064c97652118406487239ac735242141fea7c808c9ad75e0497d4d05866e00f46824d55831a060c83f4d05890211fc2fb85412d590d6e2c485b486b359ac877428d89f253820b4c0c702d1090ea72824306f505a6065835b1d3634141ad828d011a202445584812a7e05a4663846b05a60d6480a4d059f560d6e1469215062605a466382d31a0a51ac1ad871d1cc90d6e046880911561204a9f846b06b20d6a682c28d28d605a47208e0b1ee90d663aa808d10122004402807d27110a369df942d242a05a480a828d1cba13fc13b870b06263414aba8d5508ce0d626aac1790b52119caac4d05919a555c4038d05031a022a146ce5d08ba0ef427f82770e160c4c66382d306b205e46b5847f051a35521acc4ff26ce022c1258805061a46749c6428d919a233caab88a910020d3c1ac84812a66080414655599ad611faaabd75f119950b60b48f6ca77713e4ac1936d89f201f446688cb119e201c454880126da4eec240847f2dd24f2e3aa85432b9d48560b493bf24294e26ba680472a660e2cb55822f83f208ba90accc7203135ae02388a7116246744018d6a99cb03cc23f420b830645ea0b4cce502d2082c90a4ce5819605a4672820b27123a6c18980e72e9a02344028809233a22cc400953327960d44282910086a30e2c02392af013e08c41a853cb8ede54246fe538982d23394189820b01ce331c169871d06b63a626a3c0dd031e05d24b8c70b1a8d0d6ea9f808d10122004402919d09fe21dcba3846b00fa5d34a998971255e0e2c1ad813b105e24f42cd86ed0d6e21e2672c1690416339490ac08d101222ac24085f704e21c2c619514385261aa43db93f899cb082c67297251c8d3f1625e955899cb082ca9f808d101222ac240875510022014459919b02d20c4c073846b00fa33947288cdf1faa01348d6854300da0e2c7e28fdd0a022bc4a7a95bb0bca047c119813b105224443fd858b12453f161c5804d01ce16e456c8f890b12060c06b813b1052244446f942d124208cc978892299cb054ca9f808d100e233440288b30a82203c235807d258a33947278e532a7a13e443b859b1192119c2bc92b70aba395c708c6b5093133960468807119a4b1440488ab0902200440288b32a7e0c4c03e8e111fae33946cf4e1195b238447058f869c2301f4a9f808d100a202440088ab0902201c46692c51166203c23585891f5254f427c96172dfe1ad44644e0b89f25afa6f0c8330275368e17f86609b3f54f427c96172dfe1ad4b744d47852656ca0b4c20b02d254fc2a08fc48e3b023440488ab0902201c466880511664674a9f97471d6a55d22f3d19d11663ad20b4c16904165e5c2f38cc71d3d179e66382d301965d34a9f846b00fa0234402804703ea20244009533115612041c58755045e1fac08d80e70bce20bc09d45e788d601f40468805008e2024400953311561204ba6838b2a7e1d5411787eb062e2434303871d12e2442a117c22f0bce35ea4b8d5a7011905a6065816886a30474214921482d35e5c1058cc702d23b3c0468805100e23349628ed308ce4adcbca8ed682d3039c663846b00fa5d340468047100a2024a9f919d23362004455953309020e2c1a894a312e208c46a390d31c3607e42a187eb023604ec414921901b2108c21481689a8f201445995a70ede54247054351811a5d34402919d0266011c0738cc702f20d4422e910b137713fc708809e86a306341a88de12b4e43ba4b8d2af234213fc8ad420b818e032c13b89bb1b3e351c0c682690c3a5e641428da30e16331c0458807119a201401e82770c3a08940f394b1041625c474d84ff258a3a74ae08e9892e3022c40488ab10022014459940f08d625c43aa80e700fa011c9b394110fd60e2c297811b148e20a441788df01b224348bd860712421c74abb95a72201351e6cf8d4709da09dc4dd82851b46082c169818d281e17dc9c48e812ece42aa6a3c9bb050a09dc6cf8da30416063404588072cd63a046a384ff2eb5368e065870b1f2200f4134861d1b365e0cb2b82252e8207c47d5818d0116201c46692c522863eb26cfc0cb018e4f2cbcb8cc7281e022c4028809233a20048858e9f1b3e368c27f95bca79706344dd53c981ba063c08649bb819626ea95dc2450cb13f1e2fb93469f8b12fcace4eb5aefa2392739c3372bd600a48de4d558b5255d269cc61d260247c24ddc0c713753336b258d38937726ec6aa826921de09dc6668eb70c3a1c2c6cd979929623f147e38179031e022c739880522f63ad4ae98eb29f8f))) (q (ReplayFast.packedGroup 6 0x1664370861d00e2022413b95b32fad01c62dd824b1b424b2c20a86e1090e16646ba84ab0c3a1b9c0fa874106da0234a9f875724ee20242a0880100e24254099864d0af2383cab3968b0ad516ee6d092cb082a121c2cc861d0632088c5dd82770b751d5e255953f011a202445584810eaa200440288b32d6e46ba2ddc4ab1c165ed2049c29b2816024c1144599988e12ac448815318ba16ec3ab8c830b32382c6af475782a631742558757193e13e4b7b475784a6054c07384ab06321664b8e93c5267654fc93b880d100a1504002804910a2466c0888a63040e533c0bc818f070220a441588710eae000c1878c291a6a012c1d181588b7712ac0a98c5d01ce323c6d985992e3a54fc27c85bb100a202440388b3100222ac4668481258a5bfa448cc4706be0dac13a88911aea1cfc1b5864109561b843738d711c1e46c47e38658912319c462384ab0dc21ccc3a0855b17a2144c97592b70f961e8c3da84430daa18b45db84f9009a596ca709617116a22e444888a910065714240806f0a9216a467895851a052ede1af836b04ea0c646868d5f197a37742a48325176d2f461af836b04ea1d041b6856b0af204cc9e78d0d197a380c2a485dd17a14f3e02696192ade1ff42fb88b3279e5b1ab8dc62d2d15317618c831f006e5c6a20ad2cb1b42121c20a97e92f7630fc63f97b318b95eeebf497bb0bee12ac63f848118ba320c458880f2e395fa630e97bbaf765fb45dd57bbaf7630fc2558c7f19061664b6d8d5eaf7731fc9068c5cad87234cae84c5daf761664b2796db09f65fa415596c31c0632f462e9719008a49dabf4cc472fd635d2b8ec599011931fe18c831f006e5c725ddc31d063200f41134415a59610549068bbb259636840568c7f2fde5eea63fd20d18fe1664bf84bbb988e36a4ae888cb233a33149a18d748a9b12acabf949b2685105696584871b425fa418d83190a9a31fc5dd819d053a1052b61cc5d197a57dc66a4bbba59636842a6835f06d609d490683192d86357c6868cbd1bba1bcc1928bbaad871acc9658c4709f2330c46688a908fe12043aa88cb116657d4b0b823322f2094c6ba4c7f9856323c64f91bb19051536965920d090e3684bf486b303ea5b0c14d8c2b191e31fc64f95f512c2093c46688cb115222ccae284812c2e15348bc56c386321874ae5822318565b0c64f57e9afd25fbe90697f10c3a5fbabf8d6db1b195fbe18c827704465fb61258c472bea3632bf4c5990de65fa4bd9964eafd313e4bf457eb84a6473abf4c35f06d609d418c8c5d1b66357c6868cbd17764834a9f80f526755f9e0ad857eaf73056c2be57b186da52862b5857ca5974b2c0598cc4a597368405e836b06d20d7c1b694a1285a4b2c2cc97b90e3a3632965c31925955c8e2a0933f82b64cfaa50c0bd1aea5ee46c697d706d60da41af836d0e3a50b26e3c0b50a4933a618d831f032205ba65ed7c51b6532ee25b93dc890f121c6d084f10c364e2a243c487198a32ec65e8da1008200d462380471a8a594c6ba859904a649dc671c4a91b1932f601d97ba997700ecbdd80411a8a121c01f831b063e5ec40468809104a371c6748cbb19960c940c38a930a82563407e8ce301a632f42c992fb837e05da6e3d7b1007e33dc6be92fb011a2024412880d10a20c940c38dc726ce081c10684a3001617dc07e8541091213c46d04dc7830e0c940468809104a371c00580fd0a822a4c6d04dc7a5f6094c1258487232617dca5097251b8d52868c985f7049600d401d851929420334385873f06d6190432d54a189e217dc125804100764e0cb92829e890f121c97dc035188d229627894a0890f00fc67b8da100765eec2438041017216666ba827b1a89121e05c9723152612dc243835f006a0dac0208275011a201c46684f100760054009873b0e820c6c18f97e72fd2229433886f30a2e4e0c9f397d9053e166420781bb02dd229639f836b0c82229497d865aafd31cfcb8c81c70baa460432d86e10da22584ae88e0eafcf1cfc1b5874106da15acb8c865d0cc21b3c3205723817212a4251835f006a0dac0208275002636cc6af82530c362a4c2a0958d1c065c641559723239d5f962a0958d8bba5632bf1c24b0c36196abf0c557022955a60429568afbf25543be57dd9b520ad466257db8faa1f7abecc4f10c361a9ab5bd6b72c2d5f5ebdd827f1af94b2e14c861d25955f5654083bf15315f4e252930aafa312ac98557cf8d4618aabe6c3d5176510563da8414af9714946c24b47812a2d1abe4c6e92be95f1e63982531ae15f1662e82531abd5f0e26485b4af83020c239803b250d5efe2ab947aaf7b12940b457bb86d20d7c1b6836b28595ee62528d8c924f0c7418c8926af6f150454957b5a77e3432bd9d20d18aa12a46f3520d89564832bd8c2851af955a602c9568af5f0a744cf57ad8c3a1982bd5c2892f535304bd3d1972e755e963e791ca80030004003951caf4717dc2a0848ead1b03741d8968caf431e8c94c579f8eca1d0abcec20303fe5ceabcdc80122e15e5eba189e711a625822ddc07d09520134281846d24ee0234b2788051012201c4598801119a585c978806d0a3e1ad408f838b10f204ec29885bb2f2b20a446f8562af275a7c4655791901e0242bb5c6652ed55e3e14496faaeff188cbb3576b8dc647eabb3c03f0aae12dc247538f89e2) (q (ReplayFast.packedGroup 6 0x201c466880b2386201433d85190306162404783530b6a1504bf34687900e233440591c3100a060c2c48ea302b6445c2bf92bd06a74c8497a85a70bba43c487981830b1202048ce919b30ae5a7c43c83530a42258c97c86670d0e128c0488809104a1e943d387a3030616249758de51d7244f4bfb80b302b6567488c8fc90afa40b48d0945f0aba034c07e80fb08520ab40d28883070244fa990d2f50f4643ccc2394f1100a5a7c8a052f5a1e6060c263846d08e211bc0458805233600349908353084a1e943d38ddf25e9615e87986e30dd21e8cc2397f72231611e2ee9846acfb1bec95b857d2cfa21bac2ac4ff114e22ac8ce88b3119e614ea2f95770b7e147ac28d19d10020d440375335842660b28c7c2d7231e4cd4224584f8e0e30ca7d9cfb32cde3e02acec5572b3960d63009834b09b1524a8846f78dee47b22f8c7070be14ffe0c693feaf531804bd4584b862a0c5c3fa51bf810a145c8df5849a6f218ec32b5847a5d643c2c22d7a7012151263a69545217b51244aa45f18be24fec3d886190d5117c635586ad0c32183485e41f38be207ca39bc72d0e6e18aaaa1d5430ef91bbe35e87bf0dde24f44bb49ff8d761bbc49d889312ae18d438b877c833f067c4ff436186de0d8413a584392524692423c04709fe148442394c4a7e313e403e94f10bcf58b4a0792f9100e179c9f85841a8be526c14653f1919a0a329b4d3692a1146669f891992ae520c60c48830b07f00ecbfc84f30a26518a973d2e72ba960f602694acb077574cc1cc4e327dd60de2868528af571804bd554ef80fa160c28494eeb06b0a249c645e78bce2012997c053265d518e239946328695fe626997f8b067165c2ca931893ff13d414e89feab5753c40c195aaaa87550c37749658f121eac4b2926ab063080cb4e51ef84620b548f7582f8e6e1ce42b583750c8160b61ca9632ad1b08ecb4651dd8ede0e1411991dcb0570c641ca837aa3eb10948fa444d88a20d242264bfd87be0f3c5fe582989b2136c3d052138e9a484caa24bad883a106c5d64bff87820f6c1e98bfeb04f1ba43719118b04b1b9cafa581184a646b25f5cbeb3021357e13d8d5ea3cf097c8f35823897a15fab8ac6212e29044e01e8112ae4f0a0cb9345358b0614d28b7c50b22dd60160589804924f0104493432d8eb20cb2273c42709cd3d1e27a8f46ae3f144cb8f414580b605122edc5150bb5366e1488d9aac7b0e34b1e40a18a0a0282a45c5192915608633d948aa667144c99955c38bfe570aa1cc0872871607e402808ab03b204c40393d6b037151c8bc552781a605fca93561184a64f5c8ca8809000a584294ec0350c4609b4247822310ca4a72c0cc7c50da9605e01f81530aae18a2472d19d11662392a4ec4ff008e5274ac153718aba15049b89576b02b014c3e58513022f1b6c36a82ab0c5a045ac09c4d10ba547ae37191eaadcb11b4b7252a18a264a82c08d63521e5603e56c907a8fcb119c3f2471d894a1c72c06c4a52db5602e0ad928eb013094c03751d388520e2c118813523a5601e41f81b2b00b02bc292580384a654cac00c521292a5042bffc62d2ffb092cbfdc4b70cbd5fe633c9434afef1e8cbfac4670e261fa2bf9c8cd0b3a57529b5c80111564daca9957f180de18b4125865aaf93094cbe454ad89f212a4a56487b8cca21ec8d25271a34a49c48c657efa4760b1abf6c46d094e11fc24091b11e4e150c2a395cf1191545e3329516a63f4c7c01a85f709161a54bf4c5412f855f5e15a93b0af77136c35357b5894e4fba955c03f25555c8625a925ea8ab142ca2a571da7025042b5cc2832d7156fe1419720a38f06248e3932c814b134426680a52b7e55dab50d6a104495bde8bf82450e7e0deab5bc43d059d5a3621e9658a71b4e340485377a6ee120aa40d48123554aae25992aaab0b06a49ae919928bd55eead2806ea557155c95555618b2e5a32aa6c5e5272d53862fb92b4a93f062cabd53eb8a824faaa33c52501995076235807d0b1250729e7c813116a23349e7541d90f22014a7851a3900a46749a191a2a79f5df4aa652fb8cca1b9448a52cb900e53c28dec1cd0bad3f1e2c7859109c6144c3e586f52ac21aac36a87b128cd3d1e14e87b52ac13c262f286830f0a4e5a77bc96d0f55388e37384fd0a450cb61c080f50659382e3b785e31e8d357e14290dc9a7f00f419b82289a073bdc0bf8f08997b19cc2fa4cb78066507403d4c5d85c21122510c047144130a633890fe97a3527cb0b4bbb8a8217625dbc071198e2edc6c247418e8201c46638d851a8a2ede0208269124d1d060388bb70dc21b8c66280710512023440388cd1016470c66387411bea119c9628e230b76031c25b8d3f18e61fa42c481832e9a1e8c5a485b4937712dc2bf474188ce01c4144808d100a46745dd82ab0cf602240fa87412e9a011c40488012a66092c09989bb061a0a9c2079292977746846c64bb780e20a24ba38cc494c720dc0b34487833a502a038c48700e23612448c319063e48f23abc031237901c603884150eae05a405c80708eaf12ac3a0c0c7188d16ee2c9831b063e4bea2ccc513259d10560608c8681270a44134861d044501c66d08487259610542cc8d750dce01c430e80930b7632da049c31d0632024a2ddc36b06d20d7c1b695cb285901c69658c47082a35d46d084872596) (ReplayFast.packedGroup 6 0x28c176960b0f06108400085c500a25732528ccc128863342515c0710cf60c6463c82b519065e741518bdc89cf00ccb4d40678df636546ba832f0dc2139c623807104a62944332806712c247ec25496db119617dc8ce9343145529466b88ced124e011c6fa84ab2fba5312033c25300e2019cb7d8af9119a232c937919d2e764d0c2fb8a2b98f2624c660406784a601c425580671b6646dc15a8813102e49bc49b973b2e8647ac3a795db1453178c48988fb0c11139e37d8d9500e235d419786e109ce5f1c0568a2904a6320cb7d84a92f8928a603886fb187e30acb7d93d7101a279cb9d85f709461cfc1b5985889cf01c433d8525124e31546fa84e7312617dcbb58de689cf01c433d8525312910466ca8d75065e1bec3708cf700e2139c63f841102f2066c0c78de3192634bc1a980910ef6388a208c4e708221d5c51497c68eaf0c6418f8756945301c418f8a29142a1e8cba189e711a657440a992972f6528a66a9825318a1285618d831908c2104a273cda900e2199439d87330cf60ef43dc87a9122a249494884e700e219ec0cc818f19025a7c2358a51192e249c15444e796ba104463f82a8882300f4448432f9aea1bec370873b0e663654038867b09ce10441de87b90f524b041978bcc882301c433d8a290822285415a8cc51a8a14944938d84942b19ec6b889271bea1494bee44119afa118450a81f5033a01c433d831b0632321c1518411253128a60bc80710cf60dac1b48a291456378c6a989271baa14941678ccb174657cc04a8c92945728a41b5836908c20b2418d8319175e2e8c5d68bab06fe103c2258bb1113a1d4c4398328945301c433d836b06d207d4514819d05920a8c5d14a29a39e01c46f18c9309fa06446978589010251b46ea97c1008a5204665956918a257d46ee4a15942e01c2273c0710df628542738a178cca36a250ac31b06322e0c8f2832f142a0f2c1e88b4e942b0c6c18c8bb307c22d42273c31b1452139c5e08b510fba2f0c5e344e7945201c45158b5709ce1b843d187dd0fae1a4c50b8a15179e2f2c49294db2a8a496c91b44e7945228ac5ab80710cf60c6c18c8b4b070655144aa887109ce2e945e6841317a9139e23087db09ce2f6c5ea8ba896af22244ab954516972f2c3ee8b5717ae16ac5e94a2b86322ed45a787dd177e16ac5dc4a2986360c645148bb308362ef41c482f985f2112a514c44300e21b841bf8bc50836112c44e889910e6255c92892672a8a2d2c3d187d70d2628a45158bd9124a536c92d95ae969701c418d8319082619ec5eb87892c762f54935817f16952f563a98329179307d41504bc586362d445e28bc706362f0e2d58bc2978b0dfc3eb8bc9178a514ca6a4b8386360c645c183c32f992e0e18d8319169e0efc5a84b5980a6141415a9480865f0c6c18c87db0fba2f6c5e38bbf17ae2f541e4954516b2254c0ec9267065e2e0a960c31b06324b0418d8319078a0f5c5d9589980e23652c4bc045250d624e01c969a9b6733444938cc0989b36ccc498c4cb12b315464b8deb1bce624e25496daa3df12ac02384ff0d161484a6298012bee232c118838b233a47bc04f8855312310a408e9218b11f12acc00588d9c66062472f588ba1be0a0c7945263a4c6120ac44c47508e6156ac43c473099e1ab43155235ac7a0e3491a46dd8d861b72c42c74b0ef12dd65ba8b790b4e2deac41cf0b02fe3be212ec03304b902de05b8dc6b10305fc78351f9a3f209f478b580189fe6002c3fc525224161f6c3e8660ab7f56fc8fc587da316195a12ec25d1fdd12462788490b0f7170495843ab884a0eaa0dac5b9036958a62e0842d2c5161e64e189cd13d227843a5986a804f275c013802e939327244e5802eb0ef6174c1b58758c3a1962c39c6bd29c561c638382a8b0df1c1c354586da1de3ac42549138b0d71de491bd2372b5d61a627a86a6b0cf19ec150586580ee1972c31c7070fbd6186877818b030a3fd2c2fd0dd031a0614783585d899a13442eb52b1a56243c27f7c1ef04493bc60c68dd88be717cc3204d039a0606247f74d039de2340aac9c2312b25616e3ba865cb0b3190432e58578b8e0502912c7730fbd2c361fb92252b8108465868b0f04213bc6c2b818b030a3bc2c2bc1871fdd611e2d685ab159956f6ae087472b79564e3a59592ab7b48943bc442f885e4bb270cc7971c315696ad291230dc64472ad2c6e90dca454289dd13b05020a0c7a155158d7645e2a7ec23b014e5ada8c7c41d231d52fe2849367277e022c4048801100a4674ad253f183064fc2a56c083307d4c86b4f95bca5eb160c2ee85492756229c45688ab15e2470c46785af0cfe52fa368c6d1059144662ae857ca22f01fc8ce8879013e1604a8a51158a0a55dcc0a855d09c64d827e4c6b52b7523a627c84a7009a0a34a5688cd1196233c45488b3100211fca7a806f0a86047c1c588e90ac5045e0298505022d215ea55857c86a7060c0458807119a20244558353094612fc25b88571d663ac427c953d29fa507242bc807119a0d4c2518af9096e17748788857198e44f4751c467256d215e40388cd06a6128c57c84b721da13e4a63885722290d4e4048801100a22cc1a990ed1bcb13e4254804d110753d403686878aba04cc2be43538cf6177487883530d0e031c40285890102119c95b8eb92dca3aca1a9ce950dd2))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc4c851e58ede08dcc4851b3a45a1df28cbc775048a0dea83fc6d5048a1b6a245c4f1091541b637f87cb256e4a8436b845708c6138c31f976f06f53c2633886f30da9378e9a182b50a16511a6eec8112a6536ce38387ad0d4d36a615a90fe9b433684adf8f309b4356fc8fc4d9f8cca441a6cec7770af935f6b0e95e29ae3120498d9410882f1ed419b8299082d354e0e381e49a9b0cdcbae8c729a5f11843f449bb82a6155c4dd4d1989fe41fa686c4ff09fa3e3a67dd4f927ad1dee968877b2a3533de230932499df46743328879000e46da676c7a32a2d338e968919f236d332e23087b50fd1330650b8c9f8dd201c264bc27b2c21324e2309292991f1ed4c374c8389da46ca640c0f7065531fe1ce857c98f3133c26b924298e70a6469f4c6d8706484a310c4e108ee11d426b86210c8a60643a14c5d8f5a1ec493c4c518ec20d0a626c253176130fe06985890a924eac45388ad2336209c8e19502987708c416e95c0986b049c2b5488b884a49ac0d98841111530be11882db04b1242e48592590fc530ae20e94ca983b13ac2444c1391da21f4a5d85b298130a544cf4c078b062e0a5f2c5dd0b065262554c5dd0b062aa2468d1c311a24b125eec513114e60e45e040a38506028a5edc27d04a62eba5ecc4a9278529ee02384ff095629ea5ebc4ab258a22cc6cf4bd591964b125e7c38518b90eae3c483aa979b0e6411d8274978f029c9144bc58c4612dc2ec4bc38b221f1cc1485d694c7298c4094bc1894a574c4534bbf89664f725dec74f1e112ee69a39532976f55fc8bc9616976b12fc32e4bb38b3a545a5acc6e716b12ec60239533102246da5d7c6e52c092eb63748000975757dca6285213002093412a88cb233a027c214811d2c292ea608e823107165852580c04d160201ba5d2c1830b1253ea5d1c5130dea4b3a5c1c07f2ed92dee078813b245655125bac38929a52d7619b803d2d5d0ca63a983d706510d2e1a5835508950cb6196921b299d2d5e097955c96a30ff4a374b4f8a825382528c4ff09fa3bba515c7a326e9285e20983531b09117625381688827117403884131b2925a625395ba8e83199428588c888bb35d46638c87018235d21a9cd75018e0d4a20ac54113b10d4e1a98413819635d21b4c54130450d4e6ba80b91aea0d4c6ca8415176e1d041b485bb06360c6418f896902ea160450b845d08261e8c50a8d9c942f01c433d80510e761ccc3dc97f716f6146c9ba496980e219ec2dd80890e761ccc18c818f032625a43dc97f7142a359c8788d19064a0a9c5f24a158b0617749ba436980e2021c239831b063e05e40ba816f03460da46178c3f09fe53040c48805186a467401f9897013d0da6254836889cb467c510436989ca062401f8d0c86a735d420a8d9506a6060c0bc8319063e0624677803f2fc10d4e6ba835306d21e8c22e80510fd10da622e8415176e1d046718071011620344f38805185e30ec61f917b051231b4ba192b718e50d4e20a874106d20d4c61d4369882a1d042548d3506a7162439d873300e219ec3dc808b1016470c028831b06325fdc9ba85b50a360d4c2a08b751812304c1df81e118390c763d192bc80a301443898d7480a30da418e80511b4209f46a2431d863a0da633d80710e12365218ec051142a014413b836b06d20d7c18e836d063228ac3288a17045128ae028827706d60da41af831d06da0c641108a17807250b250ac2831b4125a64b482890516354a4b4cc83050e324a208c4112e85225e836808c8823279cb6140518e260142187c59d2dc9019e033808c814702348cb91a480a31c440284073856a142ca404067a3b646ba028cd9500a2092c37d86e106d60d7c03886510caa019c13a80a300e6104418797671869104633d85251a0e31fcc4a430f8dc25d9cafa8d0c80e7311c1878411008212340399288882336b46fa8cd109fa0ad40239480861f559c20840a38dc21bec02886510caa019c051836b06be09d4038867b04960db418780392cda5ecc44b97cb00c5225e01c808303ea0c7418d8319063e45b453a8a8b158e025490e83c913911046255806f2bee200467688cf2ba10cbe25595f6861f01c4bd99895065e6034b7d8e0e81470dac028835f0dc21bec038867b0c96194432a806704ea07d4125831908f24ab4020966d01460a9450b83bd065e4a643d18a1502f2077c187432f985657d464f430fa65a25a494c880d0e9e49fc17582ef083a2cdc22594cb113a225c43986090652178c60340a3989a323a039c36b06da018a033c07300ce01c4125826d1b5202f405980a31a9a323cbd48dac814701c4187841101460cbc63c40a380e21994187932d2532203440289e724fe24dc051441199a23564a538c9680e709b46d48067016601cc63f8cf680e701c41878073191e31e464b832f99060b3e000944280e701c4187807325a2203440289e724fe24dcba180a396962942039c0711a9a33ec6d687570c0205e4c224067806a4b74039928880a31bec370832f1aea10446ca80671b5202cc1b58369059e28ac497880f169d000627e8665124a23dcb9a892f10da467415a916f236e028c176960b084200042e280510f1657325a7c36b06d20d7c1b680bd265a50b2515c071061e5cecba185f709ce02f4515932d101a201493f8937198a2d2e27e86652e6a467415a916f236e) (q (ReplayFast.packedGroup 6 0x8cc91358e58b7217042de8a0931762b7ac71c59d10f9638638890eeb1a3129cc6858df843a60a2c6ec02713c9636e27084cf0d4e516435658d98cf65122aa1c6f12a8619ec35987370fa9635e2928fbeb1ab08ccae058d38dc63d02c68c4a51d51633e3a694dcb19b0fe454a58cb96222a041eb8ab08ddf1bbc5175503ab7e540ac64caff14fa0f5c55558c7b18e1a2457d921d14f9631e540921d161d631651b921d149d009e016801b004600ac013868913b960a623b847330515e7e23b847506325e7ac61d2592b7d630651e83d7146d56fec0a95beb17f438c15a8faab17b146c37555f388ee57caa6ec38329b962ee23a812d0ad55ade23b84750eee1d0c2b68768ad1b137c26b81bf0bad1ef64d189ad133a1ef44d45307871e1df24cdc38f070e2aca4c5c7530e8e2a0a3dec747260e1e0cb14898b3172263cb5b968d0d66266c2de87bcb1731b0ca7158b788e63f042528fc2b16b1e2420d83c5075162ce58a963715fd5ade11d96b6b1634474300912eb15f0e24227889d12ae1df43a3874915fd62b67da84a51f715a2623a812d2d1215aac55c7cf0fc562a623990b1215e129485657e1af9a294cbf08a4caf9b5f34346868b15fd629e23387e8b14b11dc23987450e9e1d1c3158afa95c316fc57058a38d762c2ac50c6b914cd627e0fa867b0c5560864af88a3077560561eb83c514e10eee1c2841b078a0eea97cc41b078a1122377ca1107ae2862215c42b0ddd36ce03e92f88da310fc3684c818cea36ca091c42902451d663ac8c80985f0e1461756138526584a5e3c2fb178d494e1c09252ab3b12e4ace5643871e590a5fec3db17f95fb628692f287570f441d545f3848217ca37bc50f0ded59c601b9670a9fb0bd4a7e51e78586479a6d6c4131b593c9e45897ec89831304793536d894e4db29ddc4a5277559d63719674adef1464c1053d9894a4f62b77c2732ddd5b8e2829814ab871994ae14fc789a23f1a8c9c28523254b6e03092daa94711aca5152f989f24be294ec4bb253949b63ba96f68b17141c2c54a0188da5b8a4f6d26d14d527ae016801b044227ac4f689ef140227c2aabd557144628441028a0cb127624c566589d88e611d48fcc10b23f1626e57489dd0b522b42c4bc4df09ae070c44243e387c626e41e88a3887c70f8c1e789c2b12b07844e9526d949e2a0c016801b145a0884500c2d524d927e6500847b13f1624e23d8ae4b1172bdc23d8ad0b10711cc23a91f98ece156a4ccd1f914ee03c44cc5881b10206247a1817d1e1562068148ff103023be2c37c47324996166239817f20c1611624a8b04b07309a486f58298eca18aa3fbca05134e2c3c5688a81023a1fdaae6c02d00361d74ae65559aab243f2bc3c4312f0d606625e9836afc31a2452457dd8036008c0f1807aaf83133c00d97c0af9b2bdc3478b10af9711cc87e57c7b11643f2926d24d31055f1623990c1218612a474357c183c2025abd4c75f0ab55dbe239802309ae5dbc52d579d88e643e2367c4770d9e45faaabd55703fe080453e577da4b22a6a907c01b0046483abb7c0a91b533e9c6d490deaedb01c46f5576b8ee61e4493c432986fe0ca2baecab30fb62c5ab7fc5a713a55b6e58a83db15655b3e513820315015b0e0c1907aad5f19fc57841cd839a536e26f94daad534e4431a563b8b125b92b0ec6e72c9d58468ce88b32ef957ce11e8640ab9b1d84113533585ca0b845628653144d0f2654489c717520f2499a8a72868f1d9c1a355bf94e60f2c544543da87a2a8aadbd5b707820f1452955b7947a0f3c55a5569aad228f41e38a72aad30f041df8a36aacf559c51b8a85079e29c2ab3d56714720f7c54e5567878e0f2c5295563ad5224c2994c24f04ae29ec23f848100a613fc37494c72c562f44a6288cb119e1dbc49882b1233a22cc40096ff12364ca496a4cc38dce330aaaed89110aa0962005c00b040d5456252850508fe54fca7988a705b254a22f3c4a50a0a01f42f3808aaa0f52ac1cf5503956a2a141df8a9c987f05f461f4d7185161ea404891c50b692ea64e38a8907a22ad2431c6b3009a129c6dd8db910c6204c40a88a9100222dc240806f2d9e5422431c04d094e4684a2f842910c61ff40378ba900d9218e8d0945f0852129c4598a352a12049411b82bb10c6224c4248d712a661ffc4548923090135c6498838b1ae153ee02684a72756229c458919d1166200c8d0945f2a1201bc0368429023a08cc09b9614a9f30a0487154e9830e52a2a70d4e90271536e015817107f205daa5dc7c50f41261e25589869827304c466546f83c615e2926c189249951b60bc8d030b2a504aa29c5832b6d511ea8385b4a85b53fc2a2542b8b22579a946d47b230a15042fb928d0b6947363728283056a47329a3c189310106be07a81aea63748bc91b52d9852e278a967c6e500025d0a960c7970f710386043805b01c146f62c9851523794af608e841f24312f3611b951485e70bcc5e643bb85ce11220b6c16d07754a5e35192d8a5131d9c2bf526b812a0a8a28ec4fd0a3910e60b6843916a1496e2059334a46f1074224522d8712113c9179636a45708cc12d4719824a16fc5ba8389113a255c4718718a453558c04847198ac61c643be521b871e46ca445c1631115484e5a284bf2a4547eea1580a8835f0e04b1d41238136048c0d751f981ee) (ReplayFast.packedGroup 6 0xbf616687d703aa2c541c4877f12aa257c43888a3072e1a7417e843915390bf61c487d70ee611dc23a879b240a5e7c3a28763150a2b543ac925305fa279234ec7d7077a1a7454e843b12151a761df95b70d3a2a121cbc2bb00a21f5c58a83890efe257c451895510e2254c3b9847708ea2bfc23d8ad5072e2a143b392050e862a743e38439077a0f0c43289e502160d0c362c365294110e620d844a872f0e243eb917314a60e5c225841d083629b41848a9c872f0c441c483bd07aa0efc4f28a9d0f360c241db8a6d14120b6c517864b1612479417ec1df13550b3602882bb059a2ad4c7683ab28790b3655382bb1566075421c8aab0d62254c4aa887112120b343678396859b2444555847b15461d1c4c086e108ee11a423a879b240a10ec3b38a7307060bf451e830914b60b34b0d82030c02286417787ab0c9621ac3c28aad31c608dc362892288732a9c3a387a308ee11d421c42cd877a4bb20eac05108ee11d41668aa7156607541d58ab50e8e10e63bc895510e210e490287630b4e2a8a21ccab508721b3e2d38aa30b56620c08589c688732a243c48a732b7e6364539847708e656fc2d3961b154607d49a941d5859a2a9c15d8ab300a211dc23a8aab08f62a8cc768ab50df61ac44aa895d121248243678767240a2a240ea8a3d060a10e41de8ba910ca075c085833f132a27d450c806913361e52367caa700a211ec55198ed0d622574480895510e22ad43b98a73072e0e0c17e843b273228f418287c2887343742d58409138d0e5e5398a892b7e1e24b0d860128910c263cd92592c4e2f1ca6d42fb887227e2166c05105760bec5758389059a0c24566874b0efa257c451839687571d74bb54397889a113c1de841b24b22a42184caeb071211dc23a98ed0ec62bb4902874715221df491792f8859b2bac1c4805115ca11ec3a48acd31da62bc3be8355083e10744a989fd14c22444b4486cf15ae0b3457342fb8fae0bec1c2838913360dfc5168b1513522a0c1848a9b078a113444d89090b4e2b4c1cb82130432293c0ea8afa86131dcc23b84750f364814bcf876732190bee3eb8309089a460c22783bd083a106c17d8a6d13de29641ee879b076e26f217dc2bb0fae0c24226844f08360eac3bf895d120210648c180510ee64a0417d87c3273227ccb44891f83b615f23e1c5b90bbe12942558ea70ec3625c321cb45241d0eae1de977c86130aec44e889312ae21643bf83ab05762bec23b847306122c1c3259181145a1c4c383871114d630bc90b84ab31610c2632184a72bb60c22321d22b061328b418484730e0e1c4429282d114d608dcaeb84a531a262c413698a887571f5c44e89570efe2c5442c8643160e194451682332c8226a40ef82f98b56278215dc2bb07560be45508ac707121f5c56483d90ec21dfc4af88a30f8627dca6983bd07ae219453a47c385760eac17c81db07b11d865649915157d10e6b44857487b315fc55087d7159211dc23a83d907ae0f1453a8a8b0ece48121eccac715421f5c56494cd185627dc5e38a5c85f32a845658421158e1f8c1c482f915962b1c1c4805109be11d426b87c3123e2ae45f4895311be0f644e08a75077e2a2c21c85d713ee259cc2b8aba87b30ef4016801b004600ac4e483d507b20f0c53a8a3f15161d8434f92c0923f0ef4016801b004600acc78886513920f5453a47c388ee00b400d8475004600ac2bf875f1b3a1d0c3cb8a8b077e0f0c53a98f713911e364fb98bb15750eae15d87e707560aec3f443ab87560aec5508ac72e92135c267852908ee11d4bb58c5d25361d8453a991307e355144af88a3077e247c87990ef261648721d5c2bb15422b14563847708e60c6418d8733082629d454582df05ca0efc52e8a3f230248740fa97cf0cad0aee1d587d907561f74016801b004600ac56382bb063229d40f18383132e07740f089f7139204745bd42bb87562b2c5628ac709c2135c15d83f114ba1b6c35e82dd05b2286c51f95f324b62b0c53a82372a8a254c48892670c6a1c7cc3943f1958a1e341f88abe85772b2c55f8ac505760fc43c6c4770d661ae48bf8ac287e32b1c0f1899703ba0e3c3bf89f712a6170493387c285770eac5658ac509ae133c294876d0576138423b847314ba1b6c35e8dd11b9a31742928fbf07e2092caf986570bee1d745dc862b04da3aba1f8cac7158a11cc50d8df904620e340fa81e3187607744cb8855312227da15dc3ab05a60c2c17b8307158a297450d823107e22a2c21187d915961af43c694e323a20aea1d5cac9321e2b1c3a3846103c6265c983895324a2137c016801b004600ac0ee81e113ee27240b883ab163a2a2ac8ac5a71571644e92c8a8ab223078c2be590f95922b2c55f8ac70e8e1de44a992672c5207744fb469d8d3a637ac86cad3158e11ec57d590b842e18aac84c2172f9d641e18c87610e85641637490eeb2070f4c51c59018ec25dac3f358ff911a2a62c7eca8307a6293a54fca9f07822952c7dc42108362a7ac7cc47708e61a6c31558f782166222c7ac5251e9963ce4af877ea2cb006c0159164a47b11cc00d8475005648f42ad58f1820e63be3af9888b1db1d7cbb558eb894e3b32c74c24b005a006c110847708e6555c3ae862b0d362a040ff8a4c9243237c49058e79506080c57d58a3b1ce628c58958e78d7a1b0c5825227871a))) (q (ReplayFast.packedGroup 6 0x5b4adb81b483fb058c0848239150604240b181fd047304143b9979f0f8a08e412dc21d28b108e63b9979f0f36041415d816d036a0f6c1e28a38843b0d8c1ca8d6a83fb04240b18105043a630c0fe821705fe4964538878930ce075210eca8109c2133c3568a370d1a0f6c87941638212058c539810515020aec541898b07121df44af88a312b624f44a98911077a11dc23a81fd0c8e29fc10e871f0f1229c4902876314ee1e942d689bf07f228dc17284490de20d542528636843b0ef423b847303aa19ec3468a37042e0bfc315876314ee16b493589be83fb2a0c54084771422197c17391810246295a0b1c3bd020a1dcc15d84e1099e5e7c3c0879b0f921f140da816d0812637c33d96130cbe4bbc0b18a5b03aa29aa0b1c1fd15662ac45448aad138e1d1c21187ab12ca25ac0b1889313ea482cb448aa483fb07545878b0705be1aec87441d58e8e0e2485e877c836b1dccbcf87c508ee4604af981b515622c3c5348a2705b6048a0dac7732f3e1f14af9847723021e6c0da8a5b14d6296450798212c7906d63b9979f0f8a57cc0da82df05ba28620dac4770ee65e7c3e28641045a57cc3e387c90f361e0423981b5156628643a3963d071a48d4ade895b095607d449e9542836b048c54d8a2d070a0eec8c7889d113e293c42c893d31be096c33d84ab0de1048e3a3838926361df2084c1050ee611dc5888b15150a5e7c0848ab50f921f141c48123077a06d48c095f314da28bc16f9237245e0fda0dac3bd162a0e2458884e1099e2c240b698df0cf6584c32f92ef14da0b7c35d92372c621bb2091c12302da51641ca865e82db1d942708477310e086432f41238ee65e7c3e28ab50f362a74588847723021904af98a6d06c60b7ca2c830d2b6e4372084c7732f3e1e6c54e8765020a2c4458a8477072604241de91ff28b207d410c8a53145e197c1e682e32302279453692232b262b52084c10516220aec26784d715da14a428d810788c243ba082c7db05760bf4166810507ae0f141ee810707b6075422283bd0fae1b840849815146e0fb43cd843b163a0edc184895302be27c452b891110760b6c09186ef0c9629fc11b816d12461944c64416d8d6601cc0da87d4821301443b9847708ea04240b68767021621943a183430f8e1b12084c77308e65e7c3cd8109043a28e20b6c2bb31261a742d38b1d14820c2452f82db143a063c19f41078ee611dc23a89bf13861e6c902979f0ece1b3a082c2fd059a04144c58107068a0e240b689d314f2611c0fe97df10e22424194832b0f5618040738ae5040b1d8cc4441fdb08e0e24028877308ee11d43c087890e862a443b18ae50efa5a74102895f148a228c2258309083a29820b6c2fd020a041c0b685ab137d05b616682fd020a041c1a283890efe2554438898b06520cac07385ab0b4e2734c44876313ae45cc30089b928921e244e18309185626f2083c2fd020a262c166877308ee11d41fa81fd15060c441bf810715361e6c902876315f605b4225889d113221cc19491730406293c51683f90612192c1db8a6b160e077c50391e5135105b621d879b059a107c0b68a06820f0dfc20d8789020e2bec11c87ab0c0258fa11cc37f2c7225b2083c41b00a211dc23984750ec61d0c08481f5065221c444d82fb1352041c2ad41fd85fa04144c582cd07121df41fa82fd020a0144166877308ee11cc23a895512be21c445181fd0ec648143a1810903ea0ca42ad8a71020e106c17d899083fb257c45189551212256c48682cd07120fd42a082fd020a262c15d87d703aa242c0fe8a7d05a21eac38f87890c0e29c411c9557146e0b5c52b928129fa534c4f842d18c021a3cc628239072e29c211cc3091856295a0fec59d12aa2424438895324a20e241698329065607d40fe96450a8a229c11c867b04fa2924c5a8095319a0aa211cc9850fae138426784690f561e143c48879152a26043578a492aae0b5c3258a6515e60b4424998051eb107f64aa887107120cac194890912a624443eb8469306245cc30081fd0f561e143c48239130225fc509864b152e0d2c24a8493092e2a3c464856f0fea03ac4c9434b92be228c4a989110696575a11cc5fd03fa180416986e109c2133c35795570c96292c4be95d70c6608e438880730a4a3f624bec97d08d2125424984971486132c3f7856f01d626324c0c3f90e0e43ca485c90910e205e45728a7922e60ca45228601012a1eac3c487871522543c1fc8f45094a638210fd46123ae087a1f6c3ed15050fd60ef857e82131c1c39b410585fa0aec166810502126274c4985a715a60e243a3877d12a6257c92888a3316a1a743cd83f5076e534c4fc47c38812564234eca8d08f62a5217dc99b0895042617e8345059a1f5c08282fd07121d1c3be895f11460424944847708ea481434e410987120aec08494d305f51b3e4e6847b13ad041617e82cd0ee65e7c3cd81050d3a0d12084c10931051a7634e839715211a762d589c3072f106ca65434585f22baa082c2cd0ee65e7c3e287c70eca0bf40ea82d3072e1a74082943f068a102451682e1149d1a7657582d308ea169c569810b068a15f4516856b05b6514453543978ee65e7c3c0876508ee11cc00d802307121d1c1cb877d12aa24243d5867b0c560864388807b28ce15fc0cc9882872f1dccbcf87c708ea041461a98830ae9) (q (ReplayFast.packedGroup 6 0x11dc23983070fc21d74134862a86f311cc016801b141a08845168a111bf228bc1ef837887eb0f340828473005a006c12582211bf21f7a1e6c105079a1f9a1f6c2dd05ce296a1e6c0b7079a1d7435198df07af078c0f0923d0afd0f3608287de878b133c26b924307e907f60fe8b1486f328bc5188a0d1422289c3c1868d28910bee08284610fcd096e23b847506da0de494d413d856a4ff205bc0b70e22135c05b84cf0a5102de1e681050576133c239801b08ea00ac1eb87a30ebe02dc09e87e70dc21c1c37d8713067e1494a33855b02a60664086809724b609dc32e862d04b6367c34982fb09563f548ae8de322490bee7538c5b1d8a3b2c0008e4e84b7129c2528e9a827b078c6ce83d7020a138426b87dd0cc20b3418386db04b631742e340b78c660fb403282fb079a0f5c3af810508ee11cc00d8475004600ac3a187810f2e124c3f38c5d25361bec38980b70ab6039c0aa91fd02ae47c49fb864b0afa47fc8bb82cb0c6e63ec59b83c50d62254c4ae9267241204f4c5d85b90f8204e44d6413d89be11d426b85d7027a04642b543c5b1fa10ea09ec6b112a625749339209078a04f43df898f0d86268a31bcab3151229ccab48c6c89270f341eb875f08ea11cc249855a87db041427084d700a2198416680770db6096e20982d306d60db408284df08ea135c12d83ec85f70f341eb875f08e611d417d855a8c671dd4c328d9c8b8f149492342fb87ae133c00d802b0b8e0bec3ee86610cae0c1c3ba81e303c20434448925b18ba025ca3342fb8576171c073810515f62aac1c4877f12ba257c90488a302a6268457d8aab07122c0c21087e702720bec38386fb0e2612ac2538069089e149419f915d1faa0a045d745c781ce2bec032849315560e243bf895d241204e40ab89a089270f5c00d802b0fba198403b826d291e078408643d787ae041415d87df0fc61b8418587070df61494249459d962e2c0c54392111461125e24a8aef15c2282a24ac49513fa16f44fd44958b82171c56b449389be135c01581dd08c207842eb817121e2437487784a5316e450483e82b51af90f164d683c5141510ee5838b1714d61b7454d4409945a31b450843f5a2d212948b143ed8bae52821ebc1050576137c23a84d70fbe1f8c0ee81e30bae15f42b5811907ae2bb44d58b1515fe2c64c72838f0e9246cc25584a722b10f5e26f84d7020a07742eb81e1005605c422183bd07da02f41eb975d15d6281cc3d89e087db0aec38387a9067d0f5e232830b00a2019405997dd0c961d1c23a84df09ae04140ee85d703c615f42b5811924361ef21e6c10508ea0e5eacd834b89be135c95385d6868b1ddc2ba42cd8cc257cc32b4109a41a5a12082c109020a0b34194c7e903c615fa084c10909c2041426782cd0d4e1dcc15d847708ea135c29487e9065210d41a2852506960e640f1865730fa4604af986b30f8a1d0c3a28767072e0cfc2be8065025a0f345758ae914f229844fe899d0ed61de4188838312a6256cc48893d0dd61bb425282ad1fb10f361e68b0f1506281c4d498bd07021e54416893a879b1de44ad895d127a4824c5e89a7140a0f161c7879487772bec90d89a0872f0b3408281090fd20e5c1dd8ae50b5607844eb43bb872e042408282cd0ee60ca423b84750696195caf987c50e861d9c3f486010d12631c54083b787c207844ee4397821204141668773065211dc23a834b0cae57cc3e287430ece1d143f481e3162a2bfc4d58a850c025374078837f83c227921a5c109020a19821a2c105059a1fa4084958a867f0cfc25384a51d9d0cfe76484ab22b50b465a28660859b0b3408481050ee60aec267847708ea135c29482d1065263b494d988b3126146c87783bf24b21a72194c4d7020a133c2948109057611dc239847506da0dac33086570c821f2c2b583292f725eca194c2bb1bf6129c63280770af90b4616687730f220bf40848105057611dc53e8a8108f629dcc76841305be195c8c08a56859b1dcc3c882fd05a20b343ec8a7285fb11dc23a990685a31f6455942cd82120aec16698ed0fb250f2166c2bb020a042423b836b0e661f64aa28aa7156250f4555895b12aa146cc44893d10e2195c07386412b421acc30086ea8213041408482d1059a1f6455842cd82120eac18d810505a22a643b987912f3e2a04166875d099e135c1df83290a520bf2194c47708e601c4c4f921c85a3041416681090756104c3b987912f3e1d74267847708e6135c16882e705ca14a464f8329146e6424508432986360bf41de83bf252e28e217ec75d08ee11cc90e90ef03ea1ed431542d185a20aec08282cd02120eac18d87730f225e7c3ae84cf09ae29cc544874d070655144aa8529154e21c428d8dfb094e319417e8d133112152455142fd8eba11dc239802301ce47c4195862b0d4655a2168c7d902110b3608483ab0826041415d83ab06362a6c3b987912f3e2a0c587875d099e11dc23984d70fb214a45758ab30a360b9c17283bf21de28b452787b53215096e053924e847301dcb0041fd961e1a3452741b586420f7cc60416daae23872084c109020a1fa4190801b0056058e0f181e1021a08142bf41098212058c0b68a790b5607844df416d820a058c3b9979f0f8e1f14230839328b205b4c17991082c7042408287730576058c0fe8a732f3e1e6c3e28a8904b6) (ReplayFast.packedGroup 6 0x24d437085790a821bec48194f28c6f18dc31984df054e135c2e880b705ca02f406080ad099e006c04b84a3005605c434d86e10c92308c05680bd1d3a1abe351908f22be3f5c70088468d4713e44b094f3119e150440085790d3b04ccb0c469b89be0a9c26b85d1016e09dc25187a309c211a4347869b1da63b1c73d96611ca6598c04094b5022e3b5234dc4df054e135c2e880b709461a6c8af8fd71c0238143748847211d1a6e26f82a709ae174405b84a309c2008c01587e72cb6078ca37846508b2101cabf94c70262478439a907f22d51a3e27084d71b7e370489990751d56449c7dd8847022e5b5a31bc63309be0a9c26b85d105ca030405680bd099e006c04b80b709461a7c14d8935092e1a3c34d863721c91a6e33d80711ad23172347c67b00e231bc62e46378cf601c431b8ce718b918de27084d7189a600c3fe910327de4442319c4df054e135c2e882e5099e006c04b86330d3e24d424b91088c67137c15384d70ba20b9406080ad017a18cc897912d224a3ee475484970a0201342c1807f0346027c4098a0110c644c2319c4df054e135c2e880b705ca02f405684a32212125c0d186331fbe456c70b8e1b1d9e01fc2828a211026205440c8b6b1152200445b8f2704a6093c23f848130365422319c2a709be135c2e89109092e076c0ee80b705ca133c00d809704ee128c3d185790fce150437086fb08fe5a8c45745c7a9163aac893952b1f750b9617280b70e0e10ee25f83f58e26519a172c2a709c2137c26b843b09260b943da87b10fce078c0ee85d707ea31743bb87752a6e125c9588e2513d2277435c89da87eb006c18c8413112248f468183f48927119c3f3443b89be00ac49a817088632acc1708a2c88573fb40c290dc884f3fdc0c290f287eb00ac00d810d00a227344df89dd1312327c07a8d1286f300b400d82270856555c7ff42e587ea02da153c7d7054e0de43b9879105fa02dc267802d00360b9403c86530452109c21882d328ce0d8404b819103be075cbe08b5123c21fdc215990521e510c6213801b054e1dcc3c882fd005a02dc1728653045201e41bc84cf08624374a338361012e0644be08b51085510c603c84cf060e49641d6842baad22a24c818a70884f02dc1728079054e0de43b9847708ea109c16984132535109e267801b28ce0fc60ce809685cb0fc417243f5897e519a1f8c2a70ee61e4417e83792cbe0f04aab847708ea351494d42e5854e1dcc3c882fd06f2597c1e095570fae11dc32c918124b20fc487987d9061a55a44f690b505ca2a221f8c2a708ee1f5c1bc87730f220bf4b2f83c10cb24604aab87d9061a05b484e43c188ee11ccb6642a78fae0a9a1cbc40f2b210a9e1bc87730f220e5c1e080950576519c16982ff082649e4ae682a687830e5c3ec83790ee61e4417e80b707821d7c1f843d587aa26fc1e18a7087ab0f541df89c287e300ac25184df079a15c40ed8171163a0f5c1f88aeb0b5227821f8d88512a6257c46f88a307ea0fc44df8a7313e20f0c5ba43f187e22a9c2d489c687eb27cc5488875151d0f5e53b8ad3151a0fc455143cd88ea15e40f2812d03a215aa1e0c3790f221ee21cbc3790ee61e4417e80b708ee11d494d87b3081e104c169852505a60dac1af83bd099e11dc23984bf019a580c3158275072e327c6ca4397961e2a041a1921c86f319ec3b9989918b90d0eb678af6857712fc05b4221936262542e089e8842307742eb413f870e250c08e8285027e587c95e8828836b137c26b87c70ba1058e0b184a509563b1a0b1d8eb22b104160828ab5036a29ca082c105150a0f4c529410587b6630205bc2bb016e084438981630d360414c6f875d0e22133c00d9467012e2704c7b857e820b084405b871302c61a6c3ae87110ca263e4016801b04420aeca33809502090aee10880b70ca2483a082c211016e1c4c0b1875d020a11d491e839682c7133c26b9243020a02dc15d816285f72ad45598a1914e628f40ff81b52439058e00d802b02c61f8a15dc0b705f660a4c6f810500461f8c0f1928f05750bee3838211820a1f7c1e684e1078202dc3ae83d72cbe5eb432f821105f6041401184d707ea1b6c10e83432d1e0de21fac4cf09ae490c2928245058e10c43f343d787825e04267847309ae37e433d8c5d00e2490c6ca43c583c248f21e0c3c1016e0bec08287df0eba1f9cc1683d6878308441e680b7020a1874136837986f21f9a172c2e5243a0efcc8142e595020b9451b4379899e135c29482bbaf82519a108c2d30826133c1e684e104221ab462e9781020a0c1c3f3421185a6104c1e680b7020a11dc23a843b06f20fd43b298292f02197c0fa87430f0208443f0830d0f2e45fc35982bb071a63cc451885d2b820f041aa8ab714aa2a7c5e743c1871a57041aa96c485772c5c5598a4f153663ec1e087bf24d22f3a108c0b706f20fd43b282d3082611dc23a810508765e043a18781305207d432f82bb09c2006c01184d700560bdc36d8641045a078c03d8b0d04222c5c53589a90d7a10ac03484a51d950de608280b708760b4c20983cd0576138423b847509ae0de45068a2d1462289c3b297810cbe1d0c21387e1145e0bdc34686db141e1af41e244278f02289c16987971426109c17b8a1f141e146c2154427884e28341698477061a28648bf838907821accb1084488877)))) (q (q (ReplayFast.packedGroup 6 0x10ec2e3862b0c8e09a4ad283e28877133c26b825b0a5201dc10c83dd077649e4166842b8f8a0fd60f187e687771d7c1ccc1e30fd10de601384731d8212a48a7425b899e135c294802708e643e412d84a907e9085e1ee84cf09ae14a410c927908ee11d43f487df077648143e382cd305e085c32f4219804e11ccbd98dea842f0c1c1cc802708e611d42b5837504ea085c10c956708c261b212dc4cf09ae14a4013847708e6006c011807b2a824a3c1398379042218ac33d976d078a6222108c4d707ba137c23a82cd0776096c2b592b70f96084212dc01b00560db412d98ed31de4fdc0f087e6877711d421592eb084e49e21bcc01b004601ec267843b04e6009c032854109c211cc39987450ebe1d8c3b385590fd21f7c35382cd0cae10d4975918b02320eec1bc9153206a563405e8f5086f31fa426784e10d4e0de4bf08405080e146c3448aec880f2c3c540840713b90f161ee855924f2008c23b847323e2055431587ad0fd20f14319c46131b5171e27084d70f8a191c36a443b899e135c294840c88571f14974440d804e5e721fac02708e63a5a1eec3dd1b390f8ec228adc87bb11cc23a872b0ab60f0c0138de9099e135c0ab852918b212a46f643db844e0d0c860437986f226aa1e1cac5004e138423984d70eea1dcca9b8ac315960e7e35c8df686ff009c2398cc11bd50a9e2ee9840804f009c1ed41d189f20a34a46849c82db13e4b2d851e816f0b6c5344027854e009c37d80b70a4e07441bf87130e0e149432a83e3005a006c3f19399097e0fd41cf83cd012a06741658225078605b21cfc2a703be0b920e8c2a7004e02dc0e887e3004e1c4c29387070a4a1bec32a83e3005a006c25f83f5012a06440ce8225163a0f0c165816da1ba05b487941d186fe0a9c05b80270fc60e7c0ed81d0873f137c26b85d30ae207921bfc027054e02dc3f187730a4e1c1c25f83f50c9215b461187130ae6150429286fb0caa128c02886e109be133c23b802d08ea008c01582cb04920dfc1cf8559240a49e40ba87c712061034b0194f30a4a0b2c877910d317e0f744de440d92060a9c29282cb081a53cc215913122d251cc768442bb17e29b453085ab13791036481840d085653cc7cd442b88d253cc86990c920aa3a2c86a8665009a217a206d0d10d5e3a321cfc027054e1f8c0f284410ee66224c41872d073e1f54c4b837a86ff0f8c26f802d0036135c0eb8095032206740cc85d3044a2c74c41837f13d6555c7ca904f035243c21eec027054e29b41ee8a5a87c70f6c32780b687b70a9c01387e887a3289cc6a8b048787009c15395b715122a741ed8a3886ff009c1539502804f0f0c1bf8027016e149c2b9865509461f6c18580510dc2110c26f84cf005a006c01184d700561924383852503c20f4404b82770ada12fc2e881dd08b211942308497026243c41f1837b04920aac2e38b6c87c7009c05b83c30ada1f6c0ee849709be135c2e884bf0a4e128c3708c6f1c2a1a8c70343d1804e1c1c05b85270875009e0f083c3016e15cc153837f0fbe133c23b801b08ea135c01580270ec60814902810d22ca0f44c6d945907c6025c92184bf075a0b4ca3343d189c211dc1ff8337310d009e15384cf078602dc2b9856d06fe1f7c27086a7004e118487983d1139e27844c48747260e2574904842b163a270c1e5840d137d10ae26f802b24b205d21e8d0f309be11dc23a802b07c20f440ba92050ece16ac53c43d1a1e60f4458e85ab1521009e1e180b70ae615b4153837f0fbe137c0158379004e07742308171163a10ac3448ae915ba2a64502811f0f120f442df888a8857009c2d58ae4880b0c0c202959086ff0a9c58a80b707860a9c2b989ab071e1dfc15383c3016e15cc4d5856d15be2574904837f150a1036c4180e72c850dfe15380b7078615b456f85731356047c1bf8407871e2dea1ebc203319d0f0e15381e105c90ee64e68999131203d44df4379934e1a244d041d18af20744c5d42e585ca2b544f285a915d90b96c2396ff13990a9e15384bd016d0aee55683c3152d0a9e15384070fce0b9405b8477005a006c23a80510caa193c15d840f081a5a8494d95571a910aee05b864f0caa101c17282a70946137c23a84d70e0e0aec1fa80950332077c0eb819131de15e42eb856b07720d9462883d70a920de2203c1e105cb0a9c26f84cf003611d426b82e5012e18cc3bb84070d3e1f9c0ee85d718ba109e1b6856a880f00ac05b82e5017a18cc2b8801b0ada043c06080ad099e025c15384a309be135c2158637084e175c0b881e5080e48e470c87dd313661e434786e91332411a213c637054e133c00d82e5012e030431980b70ae215b4215802b021e1ddc13b80ad09461e8c23b847503460774c5d87e72d1a1b8402886550c9e1924b63929b280261e421388350a923434a79442789be135c2138d250a422334465926f2d6640fcae98f7a8c6f0a9c267801b05ca025c0608633016e15c42b6842b0056043c3bb84df08ee11d426b86372d1a175c0ee87e700a24a6ca00986130f118de15384cf00360b9404b80c10c6602dc2b8856d221210ae015801b021e137c2dc98bb02e207942218221080e48e44cc842b0fba626c21386e930c118ce05b82a7094618cc31b849709f6076c49a86e10af21504a7946378c66137c15384d70ba202dc251863703b6) (q (ReplayFast.packedGroup 6 0xb8c1258277004e11cc90f838d06022a144af868d114643cc890845f08a20bea183cb0f243e2a020eac47708e6006c39997830c5506d613b807709c211dc00d830706f208140da8733310e194cbc141b580ee194c183837908ee11cc5138a2f145a1a340da90f303aa18acc1487631422102450e944901ee1e244da8a1307de1fa20eaca2706f228bc34681b521e6009c2398df104ee01dc267801b2cbe1884bcf91570f021aec0ea8a0f14320bdc200839b812e5f1a0dac02708e6289c1bc8a2f0d1a37c403b847708ea0f7c1e78a1114261d94c1492050c4206d4518437984ee18b403b802709c211cc00d84d70c9e0f043299783144e0eac36a8a3106971ae487f430780ee081432984e1099e09dc35682cd144e18b401384e108e6135c1d58c5d0daa0e7c51842cd804e11cc6c2425b804e1ed42398dd51bb23172102c64f00ed076e388840c83af0b6c559417d8cca2eb4348407780ee01440be81d709be135c951960f0ec1075e18382cd09be05f426b8027254601dc02884730046075c0ed90fd04b61c4c37d80cd040a4dfcb8c81c70f8e1f5c155927906960a0c1bc914b011a13f4403967486f30a0c239802709be135c27c84a91d8659d440393d7265a5f14b8a8e628697009c2398f4b065312a48f4425b804e11cc03b81d702fa0b3426f802b0e2603349bf81c70fb60f640ef8153139605c492641db8e0e01da0ebc02700ee11cc12d80ad02fa0b3418380770dc2075c37d802709be11cc26b914b1d863f4c254960d12c1075e06080770d6602b4370832903ae1eec3ed87d70b9e076c33284fd0182009c26f847309ae59d4365926f126e234c29082052d6a61b40ce81e50ade0b920edc02708e636a20ebc329004e1994359867b015a030426f84d700ee1b842678473003600ac2eb834b03b607740eb9689012e1e8cc778277021a1a4c92d98df124a197447b862d1b5247aa183c2cd09be05f426b80272546583c03b80510dc211cc23491450e261c1c37d911d21fa45442818665312e190c75e8307009a02b47e6807f231a0ad440995fb10fa1eec2c4968d21090ca626f84d7123e174a183c02708e619948a28503223a137c0118f4d019a4b449bf9719101a1eecafc42cd8e2201da110c80525a105f603b802708e605f411087112299088603b802708e61c4438987070df6447487e91510442009c239914508d202b47e6807f231a20642c187408443009c2398665223a45147a6807d25a22bc4402417d8442157403b802708e611d401184d702fa1c4c37d857d0aea078c0ef81db02a6125cc41855b0fae4e6439687d5083210fc0548da92ede29b453583d5299505f6239802700ee1bec8aa870721fa1c4c88f91470aba137c01582cd0afa3afc0f181df03b6054c2548aa102e2272c81989f7158e2afc843817d0e31088603b86e1004e11cc110914709f21c4c38386fb223e43f48aa82cd1d7e12a4abe42cd804e11cc05e80b3241e3d3c7e7824b2399088603b802708e611a42ee898304421c1c87e86652baa542c466422180ee009c239822104b71c1c87e422180ee1c4c10c85dd08ea2b5c2b5814b133a62ec4fe898309f611a4a8d88cd1196160c43e88db0cd2172421687bf12ea255c1398aea8433009c23986fb2245081601384731d4a4474254911a816f0fb405b8ab081eb4c8c250407780ee133c1a284d70a5203d4102832881eb03d403b97e70431081603b8475040a49e43ae85750afe259c09397a509be135c3f385d7073610ccc3e42058f22081210bd8a314d2628cc508a6e840b01dc1fa857e81eb01dc267847509ae2ae456283c301ea2b1c3a5852906fe49e42ba821712ce5dac3cb85b9159661ac54541b58d72455a07acac70e8a1de44aa88dd12b624345628745078601dc55c802701ea039c2a78725036a039c563872d0e8a1ccc0138477003611d4015875d18ba4a6c17e8ac1022a29d4302860907ae1a2c0fa8a1b22ee28fa07ac205158a1ccc1e180771572009c23982170eba317407a8ac1206a40c434586e90cc228fc17f901c836b06d456440f58e5a0bf453a80f701ea272c0ef8996836b169c55f4077804e1384267847300ee2b140da87450ebe1d8c3b3855915922b1c3538ac114ea0e0c3be868912b6255481a890d1212182c30283250e3e1eaa0dac3dd00ee2b14102837f24f2009c2398abf044263b43cb8acb1516096c0da914d0b7a17043c641b58b7206d4ad7856f12ea2b1c4cb895704e5096e03b83dd158a08141bf927904421e5c54598ed1596317455f85dd2b5e25d44ab825b036a15bc563899704e70e3c3bf425b804e11cc8a986e90926447a110c077042f2afc56485ab139608460f087e8840b133c26b852880ef009c2398077099e135c921914509c208143af87630fd21a9c166866122924bac1839147223617743748ae8840b08140f1815331de1fa2102c02708e601dc6f383dd24f2133c26b924309be11dc23a802b0afa081410b929b31da1e5cc3687e7088607840ee81750bae420c8a3818504410816013857d08e601dc6f38023241e4a3c1398211078a081203bc4cf09ae096c294807706f2483c10c43798cc21d8c2b783dd24f206d42158d6b06de078c9cf4077899e135c12d852907ba01dc10c837918ba0e621bcc4cf09ae096c294807706f208642b783dd004e11dc23983bb24f2) (ReplayFast.packedGroup 6 0x245c4a989772c6e1efc58b4079818a01dc0138b0f15ee29342f187490ef2254c4ad8911121a24c44918609144e08dc0fa807924b629a48bb82f3111a02aa0edc02709c211cc26b8ded22a21bec36a87c50fb2496417e97d5156105d609187a3018a05d40ed82f980ee128c20841758246015433d80c50c5a2c3c57b8a4d0bc619643a4802724b62a04aa2895b121a2f243044123804e133c23984d70dc2048c35986bb02ea0bd692195a482eb18b40ba822985fe19620bac0c50c5a28cc17a8658824718b437080c5004e11cc32c8c790246569417f82f5149e292451986b12d4e1372091c0770dc218b402a81230cb201e40eb867b09c200b400d847509ae1b543e286d924761f2cc7687d905fa08ec17a94ab0af20f342b5836504ea56441144123899e135c11640ab87aa0f2202ac4cf08ee11d426b80550156048c0ba81d7253608b6921837e83af009c270847309ae54dc6fb4175815611dc23a86e502ea117cba48a17253505d6013847708e611d46d78dad2535048e01383bd018a137c0158b0f149a102c20783fb150227740ba985918d902ae01380770946137c23b847308d211d426b86e100a2149c94d8ded25461bec6f78df70bba160c4c1851c80ab01dc02a8d2f0caa02ac0918713043207340eb82f90e2601dc32a81f50cf603141c4837912a6244492892670612288c5178a0f124608b41aa86d129b228c2184c6e1046624c431a8639130a2bfc5328a490cce1a444928af12b6262d458183091529075e02a8d2f02461c4c10c80ab00ee19541de80c515f628b45598a4f12620944c73891b07e6228c21c8a9a839b07340eb8a2c839b073417ccaab2ac628620e6c23705b60e2451196372d4e248a091c0ab00ee01546978655077a031418582ab039a293c51e8a531c3a048a0e6c6b300ee19540fa802708e60c141a58da9012a01dc3f182e50ae60be48c481cd27310d2e18294ec861701dc6978527070a1994370830b0f760d2c3654385804e11cc27e850322890d2e03b84a3004e11cc49b834a85f307d41de867b24d60e1417c8a2f136a16ac50f4385956a271c2d58aa685f319ec1c28aeb05f22c521c2c38503ea0de44af88a3089611348c8841b04a62a744c998a523650de6c5998a50ef90c2e05587e2860f01dc293802708e61c4c88e40ab80ee015469786550a4e1b84062802708e60c2c3ed86fb060e437c221802708e60de48a88287119a234c403927f29820bb4177825301550de622180770946009c23986c305da49fc1a5c8d315f243e2183c3bd14aa0ffc2ce40ab804e11cc7a98ec3015636a2143c0770946009c2398af90a4213e48a5410587fe1fa202ac02708e6428402a97e1077a18b432c8213318e2c5490e8a8480ab1c4c0138473214200b401180770caa18b402a8249018a009c26f84730036135c0158225044e5a8419b8331052e0ffc19c83f302ea1bec14381050d8636a405483070ee636bc51882db156d0c1e02881c480ab01dc32a80c509be00b400d802b0556015411282272d420cdc14b833907e605d408286fb050f01dc29386e10946009c239914b206e3d4c8a881892b59041603b86e10946199414384fd020a5742143c0770a4e014401384e109be11cc2348ded20623d3484292792df21e843e3914c820b11cc02886e1004e138426f88cd11a6201c49b930f0f761e84c3792790122326a02ac0770a4e1b843b784a3004e11cc8608d57218642b437d84f9218e14843178631119a234c465926f24fe24dc459973b2e860bb4b05930f0e9e1e0c2108609120e499c90c87c100aa158424d40c580ee00b400d8277020a06d406282fb2f9a19540ffc225004e11cc14390eb04ee133c00d802708e60fc4aac40c5820a09dc0da862d004e11cc0ff8659018a43f217dc0272f95031617d834b142e01dc03c8027099e11dc239847506f255640628287060e0eb2143c02708e60a1c850434b85f6009c239983885f709dc013847300360a0413e82fb2cda0d2c87542fb804e11dc23984751ab242e46ad929a83ff041413b81b500ee009c239802d0036014432a90fd0fae1f74389822503fe0de421882e105f62aaa1bcc02708ee11cc23a8daf215a4a6c14390dc85f7009c3a48201059b0ecc2f195870c1107fe0828027144628b45188a190e92178c1c484210efa256c4af890d11461824143827d089106d627084cf0e0e1aaa082c105036a0bec30e80270f6a1eb403b864f04ee1384239847509ae0b3492583ab06ce54dc6fb8d5b2c6607fcc7486b9150d0bee13b807709c2133c0fec64f0d5904160da824b04ee009c2678473003608140ea81052cbe07f417d834b0fd2100422f839a8697009c23b847308ea0c1e6c4929a83fb0c1c13b81b504960754102862d004e138423b847308ea135c58782e303fa0eac36a8b170d7237dc94d913c83fb009c23981fd21e6448422f87e8860f041413b81b5049607541028077004e11cc1de82fb161e0b8c18396db03fa37c4890862105ee455c35d8a6a860f09dc10283bd05f62c3c0da824b03aa18b401384e108e6135c1d586d506962c5a17dc1b5020a07d4119838d2d2609dc10280770946009c2398259266a0b8c89d97c11561041613b8205036a11dc23983c10e6e18acc14874505f60ef4082842f2acd0bee1bc82fb060d0de613b802708e607f4ac78a8285f7))) (q (ReplayFast.packedGroup 6 0x2234533401b80ee1954013847321fa00b400d8277040a07fa015c02300ee00ac02a86530c9a2c145258af30d160bea02ac02b004601dc01384e1099e11cc26b80550c8a07545828a4b05f61a3458483ab0daa01e404782f705e9023e0158055004601dc3228a4b160a0bec346808f161101e627084d70daa009c239821721fd015601580552fc20bea02ac02b003600b41128055291e02da02ac02b003600b4112802708e6555c850402b98f209dc01180770946009c2398055081a02ac03c91491d82585c02688b51172201c4018819011a3d4404a802b206a01bc0368135018202b420391211fa20b748d0407988e601dc055840d00aa09dc0118027005a006c057811900f21ba458280c50c9a19140918104823301dc25186e3070a0be4bc78b0f15025b2c9144079811209dc011802708e6046403c81231d863a9401384e108e60bc42ee92a11d7d048eb0b97770119046613b80770946009c27084732236452c04682f1100e4a8446692c5228d02be239840d00aa008c01380af1e96031437480c12235031603b802708e600b400d8b050c9a19141ed40af88e601dc055840d00aa008c2518027005a006c06288cb1166585ca848e351c9a02bc75286e9160a19343228105844e0d0c74340c5881a13e4239807700aa128c01384e108ee00b400d847509ae2be428f852103ae1ba41bf80c50182448c08287df0daa193494d86452b11041601384730f96177488f40c5804e13842398f531e6e0bc495085dd1e9d015620680c500a901e603b84a3004e11cc27c851f119622ccb0b88771c69015602a80b708c20a9202ac2fb004e11cc87b80230156015403c80c5860602de18c99010fd101e623980770946009c2708ea52c2e2f4445b95a5119e02b47da96e3258a447a02ac4f9004601dc251802708e61ba45e88521119622cca8480ad1c99008e03c805500ee138426780b70e0e015401180c531b60e4c3f440c58046041402ac023063218b403c87b518ba0d9cb1987070c3a06d492d8658804701e4062805500461c1c08a8c5d03c25d2208ac027099e11cc26b92432ed9031603c87070422015205bc1fd036901e601182fa80ab0154015c077003600ac08a857302190156011802709c2133c239847500aa341c684903518ba1c1c35386190ab6009c2398d071a123174172405588e6008c01390fd08e611d4383805500f2156c27084cf0ebe1d8c353407993320ee202ac707099e11cc23a84d700aa1ec42ad924300ee009c239976d2ed615c4a3787e680ab1c1c1cc402380ee015432780550cf6031423b847300462c3c52698df15020e0caa2895510e201e41e0862b16221d8c56880b7035e1d644d381df13b902de5888a81077a632c1f0830322ea277203cc62d0cf601540118b0f018a2934c6f8079144e08cc540954512b6216c4a99267122217dc0fa921d07a204643d18697125e21b40918ab1016e0efcc7f41238c5a110c3ec82ed1626628cc5c871f0c6904665408b11076e632a03cc65300ed008e02a80770ca60154316802709c2133c23984d700f2008c08c84cf09ae08b41d541198daa0bd2011c0550cf601e401182f705e2023e0ea83ab0fcd008e16980550cf601e41e081f50eba18b401384e108e6135c36c802331be0c0c1478119011e283c35d90fe8233138431684d70db2009c2398ab3150629ac35d81d7227a37d493c83bf0f2e2a6a047c2332b82215442e891112be55141808a570e2e1aec31a4023805a008c316824900aa19ec03c83c103ea03145278a0d03aa28cc186838d04660eac35d8c3b08ae118c52a81d710aa0dec08c955480f3031403c82d3011e14643f482f70606293c5068a33071a08cc4ff408f80f203143b7862d004e1384239802d0046135c1bf87df0fd21dcc22f82f706061b641248a4f14a6283451991d92c7a0e3411986bb24b204644a98df31472108c90c407980aa19ec062862d004e138423b847309ae01e4315876318f2569436a87cb18f201dc251802708e612fc047911d2d32447c17285dd10ee291404a8f36811f009c23986e91d7a430c1298a2f143e169c50e407980aa01dc01384e108e6135c63c837f2b4a54dc31040558c5a015403c808f0dc2196437097e10cf60bfc15086e12fc20bfc03b802709c211cc01184d70056084c091837f2b4a54dc36a923b0f8a5b7493c96b70ed21fa42b981dd0261048ebf0867b004e137c239801b00561fa420281e3021a030c0ee817131026372047c02702462c3c57b87490bc6023c30488fb2eb5023e09180792fc2015433d81f5011e0b4c154809513ba2c442d58ae8811f01e40918b1100aa023c3d490dc824701e402a80c500ee009c23985270caa023c37d80ab024605d458a8aff145e07343a4922722360c1cbcb8218839b009c2398a2f04a63b0c17c8ebc824701dc29386fb011e195403c8055018a048c0bac7a900ee128c01384731ba64374877913d050e5bec46988cb1e8649fc49b80ad16963f02091c027162a2bfc5178749059902ae25f807680f3048c03c808f818a18b43898229149901e609180550c5a009c270847309ae05d403c913d0df61b543e590f118f22ba42ee90ee80f331e40ba81230f46015433d80c50c5a01dc25181db00f219543eb87dd0432073404796f70a42111c22288cd11a649bc93f86930d2e0bac33489311222) (q (ReplayFast.packedGroup 6 0x12a43738637214231347d346378c6201dc111463382a600dc0cc8c09281643a487f863100ee42aa318c4a909f25bd228ecbd12bea094c28e462b894a12a47264621a75a0a9494e460b85325922304c4a51e5117ce379826d1871171e311865a85ef4adc17b906c87a33e941e88f7e8b834ca4afb459d89b2138c92c86de8ae7164433c83e087a3065414b83d084bb09740f886412f1513767b384dd1c7d15c614c8c8e8a4f1c1cada451d895213e4afa823305c913a6292915689c31eec36b44df85462fba15ec569057913769d68f52892f125c7604217842e57d2116c4a5045a31aa26bd3a721bd10562fb8414899f1ba4c6944c78ad20512260d83f2131125e7e880b52241124e28c8492892b3f9c6e39156892743f46e38fae88ef3e7c6e390c488eb13e425296d888af115cb974469adc6138c9b08469129111ce3b78771093111a62ae81a329ea4954a2f44638a2654e4951445fab8a120403b88e50ff9114600b947e8877144c1f8843a889318ec65e4447a88a195a21dc5132a6e46e41f0442f89ea020c338842e88733204c244433890211fc3aa85432a9910c64b7847e885f144c0fe83e088570204a414423ab9e21f2210d24b05a1104635283e0881b144c046983b1009102e03e8a1515e219fcaf142f98cca1b8c029807f09f211b457c83c1298a2f9446688cb057228048ce88b30b0a517c17c849a8813068c1559332880f188cab240e18db6029cc2e401b80360382121c01b0485101600d8b568803006c8df43ff803650521fac01b250d0fc600d879287df006ca7243ed803650e21f1c01b23690f8600d84e887bf006c8b6402f803600ba1eec6650dc601f414494c12532201440397f32dc90f6e33286e900fa13e43bd830fa5a24a64187880487b312e49ee43d78dd2593a1ead3ef114d0f460188e72879f0a64ada43cd84da30ca1e4c05923e10ee637383b8878b54949db43c38e265fea1e0d79315f10dfe27f837e8777129427c846d07ca4aa446681fb0fd90ee615a94c4876f18b45da43b3894a13e49e3860117ba1b84954400f801e131ca4b8208875b60cc1d5d7f9286a0ec43d794ba873f152423588ed115221f42da85450cc651c21cdc27d02f90e6607e8003236d0e5e37d96e2870b19c437996e2870706a4153437fa31a526c6614379809a11b4465811906ab232c18488b30ede585a1a5c7752ec90d0e12597248633233446588cf11522004240847f00de07e4b5543178fda18b445a9616862b16fca7a430580fe13e4254846d119a232c8ce88b32c224684a2f961729ea57d415b86bf0572049412a887d13a20c12185c07f09f211b446688cb119e22a48ce88b310024684b0b84c10d7e21e2184c07f009a13e4254846d119a232c467919d116620048d0945f2c2e53d403782370852049412a8849110220fc48d86350bd221f4a85858903650c1e02684f909521204ab788a7116222ac4598803119e585ca7a94b900dd0a5614a88a4860b21242c498068607624441443018bba20c217fc04d233a22ccab596d12c2d0bf6465919d2ad608dc467880100de01b48be838b23a90bee5e88237095257d4c00838b2ab9074e0e991fa83af075c6cd421984d2086217cc125036620fc471856285eb4b142ee8c1285e313e425492a929e60f945e895f50bc61d544678233100235ec1c5959885cb4aa4b5294f2859b49dcb27812304961b84160c62d2ff50aee3708bdc850f13e4254977084b75b2495441db8a26076c0fe96ba8493037c0ed42478c3a5b1a120c24f176d08b62409611114d08a61299824844713e425483e52bea4aa4a798bd11196233c3aa85490bc622cc400860729ea5664487811f0716378210cc2250be6196210bc4f909520f9495494f317a2232c46787550bc608cc45988010c0e45e49789599120e047c4904213a92a4b12102d43711e907fe02384ff175507f62c787cb03b618ec78441dba5d61eb49d741d98afe02dc2be41d78a2e1bcc33882c1052209a4b2a41d58c3a31ca0e6c225044607c43b38742836b063c4b941af815a3cb20bac3710ad5046618a83170fd50456214811d23b904164129680818b06a42848183283102de3b19302815f447c2928fba8157634489284ab1d4d025633286e51bc5023e14f85f080f3006c1208247005d01de254981080ab05242be402d80fa2ecca8e402b8bee16d42a08c1c804f13acb904023834e44fa00dc0230056006c38387e8804700ac00d802304b600b4556802706320c6c53f83bf152d009e011802d15ce006c01387b109be11cc26b8c5d2ed61ddc9518b0b15b616f46f7402d803619ec02a402b803619ec015802d00ab1dd402a402d80561f640118b0b003619ec0168055822a3172016c02709be11cc26b8777254637bc0ee8494805700ac26784e100361f6c353802d003619ec011807708ee11d430c8645240a2c1c5848a7f152e1e241e59448805b0e4c319402bb0c6006e03b802b0c92008c583802d161200ac00d8ae700aa16ac4ed40558fb62c2c5738b090e8e01dc32a8a25071a1df44a992672c520764501401b80462c1c0168b090056006c525830500ee19545128aad15ce193c579983114fe16ac3e189da805b00ac011801b14960c1458380770caa28941c6864f0fae1f745798b0b0766257c451802d072e276a016caad0842535422782bb05b6) (ReplayFast.packedGroup 6 0x22d44668eb507c908d61aa823500ca11e428c830b275622c440186eb0a4a41647c6980320ed0c2e0328479054e1bac7fb4235809a13e4236808106164eac2a480d302fe20d49a788a7115a22c4a799385233622cc08c8827100617b4989849d0936513c3c784250ede1ad411a811f026e2204337430b854e146439a90250a4a3de480486d507060c2c474473580ca11e437543c580a60f121aac0c106a91cae37088a71c8658445ee8e7e885f0a9c72e4355815a0a9c27c8355017a10ba38fc2a71ed910be2178e5486ab02f41aa4719870a406a1aac2a706a91c5e9d58ff68ddf4eac72c46eb854e02b434646dfacb64b12351ce5f21ba30fc738469da1e230fc73d468d8d461a3434e46dd83224fca34ec67b00e239347da8cd31f2e01dc12988012bea233c37392c50d3a3f4a346c67b09f210bc3468fa30dab1b9cafa825304451a367d1867b00e2147437086d5116222ac40188cf23624b147d0868d1f391b569d58f6c885f19ec0388e41186239249d58549115653cc46786e7258a10bc72b46d197ba42ca367c8a727551b0e3b783048d470d548508e9721be313434dd0ff0de61b0a1aac4f906aa397474993ab0a920dfca7998551d421b845ee8e9c86ab014c03f84f908da0d549d58549114e29eca7981191aee5844a7d4355a01a3fec67a837f06aa18ae185828c88bf5c44a3b430b94f6117a153c0bd01820c2c15384a509521a8c25484a509ea508474b430b8c560c2c0cc869b0d9e19c437986d10daa232c96283851d391b568ce93ef28be136428981a325c63a741c18e6e8da30c2cae582a70d661ae4368828d258a439453d95c5090223943fe91b1214d1b461c2830a8d9f1a6c31582a706163a7c3598199006e1ae496286cf2266054c53d95c50a8215e4b41810e8d9f1acc35c828d07ca1b840298071033200dc5ee84632b8a12042fb88e50ffa4b5ca9980db04965b1c94f92b68d7301fc46688cb06f222a48ce88b30446571424091a12a12151c5e6469b8c560c2c34d95cb0de61ae474b86c38ce21acc35e92c505f91af603f837921411ae6a11869a8d475194760469b854e519487e463180fe0de4854462b8c6202b4a32862a8c631a6c1538071061602b435183e50dc24b143578631186210be2178e528c63054cae580ad0c621a347ce91b11f751a3633884630d191abe7f192b70f96077422c8465129217549a084e30ad2465c2cc46a3815a1a6c153830b0d661a7c379965b1c8d1a7e7de8e550a3a1b84b2d469b815a0a9c038830b0d3651947e88cd3258a1a762178fce8d370a9c18588cf100251947da8e4d1fa201dcae58f968c9f3ef472a80771f3d11f6289843b0c76515a153c0bd01820a9a17ed6e321f50a9ea3297510c9e00dc0cc946511220c2c23e8e9321be0c2c359869b00a601fc6bb8d7321ca177496282a703a2567c1bc81ad023a0bf417d469b86161becb7184e30d1325240ee92b688fb014c01b86e9298a0ab43448e9709f2148446588b32a121dbc3169577233a517c0d188cd115201fc2368c4526823a741c18be50abe39bcae1815308fa18a2344c6b30dd2096cbe484f90a42232c45995090c5a4674a2f81a300a6066401b90a11b1219dc9a090fb276e41840a980dd0c524b8ca0185532bbd193ea32864f0d111a3e72485251d491a3628986fb0f964adc83f975525151a2633d851921be14947d1464fa8ca193c32dc0ad0c55193ea32867b0a32193c329ce470a4a3a5a327c30b0d661ba412d94650c9d096e27c8521119622cca7a8bd1119e200446688a92c3257d408f825704b5193e0568fa68c8b594496246378f525d6448a45738a2615ca1e8c59107c10c2e05e864507a20c2c31b8ed68c8b03043224649818e3a7a322c0bd28ca0f4418585190c6e3b04756852506fe395231cd855178244d21e8c3d1061618ce05e8ea087a30304185946507a212942e0c0bd1d2d0f4617c80ad28ca0f442e08fb52a963e4a2e0cfa72fa63e421e8cfa315f22334937846d07821b8cb5a8e4704da0f4218bc24b16b10c2e0609465061618cc28c83170b82149487f45c18616519418b85c121d10bee02684a909f21484a6292a929e60bec46588e53081170625486e91f62170487f4317815a12a457c88cf10022334454804d033200dc23683c102a60be418b8f8124e63ed218bc46d09520f0457c88cf10022334454926f0cca1b8c02680372f92245418b92d72bea03741258f7d2cf23e0a18bcf971f0a59bc7e0430b8c66519431c80ad033200dc32180c1009a12a423691211b9237147de807f06160f9437096110ffa229cb0c92d700de571424080cf04960e2c2a385f70cb208bc18b464389521b9cabf88cb119e4674400918d00ee088c7e84639a22618ce33d86328c6f00dc0cc80ad09ea302431994211d423a4c723837f1d2d18ce01b81991812502c0568153274e18cc2fb86390c6e3e8c11690de8c7302b40cc940b006e30240a98643216e448c18386388c8712a487f8631090201dc53d8fa08c730f94afa88cf0c86200434e4633806e0664604940b015a054c319863721be054c01b81991812502c0568631213a0134254806f0496054c23686430dc219643169617116a22a496b8481019e03740fc86390fd9190e02684a909f211b41f292a929e6233c0fc85410c52043c06787ef0c73020403f8f808c6f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa9c26b901921fa42a417ac05300fe11b417a44d780ca1baa04bc097017a4e9c74f4097812e13d405e8e9e87ab4b14995904687531bac7564097813202f426b84f90e32025c2a494f2812f02f474f8f47012e005c3708141017a1c6474f867103221c5ca6186ab282617dc26c83d50901025e0a080bd03220ea404b47198dd63b021d4ce9f07521c5e04c82a70d1a0a8226bc2a70d1a39aa15dc2bb08e91306c3f8fbc85eb0c64315423581723e9a0a0c0c102820bd411a84c12442437a260c4c124424182260c4c1017a488426b46a3833a4b6226bc1f501a6020427c846d1d2e43f402694c70dd20f0446695f517a210ac3f6824f0bd2207c48d8634898302f405693a71d2e3e9cae5804d077243fa0a0c2f5046a050426080bd21be135c82690771ce21a8c0568f808d4734ac6ba808300fe0be483c8379307e4b1483a44d789ae11b40bf8d75010612dca3d8541155202b46648fbb1f7a60fc1e08fbe89af56142368d750106439c8728d79078260fc87444c1828208d426b43a9833a5eba0a0c141075202f426080ad1f2113060568faf2f92391a217ce4d2f923f421d4c141046a4e9c37580b31f4d050617a823502820ea405e842f1cde014c1dc808308da130468e8d211a46347c82d9059307e1ba4a639057298a57dcc008bd11196160c5c182ad0562095c09a869d8cce5aa2260c053077201fc04197c906f201c469e909b258a1302217d0891cea5f2482843a9828208d421793ad20c1050617a83a9274e561402983b90d3a05fcac2858900a60ee427c846d02811a76041807122261a6e8878da5307d17b68ce88b32342542415685e90c6a224c46143a985ea08d41d4958500a60ee461490ff0de60bf21d4c17f2b0a162402983b909f211b487e81418dd21484a6288cd11960ab415888ed106e10ac459935d262619a433395092aee18d44898919110e239c1d481412a010bd617a82a7046a488480843839ed601dc72042f5817a0bd41538383015a3dba1c1c383054e3974be48ffa87070bd41538383085f4e9c3754383815a3de217ac053046a0a9c23682f50bda1a6c2f682a7010613e421792c50a421ba480e8d7519fe0e0c813442f919622cca84862d233a517c0d182a7085e4d0480d442f80a60a9c21745ed80a60a9c2f683b90cde40922f6c071054e020c34e919d11964b142f690351a36412cc1f90468bdb0a9c38c85ec8d3b0a9c80c8053054e1c64217466fa75a4072217cfeb276e405a17ac053046a0a9c23682f5085e19bc34dc6e30782531415a8fec8cdf0a9c33797c9298e1ba47f4900b11962f448ce862d28be55cc0d19341200d19be03f82a7010640746ba8ffd19fe409c1bc92c5070760fc81142f5846a0a9c17a9019054e13e41c1866f0a422f44465876f233a4d0c7fe8cf9060919be15386e7274e40722f6d3a720650e0e9d3869a85eb0a9c73193a71cd50aee029808108da4f1c453919d11661faca2f91a12a1207ac0f481a705e908d611a867b09f211b415d93ab0a9222aca7988cf0dc21b8c37485ed258a030433742bb85760a9c7f542bb846a0aec0fa82a70d3a030427c846d0782096c33d85190a4a409c67e8cf91ede0bec1c186e111d2408c1cb8bdd0cc65714240842b06151a7615380bd1cb90aee33d84f908da1a7415d82a70d463fa4be9954b278e3fb445388ab0172467445988cf1ed21bbe962867c8d4713e402682a708da0f0435187ff116a2334ab6806f29ea585c962838b0466047c09d88291222237ca2d46a391524f1c7fd425b8dd2096a15dc67b09f211b415d869da756152445388ab29e6467445988cf0dc21b8c37492c50bda19bc33e846701723e3c95b8f8a8cfb517c8d095092aee10a411b8125036652bc41f466f8a3214947c0907917ba41d22f6c549010216249a7817f0cfe19f4a1642bb854e0aec2f680c71cb117b62f682a70cde02d472e466f818e39022f6c46d0782162416982a71ff60ece04084f908da4f1c23a88a7233a22cc43c945f2342542433381a7046e0bd68be88670c690aee15382f505763fa4be98fec85eb19ec28c85251ede5f4c7b542bb88da0f04153838305365f4c7fd429b9ffa409c1d99022846b030411a81f5054e13e428c846d05760134111829b0a4a40649d588a7116222ac4598803119e53d4b0b956d00de4b143b8811f026e08cc1aa8f8d02fe0bd214dc4f903ea088c026846d281605e4056829b2756152445388b1155222cc40194f52c2e55b40378771023e04dc11982f506aa3e0436a95cb1f1d0d5645388b32c2e0134458880300de08ccab684f929ea047c53d961129650bd69d588ad2386209c453919b0a9202042c480d3106a30fc9a793130b6a03f4aee878f0ea63bda14dc1f50536502c0bc82a70bda3fac27a82230dc213e423682f506a917b61538f6f0daa572c7bd4355854e403480b86d50e310aee11a82a709f214641aa85250bda41dc7fb87171f1a15241bf985529e6426c15d90988bdb16242f693ab0a92034c0bf8c3f114e22b4879919b104e470c0ce8297262603f4ae485b48bdb0a9c05e8e6a86ab0a9c27c940b02f2067405680bd0d460d5472c86ef1c861524c2a94f30e561a721aac4f906aa4eac2a48c3f114e53cc5548e4b21e258443708bdd1d710d56720838306fe39a41c28e6c846b030411a42f58b12020417a430b9026) (q (ReplayFast.packedGroup 6 0x17b440288eb29ee4f5c80080310afa15fc29b856b0a820d9409585af0b621e8c0bc87e908c24fda2f6c5830bba056c02984f90bd919e602984f9218a4f5c40285eda33a22cc46d91ab055617b2128d3ad097618140ad85dd0b06014c27c86fb137615f42bf855d0a82563480493d7100a201c12846058bba13e43bd45ed8df615f42ae84e089bf137c2cc45d182b659f22ccc0971e49121628984bb006a014c0ad946305f613443e8985d0ba2068c0e496ef0aba517c40a857f116e12142a7d6910941137e17a84df012e3ca41c8d3ad1e6109468ce934d116a23e427040f78bba160c029807f09f211b428f8645119a232c46788ed109a467445991ab28be5424abb82ad056206ac2f6876f0bd2157c38a87230f0a18d42d785b31226246c48888dd11f622044a9854f0c0a03cc07b80ef0fd6206c128820d05ae1de41c844df89be0bd2094c129005d1026029919d116646ac204945e89bf137c3748053012e13e42cc84d30cf23ca46438c8b006a50d22cccf1704fa166415591ab2902205c125927f05da110c34692b71e9d1a3637d97fb0da61f9a2ccc6fb0b323cba26fc6e9012e3c5c13e84de89c3128427085c889bf1bec2ee867b012e137a270c62d09c1196e268858f26324b72321c4f10c365f649f584888873310c74384f10c3610e454945eb8de619c4278861b2fb21224246875f0032112421d8c6f0f5a4de22e0d379152510be16e93b087af12a4029807f09f211b44b08bd12c9e232c46783790ede467408c9760875b2334467880710020234171806e85ab12a427c95f512c2593c46582d52a510eae254805300fe13e4236980304a60de43ff87fd16d64b148ce88b309ae46acadd94f5034a10ac15685e90bda18d439096e112310ea64a484e30b310bee9bc857e85eb146404b82a78132033212dc0971c61050614183d6813f1dbc03f941102321fb409b85eb24c9025e05e80c10756096c32d825b013e0eac04b8519028202b40c8940b1fa2130472a86430d3e3f9c962932b1fc5096e1d59751012e05040c8940b013e0eac153825b21ce057c02983b905ea43f212dd0351cd640941bf86b905f5027e04f83ab2ea1027e1d58141015a027c38f8fa309f21ba429088cd11524eac7d3409f815a057c27c807f00a6096c1d4809f1b524bd49d58549114e53cc37184d6813f13e402983a902be1acc04f83ad258a135c99588a72756447a1d6c8cd11524eac86f409f80a601fc27c846d0dd20ac41568521119a232c46788a9233a22cc40093ab013e5424abb8e971b0e360c09284d72a661a345f243a98a3246aca628813233a1ba445488cb27564b141d495a484b7014c153900d07720a9c808825b1cb90eae04b92ad09460eaa04bc0c1017a0eb4ba88096875b02f404b84a9075a02b472343ad812e128c8c284a9075a186c74f43ad812e128c8c285f709520eb474982a7010611b47408e6f1cba311c625827d26425614750983f1d390eb633d8097094613cc01d9185095206444f1827705423a4c2fb84a924e2311c7508c4b07590eae9108097818202f42e08141015a0eac04b82a7085e1bac7e8864f28963de2217c5190cf610bc7da8f6f2756552c45598d7119e4cac318d2c5015d10be33d97d3085d170605683ab012e0a9c27c8f971ed63e4c2a494f30dd218c47cf43ab812e02b405e83ab0d36170434e80c1274e3ef41148fe68d37025c1d580bd015a1a6c34ed3a71ca91a6e04b83ab0d36030405e80ad274e01c47de864f04a62004afa88cf0dc24b14357469b815a17069d38f9e875702f40568e47015a03047c897c91f450bee27c872b20950bd60ff93aa812f030404b429b818e3a5a0ffc8a730aa135a04bc0970282057c15382f50b8207fc14d807f0d360eac17c912327564bd426b88a685371acc03f82fb06f20a6c962932b223e37046df94fa8c67204c45a867c85f71acc03f8d4f1ffa352c85682fb27564bd437086d083ff170417a809702820644279803b0c66014c03f846d0d3607fc57c86e311962f4408c86c283ff285c03f8dcf1ba2369c1bc81ff258a50d437091350f8e06fca7387970fbd1a6e17c90b68c67170417a86b30282064401d84f3142e01fc84e837912c24b14370932b1b8650d425b87390b2e1f143f395ed03c652822e0c2f5012e014cbe483b90b8218cc855468d84ae1a72319d4c70dd22f4431688cf10021becbfe95328b83014c1dc94c704b61af217ac2f5017a3a4a1d5d01d204e1804116429ba03a0a6cc2a93c687534cac88f42f580a60ee431982f5012e05040c889e3017a00ec27984f90dd21484465919d28be068c674867b0542312ca1a859707550bd604b84f90dd2148446688a9054e0bd485093ab1ff50bd6be985c0812f025c1d482f50d1a4e9c873468d8282057c9d3805300fe0ee486d807706f21ff496284d7a33a22cc33e42f587520a9c27c82f509ae44848128549275653ccc2a835485eb0ea404b8099054e1a3432190db20960bd48ab468d89ae0ea604b83a9017a3a4c02993a707723b5a1d4c68d017a0ea2346c09700a61a341dc80bd1dad1a3604c8631854e02f434640978e2e025c9d386b300e218c496280830d351c5e04b86b30e2e1c62184c30925891ae63598a7b0d724eac1ea4719812e1acc15384f90e324484812872b8d724eac29092c506a91c6626b80968e2f) (ReplayFast.packedGroup 6 0x1c66816857f031a1c5e3d497e925211c565ec8ea085ab0b5485045338f4634ba16ac22901ee42ac37582d500e21b9c25b80b30a66310c747938f152613c430d8e5b0a82154424694f72b1a004c4068e8d24fe5c6438385f105564d6433045338dce13e423684a9009a14844b195f517a2233446588cf049e095c31788b31002565c0368189023e01f409d8829105621143f6853303061fca16ac6e705aa1c549d68f9f231a204c40394f71376402238ace451d1e46349c788132bde396a16ac2d512c63e7c0c4938f1ed51bae14183da89bb0a0c27c918d10265214403926f2a3602442d59742876f1ea4be19290875719943738097192a13e4772918d02fa0ad45ac88170bee092c49b83b70d9108a61148391812e3ca2114c22905ea03dc1c8809707561b9c8dd96f08757025c27c84dd1ece12a412980770c3612dc3fe95f511661b8499195ba87235f2418bc0972de108a617a80f70dd60bd407b80970722025c18b8eef045238a218bc4b700e2025c02983ab077212a471e8c2d152613c430d85510be21c1c13b83170cc10eae04b83ab09b91bae04b8edf09f209f4374846d00fe014c3688665236e204c8ce926f11961a4cc718e228da3025c79946bd97864de2242d26f11da1ea448a818b2f850b3627c807726ca53d207bc2cd21be03dc24282cd0d7a13e405986d08da7201440588db23861aba368ccd319a23e5c9eb88051016236c8e1869d1f9e1abe2ee8583097e056c35746bda1be428435ccbd91d2d0fc628b86710de654dc1f846058b0617743028e6302a61abe2be857f0aba15042e485af0f761e8c97446058b06177435e4439a87647ea1f8c1fd128d0b3624280f70d5e10e43028071096e1ae416686710de62a4c278861b2fb2155424680150032112421d8fbb1b86145c1f89378859b025c27c8ead095201346d082cc8d7312dc2ee85830d7219c437988a50c8609dc10246b99d5a1ae4254803f0aae054c9628629119a4b2c83b46b989f23ab481284a9060110e607b848508721abc9d68071096e056c0598ceb0d7217447f146b9896e26ec2bf97e51ef110e607b84850d5e1ae421c8bd90d8701c425b86c309e2186c2f5801509191b0e72a8c712e123b4a21cc071096e1bec21c84a9009a1b0c30d88a52aca09dc12592768d873e7c6b7970921ad1ae607b84850d5e12dc03e85dd0b061ae45ec93d704f62014405880715e2470c46686632bc61b8432189bb1cd61af6ac691c70a821e8c2bf81e325251ae62ee8071096e1bec4dd86b9087212a402683ad258910e621c8e8e8d7313e460f95e50952396a357c6af0d721af46ba84b7016633242e88fba8d7b1ae4059807d09aa26ec7b746b98d7212dc35e94c1100a202445988011bca3a4a35ec67b012e3a0c7c990b31b425c6c09146b980fa13e42ee84d509c20a2443b84a91376397a357c6af0166331427c877b0bba12dc0ad8d9d0ba202cc7d646af89f21dec26f866f0bba311c74e869b838e4adcb4594910752119422c8569232d19be04b85190199137e27c84a90281121607b809709f212147728f1b1e6e02cc71a84a900ee1ff440088b3119e56ec962862d2d163d3a242c599096e025c24280710d5e137c33786b90ce21bcc54984f10c365f642aa8551091a005400c844908763bac658869a8d73025c27c8e3d1dda3d8c2548077038e1ff445996fd2b7519be7918c851dba3c8433886f3152613c430d97d9010a145c2aa94630876006422444df896e19bc26f46afa75a02cc776466f80e212dc04b866f0ce21bcc54984f10c3615542a8848d003211242c185dd0c8623bc4008077185a32043a1469ba73a1002337c0971c7a12a4109807689bf025c7918671275a1bcc2c185dd1c5e190c25488d0890b025c17a97c90813096c0598ede85eb025c78b40f781ee137c17a8485081242b488f85131b5e35d402984f9097e1a6c89086710de619bc402919d116646ac15586db0db21f4c316863f02921a7e88c84a08cdf53dca78866f15b241ba34ec4bf0ba11a6e02984f9298220148ce91ab0cf3517c15581a307531bec1d44409a75a19e48998d75006a4eb46e597f909f226ec3e5902508122014a7b46798cf25304402919d28be068c27c805323560aac45985ed8976056c6ce85ec8cf319e4859468d83464ce233ccd751aa212ec2e8448581ee137c17a90df090a18169d690e6890b12ec2ee858300a601fc27c84d509c25304402919d23560aac24244e193763ff226ac5dd0b0613e40c494f72bca4dd4b578804890b1bec02984f91166236c270855d2f7109463388ba281ef0bd426f80f704a213e402990a127ae20148ce88b328be068c0ad84bf0afa1574250862d268243ea128c25100e200d49d684f90c0a0aac8d08813100e53dc9eb8d6f21ae4024bfc934b2ece135430784848c0b01c402984f902b612ec9d6857d0afe36742a885d121ae15ac9eb812d100a22cc2f6425189f20a0c374805304a20aac8d09481102e092c93f82ed08861a32128c4bb09f20a0c0ad8d9d00a609449eb8805233a22cca2f81a30bdb1bec2be857f0aba14dc250862d0dae195c9a087c5084e4c62128c15b0976014c37d857d0afe157429b8251265a201445984a10c5a1b5c32b87c526321f2c6b3425193763fea07bc4df05ea1acc128860501ee128c30285dd0b0616e40ad86790de6))) (q (ReplayFast.packedGroup 6 0x2dc07b80770a3242d42928f932e4e1c7205bc0f700ee02dc189816102421c743708277050a0bd486e416181ee01dc05b816107420a1486e82cd0dc2332a1d0c4a5011a202445584810c0617f4166808d100a22cc8cd84a52a7e150427c88770dc20c4c03e8d7508da0e0c72493bf0b5217742cd8e5f1d5621e40a983f10af205642ae8e108707023440488ab090217dc40288b300ce4fe4add42cdb01a31ac10095f51d2505860b082cc85eb129464787b50bee50c4b338481045a229c31c867127dd058628d80f68243179c38e805300fa129427c846d18d60f94a7983bb0bfa180c465852f01de467445991a128be542411b8121085205843b7881d0fe6246c394883d1246162c0d942cd80ee02cc7d140b781ee12944a8807708f2025c28c84c11b421c7203bc077016e0bd203bc0f7016e11dc1d086e109c2147404b8519054e01dc252930b00e2025c2db847f0a824eac1c182cd0a260fc497587cb08c63b643d687b11e12037c92442cd812e38ec77f82cd0b93054c6064383894a4c2c03880970bba4b140b688cb119e30b47148e2b1166236c4008153070516de252930b00e2025c45888ab1006233c8d892c51c520fc471d4077894a025c71f8077059a1ffc2ae88a92b8a4eac2a08f0302a615e228ec4a52616025c28c8e3d0452596c31544e188ee03dc05b84e10a3712940ad933f26e25502270c4a5261601c404b851b0a3a233445484e08a3b129404b815b097e367405992c50d3a3baa28dc0b31ddd1386b91847e874302dc1d0809701ee11dc252930b0a3a38c21c1c5170de619c427c85790706253c2ae85dd0b0617a42e487bb1e110e861d080f688ef025c05b86e72376138471843a189f212941d04241812e3b7a114c5251dd902de07b82290a3602dc23b871c816f03dc11480b70a36146427c84a5028216dc120827f04ee18343708ccb213d183627c84a5028231ac28e85f7191e3a12120c4f9094a0504038808d100e23341208e911c8a4b141f88e8c8483023440388cd1012200440288b3094a54fc3f8875509f2050412091ae8a3703dc27c84a5028209ec38e80b727ae2024400851b06261fc430185fd2a7e150443b8807119a2014459919b17b208a403e846d277e16a4962859b10f2198c0ac84f904f6593c37093d7101220045ec814100e20e0a21cc45308710e0e1c1849987e23a721c1cc310706394c0a9851303fa1f2c95b85791292583c83f84652cb105662a185412e6231d476a815315b215e473f855d09361264001805702b218d43c7933c8bd318b431f8499295630322dbc5251f3d02de11480f70b6e193c05b847789f212940a095150bce0b9416c91a1233a232c09cc5a9051902de07b82290b6e13e4252814102721b84252815b097e02dc14688cd115210c205bc4bf02b6146423c847712de056c25f8d9d00e201f425284f908da58b423f859f114e21e4459933f2a82157424d849900ae18b42f486350cae244c30680b70f02230209cc4f901ee12940a085b700fa11b46d98c6b07ca233445494f30eaa01949d585a90b4652642f28607121e23ec419895502721ac40ad84bf1679193e32780f68b6f129413d85b68c9f12942dbd7232a7d0b9625284f907ca232c8ce88b32342542415682e4845313e407b84a5028201f4373837f198658746d98c6b29e6233c13d880109c2146c1898755094a13e423682230a8616a42d18c410451146e28c85250c9d138627c80f7094a1b9c1d0d72329e508a6ae7949881ef08a407b859885ab542c69640f785aa08a407b84e107423abc25b87150a350e861d0851b9376409a1d0d0b7275a44dca608805233a02cc7df945f0346056c40591c31012209445984bb09f206242be857f0aba1504abb83a12bca54442db85890f5241e490198268743146c1d044e185aa08a435c87191d0612dc38a84e08e3308a435c82d501ee12dc1ee8d7509f21c7c2788a930c364e3c2a8872b0e6a1b8438c86610cae08f43168775295617c42be82770aba0234bbb84988e6b5744466880729ee4032395ca930a824e3c30d84f1096e35d404b84f90952313cc46937b01162034405893723861c1c33086570d4e08f431687a304ea16dc2da84650a36132498287e68e3f12dc75687151376409238ac04d095213e40c494f712c6201440486e111662004add95fd00dd1ae6114909d05aa08a49d683dd21cd173643c88b31f910b5686f82298d7208a416a87150b9a4f5c40388cd1c4609ec27c961d094620148ce918d1016470c1ee85dd00e21c7c390c15b1b3a1c84059857f2a821c1cb8985410a6e1cac2ad803115b23e140c185890b6a1e8c3f487df086a1194909472b8e0e056c6ce87238f6218643f487df086a0b42390c0b31f9d1c7e0598fd08d7308a416a85cd0d711c661b783611ad51c562e680f721fd173611482d501ee1c549eb8805233a46342e683dd275a1c5e0598fae8b9b0f7427c8bd904f6587425186e700e24f5c406927f04f63a7c278861b0e0e2a4c24686610cae15542a8801504960d843ba823d27f60bbca5584430afa4e7c3f385cd0b964f9a38ac22905aa03dc38a93ad22261ba49eb880b1012209440283a1937602cc8e18fb10976056c9d6919b233a025ca2f81a30e2e406c0c482a30afe1184901854120d6162406983a126251c5e0ad84bb0e32062487a87170afd) (q (ReplayFast.packedGroup 6 0x2b6406f8edb0e8602042c481850bc20bd43fe888f114e01bcae2848104aa080c3aa854307450de602693ab0a920c940c588af114e22b4458964b1166470c4018137026a56eca7a85b500de18b431785310ac6161c12588e111ce5dd448e895d0bee1dfc3ad416585a6025c1bc813f02ca3a8c7b3413f812e04fa1bcc09709525d7a00ac61b09e212dc2468019002a2a4c2aa8671089210ecbec43058296070ca9041238246045405b830500ed0c26289983a860b025c7518f328247048c08a80ff00ee02dc1c8804d09520aec25b806d0266367438984670fce1f1c18442bb89521ff440096112dd1048e08a8077016e025c091813f81723a8c777412381fe01dc05b809702460b4c50b80b918fa368c7724123812e02e47728eed0dc62f44afa862d04960f0a08ac0b701fe04fc08a83050245059618284a92382229c8ce88b328be19f41d9816505750c1603f804d095213e4236985509020c148ce88b302320c548d0945f2b7653d414681ad03561dbc11b85c3119a233c43e88010d7e01bc491825527210c162548bd4822b04fc07f804d095202dc03b809709f204547a78cb1060a3d9437f84b708ce629c3f389bb0f461f1477f83090ffe1ff447688b309ae53d40bf85890aba16d42a08574861312dc1698a1700da0f5c0374305812e32bc656804d095213e4182852115f258447b187fd0c360e9a08ac0ff00ee02dc1bc8309096e12a408a92c487af04cc125857f28665c9208ac07f009a12a416984f908da232c467919d1166046418a88012342517cadd959f00de119c08a8c14861312a404b8c99192a0c221d3c34300dd0de625482352c222f5218ad19d11660c54a2f423580fe12a427c846d17a22584465919d11664684a2f94f50d7e16fc2e19498827f01dc05b80b90481048e04b8f2e81ff01dc05b80d7812e031c71840b780ee02dc25280b902d102de05b80d7027e01dc1698a1701fe5da409184f900ee0b4c25483a7046a09dc1bc94f129ee0f5c9c78cf326f90f5e82c8ad920110e9e029807d08da201440388b3023256ec3b780a086f335a49be90d6846b12a4029807d00ee0b4c27c846d011a5d1c40288070dc204641d38d6d0141048e254807d00ee0b4c27c846d024609dc17c83d708ea1b84340824b08ce0c3415591a110264674403887d1196022c2cf851e81ff01dc11a84a909f20de407f827701ed0de6254807d00ee0b4c09182f90c8a1a041eb41238952014c03e846d011a048c40288070ede04640504235846a031c7478a93271e1504ac68e5a846b01f406384d51376396a09fc077016e02e47c840ff895201f427c85dd06024b14322983d119a198c099880726c6022ca78900902f24a5482c40f78bba21da06bd0a1016f01dc16980ff01ee13e425b80d7095202dc144828506f21484962851f07d21bb423384751276250412a895711461dfc2268c1681af03fc03b80d704ee0a241698353018e1924625937c81af03dc0468805233a517c0d191a11016470c07f84b700ee0b4c1a980c7046a1c2c30d8a93271e15041ee81212e1a450c9bd97d90f463a840468809104a203444a8851056e312474a8e5d031a5dcc19280d7049604fc1f543dd896e186c278848d002a19c42f582fd8bba160c321423580ee031c74f80c7011a20148ce91a105560b4c1a982fd0dfe0f7411a8e9c87bb01f426a89bb1cb90bf61ee8ea08537534436c40ff81ee01dc16984f901fe12a405b828505361c2c1bc85210a3e4b141f4843318520bf223ad367235a060c26b87fc8867332c89e43e9895201f427c846d279e201c045859f10fa1adc35a91a124aa56ea1bcc4a900a601f427c846d11960de445981192e8a0c1214dc07705a612a405b80972ab103fe14d807681ef01dc07b80ff017212dc1f4843329823eba219c04d095213e440288091166200444143e9895213e4385938f074e53dc7b643a7809a201440488b3100256ec037862d2fc503fe07f8076846b118c83641619d3e102c74e41219d3a563472e40ff8172510207bc23500ed035e192818701fd02de029807d09f211b4046964f2e9a49dc402961104aa09348ce88b302324684a2f9509085204743b7961480ef025c07b8077016e3c641d38ee1012e04840b0851b1c661b8427c805300fe19ec6488c8d094a11b4b2d816d258a3cf41aa83852b8a12049d58f410a8e150c2d4859b0bfa0c2c77a961110fa20dc56c87fd0cda3c1c0379619123a035c12a83bb905604ea0b0c09709f212941f294f302c2232c2a08e33116612fc0ad95770aba15da1d3c0f700ee02dc04b8f19016638cc0b086e1012e129427c80b31c6601340908c91191a35d4665965b21ba05b49628f3d07e214547a082cd1dea2b64783985f0102162417a87fd111e229c03795c50902095410185470a86169c2fe83a384020e861f583e9074e0e8c9dc42f588da1732166d3ab187e229c78388b32daa54120b0c09709f212941f294f3119615042a488b31dea1724a7a4121894a025c28c8f3f0a4a11d48e08ee10dc2133cc2a8bdd1e7902de03b80f7016e048433d82cd1f26179c0b0818d0dc2332c86e42cd824219ec03b80b71a96353c07b8d75094a13e49df8ffd01663a0c9b692c521660fc456c90b7209a53c4a0e88090cda22ac2194161894a4efc7fe84f91b660bc4a7981831d061504b26904c8243) (ReplayFast.packedGroup 6 0x42221bcc2e506f243fa1c8c18d0312060c878980f20510e16251826d0de65eb2194c27f21d50b9628c83850a4a0b941948fbc85cb0154252807703ea0e8438e82e505b2468440988a9090217dc1c843a18a320e14292807700e2125467582d48723015438e84a500ee09b40fa82e50dc20b648d08815116e5e321c2c0770c3a09b4c2743798be601da1aac61d0ae10c264028807061205b488f40ef80aa129403e807709f211b4a9e94f327b2233407794a4865301542f384a500ee4fc49df8317831a41dc81290dd05ff053cb3741dbb0aa1202091d06f2cde437204fc2990245015604f81db00aa025c7518f2e85e31574a82409f812e027c18b8ede813f01540ed870305e212a40b6807f009a01dc0fa809708da4b14a8588cb119e198c8ce88b305fe20049f791a128be4edca8487c50f9a136411b81a3035606b478292152672033c04f8ef2862f02e40ed430b88ce5c5c18642f98bba5d8a0edc519012e076c04c82f100ca0332178c05500ee025c6438e3119160b56019826d02b612fc03d824780b608a625f815b267e1744a6f857c83b7025c76f81db0cf6025c28c85251e52076c16a80550b321ba403b84b70c4657d4125956483b70b54254805500ee19dc04b8071045231f47768cbb0de63b94b2d92c503b63baa114c2d50952015403b80970a320bc4114805500ee145c8f384a9012e091c17c92c500e20fc479742f980aa1bcc338953700e212a403b8677012e13e446588b32b7653d4316855d1e1248eca55965b1df215e43e292fc848f015403884a9048e4b1417c422984523d4217cc055009a12a403b809709f2187417c93ab114e22c445988032b7614fc03742f987e23d3a123c04d095201dc04b84f9119a232c46788a9116620049d595bb00de3d44316824b048d0756b4a81d485e301c433b80411976188c25b8bc5091a32ccbb3854126f21344780825b1ec62aa40bc817f03163c4c87983b12cc90b5604b840884b71f449bf42418aae5c0211ac4152e1508b62a385431c15080e2cb93cc81b315042bb40d78b125c1202ac0971e66035c02a80b901b219943718097018e08b41018af904b6233446588cf1152200411a82d515f22334454809708da0be41e08ee51db64eac18b423580ee025c23682350b1a3b9476d96192b8a4eac099854124023b62116c0c700ee09a404b824100ee188c25b86e3045a096a16ac09705f23baa12dc09705f238a2120c4a91c6108b6b488bd080ab035c02a42038a320ca202ac20300ee025c27c851908da08b425184a9094a01542678665048247a47728f3704da01fc8c6815b07560b54409845122763d3c21595c71e15090611684a90946096c03b862304da616c2738041091e123426884cd012e056c2a8928f196e016c980857d0ad6583cb79931080ab025c03b84f900e232cc79f8eed1ea238f43738053231a188c13692dd02b620548ce84cd09a24a3c45b88cb00ba578c7b18bb52c1e4cc402a422d812e080c116824105f23b82120caf91196467404b918d1dbd08b604b8eed00a63cfc1dc8eec8407025c10184a92de1080e04b85190a4a3ca405980770c46010406c8af9119622cc3328097099e13e42368e3129ea157411683c11e0e06ec25b848d0406133408d8f3c845b036457c88cb116613e404b80771c6253d42ae8623008208b428a81c7023508b604b807701b238c40268af9119e200411693e3124d08b604b80d9099e11b403b8e3117a218b43118041096e2f1424684d109a65b0457c88cd24de199426783c12d6a080c6588f1121e24de40dd821983260ec40b942038bba2af416a411b896e604c24640d9812e3cc206bc6d100ee080c33d81f509f211b41aa80d70952013412082d3043201fc15d83912c320bc4037838b2c22229c46595c5090255d43aa830b045e1fb429780ed023604ec414882f01b22434303866b08550866120870b00ee09a4148820301ae12a41aa861d012e13e477282192eea00f43168ed9045a56ea120c20301ae0134254809706aa19ec1bc80971dca1b5477040d786aa035c04b8609012e0904029837987723c921aaccbb00ed0c5e56c8ed8860f005cabc4203812e080c799422daa1a22d2101c317045a080a166c67507a1085e33996c0840701dc05c861d009a12a433d81f5012e13e42368203042e1b843738c8d19223cf428a8ccb21ba0b3477a8ad91e0e02042c482f50ffa229c03795c50902092c2a385430cb2573c316887d116a56ea116c3170cf6080c254822d0dc21b7a116c07703ea088a101c07719760e42100c4f125b905b627c8813116a2334c29416589e20f8a09fd0f11ee22b647c141238dea56ca08ad7bd092d03fe7de80b31d5902de531945e80ef025c03b80b71e2d01de07f80b700ee04540918165045a04fc385867b0b72013425482d3012e0e1466598a72cb632d465c8f4902da1e8c1f2830706aa17f430195c52756150c2d488e51e061ff44478ad900de3c5412a820104060e82116c1650b720de4026822d09520aec03781f9049a09542fb84a9009a0aec037824b2c3201fc385867b012e13e4236965b2eea0f9431683552b76571445a88b90fda2064c25811b01da468409d82b91052322490c437982ca1c2c2dc804d09520b4c50b809709f202e463e8c7718f6119c3f38ccb314e596c3e38ee30f461ec41f283791db2)))) (q (q (ReplayFast.packedGroup 6 0x46ba0acc123012e015405a8151831a3a52091c055094a02d427c8519281e36cc37081230cf6050434583830d1d048e038812300aa022c40388cd051a13e42528805116611cca07962d0eaa02d403e807703ea146423680ef0a864b142cd887902b20c4c0a88e491d560fc4ae78eae82b3149472a415180aa36cc37384a5281e01f423684f901162014b168807119a0a342cd88790bca4b1407780711166466c3aa80b500ee0c4c0ac8677093230c41248e528247015425284f90a32048c33d814104b9048e03880550116201c4668db3094a58b405a93bf01de4b147358e5f186e390473486e7038e1454b9880f783fa252204bc0b500aa01dc04b80f705ca06240bc8183060200f4448815109be054c09143019cc6137c80e42e580aa025c07b867b0a320c0417284a909be022c4b188072b4a2334b83863085cb02d402a807708da3a9462a86e9050602444028807119a0544af1969f05c90c0607b80970cf6015427c8519074212a426f8963203a56941809707015d0e8605a805500fa3a94731828309aa0f6c172cebf2e0e3b0a07bc0970cf602d402a84f90a32129429281410d1e4efc07783c31edd025e17283a702f601c405a805500ee025c27c818302a212a41e483a122a65f1c07b43c9882e01da0a8c03d1c9a316473a808503764f3406e966f09b20ebc0a181510487090c8fd43a785ca0e9c1e1c055094a05e405a807709f2060c1bf82771a0a22c44019171078339bc1d4c1532cdd0e9e17284a500aa14649df83a70a4a3de21d3c07700aa129427c837f04ee0f020e8c04d00aa12940e8876f27750dfea9f85a910ed0b96172805506fe12a40458963100e1b8446692c51996146426091531fa21b9cb8384e886ff02d403b83551d810b9602a8077094a58b42a09703094a02d402a8077277e03bc17282991cd50b9602a84a5281e17dc05a93bf01de323c73540ef89f2129402a808b100a22cc2398807119a20244558801281e58b403e804d29462f5a05ac0c700ee03bcbbf837f00ee09b417280ef016a01540a783a702f20ea438e8123831a060c09143a984ee0a2cb7390dc874f0b9402a837f0bce437a1bfc37f00ee0b940778055029e02cc0c681831f650dfe03b80ef2efe0b9402a8519016662b41e18fb485cb03bc05a867b00ee00cc04b826d029e0b941bf814f097e367405a805509ba1ba4141980d00ee361416a90fe85cb025c05a867b00ee09b401980ef029e0b941bfc4bb00f6188c98094c9196d0b960598055016a1ba4141980d1f4d099e19b819b2a5d03be02a8267031201dc13680ef0976188cc2d82e51aea099c02a8183031a3fb486e830984da056c1988451075d0b961338055031203bc172807700aa02d426e862304da12ecab2901a85cb01dc077826700aa188c96e84d104da12ec0bc80b302b64a3c2288cb7030606349808f692a323dc2133c0ef00ee188c25d826d00aa13e40ad928f260209dc0488805116609b40ad928f0afa01140ff42358506024440591c3101a279c11a83b683ff15742a7407980f21902077c0ef04ce05ee02a8189202103be172805304ce02d403b803300aa129438e826d061205ec07786e30d1607fc240430989f2129405a805502824032172c2e504ce015405981891ee50b9613380b50cf6015427c8519094a14940a081891edd099e05a805509f2099c04c80530bce0b9480e808b283220140d1919d23420aac02a807d09aa447c1d48da885cb02d402a826709ba179c87f8267016a01541418091100a4674a2f81a323420aac17284a300ee056c947805b0afa15fc1d494de85cb01542f384f90a320894ad6808b0dc20c24ad24267816a015403e8267094612940598cd31ee63ed466884d505060f6c7e785d11fa5099e05a867b00aa13e428c822504ba02cc7da425d8a4a58b42a48f6e844b1ba4141922881ff5dfc03b40b581fe01dc13396ad00aa089407f80b5074d03fe03b825d0c465d9c112805501fe0b940c4901881ff01dc12e862304da12ec112806500aa13e481294f7100a22cc5da862d02b603fc997857c85cb0b9402a837f0747505c8c6437f844a1c5a18bc1891ef1097611290fd00ee0894172805504ba0c5c11282e506fe124a12ec0550a3236cc2f386e70981089603b825d0522099c69c822484bb0e8c11282e500aa01dc136861d0c160f44252825d094a437c252805500ee43ac13f83c901225f5c7d343d180ee01541e8825d00ee1874136860b00aa0c4c1eb83dd831a43721ebc05500fa01dc0fa84f908da1b9c661961d29e631ac466827f0a8e168c2a18d7f08450f4603b861d04da182c02a84f907a2437c373832924510f4603b861d04da0154bc28db284bb060c0c6906105fe43aa112c07707b2089402a818900ee1874808807704da01540598f6d0e3a09dc980980a844b0b9435983d100ee0a4413380330c3a1c2c12e822487a301dc1ec805507a2022c402880b100e470c466919d21be0b9403880550dce4634abf95e309461c821e8c055094a0f0eb91962c8783187464742e5818e0b921d3d7bd21f90b9617283a3074e444a18bc18903060c5a1d9c62304da4b7c31043b185560ea21d5c26d2cd50e9e172807704da12ec20343a387b201da1bcc18d21e90cc61368033097e056c947952300ba116c198950685cb0b941bc90fc874306240c1903515b2) (q (ReplayFast.packedGroup 6 0x2d425480ff0272048c96294f129ee025c03b811b270e0f547fb411b80aa02d425484f90272048c046852102f61b84234902281ff046c07f809682430544879411b816a12a427c8055009a025c03b862302360624a7b8963100a20243708196823701dc04b811b0c46015405a804d095213e409086e102c2022c4028809032f22cc40097f12b75058603b8097016a12a402a804d030632ec8128ff7075a0f52090c09700aa02d425484f92c9e09dc4529018823702d402a809700ee0b4c9c3815901720c5a05ac09700ee5dfc0cb816100a601dc05a80970236128c020805509f2188c134848d0bb2074426684d10a8220148ce88b328be07fc0d185d30241074e1348660832f065c04b80772efe025c08d84a300ee188c2ec85410082123426881d3100a05848ce945f0346015405a89490241058603b80970c465cfc0b08197816a065c02a8ea10dd63a4a0b0c077012e5dfc0b041dba38a0eda0b0c07700aa02d40ed88cd012e046c25193dd03a620147238c47189639740c48677178a4de40b0859104b5076e40381d0832f02d403b80970236128c9ee8e9e82db189c4b8411b84b2046a0a8c1530481046e05a81511d26046c02980b507723a820a8c11b00ee025c02080b502da0544a9e86e10dd2313c1a992c51d565fe4b71415182da046c03b8097016a015427c88cd1196201c8ce91a128be068c0ed81511d260aac1128c470306065c73741db919a201c0e9c0b500aa0746a7b8e5c82db025c03b977f00ee015405a809703b602bc0e9953d0dc2046c0e8932d081a201c0b68cbb1da5074604b80b503a201da0edc1db03a7046c05a8055119a232c403919d11664684a2f95090556068c31681d3015e088c996826504ba4ce42ce81b483a7025c05a807703a6188c74f82992705074e04b80b509e23a7a0cbc1972ac24f5426885392ab6074a12cc259012d046e04b811b04b35afc03b4203a79a080c26894290a72074e30b8ae2823701dc04b8041016a074c40388cd2a7a096457c86e91d5e392431191e70a2e0d4c62792c51d56071c08d886f256d09660e98807119a025c05a92c504b23ab4abf86c31dad096603b8cbb012d076ea9e86e1012e02d403b92c503b63ab4769957f08c24adc76b41db8532189cad941d183a239aa0e9c0b500aa13e40e981db02a3054412c425d831a398212cc22523ee02420edc1d3016a015403b825904ba4cb40ed8183078109960c18e6e84bb02d402a82831d2509660e980b500aa13e41128e9284470244057c0af1d25074e05a8e9f012e02d402a81d300ed076e05a8e5c83a753dc0e8c62709e22b8c72e417b85c60b648d68811234104e602a804d095201f403b81f509f211b44028809100e46744598119100223348d0847300de148416e80a082470154046804d095201f403b81f509f211b446588cf233a22cc08c880108e64c5208ac22b0cb902be13f8e94812f0454254809700aa01dc07781790306048c09c828f015e45c43fe88010576467445988cf0ddd04e604b8099016a19ba057c097022a03bc057817a8247015404b811501de06240c680af095213e402983911bae374c2ee92c52b3e232cc2888ce81df12a402a808b12c605642179366815f12a427c805500a601f423685e727e20dfc057919d116604648d0847301de0a1c8f781db09ad03be03b81f503a2088c16c80ee822b025c05a8e9700aa12942f3818d277e02d472e83c31d2902be25288a7119604e423f409780aa048c057809705a601dc0ac818d0306062408a8fc11f0a0ea47b9415980aa0134254807d00ee07d427c808b12c6201440488071166200446694f52b7601bc03692c504660e2c08f825910aa244446f85630e4a161417a8634824702bc05a8e96815f025c02a8cc705a601f423680af009a03bc14681d130962352077c05509f203bc03b81f50446129403e859f0b52177423f88a7116222cc17a880329ea56ec8d79619023e08cca5940af812e02bc08a8055031a12949df80b51c820f0c72541158172025a057c055198e0b4c50b80af01720452057c05500fa11b427c808b100a1294b168807119a0a342cd88790cc64b1445984731b661b84a0785f70a861d549df80b500ee0c4c14894b1015e02e47208c311cae394c13292a1057a4d82057c07703ea573a04bc12300aa025c0578ef1016a01dc27c8519031206340c18eb121ba3f046ea902930da41ec1c8804d09be00f410193cd0bba4b14879859510ee0eb430e815304ee57d4314824b039902be091805509f214640ac84a90116258c402880711662334add862d03a619ec11295a5081602bcb458fb483a701540ac84a909f2022c40388cd009a2024400806f0496201445995bb0c5a258c370812300fa4b1412e81d31fa2454cb45915684bb12a427c88b329ea157437382f51f6a447c2c0927c83a761d403b41598246025c05a80550a3239347528eb104fe024440688051016201c93f88db2386233432980b509f20154752827f18aa01dc383815909465eb4125826b04be074c3738ec307e2181475f41d384fe316462a95e305d60bbc75f82ab08861f9c28a87cf03a5056662a92c52afe3afc1f88ec28247025c02a84f9094a048c0ac814107b905660ac8123012e015412e818d21e5097602a8313094a015403b81f509f206341bf822303a2437417185a92702) (ReplayFast.packedGroup 6 0x15487c80551b2a015474d81530de619c428b80e700aa040436c862d023e09fc87781d52149047e253804d011a54fc03388051012150c12b811e8203129c02686f30ce2145ca9b80550cf61acc16182c5214a187406a90ef031a09fc045962d281e019c40288090a82151c125824f1166200422f96df25b645e40808335093e0dec0e2972c823f22cc400849d093e5664280811f2f2a04ea06ac29904ce00a469f40a7a71e015487c8055278a3a6a02dcad920e5016602a90e3014e016402b805502ae035400f805b024609fc87782672149048e379805502460234402919d23420aac6ca834b0451048e02a8cdd19c208a206ac05701aa029e02b805927ae20148ce81f5014d02d606e818f27ed029e379867100aa3eac6cc8d9500a6517c0d182471b2a36647d580312d1e098c0539109018a419499c80ff09b2511405a40a781be144c25f815704c602d431d857f0afa15642b48743168a16440e4894480b3015c053805901ab01548f890a4814f015c13d8031010a01641fa86f30ce2145ca9b8157097e5a3c0aa8263014e1b64a3e80a90c761104b2c857b0ab2154cb5840a780b212fc0aa8031010a0fd437986710a2e54dc053943b01aa05140f3840481ab07d4018808500b21bcc33885172a6e12fcb478155049646542fb80d50db251f40549445088204a206ac05902aa00c404283f52876036c223802e80af015c06a80551b2a065c379805521f20054091419780ae065c06a81af29ee20140c4880b23861bcc12d80550ce243e488497d91526160c18e425ba33a468415588b300a6141433885130db218b417884a08377015487140d5832e01540d793bf094e3a6c02b8197035e53dc402919d23420aac06a82510245035602a8057032e06bca7b88051b2a202c8e18809104a141402981892832068c9df84a3101e1524b22831300fa19ec359846d04ba17f430192b301aa06ec6cb91090b06096c5c1425d837611b46cb91090b0609745c141bb8de65c7c101405780aa438c0cb81af29ee202c8e181890de619c402a8057051e06ec7e68f892fb21624084c7a3021106ee0cb94f71016470c0c480550a2e02143798671037643e2147c057032e06bca7b880b23860624379867100aa0a3c7e682bb89e25f641ff87a31fba160c084428f832e021c28b94f71016470c0c486f30ce206ec146c05521f106eebec93e70f461604084d7b70b69015e02b8197035e53dc40591c310122094402919b03121bcc02a93bf0a92129c72881091cf2162406993130b6a03f41e58ccb21dd04260cb96450bee4efcb438109094e128c2a4831329ee202c8e1880f100a062403e86f300aa06ec0fa932b1d9a160c2da87a30fd255942328657044708f413a41bb8a2e319c2a48e8b0376088c766858315e2097629a8bbd0b69088e3798593128a221411597ac80af01549d690f900ca065c0d794f710122094402805506264efcb228385214a09ec11180b30a92466c0c4807d08da337c7c4858901a6497498992b301fa03ec08e842500ae0c8c1ae425b91ae16d2111d6450bee4efc251854929ee202c8e1818901121bcc02a80b319ba33841018fdd0b0616d43d186a919960a7a101c3ff037e088a0e8cb451865065e0cb825b04ba06bc0e886b300aa080c6dd8db929f63aa2101d5cb04050a1e0ce90ee8407015414382031d350a1e02a90a484bb1bcc33880551e76329c77e8e3904ba3c3cac28f5d0a2603bc00a8f4c81df129c077425d80aa38e477e8ca71956057c12e8f4d09e2186c25b8a93091a00642248c8126f1097628286f30ce21acc02a85490406129c78f93ab01de187445384cd0d4e135c18a87a328a5096e05e81fe84b30154832424180aa4422111c5130de61344c2e89450ba622143e88565084107fe02a8f2c83a3015411141af80aa40520cbc19700aa07440ff81af015a3ee47cd8e51274e080c7e64223a74e43e20d7c055035e3ba2101c4a7289646c20ffc0551eee02b477e41d180aa02cc05e8ee8832f0154ae58ee900aa06ba0bdd4f120c905b68ce93ef28be136434641618332502a09cc1831fe9048e02a901520ca561488441218e721cb42ad411b881e5caa07fc08701ba00ba077d3ef0d9d02d6bf786d8812f09e4852407793aa120202ac055016a12a404b807d00ee13e423680ff023604e4077808d024653dca78818d0a42147c96283e902f6167c090868103a1048609095eb02b345ac56c909a8243412c813816d2059046e07f80b50952015404b807d00ee11b409084df02b205e40c1818d02360584ba583791f4a417cb3d85812799058602a80b509be4374b6981608237015405a812109be05640c4811a824307fc02a8197031a025c03b95eb024107fe03b809700aa065c0c48cbb2031065e05a84a909f20154026809700ee022c4b1880510121b8445988012b7601bc316824b0b8d03fe05a84a909f2015403e846d0d6603fc26f81590306065c09c808d0246148428f92c50d02167c0e8c87d0c65065e02a80b501fe137c0ac818d0306062404b835300ee046c0cb807701fe02d402a84df02b2062408d8151012d065e7d28d810406417a0b0c055016a12a403b84f90a42593c46782772f35046e80680b91ed903fe05a84a909f2015404b807701fe04e4077808d02460634290817b023605849c3812082c3054486e411b80aa))) (q (ReplayFast.packedGroup 6 0x6425594752b8a4efcc0192c524ee4cec2fb85411eea33647eb80050266081c19095950892092200cc057021a059433d80710ce207e400c8fcb05763f5a00cd3d71016470c4048801100a467433d807109fe600c96a92af0946068c15586f306960064128914680331bcc33894252fb20054549903b0f460064847854103120d6a0fcd3d7100e2334af186e1258a128c0d7c80b23860bf487b4165a7ae201c4668805233a09ec33d807118c2393c37a816503f206bc763851304a207f41558247129106be2ee8583258a613425181af1cc907e60c68ccb1d6506be2c185dd2a1e15049af41658dea4f5c40388cd1016470c3388ebb05864b1425182fc81ef19ec0388ee7194638dc27f825302ca3c340d78f4b095609345b58f570346144c07b41af82ca3c34379867b00e219c400a81af1ead05960fc81651e9506beab981631026128c47682fc82cb19c437997d909e213fc651867b00e20ffc7ab816309460bf4475944d0031058e10998028157043402b8f2b02ca06bc12a831302c63a9c7db8db5015641c49df95a729e1058e0b48ea302c5095608680571e5605940d7867b00e20af402b867b00e219c437c82c304aa53c40c185891016470c08482c5002a3f2a162d4f1100a467427f92af05560942084d14702125f62161c67b00e23b1c00a8eba857b446c89382bb8de6005212ad083002a423a0d7c057035e13ec2ee82550956560c0b48877119e4dac7db41af80ae06bc25182bb1f6e41c4a9a80c48577160c2ee86710df20aeca788183100a202c8bd91c30c863f2a15dd08326c65f64a1282770f46471c7f942559cee56ac72741af8bba13ec9628877119a09dc40394f1114a420a0b2c05702ca09540d7912701564efc56c901e84ab0c4c0af8057035e3a9c7db8db5035906be0b480572ced059602b867104aa06bc88d8165224d06be02b81af21ed0a4e125806a835f19ec03884f107fe381c0d7425580ae19c427d8293223617742c186f304a90a4e02b90f70b06177437c84fb0ce2095612a8877011a128c40591c30c85095613b88a4849b06a42ee949c83f3328464e815f035a4cac7ab41ad895611ac023807f0bba4b14a4e88cd119e0c640d581ad11522004ae284812a66150c12a824d03f2524a086c0b302190a3e001941881ff00c407f428d80ae3caa131c2791e8909762fb8ccc84b74efc809410d817a043212cc56b18fd091e0d195508423357c7ca827f1f250436086820380ae44020a2c29f0d51043602b90a300ae4eb406386f319960432095c10f257e092c228400b864a061c005410d9e56080c6af808d021a336433d80710d3a079c3698fd6821b357c27f808d1016470c4048825101a21440ad84bf0cf601c4379933f0afa15046ce926304521a742fb8365025630cc9fa824b028a1b4c87892b1211e05ec2c4903b0b6a00c43d182110219051637984bf02b615f433d80711b3a08a499f8537028a156c3d887e92a8e09060f095ec84073f2c860911b09fe4f5c402880b11b6470c6f4867b00e21a74357914683ff449cac6901e83e709ec87041e789f613fc7eb4143807a0cdc0cd81432a59075646688ed05f106f60e184c6820b0c94a749193020a20220dcc6f50f6a33da0c0c185127d05ee2a483250017002c07e41178a6e156a02cc85311e9015e02c80c100ad016602b805500b205ec08b81d71dd1045e338805900ae0a4430e979904d21be402a938702f63d340638e39094e0c2c08b417b80ae01649c3805503ae05ec2f9818082f7015402b8059270e1be430e826921f2026497b816880b307fc02c80570526229402a90f900ae02e4063805502f5016602c81fe835f19c437c97d90c3612dc00c81b9037a5de20c0cfcd08ba394202cc18100b2015487780570df219c405c8f9b031a52a440591c305763f340b484a725fd060602c805521de06041ac818d012219c402b86f92fb20b4c50b8805233a517c8d081a305560d2c00cc61b09e22a4c25b848d002e0064224875f26f21e5cb9c418180ae015487c80c7013205eeb3f816880b30154832805900ae015437c8671017205ec7968057017201548778181035d05ee02a8f2d00aa43bc1ac817b00aa3eaa0bdc18100aa350c0bd880b2386075430d97d9007e0c7424841d58302047c04c8055229a05a4063816280b3340c02c805500ae02e479681af86b202444028fab1166467402b86f90ce2144ca9b82d3142e141402993ef2342128c15586d928fa18b431f87d302ab12842ae885680b3015c05c8058823f45ec9d0405980aa3eac02a8f2d00aa0d6408f405780ae572c02c4123830a3c3a02bc05521c619c402c84f500ae020c28983e10de619c4289953700aa36540fe405780ae01640aa86f3271e01540cf8037015a06640d78fab024609020d7c15301ba02d4086836506c60e5403180ff03e6511432c412380aa43bc12c8185214a45ec3fe812321f1065e0a3851302a6066c0e3811103ca0ccc21c4157817a3cea0aac0bd00b301640ff4145897e1bcc1018ccb01ba055c018818f0c52154c25f81298d8a4fda091d1b11d35047e8849065280e4052053d055276e434202cc05900aa029c87141019a2e344c3a140a780aa3a6c02b80a702021acc9c78153051a015485284a700aa19ec30e80d51f5643bc0c6827f27fe4d9cb1696bd26d1040602b80a7271e) (q (ReplayFast.packedGroup 6 0x6249a4434b8aae15442a0824b0dca17dc30786470696183c25d92d1101a49fc2be83731b3a109c0ec43738f8a1f9c36b835d888625e21a5d0d51c42387c822832303120414877426b875609aa177c07d1f363f841a593d684d702cc119815b09764cfc2be85570aa215040ad8339006a12ec3bb856b06ca0db41b8812d2a46092c1358f551dd23bf428080532b0a01cca408f0f1ec20aac90185ed21de121445a426ba5a22034405927f23860bbc221924102f209ac567435b8b0601f4b72880526590d663e487e68697141c9f442558052095219cc27d05063c7a199d70b076e17dc5dd432b8f5243c211ac6e9031a08d2191c46106450c8602a8f571c06381c7008e051fae451c141808d101a2014404927f126e4674455804f06410c8e94d87e8863b234c18e88ca805b01547018f571c0e451c141846b0a4a02340f3877b101a201440489e7115600b4190c31922c20b54865423384664422167c6e904fa0b3a18ed2cf24fe24dc185423380aa440a027c2830dca199415a850b014647348db916f231a5154b0586c90466576c027842d27210c66b9194608587203440589e723864c7a135c7a30fd1085640c8268841f053c13342078ce619d42e041fda19e3d6c67d912a83af06240bf8f14838b12ac95441c180aa3a620ddc05521ed059602a911a82630014886411789ca0232071c07d233a21e435b92ae81c315fc08b97b881b7081c7ae409383764382025c04b23c6021c1f04057899a5eea002c67b0ce2001402b86f30cee0b0c04980850a2e027c3e580db0f62038421d40dba5d6027a054c56524f9027e33d80570586027c3d686f30ce2024c28b9537000a19dc3d8874302625e1c8f3846501c64a2a04fc6710de6001430e95472b6a19ec02b82c30126075cae5809f04ba145c098978708860214a9b91e708ca4a2c0e2805f03c2078c05495ed05564ba4b8b824b041e0854190840501b615e4681854103fe0ba4435880701223caa098c67b00ae0b0c18c87b10de619c404985172a6e001433b87ad0e86187404f8165129e075c8f395cb063a04c43528401295607f2098c25d23ce0704135822b01c7071402f80e3295604c20e0d1e70a2e4f7c980971701524e6c0e0931d28da2da45b08b5b16be2d9c5b2841b05be48b2190c0850456017c1ef431d8de61f9a18cc6f30fd10c5e2c8865a862b13f4b0e42f181020bc212ac01704a9091e3128246835b1dcc0d6430d8e0e332a0a6c14d2e25079e27c81e6842f185410b430b8dca2d2a180d22525c10be603f8cee85eb1dc48d442f188d64d3a162c76f2b850a461c392bc84d301fc3a0416387165902049c0050c3a1bcc1e68093000a572c0664093858a001430e82912f32058c00280930c3a1bcc13496570522366c91c803d1fde5ca4ba086770cf6015c16187ad0e864b1c2a985670af10b1e1bb82c6858b00142f982c485cb079c8ac85091fa9052613680330292548a162c0052b960b1406642c786e60b1c1a54295852a060c0c48ff2858b001414886f304d20c3430e9736857f0afc0c681851e190b0e0388dfa857f3d140c1907c857b1164232815b2a4504c62b3813085770c1ca9742959df605fc786428da68e407a0ffd12503fe3ce212ed0ed21c209fc79542558a7a0946202856a84935e1c0dc424786721edc3b442138b1e50aa103cf0f1dfa549c77442038a6e4d5a0cbc19721dd07f629d85390af107e60fc8b7316aa0b6c5b841f983f20b7c16e8b5283f32d341738b6e83e7156408841d5805257620dcd07f058e1b6a091c12321dd06be220843d0db506b63af91f2832f06340c58efc8247063409141638df20afc3e6947c809301245f38bfd18020f1c607404988862ffc5f3400584060014024404b8f3e4bb2002c04b000a19ec038816309ea19c4041851307c2163c2b981b882c7065c0f986f3000a015c33881630c365034bec92b509461e8c2a0910303aa4b120b1c0571f52440c0d681af02c506b66da8db1035a446a0f9c00500ae065c14a8fa921ee440c6c58d8f035b09340d641b98de654dc92598690f6211f20d7c4ab21ed065e056800482cb4964b1292ec821b00dc0cc899e821306444f140ab806e06544cf4005800a080a025c057021a3a62002c0050093015c851401988ce079200ac18522f5001614680190cf601c408680570172059400a831309564efc0f980ab0212094c9eb827b0fe24cec93b880d2a7e180c2fe80050092214444a85430b52169c1038381299e20a441588710656012c1f88e048097012c3fd8445074a0f9a084c3f1224d02ae02b810d051a006405c8165002a12ac0f980ab04a64f5c13d9277101a011493f81092e320aac98482e88213015c88140ab8de6015c89384ab277e407c28b86712a6e19ec0388ad920e253c40c18ba51016201ca0785412386233412e8197053d005600c828d0172145c042867b00e2015c33880ab035e4f5c40591c30de606e49f38581002a04249c78189207506e61f89146835f145c04286711b6e446c89393e703720a7c7e340ab851a006405c8517010a015c33885dd0de607cc25180ab035e4f5a055d11b01564e3c0c4901e83e7177427d81f310ed059602b8e9881ef128c9d1971881574f9cbec8581145500660868057015603dc9eb8807119a20244558801101a214413d867b00e2043402b816504a6) (ReplayFast.packedGroup 6 0x1f2c0d7c1af09c625240ee92c8835f06e412481af24810cee0e1846325164b22114d015013e118c0de833b1aea08a219dc09f01be118c289815b01661f2c19d8461033649043ab81f303924b940dc433b813e2b640ad85b900ca048c87782a5075a0ceca7c892a875b0784964433b96c62c6ca7085de83e70cec0f943ab8b12160c847409f80124eb404f43a7831a5b0a105cfe1212e082c8b3409f813e00220bac27b0279027e04f817502b612fc2bf80e10e5a1d7c1d2c3192fb50e8688e918d1f990e466558d3b1bda36f491293891b3a060c3da8541094643bc13f925682eb056c04f839103c212fc2be857f273e14dc0ba43918062056c04f84bf02da15fc18682e70252156423291ff247d0e16897805522510026004809287070154870436ba23607fc2a4901e82a314040ad80b31f72014c1c190b102a240840c4958528320dac839438380a6530440280c5233a41cca2f836b8346480a0b2c16521c50d9602a8f3886bb49fc49b919d009d0b1e141932c852f3f2c89c90832b462014a98425180aa14947d4424d9b3a078cba441eb96f22ddc2de8b7c833b12fc13686110cc1018e1b6836b00c60fd20b6c26d0066056c94784bf003a008401c400982da0024193416d8012442a06bc06705ba4ff200ac57d0a6e5ea418c935705a1002600a80d7001206ea06bc01504660b1c0f5816d00aa14947d4805501ae43b414b80550bba1ba474c8d8f1b16261c8f78bee81af1ba4af188cd24de23b402a85dd293e035c31b85412026054cb38906282db0b1c00a82330a4a07ac2ee86e900aa578c466926f115205b40ce90a30dd209f430094610d2e16b45bc416d8dd2578c46688a924de23b402a816d1d123e6485d824d311e5714a4f905302661504b38900282db1ba4be886012e163aca00ac009002a43e201cc57f04a215f200ac5251f5607ac1ae8039058e08cc74d910102da0054877416d894e160c10a910d033a0a5cb0184cd09a65ed407788a71a0a405200ac4a70b06085488683bd06ca40540cc8153002a41940b680dd118a136c26984e307d900562538047002a06143fe88a7078a033c96b4365a93e23c49d5416d894e011c0b680dd10c10856235821526850d7616390a51d3651a4880412982a64d7c2be855304aa04a218cc7e9086a1f7a163c0bd03d5094629b825083d707ac1638f2c85ab08548c642c786ba08cc141808d08d6149403e8805101e0d941c182c70506023440488ab06324292163c6651b2a443416382d48707519c1ae43658b062bc417288c886bb002487c42ef8a4a0ce404688051012202c45591c308d6160c177850905f2082c5c190d5212e0d6ca30872720890c8e19182f886b70624b22854926a10cce402880b1706470c104c683159d00261048009064f015488242e78fce4e7c22081e4841308cc00482090bba1ba427d951b119a49bc47682e700aa43b427d951b119a49bc02a86e9033a278c13b93a50bee4b9c34b91070f46324a191d16f0b8a5152173d70b169e18da143d03f01ba424a135c0552025096602a8f2a841300240f5c23300aa3cac083c4fb0bba1dea004c0092215016645984a0801f0634199400980124884004800f04ee0a0414389e2801f08cc135800903d6429425b97bf015a405425b97bf230a17dc307947b0a8215442c18253001e082425b947b0a8246142fb810700b212dca3d8551230a183c1638d950645082671090451c3e0c8c0838059a1de0c940c58058801f141c00741eb896e51ec2a88541230a183c2fb97bf18d23a2c6328e67064609f42c1810721de0c940c585b5251a23cc4288895041a0b9c1f5400f8dca094c0078208801326ec1358233001207ac31184b7178a1504b358657049618b40838f2d25a22014404880b116620048e18259159e062481c41078f461ea408387e884b3140402684a10d0e01aa0f5c623096e010424684cd178a38e46348c651cce0a0ca7b966b0cae07ac406824b0c7649fc1ae423d86ca0574a504209a34a21ecb39892883d738e4762835b1da1002619c84b704d608cc2c18e9b001237ec7aa90c920724b441298189101a20244058851104a470c0f58541001616d429990ee83d715fc099814b192e17dc330836123950026119826b1d36160c25b80090a8215440f582090cae1984111c23d04ea0d9412c42098bee183c1c241eb8a024b444028809116620042a8804d096e07ac2be813300d6092c33085f7070507ae2ae81e98ad612841b283750c5a09d432f4009846609ac74d84b7001217dc2bf86570cc205741114009809a14042368583067212dc1c88f1f194a32a477e82530afe15d4099855d12ce01ac29587ff0ffa49bc42688b3234a083410484a1064e00240f481eb0c6a21f4489866912390e4628092d1100a20244598801009a12dc2bf85750266157403597ff094108e632b86610c5a08f4250823922310e1619c8ca71e3e32ac77e832304a643bc0cb87a9064a01662da805904190e0e64b90a484d702f4135437f890a204a135c3ab04d504160c3810484d709ac796434b8cfe4cda135c15b04d600d425d82330696007403d8021267e0dce2a882510af90d2e19c86e50976092c99f85410aa2155c968880d100a202c93f91c306964b7426684d306e654dc32b97b10c760d769bc87c5129a0d743f3437380fa45748228af10b06))))) (q (q (q (ReplayFast.packedGroup 6 0x1d62a4818900aa5ae40468809104a20148ce8031219a01d48b141b9837243ca0edc0550642457a0ebc055200640fcbd5903c80eb0c941cc401b8262006c027807501be005437d80ff80aa3d6464e8ee71eb60b3c78e40758262006c06f81bd00aa066c0a7804f00ea11840cd92410346053caa0812d267e154c02784ff00aa5ae42b5819d15b2041203acfd91f325ae407a401b8262006a018c18d00e9006e07f80df00aa0054370801b057e43b402a910500aa01d4795401b802a014401891f10042006a018c087006101d63d4960900ea076a094d2b921e60a0c7a240318062063c56c84bf025103fe4ac8beb1e6101d6a4395b908f6089200dc14f0062006c07f807500ba23146ce975681bf02f406f4175901a0d744024149867209ec86940df81be04c6383801481bf005437081bd01be453c8a880b30cca3d347e682b50a16028c8e685f704962ed431686c91266201c96840df802a06f499f815b2a8214dc2a086e108d604c47af80df1ec2199410f8f1f1eaa05b416a80330b124d5c56c8f0e8263371c00a81bd267e056caa085370a821b840ee8131006617dc9ab926326ee2b6402782831aa900ce00a84bf02b655043bb8051006609b415e928f00ba4cfc29b8bb52b0219043b3855b009e0cd496998ab029104c60ba833904020384107821f306a19940eb8130841f43247cd813d21a9080619c90ef078e60d4048824921a907766e3933f0a8205b40ee81759fbe456c869817522d1077619c82ef24c6180486841d1833603d20dec6fb0029029e0538f9a835f0bd4250414da7ae022c0c49004827309ecba384a300f504ae0c18189031a41cc81082ff21dd03d6046880911562034428803112a2518425185410255029e05380532191037ec7a8ee8813f13241ad404f82b64a3c00f820e802b02f404f80f5009e19ec0388015097213c401a848d0c26122c0ad8d9d26f21f1c3d687de80f70ad437393d7239e2014125919d00f601148db4015813e00540ad809f01ea013c33d8071006206f406f84bf1b3a07443d6924b05a21f3c22c87e6809f013c1c180f4809f03d419380f504b203d40d78139013e015437480b300ca056c0278cd51eea08d4a7b8fc3029a20141e584611fb6466c7c3969f26ba26944a18aae809f13fc14180550dd2019411a826b031253dcaf2880d100a202440589e724fe24dc8cd88252386070cb2380fb009e4cac69a814c809f467402a81b9079634dc027909281f71624069935d262616d407d80fd23ea0e04444882d0f29070e2a085a7261a27620dcc28300aa45046ed830b2a2d0536a7b818902b612e46ce82830a261f2c0a68461264a1e8c3d982c303ba617483f833a835f027c09c801481c306fc901401582b612fc6ce80e10e6600520a6d32b0342340c966401582b612fc99f814d002904e6ace8138833b060c1478838827304e404f814f033611840f281c903865d243ab81f306622d1425f85ee827326ec09c809f029e067405985130f960eb40d7419d897e06e209cc0f500aa027c01881bd1b1a12fc99f824d0ab207442f791e1168a11641ac410580aa3e1c69990832122414c167909281eb02f487180f5013e041418683c6820b027c08280f5275a00147b080b31dd2142c6558ca71eaa014c09c803115b206f406f8f0f0b1212fc99f85410ab207443d187ad0b6a492c3a188eb033a22cc11c41d1897e1fa418c8b45057904e60ad8cab194e12fc0a6872301c1041608280f5013e0f1c2308179016604e40df9240827300140c4820104f6074420b81388403060c1e041d183064152098c18307710416082830d01e9041607a809f026243bc00280b303a200d41ec8201097217dc2458541045209fc0488805233a0e448c68f9b020a3dda1c8d039020a4322114d0d5020a41120e8c15b097e05346ce80e10e661c8a098d0ef04fe03d4a13809f037a2b640a780e701ea00140598229072204c49d483a0826301f405985b900ca11ac04888051016470c09883cd0b125c8c43c85b5271a495c2d886630f4617dc2ef86a700ae23fc268960f117a0f4466e81d087a304f425743cd8a16140c7ea405b8312060c02d9020801b157406985890a16199403e94f7100a2024405919d001a21e443f88252386069c0d28471000e03f407d85b523560e043a987a5056e44fa1e5c1bf02b6480a1e4c7bb2bf50f1e0918ad9032d0ee684b8ad9208908a61e08ad904510e868a883a1228906e6947826d2f1103d60dc809f02b636541dc8f3b1b7a03d423084bf267e0534aa087e70fd211542b287b3035a2d1416883310c1e17ba07ad0ef031a03d21dcc09f016606e40ad85b900ca0ee41de846105964434c5f83c70dca442a1e3cbf917ea2ccc2ef8387120a53ac4519190877306e404f8f2d21de02cc5f5818d07725d3c124910c81eb44940598fb900a644c4281912f0cca056c87796350f520f1c810974f101a20144f388b3097e550434a855d0bee03d21e3d635224a11b40598fb915b241cc2c4979104d10f167fa904520723ddc8218589078711b416a43b984fe02cc1dc827f22d241143d48ad90122425c405858923865c8c2da43c1a12e423409e8f8887730244124c805233a20344f392fb1fbe46348ad4229a08a40e409e8f768373027cb8381b883bb138cb5d92e48373027c995822901ce068404f80b30a26) (q (ReplayFast.packedGroup 6 0x441c02a82d3095613f4373957f062a0714a7988cd04f617dc2a08807011605e408290a31a9a096a082c08904b903fe16c82e31bba4aba07dc0fb2b9e21f436586c90f16178c9cb40fb8eda1dbc36640f58e0e196205ec0bd0705036ea558578817b030405c801d095605a412c40a788e211bc463409f852e451a04dd7a7011900c63da803080f712dc98c848880bb164c0df82190541007600e838280b708fc164404f8dc2002200ec01d038100c638787e4803b06ec00e803080971ec4354403fa5da1e74025401d81720072016c5dd2205007600e805501823caa00ec02d2d7e015400e90a2805b00b402a8327274e3caa016ca1700aa12dc016804f077a06340458809100200fc278870b0c3612348818d91060a115cbbc404f80aa43b4b298326807f12dc7ec8047009d00b602a803f20260624016403f807e4e3c0a985571fb218a402380c5212100c60dd80310069013ebfa871308ce1f9c3c891e10f7215fc30f813305265c9201ac055220d00c650b870308ce5d2425b87e70f9a1f14018860f03b2052ca5582610c7e5fea018c70308ce1f9c3e287cd096e5d24bbc8657029618ec17d402dafee285200ec2890cca1b8cbfb929880371bec004400d84fe0a047af4001817a0034000801586ca3cea000c01b005a006c9d68001017a00c4006801d0166005437086fb079629444dd80551dce3c7414a8f5b1eb2015477d8f0d01a6162415a8c9d04fa0c745d6817d0a46070c17c886910424ed41754031801a02f4796400d80360034016c62325ba133400a8051003a12ec136985b062e00c4000400d806a00b400e80b300364eb400080bd037a0f2c02780551f6e44a46da8db1203e44ac838828d02b64cfcaa085410019013e00e800100364eb41e58461005a02cc01a804f029e066c1c281e5034601547db90af20e20a240ce4035805a0074059801b275a000400a90b1224a44bc7dc828908da016c048880f0df60f2c89890730b1209a2016c01d003612ec000801500a200b4136862330b64b7418b84cd0063583c198402d805a015400d93ad000202f400e80b3077a005437096b9037a0f2c4dd829501222014404880b0136466c41291c301664eb401a805500ca056c99f854100623dd407d8f86806301540328139020a03ec849402da202007400d84bb000200d400a805102b63674016826d251e188c198802108a60724b509240805b00b400d93ad00fa00740598001017a0054018805d1fbe3ddc37d83cb265a3f847c4963b10090176016814d100a46748c681bd221900b64dd801a803b006c25d803502b600b4136928f285e00740108372805b006c05993ad017a0054370807b03ce06f44dd933f0a8201540ff805d1eae3b9c7ac802d1eb501ee00d80b302b6000405e81bd13764cfcaa085510ad604b4901807b1e763ba47b082b501b501ee00d8015275a06f425d933f0aa208f401a805102b63674aa0856b06e2548c0008461025a49040bc824b240615044dd80b3077a1b84032808b100a2024405919d2336082c41291c3014e01ec892912f02a244b203dd4a7078a03ec7c4405d80aa00d40ad84b900ba17748b090cb00f63f5a02ec05519f657948014001816602f400090dd037a017400a801b0dc24eb486e805522523ce4930912a80bb44c40ab801b275a44bc33280150dc24a42019c18d04fe0244406880b13ce470c0c6970b2f460eda000c015003602f49d686e1006606f44dd933f0a82017402a8f45193a3d647ad81291dce000497d405da1de3d847aa8ee91ebe3bf41bf918c8067006c9d680150dc201440198055037a26ec02e8fc31bbe45046ed902b21e605d4163405d8972056c6ce954100aa4eb407e8035013e09b4947862302da0af4022805d176a190496987e30b9e07940bc8091100a467411a9163236e3f6204fc055006a08d48b190cd02723f62019c01b275a02241d9801b275a43bc04480150dc206f44dd933f032e15040a6880b23860edc12491688037005438380331b8e006c86f4033803600cc0b2404f89f254ea019c0bd0262027c00d8365013e03fc00d801501ea013c02a901f06d659142fb86fb006503d604f80ff00360154857805501ea44a4b87901e81eb01540ad819b22520a2407a409f897e027a083c5a528c1027e00d912f1e763ee46de801501fe014408390b10256013c184808b224a4084839880b0a0a50748e1809e820f056c00d912f31620a24a0481d1204103fe098810701fe006c00a86e106ca01548948fb72c6a5d1a083c0ff0036129479c84a521ba0054370912924c21bec89540ff8036438a07ec27f230d03e60dd90f881bf0c940c380f8813735846ae8f99219a05d4867407581a6020407e816703ee026c3fa4031867205247af401b817a02cc00d402d89fe578c2c182f91195006e00d81bb01bd006e098802d0036037c0de80ff02b605b425f933f0afa080c019402d802a1c1c03a80150dc2037c02a801b1fb23dd41418031020e00b40c496450a923f0cc1a85f72e0e00cc7cc407580ea037c27f80550036005437086fb020a5794b2285dd0bee00cc0ed41059a1e342c81f903d01c30a0c0ba808c80eb037c00a801b0dc2015403296b9011a346440688051012202c2ee89e724fe24dc8cd882523861bec0eb81890a92076c03a81b903ba0414070941f2b8d07762a4818901f5) (ReplayFast.packedGroup 6 0x9c21c0c1d1017f02fc1c041b381a206ca1c0c0c901f10d9e402919d06cd02fe06480be86671524b2294f70537160c19942718a1e60dc26884d3053502fe11280bf000202640b484a304e2383205fc0c9017d0a6e0298505233a22cca2f91a103460aac14d40bf800202fc05e42099d3a4b4440591c3100a11ac0c485492c8a0824603431b89de497a0b7cd01063605ba1bfc2d3000207421bbc50508da01fc43c866327dd0d96000815a866f0d94c1b40a5900a22cc40384d3014a4fb4a84409daba6138cbda4003a656252404e8e770346000c41c42bb83360cdc5ae82bb0a8204ccb8e4373ab464e821b8c2992dcd0dae14180bc86cf497c1b2c4d3013b1c043e5894b013a61da1afc41318a90d76085804886b7229c23f42ed84fe02420c5c2b50cca1b948b786932c160bb4a6a92692bc10076285801c82f7062c0bd433b86ce0cea005c28500150956002801a8097186402540a98b1e02a2012c02504a90d6637b800485f712dc17d433b86be541a0e6d69b03990ce6b1a808c81c309ac0708202866b0a0c13640e1841608a4070410788d619941448601020d0cc625186e10a51029640988b501490c0e9a181d082af056c0ab830301c20a3a197c9b704d10c9ec0e934286473a9c7648c5f18b60382190cea518a6315c0708ec084a30a3c6638250863b09b466380f8862f3a0c7478c41187a038218ac04704a64f82185c8ad1162209c401944e801f12d430d8c1c801b003c0064123801e048a0cbc00f032d025e00780968203003c0804309801e62fa182c00f2c5d0c0e0078c6285ff003c70d42fd801e45a217cc00f1a750bd600790ee85df003c65342d9801e3d8216ac00f1ebd0b460078dfc859f003c6fd42c7801e344a161c00f1b290af60078e168543003c6b14297801e1bc214ac00f0bbd0a3e0078ece851b003c8694281801e456a136c00f221509ae007904284c7003c2564261801e12c212ec00f2261096e0078dba84b3003c7ae4251801e3af2126c00f229d09260079144847f003c8a64239801e40c211ac00f1bd508a60078d14844b003c80a421f801e410210cc00f2089083e0078efc8417003c6884203801e4082100c00f22a107fe007916683fb003c76841f7801e44b20f3c00f20c90776007909683b7003c82a41d9801e39e20ebc00f211907460078e9a8393003c6c941c5801e44020e1c00f1f550706007910c837b003c6cb41bb801e45720dcc00f22b10676007903882fb003c8644175801e3d520b6c00f2249059e0078dfe82b7003c7544157801e319a0a8c00f2185053e00790b0829b003c8524149801e40120a0c00f1e3d04e600790d48263003c6b2412b801e3d3207dc00f19b503de0078fb8817b003c796409b8eaa03ea02ecb47170900d611b8848801f1464007802d818e0002007c00f038100768ce8322801f03dc095800f013602b4016400f817a00741698519026203340958131001e00b69108035096e46142fb802c80ab0174084402d817a007402a802d0dd23ea46c5839b2145003e0078259026202f402a90f7010602f400e82d3007612dc9108063295a0d9c1bb82750df65e02098c0ad01ef0154795800f817a0074044851905a6033400780bd003a00b4141808d100e233402a86e92bc6440a04dc0bd003a00b4169867b0271003e05e801d005a0a0c046880d126e279c09580550dd212dc04d81f50082188c24684d126fe1eec0078665234a545c07b84fd0d8e1d3c1578070801f04ac04d8623096e1764020848d09a202f400e813124fa15bc0e38515110a4dfc2ed85550aa200b4141808d1016470c40689e700aa1ba4707800f2282583c3e3846104561d0c0f281f12d4104c6095809b008212dc311848d09a2251a04dc12b017a0074016809b0262071c1d892d1101a49fc14186e926120bb2098c09925a22024400880d24fe015437490cf04a65facb0382ab083a5c6400f8013008a01ac1c384b70b724b44402919b00aa1ba40199141089626ecae38899207e424c41d8135036e4d7204dc02d017a0074968880d126e279c141812b0dd213f433296fb0136545c25185f70f4603dc15581c72e1a5c640098021091a123c269985d0aa215543dd86c70c5a17d432b920500a21af207bc6e92fd60a0c04d92d1101a279ca8b874f126e49fc02a86e923d60bac12780719452575a016c0551d320154882802d017a4e9c0dd402d825632ec09584f10a32001405e801d00aa01c416980f7120600b48b08e13219e3d6c2ee93d704f607f440588770dc2186c8e184a309124dec17e402d8a32001407b8903017a007402a8f2b21461b9c02a802d19f503de09880bd003a03dc15a86e700aa0504bf590a282831b9c02a8f1d04a65814186826281ef01547d480bd003a0154795812b0c3613c402a90a30dce13f4bf5827b055603dcb27412b817a06ea087c6a107c1012e383804a817b070405e814914f657142558481008e13fc03f812b0a320b4c2928055064e1ba4be88141298a17e4b15832f311e14841568257119623548ce92d5023a0964087811d0a92291c6878302821f04cc2a0846b01ce553c0cc810f019e1fd440d83ba829302f428c82d30256094209cc519003504ae02a8e99025604c602a8519000a441a095c0bd025602b402a854d1f5104ae02a812b1e5504b611d91fa825702f402a8519000a))) (q (ReplayFast.packedGroup 6 0x12dc08f87a90b1216d42a0834501120b0c17b80cc823f040408c80ef016e0bd4145808d100a46740eb867923410466b838101820226ec001410181de02dc01682250466079c8cc81d0816f082409780bd0106000c2798573007600040778099096e5084a3d918500c615442aa860f295a040417c81672e1a034c0bf8589034602da077c11f01de0264044825481df000c0778513037e164ca8281cb02324a942eb85650fa20b4c1a984b70dfe4c64bbc40ef800612dc077823d023e000cc0b81290d6601fc01697f50f460c1404688051016203c8ce88b323860744023889725aa07141198225039206f45788583031214d43338669238e16d42df854b0942247411b941a8253000c37f862303a5047e001812f0a2616ec0df8593254a52b405e41198b26073a04fc0530a0a11ac03f828325a254fc3f893fd100a1d542fc82ad1166046423995772a1214b449182c512264a6443c87871239000e37d8002813b03240004003813a094411c8251097a143c0aa8003056207cc0a980c924be1344269857f0afa15042a9856b06da088408f815500060264b1a8129074e02444028271013d04a6044846b24c60234402880b04e2470c1d582bf05360cac2da411f9aaa04a48909153211203f408f4129a1e602240458805063644a4848915f02520dca0f9c251097a000c0a9819b03e6032415882e50afe15f42f7855303d90c6e8ce97b528be39f40d48ed2860357a44a88253257d0b9625e924502a600f4133802900710ac6065825084e322cc8ce850f2486134ca9b850500a6468415586d90db618b431f87cd09424b1c2ae91a684a3055404482510132095600080cc84a3055404c80c701f20906663833f02d108f604c850505c908e61c884d10d1107b62b5823d2bfd05560aa80c303da3ca2110c18f2bd907b600181550a1e030c06486fd097a14a42698e3102a63cac25397b5114e0da423f4155825e082407c800315b200040e8846b00fe079c0e285890a0a129c37d8397222a198ca2e412f84120952077c00504d901de2fb824b00ed03662538f2a817f11ac4bd40a58aba0362001c003013b001425e8358802f4efc25183588007027487e8003013a029477c8239002e032c37e84bd203a40bc1388220814b02fc00b40038006029400b809d01f2011c37e8336817f0e6404e80f8802f0274808809d01f2029400b90fb0dfa143c25e852900060274061924d01162014459919d09a654dc023850923324f9469882ab0db61b6405f9082802f0294001809d21f603e428786fd097a14a4269953709a2491428494f7031220149ad919d03464f9415586db129a1b643e6863f242a005c014831f295600e205fc7cd0c5a18fc0aa40a5813a028607c80c31e51027609780bf0a1e028400180990dfa03bc1c8903d09a613bc253809d014a3c040b487fd114e0234a788b01204a46c4240827701fa3fdc1259753201103be05f812f0142000c37e80c303da4414253825101de0274079835a83db0d7c7ac412f8142406400180a1017e0ac409786fd0a1e12f492f84d109a64efc253915f29ee202c8e18805233a4efc25381890a9246649f28acf05561e8c36c863f1c1242443f482410601069e2879242825f02fc37e850f0142000c7b1858306363d6205fc0a104d9027628984a7013902860f6812f017e000c02384bd0196069c1c080a1203e0d9c96840a1834e1bf406583910a2614141998251014a229c968847f0b4602821c0c4a72025069e1c884bd0dfa13bc0d38efa83db0894097c12f0dfa000c0f680bf008e0cde25e94f7100a467419b41cb839622121bbd20702d107b609780bf00060d7c0618f2a834f129c19980ef114e04cc218412f817e000c28981c500eb129c9d588a7116628d42ae850508e622c440188ad104e011c03f846b0232466c8ce85490b72574ca2f91a12b3254cc09791170b02069c0d28231026e034c0bf866700ea212c0f6938486bf129c19986ce825f517c8d0941123a654ca077c513094e566404e87fc817f03bc05f90168143143c37e84bd24be134c235807f19f233f480f84a72f6a25440508805114e21f40468685090102fe05f80ef0006160c37e850f097a404c25383770ffa229ca99848104961c6a077c00301de0d7c05f8047198e53dc4048801277e129c25196450bee1524af481890dfa4914893828321965594125806b026615fc2be80250a6e15acbd4812f0fd20f7c0f0954881df0d7c05f80030dfa143c25e80c324be134c0778f5686bf53bc05f80c3017e000c28786fd0b063cac18dc4a706ee1b3a158c4bd063502fe05f8cc7003502fe05f80930413030405e4125a5a22024400880511664674141804700fe14149fe945f146a0ac4156812508d604644598283094e4f1403387f12a7e11ccb55825726a9056e04c84a702d2024a05fc2d30035000e05f8e97017e3a7c05f83810412056c9688283100a46740e8835f1cca4efc251925f09a2134c001435fa5a22014199c6fd097a09c20adc209017e0d7c0ad8ea718c20bda0adc15b04120e0405f8333198e397a199c08906666234128c6fd04a26062199c70530320624128c4d10706607a0adc0bf070209440ad4209870202fc19982091cb90cce1c080bf011211ac6638e5f1d566234199439989de0e4637e981887030e0406180bf1c610e0e28795d30946) (q (ReplayFast.packedGroup 6 0x23140c78267228206349ad81a325c60ed44b940c782ce011c0c58509018a009405b8da7018e034425380df1a8252fc0a981792102035403b837081bf129c6d38dab297e0ea41bc40d18132422c06583a9224636a489e827f112d031e87f8099018e416c9e2845d20f1031e85593bd1442068c0c784bd25c61364a3c40c582ce02dc02380c5222100aea788809100220148ce80030a0a56641a891ae804b059c05b8047000600940629049255607fa012c003004a07749558ff8804b000cc0b901a803b06249d940118cce19a4a5e400b8ede1dc425082d080070074008800b05ea000cb29802b04d9000e008802b003a00940018047018e03acaf891b6818f000c0128011008e062404991b704f64ea2005c00b004a000c02391b7233e031a005c18700560074012850b0022000c02380d129d20c94142880d100a20244288895233a200441292af056e03b400582ff057a5fd43d180de80172a4c30d85410686002a076c4b7070a2a4c30d87070a821984125800a81a30344075c3851976053a015c01d004a0044001804719c600ac04980d1ad7e0532015c01d004a1994001804719c653dc40689e700560a2c2858805233a4abc06886bb030e0adc15c8809100222cc44a847900220c943d4962301da1a541f58771069e096c2fb844f09425c9444e824b117a098c03740d180564984012402b80220094001804719c6007401580932d7e0c12015c025000606240238ce301d6113444e8899117a0094001850b003a53dc402919d255e0adc96a8809104a20040238ce308f2004403f8093039206f4148802b2d7e504403580d1029a098c236931681d7004417a80250a16000c00e94f7100a467496a81a310122094400880d13ce19940238ce3096e039c03f809308ce5fd43d186950bee5c94125826f00d604ccb5f92330afe046c0a68be10a8228ec07592b281db0a24a7b8809104a2004406889503121ea419280df87d600ac068813501bd00ae8ef9553264d0076015810701da0264001806500220904012850b070a0cfc15a801c81db0264001806500220904012804719c6056c0b6402b805600440e2402b804a142c0088003013200ac40a92af020e129c0b48308805711b433d80250006011c03f88011156041cacc84a7235e11fc09b80ed01e600ac3f74107802203e2015c3a3281e58b43aa822e804b0554008c02b097a000ca3c84f7039e53dc8ed8025055600ac38484bd28f2041c00880b70006011c0c494f71016470c888812500ae1e8c567854102e104962fb861b2c8a43fa015c025020e02dc8898003024a142405b802505a602641418897005653bc6d441718e22608c0ef81e302660a4c0fc402b824a000c0129199020e12f40c481710b064b44402919d1442068c2848283112e02dc023807f02e6064c23087110fd21e8c0154193a5a2203493f828305a602dc0448af50e2242fc01582a917e65334b034173a5a2202c8e188091002201416e806b026605cc901906a82e74504c11834b15e105c62c1818925a2202c8e188091002203444a85090506225c02387a902e22b3c16e82df239201aa0b8c2830f5200aa092c0b7004a041c008916b000602dc0128107002253dc4048801100a22cc25e8171024a45520b8c2d3016e011c0328af521b2094c03581330e224bcc2be982309ee157429b9161094207b416040258196009405b90e8804b032c001850b29ee20148ce92af10122004459818926b6203c00884bd008e01fc87291990b0606ac82e8193004a077c8708af10d7e1a7a012c089004a439c1528beb065d0096872850b26b6068c05b94790e1a1364870817102e611b4012939901c607aa0c9d19d1ae635dc28592af26b6068c023920303261184099806b2aa6271413480e321ce1c345b941b389da51e4384861d2725041e083800280235fb406581b3002202dc04c8da903a506ce00880b72fda43fa008c003277e129c00880b7220d041eaf893428023143425e9479019600440658003008e53dc402919d236e439a008c50b08d614342dc8003008e01fc6718665031253dc2a49645002201d4a0e935b100a202408385f90bfe467443c92af0b0e161415c82b71b6a3cd446c87ef108206ca0e9c0030a16073eaf892ae824b04948b0418b816e4442063c18705d9007695789b31026201c4548ce50115000e0ab80c902ce000c0638157003a032c5df8e991d023a4c8c68813100e53a474a400380063a5a094c189288d031e186801d803a062c3598129018e07420c5c01d02ab02dc0e0401d816e055400e80c901963ab4a7b8805233a4634764401d8006032406583210966000c190818915ea0c5c1448091101a201440589e724fe24dc8e181cf0f461ea40e9801d0315074e0bf90dc839f1994a8b86950bee5fb460e93371d55072e3d187a91d7205fe3888d2e82cf02dc75040038006032c0abc12f03a1000e001812f1d25000e001812f1d3206241d1412f818e0272001c12f0006031c0648364800704bc23c800303fa032c757412f88f2000c169812f02ab0324750412f800207f2094c00102ae07f208fc4b31259046604282428203094c400884f15fa6022077c25304f6581c35b82e8816f000c01380b680570234406880b13ce470c0158696816f001413680ef016e000c080802d02320bd4145808d1016470c04481230132) (ReplayFast.packedGroup 6 0xc40aa803b09e6020c33d809900c600e4098814f078650d42c4805503b500e65ed8092806300649d3826c8033000c05e401181f2004405b800309da03242778f511ea638d4332804701963cdc15a86e5003257ec2c487bb1e1606fcc2e401181f212f400180b700223d4c07c8fc51ea219940648e35008e1434c1b80cb0dc23cdc15a80192bf616042c487bb0bae06fc785402b832249ec36e401980060f0c7a54011818603e2001c02b025e00647e28003044a04bc0e88099005600441bb938f01f100460498011025e00649a18813100e53c456c81e6805700e4018802b009e00440978283027a0c8a01cc12f009e3a4c018c031002200ac332809f0a165074027804719c611ac097801900fe2b6469480391a4e129c4a880d1234622a4b9e887c8063013c008802b008e338c018409f825e006404f97ed025e3a5c008802b009e011c67190de813f00ac027801102ae011c04f8ce302c9027e25b804f002200ac332850b0006011c67180e10aae5d9c5e285f7029e0a24a608897291220142ba86bb11661574250816c8057013c008812f000600ac04f838504d60a3c12683270aae2f14146409f818e00ae066804f025e00ac756804f002204bc00c8ad904ca0e8c191402b825e00640088ad900564d0c8ce880529e241a2015c04f1b8a3724097801915b241dc0159128809f013c065826c809f032c027812f0032004403f8ad90196014c40281e70b125b940e24053a9e2079a008c0b71b4e04bc00c81550b72000c03f809f1cda31d49558ad91d8639fc23582650b12032c75794f1100a202c8ce88b323863f1476b8ecb0396141402991a128be16d443c82ad034a150c2a386690cce00440d7409f813e000c80d8155255643fa06ac143033614342308711306e1344b07822b059607e204fc1550196000c80d8155025e00647e28155025e006404f912b22c6035456c92d10a82424c40585890306470c2da87a30f5205fc8a0409f9b4e04bc00c85b915b2035c04f81591c4e00aa06bcda71b9e00ac83c409f894e027c14180d681ab0554062c153304502be10e96332cba051204dc27f012500e6a0e9070804b0cd404940198032026c06290e48033035400c80af013600e401280cb0b06054c06e90dd06721ea40c6880b23860da42da40dd82a64aac86f86650a1601fc05f881925aa068ca8940af815e026c06290e681ab006406580d4819b000c80c40af8136006400180af2556031480640af8136031487280cd018a026c057830d21b902be2c180d5015e063c23580190072009428586b300fe0634045935b100a068c8ce89d101c606d495786c127321c345be40d5813600c2068c04700061ffc409957a815f026c05780c520b9033604d80190196437a04dc0af003200e401293431026201c04d80cd01a20354955808d27ae054c19480dd04ce428206ac09b01aa000c80840d5804a00e400c809b019a4d0c4098807064e2efc0018cf319e2081c046861b04ee320a068c00301a23fc45df83271fd103469559060819b011c67180c78006406495590fc813700e401293431026201c0238ce305a60064044808d04fe0334068809b21e60ea46d0409b804a00e400c80c7019a03449a18813100e0234189809b01aa4f5c85140d587520b4c08240d1804a00e4057804719c641a40128039015e031c189906301374d0c409880727ae02342358815116e205c49b88a9008e338c15a850b00fe026a066c0cd2686204c403808d04fe000c807409b894e28d42af848108fe03fc04d40cda686204c403808d27ae2054400804719c60ad435980030132406413b82d305963fec066824b05c60b84384861d079e100c5fa40cda35e404a063c039004a4d0c4098807015e000cb0490f1202e419c9eb83a9214d02be05780c581960062057c039004a53c4402919d2ae64d0c87240318006403200cc233003256ac0f34019846600c417a80990112000c01c80250a1606349ad808b100a467406693e50356160c00c818f04490066233808b1012200440788050a164d6c0d1804700060064099815300d608a41059553138a09a4071826b0e1e2dca018c03101120a9a027c003044900c60018225004a1acc06e9561302e0ebc3ea8031063900e60e88e9900723a7c01280cb00a6338c74940398072204c40380cb011a0c3405740399d3a00948c6803900a612f4065947909b2517c9db81a3267239c201cc0031cb9009605b8003203600940b380b7007207fc10095ab03ba054c0c7804f018a0974385846705cd03160dd95ab03ba4f1406f8138809f0bf4663825d009e06ec253809e807302dc062906b02ce02dc01280c50316031c068803901aa03ac66394c125a242da075d0db27ae032c89b40d588d620344028851180e032c06a913721b64f148b140d5831e032c0a990ab2d2e021e14183008073059c05b8025018a062c06380d1075200e4046808b01fa063475b90dc807303740c78153022600f40438047100a20248ce88011156288496b81a309464b8c6ce816f03e200e2068c58322ae422c0a980d1218e00f41d48629227a15040c68d7081a3063c0a9804729822034402927f233a28840d192e30196079426c84d12246110c9ed83312c0d031e0b3818b0a12031405b8003018e424c143818f01a2433c25e80cb28f244ac26c827b25c6068c08b40d182a6)))) (q (q (ReplayFast.packedGroup 6 0x1c1c25b8a930c3600ec3304185894e4efa0c0c7070fcd05fe05c803682fb1454286803682f702b40b341738a2a0b320b8d2ef2575059e0618036820309f4080984282271cf439740878196032407d8087013903ee1418018810f05a4046880d10a2032c0c18189031a05e400c80c7022604c40a983a9010e03ea076c0ed0472059c06b846125f603620b7c18902a603aa0b4c4eb0219059e96487e919da035a0b0d22101f1026e04d80bc82b70ef46af82790029000e0018210827f000c09f4159800639520abc0031cad055600181b0829f000c0db414980063f620a2c0031fa105060018e48827b000c7bc413980063dba09bc0031ee104d60018fda8267000c7c2413180063dfa092c0031f1d046e0018e42822f000c7c3411380063e92086c0031f4d04260018f74820f000c72741058006335a07fc0031c9503f60018f9681f7000c7c840f780063e32079c0031dbd03b60018ee481d7000c7b940e980063dea071c0031fc903860018fbe81bf000c7d840dd80063f0a06cc0031f81035e0018fd281a3000c72640cf80063ed2066c0031f51031e0018f6c8183000c7eb40b780063eea05ac0031f5902be0018e528157000c7e740a580063f8a050c0031f6d027e0018e40813b000c723409980063e8204bc0031f3d02560018f988107000c667407f800603ea03bc003197d01d60018cc480e7000c07b406d802a0dac16a40638e620c1c19e80e480ab09fc0a040378006070a015c1c702a6544a011c0031f5d00660018fa2802316443cc83e08007000c0618010800700440648019002212f401580b70006008c02a862d006e38fc71b8e330a16199437282b50d9224e440c918c806f008c02a862d005602dc00880370a0a129c4b488b51166018c454824b2ef600c201bc0031eb6025479c4023800600ac01b80b71ea63cdc7a583c30b06008c7a7405580aa01b44538073005602dc0018657004617dc0188f5b1e723d5c2c1821480db01cc001955f016e467403684a70cae01dc32f40738e220042036c0031eb64d0c79c40638ffa54ca02ac0031c6100ae01580031e6100de01580031e6200dc00180b71e6500de01180031e560064001955f006e160c03f8a011026015400191b71c65015603f8a011026000c9a18f24806f00440018e3b006e032c79e403780062f6c57a8f20805702dc01b802b00063cba027c4bd036500ae186802a807312f43ff88b52b3204cc02e402b8072160c01580190022013c02a8019013a00ac00880031c621c3428580032686205430e88b71e5612f4991896880ab12f4001809d2abe11ac285807f236e204c43e80551c61017604e857d3046157429b81e880ab000c04e955f0e1a46dc40a88b71002204c45485b90a16015478e80af12d228d425395990d6a158423f832d1805015604e8315026615f4c1185370ad607b41ba8d6a809f16e40018f2900320044023cbbf09661c3404e861b2e66003c01dc6570aa2088a01cc01900063c9201bcfc5002100ae0018f328033032c008c0190182004401d804f05e90046008802b01260004011815504da02ac13b81952816067c01b80b702a64f2405a839303a20534023825305ce1b84039401180720044119403980aa024c015858328ca0004001826d0072028202ac1550126015415a9343280a00040ec405581260554015819f05ea16e415a80b70132204c41b81e7035206140c080cf033e00dc0cc8153021a058413b93f7059626bc02e402b80aa09b4000802b008e0742015c1550126089415a802b2a4e008c119402b83ce024c0aa91b71026000401582f50322502c04b814d109a208c0e8822504a64e9c0bd80f880ab00ac17a803b812600040aa92fb124a4674181402b8056024c0aa82b5004608cc112952703cd00ae027809304da089427a829d090e00ac084803b0002055402a8813060501560aa850b00fe22a402a814d03a203e4129804726860c542358545102a03a443e85f70fde198c35581fb0dc2581202ac39f01f1013e049804f02aa2f6c1bf404f829a024c00086a3002200ec01c80f88077160c119403982aa08540e84031894e1202011c003004602f4008c01100460304049401180460b4c04e80b7002207440189207008e07042859343102a22dc0058813115211ac626848108fe151c2a18039044a2ec41259343102622a424085f724de0aec0b082f525f609b201cc14905422b64ae7842b03b500c60e09343102622a490393aa8047030c2868011000600c406580230a163f1425e80391e7e199479c84a700763c1c56c95051dea15749d5936f146900ee235800300fe162421582f1099622d477a88ab2aee054c052847e8073004400180d92686205445b8801102622a4937804700062ec4626848108fe4eac036824b0bee150409985770aba28d47ac8f1d1df64bec15d8f44804702dc00180231f8a3d9a011c0310196000c05b8f410a1a12f47ad80b7000632e46d3801108d6141425380751e062b6478a8039116a22e4454842b10062064240847f0cd2199cacc953325aa17fc2a1811d049e095c0114039800602dc00880751e06054c88c8a348063032c00180b7019238cc7e28e3d000638fcaaf8e370786000c71f86e50cca0ad428685810b1238b40df83c90bad004600897ed0022055c00c80c1244200c40aa803902fa2f6c0b64039805a) (q (ReplayFast.packedGroup 6 0x193432a85f5035a1fa2017c1c70baa1f3c03380b925de071cb868515005617543e785d30b1e164403380bb0166074405c89df002a00bc2bc857d137615642518743008200cc021c5f724961494126820102ca04040a84041838e14542e9858f0b225c34033802f005617543e781470af215643a180490c7a49b46a9810b067500be01580ad017600ba019c05b0be900be0e385150ba6163c03380b303a202e400a85790afa128c25b811326ae45fc32c87070a4a0594095824927860542015c067038e17543e785150ba6163c2c880b92a0a0054b8680b3010a052ca55815302ba018407291fb232e4bbc05683ef008612dc98c865c802b02ec00a802b005e285c11a82d30a4900be015805f002a15740e3970d00ce02cc28a80ad0172519c74b824d0402059409582490a0601f414192d1009a203440289e711665b948d292f1094216042fb803280570104017805f0ade005429b81c72e1a019c28a85690ab60b0c01e802b0f5a1d0caf381f1042e01246a9810b044e08ac325972e80931164232926d23f500ae033805f005e14dc02082c30ad2071cb86851500561f7c3f483190f8e11943a191fb24da085a015c05f005e005402085370ab600ac17a81c72e1a019c16193fb0a2a15bc01e80b90ad2012422c846503c21f6c0ea91fb02324dfc97781030426089a024cad90a2a02146a987e30216172c58e810f0091010602081c72e1a00bc02f87330ebe1d8c2b4856d0e0e1fa4330825f251501060e3970d0a2a00bc02f8733017202b43b180150aba019c05985251d2e0934100816502560924281807d25a2013440288b32dca12849788581006718b425188852c1e045200ac041005e017c03380850ada188c00a831f0e7e014403c8656802b071c033817f30ba1f1c28a84d12c1e134c3119221005e017c2b693dd0ade02e42b480b303a2010429b855d2e1a0bec11596c12cd60734316863d0dc21f6c13b837b1aa64f4c0bc82f50066013402c8075116a201c937808d05b24bec00a403382ea05b4019828080eb1284262850304b9016616a8385050202442628059100900be5e280ad017201b4059802f008a007c02f855d03ea018c07c805380a60742031c1c70b2646f40bb95c724b1014e05e867b00a6201440488b3100222ac0e2803f894e4bc49e8849e805f02cc0e8809900be019c05c80f90a4a15a40549719038e5c3428a803f09a26174b0787c700c600bc1644063838e5c3405c80f90a4a02a401f985d0f8e579cb8c84d1038e61743e385152c1e02e403392ef00ea4f7c14c86a10d4a4bb4052403f80be019c05c80f90a4a15a40549719038e5c3428a808502e6579c031859307c2583c9fd92ef00ea1ec49ef82470d3200fc052c7e903c2539a031c02f25160b2421f8180805f579c042823b048a07bc10b87430f62018c3b4802f0436149a02fc1c72e1a019c28a85d30baa13442c8858f0f9e02e402f809f17be0294b8c80bb01f21494af382c925de091407a40a580c2036a04fc0bb0585026604280ad07ea0bbc020803d059e08d40c282c680bf02e40e385150ba6163c042805f01321ccc1fa8041007a156a04cc099038e02e405d80b3015a14542e9858f0b22160426889df2a0a5c3404f835528ce05fc07c409f817a150409182f504fe024440591c30b6a1e8c3d4809f28ce05fc126409fabce49d204cc0b90176024a02fc1c70baa1f3c02f80612e1a02ec04c82c308c20deca55822b27a502660e385d50f9e1454a82970d0ba6164405692310176017c03082f505864a2ca5580991aa60a948f0835d034102660e385150ba617543e780ad00be01842c785912a0a5c3494594ab2bce354c0d0822b25b5019e033869a80eb164c90a406d8a4a03e2012c02500d9019e02782c280bb12cc8f6404f817601d2023c0cb003100e6400935f212a027a000c17d000201740658511019a144427b80390a22032404e403982ce03cc386830d097a011c01c804f2f5a09dc12580668073013400193c10071011e023810c80bb0004288850f014a032c2c180c301e601f401180ab00ba02bc04c96e5100a0324068814125560a0c996809e81330324083405d80ba02ac03e80a50b06000428880990142033cb7292ab100a53dc09c409980021c44332851105061b940c3929924c214cc06e405d81560004287851102fa133427b813501c2035c02692d10966201440488b310021c440bf809900ba094c96140af8192055a055c46b00fa02942c180010a1e144427b80c901560504083815705065b94a5a88050b56022a055c07d0b0602ac05080e12dca201407d808c815711ac03e858325a2201440488b32dda21e440088ab1b4e04d433491af268a00c41168968814b000406580010a2205f40b380f309ee02dc07180a50e1a02ac13b827f28621ed487840ab8e1a059c07980c1019202bc026808d100e12f402380ab00ce00e412597ac81c70004288817d0a1e038c0b380f30182061e14186e50cca01f4187417f8c4601049c54001806e000405680bc800300040be84cd00fa08cc01b826d0b06145c0e081c52dca11b440292d1017201f41c28525004a07dc12e96ed02ca2014a10932d040500060bf809302fe00040e88037015a05f427b80bd038a1c1c18682f504fe023440288b3030e053401d93c501f1061e65d861d01f2019c9fc89688077) (ReplayFast.packedGroup 6 0x4cb440689e700510076141801d15b2007c006932b019203a40ab946b094e04d200ec283003e003433286e524c20324388801d28d6062494287a31a5e03fc25380dc803b0a0c0af800d0b7204fc23097a10fd1004e00f800d003a03dc00980c90235004e006801f002608e40924013801a00d4099804501e64b4440689e70cca545c0098116803b00cc006801f018603cc01092d1101a279c014800d003e007406180f300424b4440591c3101222ac0c18589005e013c0a984bd1b3a03142a09835268a16d404a87a901ba08e406a4033801a02042c48021003e030c079818305060244402803300810086006801f006a051401f8021094e052201fc00d006a007c00e80c301e6060c02485410042022c402880911662004455804b03ea054c0068035028a007c25e81490aee01342ae803e8097003401a8145003e030c0798097278a0522024c145018658b4079401d803e003400e80c301e5007600f800d003a00d4021c145027a00840c28148803b162400685b90086034c02280f325a20a0c0b5925d101a202421289e7104a0074014c035003e003438880ec803b613400e80292dd60a52022c0c3003d010e006801f018603cc9688805003e00342c48081047203a4b728108808308e408396e502ad00d6bf6801e8067032400f402f8196007a015d4ff268900a608e814e804303240ac401f801a00da00ac4a726e5004e23588091156201403e85030b424d12008d3c50299002e261880911562014459804d00624f149a2800b2795003604f8013017600540e3970d00ce02cc28a85b90ad202e4008856f0ada02b4006801f00421dfc4ad895512ba257c45f88711202228c14a8b97164a00a4383852504c201a45bf83610ca22e6c0198d53172600bc1ca8b8b22e62e1c15483bd07f200aa017c12d06f500a600980110ade071c00685b90a2a02cc033970d002a02ec2b480b90ada007c010877f12ba240414a8b25172e257c451895b117e00a4292826100d22dfc1b0802f0067119417991fa805f071c6a98b930fce1fa43e391e1077a0ff4015c44b08362e3a014c00d0b7214540e380b300ce5c3400a80bb002615a405c80110ade15b400f80210efe25744808295173a256c49e80ad0cf60c3414b82f500560a7c5c340218b7214540e380b300ce5c3400a80bb002615a405c80110ade15b4006801f015a02a40428b9f16520a5447f890510e622f445180212516354c5ca802904ea0e545c6802f0fce1fa43e385cb0ebe00cc17a87b907a64fec2088b8880670ef41fe844b08362e42017c7070ca22e848b982a3171100a65cc8d6b17021c1c034852504c1007e056837d003e0a5447f8957117a00a4594802107160e1c9458275179500a61c695450d621de41c78389164e1d1c58f8b2116460d04595401f964a0e3c5cf400d838e5c3428a8013002215bc05685690ada02e405d801500ce16e4006837d06920d340a7883f1086255c45e8905052a007c230928b05ea4fd4010829f013655145f1401f803e30641c78b38803f0e1c1c48b40801b004c008856f015a02e405d80150b7200343bf895312ba257c41d92091202228c14a801f00522ce420f94d3089e0ef4015829f165d00ae0ad8054805316e408e814f02aa10642168425083e057c60d92311815007e056846508c2078417a93f501360a7c5f18b2f16c603c408e813a801b007c0e3970d0a2a004c008856f015a15a42b680b90176005403385b9001a2fec0148c1908c20bd404d829f17e100a65a0811d083e053c41f8841105a22f4450813b0042534c07383bd068e30141df8437182100360e3970d0a2a004c008856f015a15a42b680b90176005403385b9052a23fc45e802125160032010c36306de47ec8cb92ef0cbe1c1c2928da105462fb45988ba700d20982006c5b9052a23f441d801f0172019c006814f0832107c1648bf6801b004c008856f0b720a5448288a3003e02b42b680b9017600540338357023a2cec59a94d3089e003438381811ad61f3c977400d877a00341548b30803f071cb868013002215bc05685690ada02e400a80b30b720aac214971900c24a2c00f834d023a00843bf8b4116760a5448288a329a6113c1de82df05ae2d0cc388b30804310a44ae895f1202228c14a8b3929a6113c1de82df05ae2cfcc388b2e803f10a400f883f108621044ab8859120a228414a802900420fdc1188b411832308416d81628053255c1b0982b04ea0df43bf8c0518320c44014844f184a0b7c3258c2680531dbc01a402197a609cc596401f8852053a008c0bb0172071cb86851500260084056801101f2149418680b303a21c1c25180a90aba0054033829f0be2012c26884d330ba583c3e3924b0e86007c03180292e320114029809327b602f2014c1710591007e033801f00525c64a5b85f48043004405c80a9017600540e3970d0042134403680ad061a023a010c57f02ba004405c80a90176071cb86851526fe583c3e394ab23f608ec122865d01f2492c29240118152071cb868515010a12dc2bf802100f61644008937e8043057425b80a9038e5c3428a84d130ba583c3e394ab23f64c6411d82450cb9004e01780670176071c015970d0baa1f3c28a91fb0afa128c2328d532e32018406d80210026174c2c7859109a202cc0e880b913be00540429463008600cc8fc833a8067))) (q (ReplayFast.packedGroup 5 0x5c012401b802e006a004c0170011000600080170a49007600b8092803302ec00040178172000200ac0b1000300dc25e8017255600040108013003a13b40a28149009a00340a9857f2a3e15f42a0855d0029000601b80c902ce03cc01b8001003a021c0458809100222ac00f8037097a00640b380f30116202c8e18017001a054c2bf80c1234e15042a99835159e15ac04a87a90286037200fc037097a000400c80132b322d249a2401d8002069c01b4019806e143c3808018802f003400e810d006e005c0648012802f02d42c1816701e6007c0118549030a04a400b81490f461ea464980dc804704242538037019604e4032850f0dfa12f4a3c925f027a021c968940f2c5a20242fb8541007100860648036803b007400fc0370192000200ec027006d00660b48528801f4b44406927f0dca581c1298809100201ac1c3806f05060bac159866513ce1a442fd885128864a643d287a7100a4a4403e844b001e22742c288bd2dca098a001c2af049e0baa000c001001a02d2000c0df000219940b380f3002601f42c1850700064b4414186e525322034402880f0f4e1e944f389372dca274405f86912e6a11c4003846f0bee0064463807f0106047c03b4019a5a220344288283250600649ed400fa506581c12987fb00d60bac44c83870566112a001c01301be059c00080f30006003c065803680331fec45d8262801f160c03e80cf001e2014b7280a0801f01cc955813901f64cb2001c01908ba331c0504001806e008c276924302ce008c00e8583001e03cc0098001021a117406640018026037c0b380f3004600742c1800f09b61c242768001272a1ab430e801f0f6a000a00fc70900024e542fb808d101222ac014810c8003160c00f854109b212f4000870904ee023440591c30042015c3d191c70b6659a40c6802f26be04da017c3fb018e351c09840219016470c40488ab101a214493f880f100a09dc2a085830bee187401091c70b6659a40bc818d005e05bc075813301b204441f98d46805f2024455802980620332010c2770a0e01f43a8810d08d60c4c01880bf0a86162c0828095014219ac394825301de325c3fc94d70419007e26d84bd00021c2427680cb003e09dc0468809101622ac8e185af0f461a9c2fb84830219007e26d93950d5a17dc30e87a30b5e23bc47a88ab101e120c07e93d7019d003e25e80010e1203cc30d800f0a82007c02b93950f4609dc10285ae803f1c2402e4001800251e200ec023016a3f1401b4013813a02ec0e8400d801a3f1400f400d80260034023801e80270034009804501e62b6401a801f0086004c56c8035001a0224141801d01d6) (q (ReplayFast.packedGroup 4 0x470c0c48011000a2b3c3d18707074a0c6439d812100450006012801300121bec0e08003003a00243708015011a203493f9607100a01f4000823304da07240de866501464a64b76874f0f4a029a001c019004a0034119800b04da004c00e800b0002003400486e10886000c006801b0381000e968880d126e49fc4f388050506160c03e85072dda000cb7286652a2e5cd48d280070f461e9c00787e300e24c12005c443000a004c00e808900fa0034186870700661fa404587a31016203c481801f2386005c56780f90a920c4c05f802d0016009a00fccbb0041005e017823f030a06e200ac017002a0004136801d04fa05840a64015802a005e00c801e802704bc009400f801e005a010c12f0041006e002801a806700440cb403180220892017c011043d00b6008821880530044107402780220672011c57f0cc20e7432b8575024e462a00bc019003900460e280170046004200bc001005a004c25380270022105c0bd803d02a618a409182f5001a0014481802d002601342bc855d002e126c45a8807012202f2013c001002200340028903005a004c253804d0a8211fc45388b312d20004316847f1162200c01680130c3a1c1c9f186588023007401289bb005a004c00880f8804b05ec05e4023aefe03e200bc0170135008600b803a803f) (ReplayFast.packedGroup 2 0x320034000801f000205ec00180290256152412c858300260c3401980050f4600ac0ba4005802200040bd800500060c34019825905b2141c38380290256152400983a50e720484acd8175094601349a293732b520c2a001c0f90062004c0c281b900624efc25196450bee152400094f71016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42441 : (runProg 6 (evenMask 217) (s42441,get4 s42441 0) p42441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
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
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6415 := (m.poolC false [20, 34] [58] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h2 h8 h21 h38 h46 h52 h72 h80 h85 h99 h108 h116 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u128 (R u108 (R u80 Z2480 80) 108) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s42441 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3353,Z7205,(R u1 Z8 1)⟩,⟨Z896,Z4232,Z896,Z896⟩,⟨Z1538,Z5606,Z1538,Z1538⟩,⟨Z2560,(R Z6581 u99 99),Z2560,Z2560⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3579,Z7351,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1110,Z4456,Z1110,Z1110⟩,⟨(R (R Z1735 u2 2) u38 38),Z6038,(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨Z2757,(R (R Z6793 u21 21) u85 85),Z2757,Z2757⟩⟩,⟨⟨Z491,Z3762,(R (R (R Z7597 u21 21) u85 85) u99 99),Z491⟩,⟨Z1240,Z4690,Z1240,Z1240⟩,⟨(R u37 Z1969 37),Z6189,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u128 Z2893 128),Z6914,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z679,Z3930,Z679,Z679⟩,⟨(R u27 Z1397 27),(R Z5205 u124 124),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2276,(R (R Z6408 u21 21) u85 85),Z2276,Z2276⟩,⟨Z3105,Z7056,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3412,Z7230,(R u65 Z26 65)⟩,⟨Z930,Z4290,Z930,Z930⟩,⟨(R u27 Z1560 27),(R (R Z5771 u112 112) u124 124),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2582 116),Z6624,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R Z323 u8 8),Z3618,(R (R Z7491 u21 21) u85 85),(R Z323 u8 8)⟩,⟨(R Z1143 u85 85),Z4516,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1791,(R Z6067 u99 99),Z1791,Z1791⟩,⟨Z2795,(R (R Z6816 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨(R u27 Z524 27),Z3805,Z7649,(R u27 Z524 27)⟩,⟨Z1307,Z4924,Z1307,Z1307⟩,⟨(R (R Z2034 u8 8) u38 38),Z6239,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u57 Z2924 57),Z6954,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z722 u110 110),Z4100,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1447,(R Z5300 u124 124),Z1447,Z1447⟩,⟨(R u46 Z2335 46),(R (R Z6438 u21 21) u85 85),(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨Z3155,Z7093,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3465,Z7267,(R u65 Z71 65)⟩,⟨(R u91 Z977 91),Z4336,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1598 91),Z5975,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2646 u99 99),Z6731,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z3661,(R Z7522 u99 99),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1184,Z4568,Z1184,Z1184⟩,⟨(R u37 Z1879 37),Z6114,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2821,Z6845,Z2821,Z2821⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3832,(R Z7703 u99 99),(R (R Z591 u16 16) u44 44)⟩,⟨Z1355,(R (R Z5039 u112 112) u124 124),Z1355,Z1355⟩,⟨Z2117,Z6287,Z2117,Z2117⟩,⟨(R u121 Z2944 121),Z6980,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u80 Z755 80),Z4142,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1502,Z5352,Z1502,Z1502⟩,⟨Z2392,Z6475,Z2392,Z2392⟩,⟨(R Z3234 u64 64),Z7118,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3538,(R (R Z7322 u21 21) u85 85),(R u65 Z126 65)⟩,⟨(R u116 Z1022 116),(R Z4396 u112 112),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5996 u99 99),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R (R u116 Z2699 116) u124 124),Z6753,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨(R u65 Z443 65),Z3718,(R (R (R Z7569 u21 21) u85 85) u99 99),(R u65 Z443 65)⟩,⟨Z1212,Z4648,Z1212,Z1212⟩,⟨(R u101 Z1899 101),Z6140,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2859,Z6889,Z2859,Z2859⟩⟩,⟨⟨Z619,Z3866,(R Z7789 u99 99),Z619⟩,⟨(R u91 Z1379 91),Z5091,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2188,(R Z6367 u99 99),Z2188,Z2188⟩,⟨(R u121 Z2979 121),Z7014,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4180 u124 124),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1519,Z5432,Z1519,Z1519⟩,⟨Z2488,Z6523,Z2488,Z2488⟩,⟨(R u128 (R Z3312 u124 124) 128),Z7150,(R u128 (R Z3312 u124 124) 128),(R u128 (R Z3312 u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3375,Z7212,(R u1 Z13 1)⟩,⟨(R Z906 u2 2),Z4248,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1543,Z5648,Z1543,Z1543⟩,⟨(R Z2565 u52 52),(R Z6590 u99 99),(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z247,Z3593,Z7359,Z247⟩,⟨Z1114,Z4472,Z1114,Z1114⟩,⟨Z1759,(R (R Z6051 u21 21) u85 85),Z1759,Z1759⟩,⟨Z2764,(R Z6797 u99 99),Z2764,Z2764⟩⟩,⟨⟨Z501,Z3776,(R (R Z7607 u21 21) u85 85),Z501⟩,⟨(R u72 Z1246 72),Z4704,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u37 Z1973 37),Z6196,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u116 Z2897 116),Z6921,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u46 Z689 46),Z4052,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u27 Z1401 27),(R Z5219 u124 124),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R (R Z6412 u21 21) u85 85),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u57 Z3112 57),Z7060,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3432,Z7238,(R u65 Z31 65)⟩,⟨Z934,(R Z4301 u124 124),Z934,Z934⟩,⟨(R u27 Z1570 27),(R Z5919 u99 99),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2587,Z6713,Z2587,Z2587⟩⟩,⟨⟨Z352,Z3633,(R (R Z7498 u21 21) u85 85),Z352⟩,⟨Z1147,Z4530,Z1147,Z1147⟩,⟨Z1825,Z6071,Z1825,Z1825⟩,⟨Z2801,Z6821,Z2801,Z2801⟩⟩,⟨⟨(R u91 Z550 91),Z3813,(R Z7657 u99 99),(R u91 Z550 91)⟩,⟨Z1329,(R Z4934 u124 124),Z1329,Z1329⟩,⟨(R Z2058 u112 112),Z6247,(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R u57 Z2929 57),(R (R Z6961 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z739,(R Z4112 u124 124),Z739,Z739⟩,⟨(R Z1469 u21 21),Z5326,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u46 Z2342 46),(R (R Z6442 u21 21) u85 85),(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨(R u46 Z3178 46),(R (R (R Z7098 u21 21) u85 85) u99 99),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3483,Z7285,(R u1 Z90 1)⟩,⟨Z985,Z4348,Z985,Z985⟩,⟨(R Z1628 u64 64),(R (R Z5979 u21 21) u85 85),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u116 Z2679 116),Z6736,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3670,(R Z7531 u99 99),(R u80 (R u72 Z397 72) 80)⟩,⟨(R Z1196 u85 85),Z4584,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1885 37),Z6124,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2829,(R Z6853 u99 99),Z2829,Z2829⟩⟩,⟨⟨(R u80 Z596 80),Z3839,(R Z7738 u99 99),(R u80 Z596 80)⟩,⟨(R u27 Z1363 27),Z5069,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u46 Z2135 46),(R (R Z6352 u21 21) u85 85),(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u57 Z2948 57),Z6990,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 Z760 80),Z4150,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1506,Z5362,Z1506,Z1506⟩,⟨Z2403,Z6483,Z2403,Z2403⟩,⟨(R u128 Z3241 128),Z7126,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨Z161,Z3545,(R (R Z7329 u21 21) u85 85),Z161⟩,⟨(R u116 Z1028 116),Z4408,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1659,Z6000,Z1659,Z1659⟩,⟨(R u37 Z2708 37),Z6759,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z460,Z3724,(R (R Z7576 u21 21) u85 85),Z460⟩,⟨(R Z1222 u8 8),(R Z4660 u112 112),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1904 101),Z6158,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2875,Z6893,Z2875,Z2875⟩⟩,⟨⟨Z642,Z3875,Z7815,Z642⟩,⟨(R u91 Z1383 91),(R Z5099 u124 124),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2203 108),Z6384,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R Z2998 u124 124),Z7037,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u1 Z833 1),Z4188,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1525,Z5452,Z1525,Z1525⟩,⟨(R u57 Z2499 57),(R Z6536 u99 99),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R u128 (R (R Z3316 u112 112) u124 124) 128),Z7174,(R u128 (R (R Z3316 u112 112) u124 124) 128),(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3382,(R (R Z7217 u21 21) u85 85),(R (R u1 Z18 1) u2 2)⟩,⟨Z918,Z4264,Z918,Z918⟩,⟨Z1548,(R (R Z5690 u112 112) u124 124),Z1548,Z1548⟩,⟨(R u116 Z2571 116),(R Z6595 u99 99),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R (R Z272 u2 2) u38 38),Z3599,(R Z7367 u99 99),(R (R Z272 u2 2) u38 38)⟩,⟨Z1134,(R Z4488 u112 112),Z1134,Z1134⟩,⟨Z1763,Z6055,Z1763,Z1763⟩,⟨(R Z2776 u38 38),Z6804,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z508,Z3784,(R (R Z7625 u21 21) u85 85),Z508⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4716,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1988 101),Z6201,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u128 (R u116 Z2902 116) 128),Z6927,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨(R u80 Z699 80),Z4072,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1420,(R Z5255 u124 124),Z1420,Z1420⟩,⟨(R u101 Z2316 101),(R (R (R Z6416 u21 21) u85 85) u99 99),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3132 121),(R (R Z7082 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3437,Z7249,(R u65 Z63 65)⟩,⟨(R u27 Z941 27),Z4312,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1584 91),Z5960,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2613,(R (R Z6718 u21 21) u85 85),Z2613,Z2613⟩⟩,⟨⟨(R u72 Z383 72),Z3641,Z7504,(R u72 Z383 72)⟩,⟨Z1156,Z4540,Z1156,Z1156⟩,⟨(R (R Z1844 u44 44) u52 52),Z6084,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2805,Z6829,Z2805,Z2805⟩⟩,⟨⟨Z560,Z3818,Z7665,Z560⟩,⟨Z1344,(R Z4963 u124 124),Z1344,Z1344⟩,⟨(R u57 Z2076 57),Z6254,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2933 121),(R (R Z6968 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z746 u16 16),Z4124,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1483,Z5338,Z1483,Z1483⟩,⟨(R u46 (R Z2351 u38 38) 46),(R Z6457 u99 99),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨(R u128 Z3195 128),(R (R Z7105 u21 21) u85 85),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,Z7310,(R u1 Z100 1)⟩,⟨Z1000,Z4363,Z1000,Z1000⟩,⟨(R (R Z1632 u16 16) u64 64),Z5986,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u116 Z2686 116),Z6740,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u1 Z408 1),Z3692,Z7541,(R u1 Z408 1)⟩,⟨(R Z1200 u85 85),Z4608,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1891 101),Z6130,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2841,Z6861,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z603 80),Z3854,Z7746,(R u80 Z603 80)⟩,⟨(R u27 Z1367 27),Z5076,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2145 108),Z6356,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2952 57),Z6998,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z768,(R Z4162 u112 112),Z768,Z768⟩,⟨Z1510,(R Z5383 u112 112),Z1510,Z1510⟩,⟨(R Z2429 u112 112),Z6488,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3251,Z7134,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3564,(R Z7334 u99 99),(R (R Z167 u2 2) u8 8)⟩,⟨(R u116 Z1034 116),Z4424,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6020,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 Z2729 101),Z6767,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z471,Z3746,(R (R Z7583 u21 21) u85 85),Z471⟩,⟨(R u72 Z1230 72),Z4674,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u101 Z1937 101),Z6178,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R (R Z2885 u52 52) u64 64),Z6901,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨Z666,Z3881,Z666,Z666⟩,⟨(R u91 Z1388 91),Z5111,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2258 108),Z6394,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7042,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u65 Z866 65),Z4204,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1530,(R (R Z5491 u112 112) u124 124),Z1530,Z1530⟩,⟨(R u121 Z2523 121),Z6560,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3322,Z7178,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,(R (R Z7224 u21 21) u85 85),(R u65 Z22 65)⟩,⟨Z924,Z4272,Z924,Z924⟩,⟨Z1553,(R (R Z5735 u112 112) u124 124),Z1553,Z1553⟩,⟨(R u116 Z2578 116),Z6618,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z300,Z3614,Z7389,Z300⟩,⟨Z1139,Z4500,Z1139,Z1139⟩,⟨Z1786,Z6063,Z1786,Z1786⟩,⟨Z2783,(R (R (R Z6809 u21 21) u85 85) u99 99),Z2783,Z2783⟩⟩,⟨⟨Z512,Z3791,Z7641,Z512⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4732,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2011,Z6214,Z2011,Z2011⟩,⟨(R u57 Z2917 57),Z6947,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u80 Z708 80),Z4088,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u91 Z1425 91),(R Z5274 u124 124),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2325 u110 110),(R (R Z6420 u21 21) u85 85),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u121 Z3142 121),(R Z7086 u99 99),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3446,(R Z7257 u99 99),(R u65 Z67 65)⟩,⟨(R u27 Z956 27),Z4324,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u91 Z1591 91),Z5965,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2619 u52 52),Z6723,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z3651,Z7512,(R u80 (R u72 Z387 72) 80)⟩,⟨Z1168,Z4556,Z1168,Z1168⟩,⟨(R u108 Z1859 108),Z6095,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2811,Z6837,Z2811,Z2811⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3825,(R Z7688 u99 99),(R (R Z587 u16 16) u44 44)⟩,⟨Z1351,(R Z5005 u112 112),Z1351,Z1351⟩,⟨(R u121 Z2096 121),Z6261,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2940 121),(R Z6973 u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 Z751 80),Z4132,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1498 u85 85),(R Z5345 u112 112),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2382,Z6461,Z2382,Z2382⟩,⟨(R Z3209 u110 110),Z7110,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3510,Z7317,(R u65 Z115 65)⟩,⟨(R Z1011 u52 52),Z4376,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5992,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R (R u116 Z2695 116) u124 124),Z6748,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨Z429,Z3701,Z7559,Z429⟩,⟨Z1205,Z4626,Z1205,Z1205⟩,⟨(R u101 Z1895 101),(R Z6136 u99 99),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2855,Z6884,Z2855,Z2855⟩⟩,⟨⟨(R u80 Z608 80),Z3861,(R Z7771 u99 99),(R u80 Z608 80)⟩,⟨(R u27 Z1375 27),Z5086,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u108 Z2159 108),Z6362,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2956 57),(R Z7006 u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 Z806 80),Z4170,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1514,(R Z5416 u124 124),Z1514,Z1514⟩,⟨(R Z2433 u112 112),Z6496,(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨(R u128 Z3294 128),(R Z7142 u99 99),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3574,Z7341,(R u72 Z186 72)⟩,⟨Z1106,(R Z4444 u112 112),Z1106,Z1106⟩,⟨Z1712,Z6030,Z1712,Z1712⟩,⟨(R u101 Z2740 101),Z6771,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z480 u2 2),Z3752,(R (R Z7589 u21 21) u85 85),(R Z480 u2 2)⟩,⟨Z1236,(R Z4682 u124 124),Z1236,Z1236⟩,⟨(R u37 Z1959 37),Z6185,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2889,Z6907,Z2889,Z2889⟩⟩,⟨⟨Z671,Z3885,Z671,Z671⟩,⟨(R u91 Z1392 91),(R Z5174 u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R Z6404 u21 21) u85 85),(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),Z7050,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z887,Z4220,Z887,Z887⟩,⟨Z1534,(R Z5568 u112 112),Z1534,Z1534⟩,⟨Z2547,(R Z6569 u99 99),Z2547,Z2547⟩,⟨Z3339,Z7186,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3359,(R Z7206 u99 99),(R u1 Z9 1)⟩,⟨Z898,Z4236,Z898,Z898⟩,⟨Z1539,Z5613,Z1539,Z1539⟩,⟨Z2561,(R Z6582 u99 99),Z2561,Z2561⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3583,(R Z7353 u99 99),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1111,(R Z4460 u124 124),Z1111,Z1111⟩,⟨(R (R Z1737 u2 2) u38 38),Z6046,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨Z2758,Z6794,Z2758,Z2758⟩⟩,⟨⟨Z495,Z3763,(R (R (R Z7600 u21 21) u85 85) u99 99),Z495⟩,⟨(R u72 Z1241 72),Z4692,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u37 Z1970 37),Z6190,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u128 Z2894 128),Z6915,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u46 Z680 46),(R Z3946 u112 112),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u27 Z1398 27),Z5206,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z6409 u21 21) u85 85),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u57 Z3106 57),Z7057,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3413,Z7233,(R u65 Z27 65)⟩,⟨Z931,Z4292,Z931,Z931⟩,⟨(R u27 Z1564 27),(R Z5829 u124 124),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2583 116),Z6682,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R Z324 u8 8),Z3619,(R (R (R Z7492 u21 21) u85 85) u99 99),(R Z324 u8 8)⟩,⟨(R Z1144 u85 85),Z4520,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1818,(R Z6068 u99 99),Z1818,Z1818⟩,⟨Z2797,Z6818,Z2797,Z2797⟩⟩,⟨⟨(R u27 Z529 27),Z3809,Z7650,(R u27 Z529 27)⟩,⟨Z1321,Z4926,Z1321,Z1321⟩,⟨(R (R Z2035 u8 8) u38 38),Z6240,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z2925 57),Z6956,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z724,Z4104,Z724,Z724⟩,⟨Z1450,Z5313,Z1450,Z1450⟩,⟨(R u46 Z2336 46),(R (R Z6439 u21 21) u85 85),(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨Z3158,(R (R Z7095 u21 21) u85 85),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z87,Z3467,Z7269,Z87⟩,⟨(R u91 Z979 91),Z4340,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1606,Z5976,Z1606,Z1606⟩,⟨(R u116 Z2674 116),Z6732,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3663,Z7523,(R u80 (R u72 Z394 72) 80)⟩,⟨Z1193,Z4572,Z1193,Z1193⟩,⟨(R u37 Z1880 37),(R (R Z6117 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2824,Z6846,Z2824,Z2824⟩⟩,⟨⟨(R u80 Z592 80),Z3833,Z7724,(R u80 Z592 80)⟩,⟨Z1356,(R Z5051 u124 124),Z1356,Z1356⟩,⟨(R u46 Z2122 46),(R (R Z6349 u21 21) u85 85),(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z2945 121),Z6982,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 Z757 80),Z4144,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1503,(R Z5356 u112 112),Z1503,Z1503⟩,⟨Z2395,Z6476,Z2395,Z2395⟩,⟨(R Z3236 u64 64),(R Z7119 u99 99),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3539,(R (R (R Z7323 u21 21) u85 85) u99 99),(R Z139 u99 99)⟩,⟨(R u116 Z1025 116),Z4398,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u128 Z1650 128),Z5997,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2700,Z6754,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z447 65),Z3719,(R (R Z7570 u21 21) u85 85),(R u65 Z447 65)⟩,⟨Z1214,(R Z4650 u112 112),Z1214,Z1214⟩,⟨(R u101 Z1901 101),Z6150,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2862,Z6890,Z2862,Z2862⟩⟩,⟨⟨Z621,Z3868,(R Z7794 u99 99),Z621⟩,⟨(R u91 Z1380 91),(R Z5095 u112 112),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2193 u44 44),Z6369,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2980 121),Z7028,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4182,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1520,(R Z5436 u112 112),Z1520,Z1520⟩,⟨(R u57 Z2490 57),Z6526,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u128 (R (R Z3313 u112 112) u124 124) 128),Z7164,(R u128 (R (R Z3313 u112 112) u124 124) 128),(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3376,Z7213,(R u1 Z15 1)⟩,⟨(R Z908 u2 2),Z4252,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1544,(R Z5656 u112 112),Z1544,Z1544⟩,⟨(R Z2567 u52 52),(R Z6591 u99 99),(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3595,Z7360,(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨Z1115,Z4476,Z1115,Z1115⟩,⟨Z1760,(R (R Z6052 u21 21) u85 85),Z1760,Z1760⟩,⟨Z2766,Z6798,Z2766,Z2766⟩⟩,⟨⟨Z504,Z3778,(R (R Z7609 u21 21) u85 85),Z504⟩,⟨(R u72 Z1247 72),Z4708,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u37 Z1974 37),(R Z6197 u99 99),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u116 Z2898 116),Z6922,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u46 Z690 46),Z4056,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u27 Z1402 27),(R Z5240 u112 112),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2290 37),(R (R (R Z6413 u21 21) u85 85) u99 99),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3117 57),Z7063,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3433,(R Z7239 u99 99),(R u65 Z32 65)⟩,⟨Z935,(R Z4303 u124 124),Z935,Z935⟩,⟨(R u27 Z1571 27),Z5954,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2592,Z6714,Z2592,Z2592⟩⟩,⟨⟨(R u72 Z380 72),Z3635,(R (R Z7499 u21 21) u85 85),(R u72 Z380 72)⟩,⟨Z1148,Z4532,Z1148,Z1148⟩,⟨Z1831,Z6072,Z1831,Z1831⟩,⟨Z2802,Z6824,Z2802,Z2802⟩⟩,⟨⟨(R u91 Z554 91),Z3814,(R Z7658 u99 99),(R u91 Z554 91)⟩,⟨Z1330,Z4935,Z1330,Z1330⟩,⟨Z2064,Z6248,Z2064,Z2064⟩,⟨(R u121 Z2930 121),(R (R (R Z6962 u21 21) u85 85) u99 99),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z742,Z4116,Z742,Z742⟩,⟨Z1470,Z5327,Z1470,Z1470⟩,⟨(R u46 Z2345 46),(R (R Z6443 u21 21) u85 85),(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R Z3180 u64 64),(R (R Z7099 u21 21) u85 85),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3486,Z7290,(R u1 Z91 1)⟩,⟨Z989,Z4352,Z989,Z989⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5980 u21 21) u85 85),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u116 Z2680 116),Z6737,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z3689,(R Z7534 u99 99),(R u80 (R u72 Z399 72) 80)⟩,⟨(R Z1197 u85 85),Z4588,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6126,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2830,(R Z6854 u99 99),Z2830,Z2830⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z3840,(R Z7739 u99 99),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u27 Z1364 27),Z5073,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u46 Z2136 46),Z6353,(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨(R u57 Z2949 57),(R Z6992 u99 99),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z763,Z4152,Z763,Z763⟩,⟨Z1507,(R Z5370 u124 124),Z1507,Z1507⟩,⟨Z2420,Z6484,Z2420,Z2420⟩,⟨(R u128 Z3245 128),(R Z7128 u99 99),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3546,(R (R Z7330 u21 21) u85 85),(R (R Z162 u2 2) u8 8)⟩,⟨(R u116 Z1030 116),(R Z4412 u124 124),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6009,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2712 37),Z6761,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z462,Z3742,(R (R Z7578 u21 21) u85 85),Z462⟩,⟨(R Z1224 u8 8),(R (R Z4664 u112 112) u124 124),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1932 101),Z6160,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R (R Z2880 u52 52) u64 64),Z6896,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨Z643,Z3876,Z7846,Z643⟩,⟨(R u91 Z1384 91),Z5100,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2222 u99 99),Z6389,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7039,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u1 Z840 1),Z4192,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1526,Z5462,Z1526,Z1526⟩,⟨(R u57 Z2503 57),Z6538,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3317,(R (R Z7175 u21 21) u85 85),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3384,(R (R (R Z7218 u21 21) u85 85) u99 99),(R u65 Z19 65)⟩,⟨Z920,Z4268,Z920,Z920⟩,⟨Z1549,Z5703,Z1549,Z1549⟩,⟨Z2573,(R Z6596 u99 99),Z2573,Z2573⟩⟩,⟨⟨(R u72 Z284 72),Z3602,(R Z7368 u99 99),(R u72 Z284 72)⟩,⟨Z1136,Z4490,Z1136,Z1136⟩,⟨Z1771,Z6058,Z1771,Z1771⟩,⟨(R Z2777 u38 38),(R (R Z6806 u21 21) u85 85),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z509,Z3786,(R (R Z7630 u21 21) u85 85),Z509⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4720,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1998 101),Z6202,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u128 (R u116 Z2903 116) 128),Z6929,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨(R u80 Z700 80),Z4076,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1421 91),(R Z5261 u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2317 101),(R (R Z6417 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3136 121),Z7083,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3439,Z7252,(R u65 Z64 65)⟩,⟨(R u27 Z945 27),Z4316,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1585 91),Z5961,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2615 u52 52),Z6719,(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3642,Z7507,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1157,(R Z4544 u124 124),Z1157,Z1157⟩,⟨(R u108 Z1855 108),Z6092,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2806,(R Z6830 u99 99),Z2806,Z2806⟩⟩,⟨⟨Z565,Z3820,Z7679,Z565⟩,⟨Z1345,Z4975,Z1345,Z1345⟩,⟨(R u57 Z2080 57),(R Z6257 u99 99),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2934 121),(R (R Z6969 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4126,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1494 u85 85),Z5340,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u46 (R Z2353 u38 38) 46),(R Z6458 u99 99),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R u128 Z3197 128),Z7107,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3496,(R Z7311 u99 99),(R u1 Z101 1)⟩,⟨Z1001,Z4364,Z1001,Z1001⟩,⟨(R u80 Z1635 80),Z5989,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u116 Z2689 116),Z6743,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3694,Z7543,(R u1 Z411 1)⟩,⟨Z1201,(R Z4612 u124 124),Z1201,Z1201⟩,⟨(R u101 Z1892 101),Z6132,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2850,Z6875,Z2850,Z2850⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z3858,Z7760,(R u108 (R u80 Z604 80) 108)⟩,⟨(R u27 Z1368 27),Z5077,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2147 108),Z6358,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2953 57),Z6999,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z770,(R Z4164 u112 112),Z770,Z770⟩,⟨Z1511,(R (R Z5400 u112 112) u124 124),Z1511,Z1511⟩,⟨(R Z2430 u112 112),Z6493,(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3257,Z7135,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3566,Z7335,(R u72 Z173 72)⟩,⟨(R u116 Z1035 116),Z4428,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6022,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2732 101),Z6768,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z472,Z3747,(R (R Z7585 u21 21) u85 85),Z472⟩,⟨Z1232,Z4676,Z1232,Z1232⟩,⟨(R u101 Z1938 101),Z6180,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u116 Z2886 116),(R (R Z6904 u21 21) u85 85),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z668,Z3882,Z668,Z668⟩,⟨(R u91 Z1389 91),Z5144,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2264 108),(R (R Z6401 u21 21) u85 85),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7043,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4208,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1531,(R Z5503 u124 124),Z1531,Z1531⟩,⟨(R u121 Z2529 121),Z6561,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3323,(R Z7179 u99 99),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3401,(R (R Z7225 u21 21) u85 85),(R u65 Z23 65)⟩,⟨Z926,Z4276,Z926,Z926⟩,⟨(R u27 Z1554 27),(R Z5737 u112 112),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2579 116),Z6619,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨Z317,Z3615,Z7395,Z317⟩,⟨Z1140,(R Z4504 u124 124),Z1140,Z1140⟩,⟨Z1787,Z6064,Z1787,Z1787⟩,⟨Z2790,(R (R Z6810 u21 21) u85 85),Z2790,Z2790⟩⟩,⟨⟨(R u27 Z515 27),Z3792,(R Z7643 u99 99),(R u27 Z515 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4906,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2028,Z6224,Z2028,Z2028⟩,⟨(R u57 Z2918 57),Z6949,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u80 Z709 80),Z4092,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u91 Z1426 91),(R Z5292 u112 112),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u46 Z2330 46),(R (R Z6429 u21 21) u85 85),(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨(R u121 Z3144 121),Z7087,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3460,(R Z7260 u99 99),(R u65 Z68 65)⟩,⟨(R u91 Z967 91),Z4327,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1592 91),Z5966,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2621 116),Z6726,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3652,(R Z7513 u99 99),(R u80 (R u72 Z388 72) 80)⟩,⟨(R Z1170 u21 21),Z4560,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u116 Z1860 116),Z6102,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2813,(R Z6839 u99 99),Z2813,Z2813⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3828,Z7694,(R (R Z588 u16 16) u44 44)⟩,⟨Z1352,(R Z5009 u124 124),Z1352,Z1352⟩,⟨(R u121 Z2102 121),Z6264,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2941 121),Z6974,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 Z752 80),Z4134,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R Z1499 u85 85),Z5348,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2383,Z6463,Z2383,Z2383⟩,⟨Z3211,Z7113,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3512,Z7318,(R u65 Z116 65)⟩,⟨(R Z1014 u52 52),Z4380,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u80 Z1644 80),(R Z5993 u99 99),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 Z2696 116),Z6750,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3706,Z7564,(R u65 Z434 65)⟩,⟨Z1206,Z4632,Z1206,Z1206⟩,⟨(R u101 Z1896 101),Z6137,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2856,Z6885,Z2856,Z2856⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z3862,(R Z7773 u99 99),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u27 Z1376 27),Z5088,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R Z2168 u110 110),Z6364,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨Z2972,(R Z7007 u99 99),Z2972,Z2972⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4172,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1515,Z5417,Z1515,Z1515⟩,⟨Z2434,(R Z6497 u99 99),Z2434,Z2434⟩,⟨(R u128 Z3299 128),(R Z7143 u99 99),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨Z191,Z3575,Z7343,Z191⟩,⟨Z1107,Z4446,Z1107,Z1107⟩,⟨Z1726,Z6031,Z1726,Z1726⟩,⟨Z2753,Z6774,Z2753,Z2753⟩⟩,⟨⟨(R Z481 u2 2),Z3756,(R (R Z7592 u21 21) u85 85),(R Z481 u2 2)⟩,⟨(R u72 Z1237 72),(R Z4684 u124 124),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u37 Z1960 37),Z6186,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u128 (R u116 Z2890 116) 128),(R Z6908 u99 99),(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨Z676,Z3886,Z676,Z676⟩,⟨(R u91 Z1393 91),Z5188,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R u108 Z2273 108) u124 124),(R (R Z6405 u21 21) u85 85),(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,⟨(R (R Z3075 u44 44) u64 64),Z7051,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z890,Z4224,Z890,Z890⟩,⟨Z1535,(R (R Z5569 u112 112) u124 124),Z1535,Z1535⟩,⟨Z2548,(R Z6570 u99 99),Z2548,Z2548⟩,⟨Z3341,(R (R Z7202 u21 21) u85 85),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3372,Z7207,(R u1 Z10 1)⟩,⟨Z901,Z4240,Z901,Z901⟩,⟨Z1540,(R (R Z5635 u112 112) u124 124),Z1540,Z1540⟩,⟨(R Z2562 u52 52),(R Z6583 u99 99),(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3589,Z7354,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1112,Z4464,Z1112,Z1112⟩,⟨Z1755,Z6048,Z1755,Z1755⟩,⟨Z2760,Z6795,Z2760,Z2760⟩⟩,⟨⟨Z497,Z3764,(R (R (R Z7602 u21 21) u85 85) u99 99),Z497⟩,⟨(R u72 Z1243 72),Z4696,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u37 Z1971 37),Z6191,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2895,(R (R Z6919 u21 21) u85 85),Z2895,Z2895⟩⟩,⟨⟨(R u46 Z681 46),Z3950,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u27 Z1399 27),Z5208,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u46 (R u37 Z2281 37) 46),(R (R Z6410 u21 21) u85 85),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R u57 Z3110 57),Z7058,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3415,Z7235,(R u65 Z28 65)⟩,⟨Z932,Z4296,Z932,Z932⟩,⟨(R u27 Z1565 27),(R (R Z5844 u112 112) u124 124),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2585,Z6684,Z2585,Z2585⟩⟩,⟨⟨Z326,Z3620,(R (R Z7493 u21 21) u85 85),Z326⟩,⟨(R Z1145 u85 85),Z4524,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1819,Z6069,Z1819,Z1819⟩,⟨Z2799,Z6819,Z2799,Z2799⟩⟩,⟨⟨(R u27 Z531 27),Z3810,(R Z7652 u99 99),(R u27 Z531 27)⟩,⟨Z1324,(R Z4930 u112 112),Z1324,Z1324⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z6241 u21 21) u85 85),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u57 Z2926 57),(R (R Z6959 u21 21) u85 85),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z735,Z4107,Z735,Z735⟩,⟨Z1451,Z5316,Z1451,Z1451⟩,⟨(R u46 Z2339 46),(R (R Z6440 u21 21) u85 85),(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨(R u46 Z3166 46),(R (R Z7096 u21 21) u85 85),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩⟩,⟨⟨⟨Z88,Z3477,Z7270,Z88⟩,⟨(R u91 Z980 91),(R Z4344 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1608,(R (R Z5977 u21 21) u85 85),Z1608,Z1608⟩,⟨(R u116 Z2676 116),Z6734,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u72 Z395 72),Z3665,Z7528,(R u72 Z395 72)⟩,⟨Z1194,Z4576,Z1194,Z1194⟩,⟨(R u37 Z1881 37),(R (R Z6118 u21 21) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2825,(R Z6848 u99 99),Z2825,Z2825⟩⟩,⟨⟨Z593,Z3835,(R Z7733 u99 99),Z593⟩,⟨Z1357,Z5058,Z1357,Z1357⟩,⟨(R u46 Z2124 46),(R (R Z6350 u21 21) u85 85),(R u46 Z2124 46),(R u46 Z2124 46)⟩,⟨Z2946,(R Z6983 u99 99),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z758 80),Z4147,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1504,(R Z5360 u124 124),Z1504,Z1504⟩,⟨Z2398,Z6481,Z2398,Z2398⟩,⟨(R u128 Z3239 128),Z7123,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨Z141,Z3540,(R (R Z7324 u21 21) u85 85),Z141⟩,⟨Z1026,Z4400,Z1026,Z1026⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5998,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u37 Z2703 37),(R Z6755 u99 99),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z455,Z3721,(R (R Z7573 u21 21) u85 85),Z455⟩,⟨Z1216,(R Z4652 u112 112),Z1216,Z1216⟩,⟨(R u101 Z1902 101),Z6151,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2863,Z6891,Z2863,Z2863⟩⟩,⟨⟨Z631,Z3873,Z7809,Z631⟩,⟨(R u91 Z1381 91),Z5096,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2197 108),Z6372,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2981 121),Z7029,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4184,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨Z1521,Z5441,Z1521,Z1521⟩,⟨(R u57 Z2493 57),Z6527,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R u128 (R Z3314 u112 112) 128),Z7165,(R u128 (R Z3314 u112 112) 128),(R u128 (R Z3314 u112 112) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3378,(R (R Z7215 u21 21) u85 85),(R u1 Z16 1)⟩,⟨(R Z909 u2 2),Z4256,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨Z1545,(R Z5660 u124 124),Z1545,Z1545⟩,⟨(R u116 Z2568 116),(R Z6592 u99 99),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3596,(R Z7362 u99 99),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨(R Z1117 u21 21),Z4480,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1761,Z6053,Z1761,Z1761⟩,⟨Z2768,Z6801,Z2768,Z2768⟩⟩,⟨⟨Z506,Z3780,(R (R Z7610 u21 21) u85 85),Z506⟩,⟨Z1249,(R Z4710 u124 124),Z1249,Z1249⟩,⟨(R u101 Z1986 101),(R Z6198 u99 99),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u128 Z2899 128),(R Z6923 u99 99),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u46 Z691 46),Z4064,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u27 Z1403 27),(R Z5244 u124 124),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2291 37),(R (R (R Z6414 u21 21) u85 85) u99 99),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3118 57),Z7065,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3434,Z7246,(R u65 Z33 65)⟩,⟨Z936,(R Z4304 u124 124),Z936,Z936⟩,⟨(R u27 Z1572 27),Z5956,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2594,Z6715,Z2594,Z2594⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3637,Z7502,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1154,Z4536,Z1154,Z1154⟩,⟨(R (R Z1839 u44 44) u52 52),Z6081,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2803,Z6826,Z2803,Z2803⟩⟩,⟨⟨(R u91 Z557 91),Z3816,Z7662,(R u91 Z557 91)⟩,⟨Z1331,(R Z4945 u112 112),Z1331,Z1331⟩,⟨(R u57 Z2067 57),Z6249,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2931 121),(R (R Z6963 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z744,Z4120,Z744,Z744⟩,⟨(R Z1472 u21 21),Z5328,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R u46 Z2348 46),Z6454,(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R u128 Z3186 128),(R (R Z7102 u21 21) u85 85),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3489,Z7308,(R u1 Z92 1)⟩,⟨Z992,Z4356,Z992,Z992⟩,⟨(R (R Z1630 u16 16) u64 64),Z5982,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u116 Z2683 116),Z6738,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u72 Z402 72),Z3690,(R Z7536 u99 99),(R u72 Z402 72)⟩,⟨(R Z1198 u85 85),(R Z4596 u112 112),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1889 101),Z6128,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2831,Z6858,Z2831,Z2831⟩⟩,⟨⟨(R u108 Z600 108),Z3841,Z7743,(R u108 Z600 108)⟩,⟨(R u27 Z1365 27),Z5074,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2137,Z6354,Z2137,Z2137⟩,⟨(R u57 Z2950 57),Z6993,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z765,Z4156,Z765,Z765⟩,⟨Z1508,Z5371,Z1508,Z1508⟩,⟨Z2425,Z6485,Z2425,Z2425⟩,⟨(R u128 Z3246 128),Z7129,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3550,Z7332,(R (R Z163 u2 2) u8 8)⟩,⟨(R u116 Z1031 116),Z4416,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6010,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2714 37),Z6762,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z463,Z3743,(R (R (R Z7579 u21 21) u85 85) u99 99),Z463⟩,⟨(R Z1225 u8 8),(R Z4668 u112 112),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1934 101),Z6162,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R Z2881 u52 52) u64 64),Z6898,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨Z647,Z3879,Z647,Z647⟩,⟨(R u91 Z1385 91),Z5101,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2251 108),Z6391,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7040 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z852 u21 21),Z4196,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1528,(R Z5470 u124 124),Z1528,Z1528⟩,⟨(R u57 Z2506 57),Z6540,(R u57 Z2506 57),(R u57 Z2506 57)⟩,⟨Z3319,Z7176,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3385,(R (R Z7219 u21 21) u85 85),(R u65 Z20 65)⟩,⟨Z921,Z4269,Z921,Z921⟩,⟨Z1551,(R Z5710 u112 112),Z1551,Z1551⟩,⟨Z2574,Z6612,Z2574,Z2574⟩⟩,⟨⟨(R u72 Z287 72),Z3603,Z7372,(R u72 Z287 72)⟩,⟨Z1137,Z4492,Z1137,Z1137⟩,⟨Z1773,Z6061,Z1773,Z1773⟩,⟨(R Z2778 u38 38),(R (R Z6807 u21 21) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z510,Z3787,Z7633,Z510⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4724 u124 124),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z1999 101),Z6203,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2915 57),Z6930,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z702,Z4080,Z702,Z702⟩,⟨(R u91 Z1422 91),(R Z5265 u124 124),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2320 101),(R (R Z6418 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3137 121),Z7084,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3441,Z7254,(R u65 Z65 65)⟩,⟨(R u27 Z951 27),Z4318,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u91 Z1586 91),Z5962,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2616 u52 52),Z6721,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u72 Z385 72),Z3644,Z7509,(R u72 Z385 72)⟩,⟨Z1158,Z4548,Z1158,Z1158⟩,⟨(R u116 Z1856 116),Z6093,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2807,Z6834,Z2807,Z2807⟩⟩,⟨⟨Z567,Z3823,Z7680,Z567⟩,⟨Z1347,(R Z4976 u124 124),Z1347,Z1347⟩,⟨Z2086,(R Z6258 u99 99),Z2086,Z2086⟩,⟨(R u121 Z2935 121),Z6971,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z748 u16 16),Z4128,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1495 u85 85),Z5341,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u46 (R Z2354 u38 38) 46),(R Z6459 u99 99),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨(R u128 Z3199 128),Z7108,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3508,Z7312,(R u1 Z103 1)⟩,⟨Z1003,Z4368,Z1003,Z1003⟩,⟨(R u128 Z1636 128),Z5990,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u116 Z2692 116),Z6745,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3696,Z7544,(R u1 Z415 1)⟩,⟨Z1202,Z4616,Z1202,Z1202⟩,⟨(R u101 Z1893 101),(R Z6134 u99 99),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2853,Z6876,Z2853,Z2853⟩⟩,⟨⟨Z605,Z3859,Z7761,Z605⟩,⟨(R u27 Z1371 27),Z5084,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2157 108),Z6359,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2954 57),(R Z7001 u99 99),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z776,Z4166,Z776,Z776⟩,⟨Z1512,(R Z5401 u112 112),Z1512,Z1512⟩,⟨(R Z2431 u112 112),Z6494,(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3263,(R Z7137 u99 99),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3570,Z7338,(R u72 Z174 72)⟩,⟨Z1036,Z4432,Z1036,Z1036⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6023,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2734 101),Z6769,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z475,Z3749,(R (R Z7586 u21 21) u85 85),Z475⟩,⟨(R u72 Z1233 72),Z4678,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u101 Z1941 101),(R (R Z6181 u21 21) u85 85),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u128 Z2887 128),Z6905,(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨Z669,Z3883,Z669,Z669⟩,⟨(R u91 Z1390 91),Z5161,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R Z6402 u21 21) u85 85),(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7044 u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z883,Z4212,Z883,Z883⟩,⟨Z1532,Z5538,Z1532,Z1532⟩,⟨Z2537,Z6562,Z2537,Z2537⟩,⟨Z3327,Z7180,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3403,Z7228,(R u65 Z24 65)⟩,⟨Z927,Z4280,Z927,Z927⟩,⟨(R u27 Z1558 27),Z5748,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2580 116),Z6620,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R Z321 u8 8),Z3616,(R (R Z7489 u21 21) u85 85),(R Z321 u8 8)⟩,⟨Z1141,Z4508,Z1141,Z1141⟩,⟨Z1788,(R Z6065 u99 99),Z1788,Z1788⟩,⟨Z2792,(R (R Z6813 u21 21) u85 85),Z2792,Z2792⟩⟩,⟨⟨(R u27 Z518 27),Z3801,Z7644,(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4917,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2032 u38 38),Z6237,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u57 Z2920 57),(R Z6950 u99 99),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4096 u112 112),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u91 Z1428 91),(R Z5294 u112 112),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u46 Z2332 46),(R (R Z6430 u21 21) u85 85),(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨(R u121 Z3149 121),Z7090,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3462,(R Z7262 u99 99),(R u65 Z69 65)⟩,⟨(R u91 Z971 91),Z4328,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1596 91),Z5973,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2624 116),Z6728,(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3654,Z7519,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1181,(R Z4561 u112 112),Z1181,Z1181⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6106,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2815,Z6840,Z2815,Z2815⟩⟩,⟨⟨(R Z589 u44 44),Z3829,Z7695,(R Z589 u44 44)⟩,⟨Z1353,(R Z5018 u124 124),Z1353,Z1353⟩,⟨(R u121 Z2106 121),Z6284,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2942 121),Z6977,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4136,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1500,(R Z5349 u124 124),Z1500,Z1500⟩,⟨Z2388,Z6464,Z2388,Z2388⟩,⟨(R Z3232 u64 64),Z7115,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3515,(R (R Z7320 u21 21) u85 85),(R u65 Z117 65)⟩,⟨Z1018,Z4384,Z1018,Z1018⟩,⟨(R u80 Z1646 80),(R Z5994 u99 99),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R u116 Z2697 116) u124 124),(R (R Z6751 u21 21) u85 85),(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨(R u65 Z437 65),Z3708,(R (R Z7567 u21 21) u85 85),(R u65 Z437 65)⟩,⟨Z1208,Z4636,Z1208,Z1208⟩,⟨(R u101 Z1897 101),Z6138,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2857,Z6887,Z2857,Z2857⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z3863,(R Z7774 u99 99),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u27 Z1377 27),Z5089,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2170,(R Z6365 u99 99),Z2170,Z2170⟩,⟨(R u121 Z2977 121),Z7011,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4176,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1516,Z5418,Z1516,Z1516⟩,⟨(R u46 Z2437 46),(R Z6498 u99 99),(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨(R u128 Z3305 128),Z7147,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3577,(R Z7344 u99 99),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1108,Z4448,Z1108,Z1108⟩,⟨(R Z1733 u38 38),Z6032,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2754,Z6776,Z2754,Z2754⟩⟩,⟨⟨(R Z484 u2 2),Z3758,(R (R Z7594 u21 21) u85 85),(R Z484 u2 2)⟩,⟨Z1238,Z4686,Z1238,Z1238⟩,⟨(R u37 Z1961 37),Z6187,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u116 Z2891 116),Z6909,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z677,Z3914,Z677,Z677⟩,⟨Z1394,Z5189,Z1394,Z1394⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R Z6406 u21 21) u85 85),(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7054,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z892,(R Z4228 u112 112),Z892,Z892⟩,⟨Z1536,Z5587,Z1536,Z1536⟩,⟨Z2551,(R Z6571 u99 99),Z2551,Z2551⟩,⟨Z3351,Z7203,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3373,Z7210,(R u1 Z11 1)⟩,⟨(R Z904 u2 2),(R Z4244 u124 124),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1541,(R Z5644 u124 124),Z1541,Z1541⟩,⟨(R Z2563 u52 52),(R Z6584 u99 99),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3591,Z7357,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1113,Z4468,Z1113,Z1113⟩,⟨Z1758,(R (R Z6050 u21 21) u85 85),Z1758,Z1758⟩,⟨Z2762,Z6796,Z2762,Z2762⟩⟩,⟨⟨Z498,Z3775,(R (R (R Z7603 u21 21) u85 85) u99 99),Z498⟩,⟨(R u72 Z1244 72),(R Z4700 u124 124),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u37 Z1972 37),Z6194,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u128 (R u116 Z2896 116) 128),Z6920,(R u128 (R u116 Z2896 116) 128),(R u128 (R u116 Z2896 116) 128)⟩⟩,⟨⟨Z688,Z4050,Z688,Z688⟩,⟨(R u27 Z1400 27),(R Z5215 u112 112),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R (R Z6411 u21 21) u85 85),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u57 Z3111 57),(R Z7059 u99 99),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3417,Z7236,(R u65 Z29 65)⟩,⟨Z933,Z4300,Z933,Z933⟩,⟨(R u27 Z1566 27),(R (R Z5847 u112 112) u124 124),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2586,Z6703,Z2586,Z2586⟩⟩,⟨⟨(R u72 Z334 72),Z3632,(R (R Z7496 u21 21) u85 85),(R u72 Z334 72)⟩,⟨(R Z1146 u85 85),(R Z4528 u112 112),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1822,Z6070,Z1822,Z1822⟩,⟨Z2800,(R Z6820 u99 99),Z2800,Z2800⟩⟩,⟨⟨(R u91 Z548 91),Z3811,(R Z7655 u99 99),(R u91 Z548 91)⟩,⟨Z1327,Z4931,Z1327,Z1327⟩,⟨(R u72 Z2056 72),Z6245,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u57 Z2927 57),(R (R Z6960 u21 21) u85 85),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z738,Z4108,Z738,Z738⟩,⟨Z1457,(R Z5324 u124 124),Z1457,Z1457⟩,⟨(R u46 Z2341 46),(R (R Z6441 u21 21) u85 85),(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R u46 Z3175 46),(R (R Z7097 u21 21) u85 85),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3479,Z7284,(R u1 Z89 1)⟩,⟨(R u91 Z982 91),Z4346,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1617,(R (R Z5978 u21 21) u85 85),Z1617,Z1617⟩,⟨(R u116 Z2677 116),(R (R Z6735 u21 21) u85 85),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z3668,Z7529,(R u80 (R u72 Z396 72) 80)⟩,⟨(R Z1195 u85 85),(R Z4580 u124 124),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1883 37),(R (R Z6120 u21 21) u85 85),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2827,(R Z6851 u99 99),Z2827,Z2827⟩⟩,⟨⟨(R u108 Z595 108),Z3837,(R Z7736 u99 99),(R u108 Z595 108)⟩,⟨Z1358,Z5059,Z1358,Z1358⟩,⟨(R u46 Z2134 46),(R (R Z6351 u21 21) u85 85),(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u57 Z2947 57),Z6987,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 Z759 80),Z4148,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1505,Z5361,Z1505,Z1505⟩,⟨Z2401,Z6482,Z2401,Z2401⟩,⟨(R u128 Z3240 128),Z7125,(R u128 Z3240 128),(R u128 Z3240 128)⟩⟩⟩,⟨⟨⟨Z151,Z3543,(R (R Z7327 u21 21) u85 85),Z151⟩,⟨Z1027,Z4404,Z1027,Z1027⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5999,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u37 Z2706 37),Z6756,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z459,Z3722,(R (R Z7575 u21 21) u85 85),Z459⟩,⟨Z1219,(R Z4656 u112 112),Z1219,Z1219⟩,⟨(R u101 Z1903 101),Z6152,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2869,(R Z6892 u99 99),Z2869,Z2869⟩⟩,⟨⟨Z640,Z3874,Z7810,Z640⟩,⟨(R u91 Z1382 91),Z5098,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2200 108),Z6382,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2982 121),Z7034,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z830,Z4186,Z830,Z830⟩,⟨Z1524,Z5443,Z1524,Z1524⟩,⟨(R u57 Z2497 57),(R Z6534 u99 99),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨(R u128 (R (R Z3315 u112 112) u124 124) 128),Z7170,(R u128 (R (R Z3315 u112 112) u124 124) 128),(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3380,(R (R Z7216 u21 21) u85 85),(R u1 Z17 1)⟩,⟨Z910,Z4260,Z910,Z910⟩,⟨Z1546,Z5661,Z1546,Z1546⟩,⟨(R u116 Z2570 116),(R Z6594 u99 99),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3598,(R Z7365 u99 99),(R (R Z271 u8 8) u38 38)⟩,⟨Z1132,Z4484,Z1132,Z1132⟩,⟨Z1762,Z6054,Z1762,Z1762⟩,⟨Z2771,Z6803,Z2771,Z2771⟩⟩,⟨⟨Z507,Z3783,(R (R Z7624 u21 21) u85 85),Z507⟩,⟨Z1254,(R Z4712 u124 124),Z1254,Z1254⟩,⟨(R u101 Z1987 101),(R Z6199 u99 99),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u128 Z2900 128),Z6924,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u80 Z698 80),Z4068,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u27 Z1404 27),(R Z5251 u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2313 101),(R (R (R Z6415 u21 21) u85 85) u99 99),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3123 57),Z7066,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3436,(R Z7248 u99 99),(R u65 Z34 65)⟩,⟨(R u27 Z938 27),Z4308,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u91 Z1580 91),Z5958,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2606,Z6717,Z2606,Z2606⟩⟩,⟨⟨(R u72 Z382 72),Z3639,(R Z7503 u99 99),(R u72 Z382 72)⟩,⟨Z1155,Z4539,Z1155,Z1155⟩,⟨(R (R Z1843 u44 44) u52 52),Z6083,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2804,Z6827,Z2804,Z2804⟩⟩,⟨⟨(R u91 Z558 91),Z3817,Z7664,(R u91 Z558 91)⟩,⟨Z1332,(R Z4959 u112 112),Z1332,Z1332⟩,⟨(R u57 Z2074 57),Z6250,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2932 121),(R (R Z6966 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z745 u16 16),Z4122,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1476,Z5329,Z1476,Z1476⟩,⟨(R u46 (R Z2350 u38 38) 46),Z6456,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨(R u128 Z3188 128),(R (R Z7104 u21 21) u85 85),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3491,Z7309,(R u1 Z99 1)⟩,⟨Z995,(R Z4360 u124 124),Z995,Z995⟩,⟨(R (R Z1631 u16 16) u64 64),Z5984,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u116 Z2685 116),(R Z6739 u99 99),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z406,Z3691,(R Z7537 u99 99),Z406⟩,⟨Z1199,Z4598,Z1199,Z1199⟩,⟨(R u101 Z1890 101),Z6129,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2839,Z6860,Z2839,Z2839⟩⟩,⟨⟨(R u80 Z602 80),Z3848,Z7745,(R u80 Z602 80)⟩,⟨(R u27 Z1366 27),Z5075,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R Z2141 u44 44),Z6355,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2951 57),Z6996,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z766,Z4160,Z766,Z766⟩,⟨Z1509,Z5372,Z1509,Z1509⟩,⟨Z2427,Z6487,Z2427,Z2427⟩,⟨(R u128 Z3247 128),Z7132,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3551,Z7333,(R (R Z164 u2 2) u8 8)⟩,⟨(R u116 Z1033 116),Z4420,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6012,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2722 u21 21),(R (R Z6766 u21 21) u85 85),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z466,Z3745,(R (R Z7580 u21 21) u85 85),Z466⟩,⟨(R Z1227 u8 8),(R Z4672 u112 112),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1935 101),Z6170,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R (R Z2884 u52 52) u64 64),Z6899,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z665,Z3880,Z665,Z665⟩,⟨(R u91 Z1387 91),Z5104,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2253 108),Z6392,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7041,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4200,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1529,(R Z5490 u112 112),Z1529,Z1529⟩,⟨(R u121 Z2516 121),Z6552,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3321,Z7177,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R (R Z7222 u21 21) u85 85),(R u65 Z21 65)⟩,⟨Z922,Z4271,Z922,Z922⟩,⟨Z1552,(R Z5714 u124 124),Z1552,Z1552⟩,⟨Z2577,Z6617,Z2577,Z2577⟩⟩,⟨⟨Z298,Z3613,Z7375,Z298⟩,⟨Z1138,Z4496,Z1138,Z1138⟩,⟨Z1775,Z6062,Z1775,Z1775⟩,⟨(R Z2779 u38 38),(R (R Z6808 u21 21) u85 85),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z511,Z3789,(R Z7634 u99 99),Z511⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4728 u124 124),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2000 101),Z6204,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2916 57),(R (R Z6946 u21 21) u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z703,Z4084,Z703,Z703⟩,⟨(R u91 Z1423 91),(R Z5270 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2322 101),(R (R Z6419 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3138 121),Z7085,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3443,Z7255,(R u65 Z66 65)⟩,⟨(R u27 Z954 27),Z4320,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1590 91),Z5964,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2618 u52 52),(R Z6722 u99 99),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u72 Z386 72),Z3645,Z7510,(R u72 Z386 72)⟩,⟨Z1167,Z4552,Z1167,Z1167⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6094,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2810,Z6836,Z2810,Z2810⟩⟩,⟨⟨Z579,Z3824,Z7685,Z579⟩,⟨Z1350,(R Z4988 u124 124),Z1350,Z1350⟩,⟨(R u121 Z2093 121),(R Z6259 u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2939 121),Z6972,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z749 u16 16),Z4131,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1496,Z5343,Z1496,Z1496⟩,⟨(R u46 (R Z2355 u38 38) 46),(R Z6460 u99 99),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨Z3202,(R Z7109 u99 99),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3509,Z7315,(R u1 Z104 1)⟩,⟨Z1006,Z4372,Z1006,Z1006⟩,⟨(R u128 Z1641 128),Z5991,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R (R u116 Z2694 116) u124 124),Z6746,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨(R u1 Z417 1),Z3697,Z7558,(R u1 Z417 1)⟩,⟨Z1203,(R Z4624 u112 112),Z1203,Z1203⟩,⟨(R u101 Z1894 101),(R Z6135 u99 99),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2854,Z6881,Z2854,Z2854⟩⟩,⟨⟨(R u108 Z606 108),Z3860,Z7766,(R u108 Z606 108)⟩,⟨(R u27 Z1372 27),(R Z5085 u124 124),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2158 108),Z6361,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2955 57),(R Z7004 u99 99),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4168,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1513,(R Z5415 u124 124),Z1513,Z1513⟩,⟨(R Z2432 u112 112),Z6495,(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨(R u128 Z3292 128),(R Z7140 u99 99),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3572,Z7340,(R u72 Z184 72)⟩,⟨Z1095,Z4436,Z1095,Z1095⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6029,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2738 101),(R Z6770 u99 99),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z478,Z3750,(R (R (R Z7588 u21 21) u85 85) u99 99),Z478⟩,⟨(R u72 Z1235 72),Z4680,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z1958,(R (R Z6182 u21 21) u85 85),Z1958,Z1958⟩,⟨Z2888,Z6906,Z2888,Z2888⟩⟩,⟨⟨Z670,Z3884,Z670,Z670⟩,⟨(R u91 Z1391 91),Z5168,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R Z6403 u21 21) u85 85),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7045,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z885,Z4216,Z885,Z885⟩,⟨Z1533,(R Z5539 u124 124),Z1533,Z1533⟩,⟨Z2541,Z6564,Z2541,Z2541⟩,⟨Z3337,Z7185,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3410,(R Z7229 u99 99),(R u65 Z25 65)⟩,⟨Z929,(R Z4288 u112 112),Z929,Z929⟩,⟨(R u27 Z1559 27),(R Z5770 u112 112),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2581 116),Z6622,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R Z322 u8 8),Z3617,(R (R Z7490 u21 21) u85 85),(R Z322 u8 8)⟩,⟨(R Z1142 u85 85),Z4512,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1789,(R Z6066 u99 99),Z1789,Z1789⟩,⟨Z2794,(R (R Z6815 u21 21) u85 85),Z2794,Z2794⟩⟩,⟨⟨(R u27 Z522 27),Z3803,Z7647,(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4921,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6238,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2923 57),Z6951,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z714,Z4098,Z714,Z714⟩,⟨(R Z1446 u124 124),(R (R Z5295 u112 112) u124 124),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u46 Z2333 46),(R (R Z6437 u21 21) u85 85),(R u46 Z2333 46),(R u46 Z2333 46)⟩,⟨(R u121 Z3150 121),Z7092,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3463,(R Z7263 u99 99),(R u65 Z70 65)⟩,⟨(R u91 Z973 91),Z4332,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1597 91),Z5974,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2627 116),Z6729,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u72 Z391 72),Z3656,Z7520,(R u72 Z391 72)⟩,⟨Z1183,(R Z4564 u112 112),Z1183,Z1183⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6113,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2819,Z6843,Z2819,Z2819⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3830,(R Z7702 u99 99),(R (R Z590 u16 16) u44 44)⟩,⟨Z1354,(R Z5038 u112 112),Z1354,Z1354⟩,⟨Z2112,Z6286,Z2112,Z2112⟩,⟨(R u121 Z2943 121),Z6979,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4140,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1501,Z5350,Z1501,Z1501⟩,⟨Z2389,Z6473,Z2389,Z2389⟩,⟨(R Z3233 u64 64),Z7116,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3528,(R (R Z7321 u21 21) u85 85),(R u65 Z125 65)⟩,⟨(R u116 Z1019 116),Z4388,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u128 Z1647 128),(R Z5995 u99 99),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R (R u116 Z2698 116) u124 124),Z6752,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3716,(R (R Z7568 u21 21) u85 85),(R u65 Z441 65)⟩,⟨Z1210,Z4644,Z1210,Z1210⟩,⟨(R u101 Z1898 101),Z6139,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2858,(R (R Z6888 u21 21) u85 85),Z2858,Z2858⟩⟩,⟨⟨Z618,Z3864,(R Z7788 u99 99),Z618⟩,⟨(R u91 Z1378 91),Z5090,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2181,(R Z6366 u99 99),Z2181,Z2181⟩,⟨(R u121 Z2978 121),Z7013,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z4178 u124 124),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1518,Z5431,Z1518,Z1518⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6499 u99 99),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),Z7149,(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3578,Z7350,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1109,Z4452,Z1109,Z1109⟩,⟨(R (R Z1734 u2 2) u38 38),Z6034,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨Z2755,Z6777,Z2755,Z2755⟩⟩,⟨⟨(R Z485 u2 2),Z3760,(R (R Z7595 u21 21) u85 85),(R Z485 u2 2)⟩,⟨(R u72 Z1239 72),Z4688,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u37 Z1962 37),Z6188,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u116 Z2892 116),Z6912,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u46 Z678 46),Z3926,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u27 Z1395 27),(R Z5201 u112 112),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R Z6407 u21 21) u85 85),(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R Z7055 u21 21) u85 85),(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z894,Z4230,Z894,Z894⟩,⟨Z1537,Z5596,Z1537,Z1537⟩,⟨Z2558,(R Z6572 u99 99),Z2558,Z2558⟩,⟨Z3352,Z7204,Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42441 ok42441)
