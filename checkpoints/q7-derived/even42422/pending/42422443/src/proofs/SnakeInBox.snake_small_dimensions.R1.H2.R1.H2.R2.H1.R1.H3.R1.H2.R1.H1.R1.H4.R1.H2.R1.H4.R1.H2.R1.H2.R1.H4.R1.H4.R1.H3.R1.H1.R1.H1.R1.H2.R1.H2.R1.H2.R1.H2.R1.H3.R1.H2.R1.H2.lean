import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s16477 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 96766418878476) (lf 57349) (lf 57349)) (lf 8707709976289488437388) (lf 9371950412022486253726) (lf 3514795)) (node (node (lf 1155211) (lf 8707863083279293595668) (lf 1155211) (lf 1155211)) (lf 1564823) (lf 1135037413527748780) (lf 7084360466799689891884)) (node (node (lf 1677910025) (lf 129757271130206) (lf 1677910025) (lf 1677910025)) (lf 680003) (lf 16980599021) (lf 12013699092)) (node (lf 88255274414894044026257412) (lf 14430134419) (lf 3195173) (lf 7674476113383164837896))) (node (node (node (lf 1204359) (lf 8707800028486463782924) (lf 1204359) (lf 1204359)) (lf 1071961176731410574) (lf 59930162520101) (lf 3391859)) (node (node (lf 11745222791) (lf 8191147086930162090010) (lf 11745222791) (lf 11745222791)) (lf 855787295844221082) (lf 9372022478413690945710) (lf 1112466082901360648)) (node (node (lf 8043618172539944263818) (lf 1071986461069115462) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 876623) (lf 140204578824415) (lf 936833392875012122)) (node (lf 15503515811) (lf 14967038163) (lf 3424567) (lf 84671522357256))) (node (node (node (lf 1155205) (lf 129751902421006) (lf 1155205) (lf 1155205)) (lf 483379) (lf 13208400238163494748198) (lf 95667981148206)) (node (node (lf 114361021612168) (lf 129753378816036) (lf 114361021612168) (lf 114361021612168)) (lf 139101174472861) (lf 8389566549) (lf 1112519958971924488)) (node (lf 6375596047) (lf 14027432077) (lf 3227913) (lf 2023494)) (node (lf 101716168319113) (lf 745499) (lf 3457353) (lf 130851011411976))) (node (node (node (lf 11208351879) (lf 8707601874500905631764) (lf 11208351879) (lf 11208351879)) (lf 9002857885867424759956) (lf 15906726115) (lf 1135002774078980142)) (node (node (lf 10182981059645083369476) (lf 11811733552) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 4362592317) (lf 206716307161144) (lf 999897532962947084)) (node (lf 158336117096472) (lf 16040730831) (lf 3178773) (lf 122057803939910)) (node (lf 59927477723149) (lf 1826911) (lf 3359063) (lf 81373255860236)))) (node (node (node (node (lf 548869) (lf 122055186694156) (lf 548869) (lf 548869)) (lf 61026184060943) (lf 6510338129) (lf 3539303)) (node (node (lf 147335430619140) (lf 738675005982015514) (lf 147335430619140) (lf 147335430619140)) (lf 4362543157) (lf 69826572574767) (lf 9297996777246626889772)) (node (node (lf 10268893333) (lf 999895880608301104) (lf 10268893333) (lf 10268893333)) (lf 15302557900) (lf 16980549821) (lf 936847138716516372)) (node (lf 125906229502117) (lf 7852433429) (lf 3359023) (lf 78074452492296))) (node (node (node (lf 872488965) (lf 693632412638461966) (lf 872488965) (lf 872488965)) (lf 35737416622121) (lf 1876195) (lf 3252619)) (node (node (lf 11879440525) (lf 1062934181703106586) (lf 11879440525) (lf 11879440525)) (lf 35738222026805) (lf 62129722499121) (lf 806229004821676040)) (node (lf 103914386186389) (lf 12175328519692063621130) (lf 17114603713) (lf 1112518860668239898)) (node (lf 8486285992611741450374) (lf 15101255893) (lf 3391803) (lf 6493992579054663139336))) (node (node (node (lf 1105927) (lf 8191147080333092323342) (lf 1105927) (lf 1105927)) (lf 1532083) (lf 1108016365720846502) (lf 774704908015599640)) (node (node (lf 5570207763) (lf 8191147092427720228900) (lf 5570207763) (lf 5570207763)) (lf 4362592315) (lf 16980549813) (lf 806229005090111500)) (node (lf 122606218076311) (lf 1695823) (lf 3195149) (lf 16577593424)) (node (lf 12416524425) (lf 14967070875) (lf 3195211) (lf 846751501434454024))) (node (node (node (lf 40134926082057) (lf 114359142055956) (lf 40134926082057) (lf 40134926082057)) (lf 466967) (lf 1941613) (lf 864793393506025530)) (node (node (lf 7822122132367603810436) (lf 130853695766576) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4362575921) (lf 16980599019) (lf 806234502782550030)) (node (lf 6644080675) (lf 16040714383) (lf 3326229) (lf 999913478498795600)) (node (lf 103915728511117) (lf 69825364418591) (lf 3539287) (lf 8707529812508821061644)))) (node (node (node (node (lf 286739) (lf 7674638245168773726220) (lf 286739) (lf 286739)) (lf 97318524477583) (lf 1843409) (lf 3260781)) (node (node (lf 7527046286980775231620) (lf 8781388854094412939290) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 8120639513) (lf 110621361578709332567834670) (lf 954857686519414828)) (node (node (lf 12416393365) (lf 8781587024572645507120) (lf 12416393365) (lf 12416393365)) (lf 125358554316932) (lf 2089087) (lf 1112518860265586708)) (node (lf 8412526037914533249156) (lf 14295916693) (lf 3309873) (lf 6051198663690790535176))) (node (node (node (lf 2483134469) (lf 7674584203072756809742) (lf 2483134469) (lf 2483134469)) (lf 11216124835161333678120) (lf 15906676901) (lf 3506553)) (node (node (lf 11879424137) (lf 8781587012478017601562) (lf 11879424137) (lf 11879424137)) (lf 11658900736126696767532) (lf 2056439) (lf 16577003528)) (node (lf 103364630364308) (lf 1679499) (lf 139654889996480) (lf 98417297113124)) (node (lf 26940786647049) (lf 123159665344664) (lf 3375425) (lf 8707601867903835865096))) (node (node (node (lf 4764803079) (lf 1062927584633339918) (lf 4764803079) (lf 4764803079)) (lf 31339638464533) (lf 15436906664) (lf 1008893188419354654)) (node (node (lf 10403094675) (lf 8707709969688055742500) (lf 10403094675) (lf 10403094675)) (lf 8523341855) (lf 1040503) (lf 12013633548)) (node (lf 122608365592719) (lf 5436465167) (lf 3326221) (lf 135801497763888)) (node (lf 26941055082509) (lf 8389402715) (lf 3211601) (lf 8191291192222633558024))) (node (node (node (lf 9740205152083657170950) (lf 7674638249566820237332) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1515699) (lf 13429788193594314408036) (lf 1008923974744932438)) (node (node (lf 2080563219) (lf 129754989428796) (lf 2080563219) (lf 2080563219)) (lf 12953575613) (lf 17114816699) (lf 936826793187762190)) (node (lf 1351717) (lf 1513271052884099144) (lf 3277083) (lf 1062971569863491678)) (node (lf 130304812884133) (lf 140202833862871) (lf 3277149) (lf 7674539165976971395084)))) (node (node (node (node (lf 1106053) (lf 999876089399001100) (lf 1106053) (lf 1106053)) (lf 131403384938639) (lf 15369789603) (lf 3285391)) (node (node (lf 9961593097067773902854) (lf 122056126218266) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 1531963) (lf 1144045712696983726) (lf 1135001672419770412)) (node (node (lf 10404369013426501148682) (lf 1062963868517138502) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 44535120453641) (lf 17114816735) (lf 84667093377050)) (node (lf 6912548903) (lf 1761367) (lf 3424565) (lf 7674512142180183867400))) (node (node (node (lf 11074084997) (lf 96766553096206) (lf 11074084997) (lf 11074084997)) (lf 11879686313) (lf 16443613413) (lf 3359103)) (node (node (lf 96766553849992) (lf 103365099356196) (lf 96766553849992) (lf 96766553849992)) (lf 103916399665325) (lf 9224480056518695862450) (lf 135798813409288)) (node (lf 2080595983) (lf 1925339) (lf 3227907) (lf 12013928496)) (node (lf 11879653543) (lf 1794139) (lf 3162439) (lf 9127378952))) (node (node (node (lf 9597689991) (lf 90169885884436) (lf 9597689991) (lf 9597689991)) (lf 103915996881045) (lf 7449976939) (lf 1008900885000749100)) (node (node (lf 1220629) (lf 8781587017975575740452) (lf 1220629) (lf 1220629)) (lf 17114325167) (lf 2023655) (lf 936825693676134412)) (node (lf 6509813785) (lf 7449862223) (lf 3260687) (lf 114354578571315)) (node (lf 59926672416781) (lf 191321466421332) (lf 3342673) (lf 6051171644292049518604))) (node (node (node (lf 756688309476966532) (lf 1071938082557181972) (lf 756688309476966532) (lf 756688309476966532)) (lf 1564851) (lf 1135037413930598604) (lf 1144037461124431968)) (node (node (lf 10671546503) (lf 15972810822) (lf 10671546503) (lf 10671546503)) (lf 12953559217) (lf 2072701) (lf 999897533097164814)) (node (lf 55528894308389) (lf 5704933395) (lf 3178785) (lf 6051162634893771505672)) (node (lf 1062952877965025444) (lf 8265145767599913156766) (lf 3211615) (lf 6493992581253686394892))))) (node (node (node (node (node (lf 90117) (lf 103363488743436) (lf 90117) (lf 90117)) (lf 1433647) (lf 1843297) (lf 3342691)) (node (node (lf 1171595) (lf 8781713109969049321492) (lf 1171595) (lf 1171595)) (lf 1368215) (lf 1957999) (lf 810742498443296812)) (node (node (lf 1677893641) (lf 130856782774366) (lf 1677893641) (lf 1677893641)) (lf 811075) (lf 16980598973) (lf 846775146168942612)) (node (lf 88255274414894044227608580) (lf 981902380739747986) (lf 3227941) (lf 8707493781512778776584))) (node (node (node (lf 1335431) (lf 8781587004781436207116) (lf 1335431) (lf 1335431)) (lf 1071961176664227982) (lf 64328745918501) (lf 3473779)) (node (node (lf 11745353871) (lf 8781442897289941483546) (lf 11745353871) (lf 11745353871)) (lf 1126004373065261234) (lf 62129856946257) (lf 806222407751811080)) (node (node (lf 8043618171440365453450) (lf 8707863116264642429008) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 647179) (lf 140203773386943) (lf 1112503467505221658)) (node (lf 11745419399) (lf 14430134423) (lf 3473719) (lf 693629114103578632))) (node (node (node (lf 11074183301) (lf 130851414065166) (lf 11074183301) (lf 11074183301)) (lf 417827) (lf 16040911075) (lf 10469900355)) (node (node (lf 114361021595784) (lf 130852890460196) (lf 114361021595784) (lf 114361021595784)) (lf 103915996946589) (lf 8389566517) (lf 806222408020246540)) (node (lf 52228882915343) (lf 1941709) (lf 3260681) (lf 13959299123)) (node (lf 11342749833) (lf 6376087579) (lf 3490121) (lf 792708305905909768))) (node (node (node (lf 747680011046158471) (lf 8781388850795878055956) (lf 747680011046158471) (lf 747680011046158471)) (lf 9002839869819446395028) (lf 16846266603) (lf 837768497206870068)) (node (node (lf 10182981059645284720644) (lf 114361021104176) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 4362592305) (lf 8523833403) (lf 1062947927746248716)) (node (lf 158336117375006) (lf 14027448463) (lf 3195157) (lf 129754385449030)) (node (lf 103915728511141) (lf 69825498701911) (lf 3408215) (lf 6493920523659648335884)))) (node (node (node (node (lf 155655) (lf 129751768203276) (lf 155655) (lf 155655)) (lf 61026049777679) (lf 794705) (lf 3178861)) (node (node (lf 1206988890263601156) (lf 7674584209669826576410) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 8120639541) (lf 69826438324271) (lf 864785693971841068)) (node (node (lf 10268893321) (lf 1062946276331012144) (lf 10268893321) (lf 10268893321)) (lf 14228750468) (lf 16980484285) (lf 936830094340128788)) (node (lf 6641602578041397330052) (lf 1531287650685304852) (lf 3440943) (lf 6493893499862860808200))) (node (node (node (lf 1409359877) (lf 90169483231246) (lf 1409359877) (lf 1409359877)) (lf 62126769446959) (lf 15369789605) (lf 3375481)) (node (node (lf 14026924173) (lf 1071941381092065306) (lf 14026924173) (lf 14026924173)) (lf 68723839311931) (lf 1007699) (lf 806234502379896840)) (node (lf 103914386186381) (lf 1695949) (lf 16980385985) (lf 1071955127940530202)) (node (lf 1384489) (lf 14430150809) (lf 3522875) (lf 6936714436824497684488))) (node (node (node (lf 1006706695) (lf 846754799969337358) (lf 1006706695) (lf 1006706695)) (lf 1466531) (lf 15504023721) (lf 6346436649659320827928)) (node (node (lf 1812127763) (lf 8707655926492527198244) (lf 1812127763) (lf 1812127763)) (lf 8523358271) (lf 16443547829) (lf 693631316415168524)) (node (lf 105014032031887) (lf 5436465223) (lf 3244301) (lf 14899634270)) (node (lf 6789194545579406164104) (lf 14698569883) (lf 3260747) (lf 936823494653034504))) (node (node (node (lf 9740061028098481635332) (lf 122055723565076) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 516135) (lf 68727060930667) (lf 1135009371148746810)) (node (node (lf 7822230218758660702340) (lf 12617039932) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4362543153) (lf 16980599003) (lf 1112479277443743758)) (node (lf 11208532131) (lf 1712209) (lf 3408153) (lf 1112511167710609488)) (node (lf 130304812916909) (lf 105785658228184424664186958) (lf 3178845) (lf 6051225687487578062860)))) (node (node (node (node (lf 548883) (lf 8707655913298387664908) (lf 548883) (lf 548883)) (lf 131403519221927) (lf 6913040483) (lf 3309933)) (node (node (lf 1171471) (lf 96767358402586) (lf 1171471) (lf 1171471)) (lf 12953526453) (lf 110620845065368920025317422) (lf 1008900882047959084)) (node (node (lf 12416393353) (lf 8781650074967428808752) (lf 12416393353) (lf 12416393353)) (lf 98530627489893313900199942) (lf 14093884496544902529086) (lf 806234503587856410)) (node (lf 8412526040113556504708) (lf 2007253) (lf 3326257) (lf 81372987424776))) (node (node (node (lf 2483200005) (lf 8191093037137563779086) (lf 2483200005) (lf 2483200005)) (lf 11216124835161333661736) (lf 2007269) (lf 3187075)) (node (node (lf 14026907785) (lf 8707863086577828479002) (lf 14026907785) (lf 14026907785)) (lf 11658900734477227950124) (lf 2056419) (lf 1112485874110955528)) (node (lf 103364630364300) (lf 1794255) (lf 17047486656) (lf 936847139790258212)) (node (lf 31338833158153) (lf 14363033752) (lf 3408193) (lf 8781388844198808289288))) (node (node (node (lf 1543626759) (lf 1071934784022298638) (lf 1543626759) (lf 1543626759)) (lf 33538661720085) (lf 1884328) (lf 1144001177240715294)) (node (node (lf 14161191059) (lf 936838887815823396) (lf 14161191059) (lf 14161191059)) (lf 12819325087) (lf 974951) (lf 16577036300)) (node (lf 855771350710796430) (lf 6375989319) (lf 3162383) (lf 1112503468981616688)) (node (lf 59926672416805) (lf 8389353557) (lf 3244369) (lf 8707800026287440527368))) (node (node (node (lf 9740205152083657170948) (lf 8191147083631627206676) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 1564857) (lf 13429734148749317144620) (lf 1144031963566293078)) (node (node (lf 5838725143) (lf 13959299142) (lf 5838725143) (lf 5838725143)) (lf 12953575601) (lf 16846250171) (lf 936847138313863182)) (node (lf 29139809902627) (lf 1513271053890756686) (lf 3326235) (lf 1112518865231642718)) (node (lf 130303739076749) (lf 140202833862815) (lf 3293533) (lf 8191048000041778364428)))) (node (node (node (node (lf 1138821) (lf 1062926485121712140) (lf 1138821) (lf 1138821)) (lf 131404458745999) (lf 15504007331) (lf 3309935)) (node (node (lf 9961593105863866925062) (lf 130852219371546) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 11585104751533025091634) (lf 1076488969238724782) (lf 1008901981559586862)) (node (node (lf 10404369013426299748362) (lf 1071971067906097222) (lf 10404369013426299748362) (lf 10404369013426299748362)) (lf 180325276262470) (lf 17114718431) (lf 98416626024474)) (node (lf 6912598055) (lf 12618104422856248672278) (lf 3473717) (lf 8191020976244990836744))) (node (node (node (lf 1122437) (lf 9530032142) (lf 1122437) (lf 1122437)) (lf 12953460909) (lf 15906676901) (lf 3383707)) (node (node (lf 114358739894408) (lf 11006427172) (lf 114358739894408) (lf 114358739894408)) (lf 103916399599773) (lf 8121131109) (lf 999897532694511624)) (node (lf 6375596059) (lf 1053962173398220938) (lf 3383707) (lf 16577331248)) (node (lf 11342766217) (lf 778331) (lf 3375433) (lf 114358336749576))) (node (node (node (lf 10134560903) (lf 6493992585651732906004) (lf 10134560903) (lf 10134560903)) (lf 134702859460757) (lf 7315742819) (lf 94568469889068)) (node (node (lf 10182836929063844724740) (lf 8707863092075386617892) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 17114325151) (lf 2023639) (lf 936847138179645452)) (node (lf 6510092319) (lf 6375989263) (lf 3293455) (lf 114361222430790)) (node (lf 33538124849165) (lf 191323345518682) (lf 3342675) (lf 78074720927756))) (node (node (node (lf 106507) (lf 8191291198819703324692) (lf 106507) (lf 106507)) (lf 1466535) (lf 1135037413930598572) (lf 1135033560404557926)) (node (node (lf 14429642887) (lf 122059750096976) (lf 14429642887) (lf 14429642887)) (lf 12953526449) (lf 8389615725) (lf 999877190588547086)) (node (lf 88253503491431971867082756) (lf 102157552558725185994768402) (lf 3211553) (lf 76974940848136)) (node (lf 1062946280693858444) (lf 9371954918371161194654) (lf 3277151) (lf 738667309400621068))))) (node (node (node (node (node (lf 155653) (lf 9395814412) (lf 155653) (lf 155653)) (lf 61026184060967) (lf 6510338129) (lf 3457381)) (node (node (lf 1269899) (lf 90170288537626) (lf 1269899) (lf 1269899)) (lf 9076653869361316282518) (lf 69826572574827) (lf 9297969755648862617644)) (node (node (lf 3825410057) (lf 130857722298476) (lf 3825410057) (lf 3825410057)) (lf 15369674957) (lf 139105067180221) (lf 98416223371284)) (node (lf 99517413499043) (lf 1744981) (lf 3309861) (lf 5682236760618164142088))) (node (node (node (lf 1335443) (lf 6493920524759159963662) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 1603345245797105700) (lf 3506547)) (node (node (lf 7600842271574514024582) (lf 936833390257684506) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1126003273486450842) (lf 62129856946225) (lf 1112467182413004808)) (node (node (lf 8043618172539877081226) (lf 8781650092559614853200) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 745539) (lf 9408965512754617893054) (lf 999897533902471194)) (node (lf 15503581351) (lf 14967038103) (lf 3506487) (lf 7674539163777948139528))) (node (node (node (lf 1220741) (lf 792711604440793102) (lf 1220741) (lf 1220741)) (lf 417811) (lf 15504007335) (lf 1008901980485607470)) (node (node (lf 1204243) (lf 6936768495413189017636) (lf 1204243) (lf 1204243)) (lf 139100905906333) (lf 7852564533) (lf 806225706555179020)) (node (lf 86441664369572064459407374) (lf 1679501) (lf 3326217) (lf 13960110160)) (node (lf 12416589993) (lf 14967070931) (lf 3539273) (lf 8707655911099364409352))) (node (node (node (lf 1122313) (lf 96766955749396) (lf 1122313) (lf 1122313)) (lf 9002857884217955877012) (lf 16040943843) (lf 864790094971142196)) (node (node (lf 117110136316053) (lf 122057602613296) (lf 117110136316053) (lf 117110136316053)) (lf 35738222010417) (lf 8255266875) (lf 1071955127001006092)) (node (lf 158336117375000) (lf 16040845519) (lf 3227925) (lf 135805524607046)) (node (lf 97318390243469) (lf 53332690001951) (lf 3424599) (lf 666609715362562060)))) (node (node (node (node (lf 286727) (lf 130851279847436) (lf 286727) (lf 286727)) (lf 11142112670088899641358) (lf 1843423) (lf 3195245)) (node (node (lf 147337511018506) (lf 8191093043734633545754) (lf 147337511018506) (lf 147337511018506)) (lf 4362543145) (lf 69826438291503) (lf 9298023798844391161900)) (node (node (lf 101715094446217) (lf 1071953475719970864) (lf 101715094446217) (lf 101715094446217)) (lf 15302492292) (lf 139104664527037) (lf 1112503467102568468)) (node (lf 8412526040113757855906) (lf 1745107) (lf 3178801) (lf 6936615357632695353352))) (node (node (node (lf 2483101701) (lf 6493992582353198022670) (lf 2483101701) (lf 2483101701)) (lf 11216124826914795126824) (lf 16443613413) (lf 3408249)) (node (node (lf 11879440521) (lf 8191291202118238208026) (lf 11879440521) (lf 11879440521)) (lf 68723570860085) (lf 111830139851395718072385586) (lf 1112479277041090568)) (node (lf 103914386137229) (lf 1794253) (lf 17047716064) (lf 12013830180)) (node (lf 22542605918217) (lf 15101239449) (lf 3309885) (lf 7674584199774221926408))) (node (node (node (lf 1543577607) (lf 936826793187917838) (lf 1543577607) (lf 1543577607)) (lf 1466515) (lf 1884388) (lf 6420223625954293252120)) (node (node (lf 5570256915) (lf 8781442902787499622436) (lf 5570256915) (lf 5570256915)) (lf 8523341883) (lf 16443416757) (lf 1112473779751305228)) (node (lf 122606218076303) (lf 6376005711) (lf 3260685) (lf 15839158380)) (node (lf 1417261) (lf 16846119067) (lf 3342667) (lf 999873890375745544))) (node (node (node (lf 9740205143286557491204) (lf 129752305074196) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 319511) (lf 68726792478765) (lf 1135012669683630144)) (node (node (lf 7822230220957683957892) (lf 114361826410556) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11806208975238779568176) (lf 16980598971) (lf 12013649934)) (node (lf 15235063971) (lf 62128917192777) (lf 3162395) (lf 1112518864292118608)) (node (lf 130304007577741) (lf 105784551419033653416149022) (lf 3195229) (lf 84671790792716)))) (node (node (node (node (lf 548899) (lf 846753700457709580) (lf 548899) (lf 548899)) (lf 131404458762415) (lf 106993846205060452603936802) (lf 3342701)) (node (node (lf 25840603750407) (lf 10335338522) (lf 25840603750407) (lf 25840603750407)) (lf 12416622761) (lf 110621361578709332567638062) (lf 1026915280557473836)) (node (node (lf 828746454143238280) (lf 8781713125362212110384) (lf 828746454143238280) (lf 828746454143238280)) (lf 98531217785703672605851654) (lf 14093884496544902398014) (lf 1112479278249050138)) (node (lf 8412526040113757855876) (lf 1745045) (lf 3375413) (lf 6493920521460625080328))) (node (node (node (lf 9463472261) (lf 8707601871202370748430) (lf 9463472261) (lf 9463472261)) (lf 11879702697) (lf 16443547813) (lf 3219847)) (node (node (lf 14027202701) (lf 8781713113267584204826) (lf 14027202701) (lf 14027202701)) (lf 11658900736126696718380) (lf 2056371) (lf 846775145363636232)) (node (lf 103364630315148) (lf 1925327) (lf 16913268928) (lf 1112503468176310308)) (node (lf 10920724719606218145828) (lf 15034138776) (lf 3440961) (lf 96766150443016))) (node (node (node (lf 2617368583) (lf 7674539170375017906196) (lf 2617368583) (lf 2617368583)) (lf 93091568025198314593337364) (lf 1867944) (lf 810742501396086828)) (node (node (lf 10403111059) (lf 8191291207615796346916) (lf 10403111059) (lf 10403111059)) (lf 17114325179) (lf 974935) (lf 98415686500364)) (node (lf 999903581552427150) (lf 7449731143) (lf 3211535) (lf 1112519961656279088)) (node (lf 33538393350157) (lf 8389402709) (lf 3260753) (lf 8707863076682223829000))) (node (node (node (lf 10268778631) (lf 936830091722801172) (lf 10268778631) (lf 10268778631)) (lf 1515687) (lf 13429788193594314407980) (lf 123155772211296)) (node (node (lf 10671562903) (lf 14898937926) (lf 10671562903) (lf 10671562903)) (lf 106115557171377) (lf 16846119099) (lf 936826795805245454)) (node (lf 55528088969251) (lf 123159329751244) (lf 3359007) (lf 1112519965682810988)) (node (lf 130304812884109) (lf 140202699579551) (lf 3342685) (lf 8781343810401557757964)))) (node (node (node (node (lf 1204357) (lf 1071933684510670860) (lf 1204357) (lf 1204357)) (lf 1071961176731410598) (lf 1053968771944571042) (lf 3482023)) (node (node (lf 9961593105864873598986) (lf 792718201510559770) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 105016045559963) (lf 1144045712696787118) (lf 8264979113515059462196)) (node (node (lf 6862900449933387776138) (lf 1062971565098647622) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 180325276262408) (lf 17114718399) (lf 936833390257528858)) (node (lf 11745435815) (lf 12618104419007622332438) (lf 3359031) (lf 8707529810309797806088))) (node (node (node (lf 10000375941) (lf 114358739402766) (lf 10000375941) (lf 10000375941)) (lf 864788446912544936) (lf 1892455) (lf 3441023)) (node (node (lf 936845489046913160) (lf 114360215797796) (lf 936845489046913160) (lf 936845489046913160)) (lf 139101174472885) (lf 8121131093) (lf 1112511162878771208)) (node (lf 2080563215) (lf 1712333) (lf 3178761) (lf 12617932860)) (node (lf 97318121808009) (lf 745555) (lf 3408201) (lf 122054918258696))) (node (node (node (lf 11208302727) (lf 7674584206371291693076) (lf 11208302727) (lf 11208302727)) (lf 6936804533563976614036) (lf 8255283307) (lf 1008901984512376878)) (node (node (lf 10182981044251920580612) (lf 8781713118765142343716) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 9371810785588751483038) (lf 206716307161204) (lf 936825696293617676)) (node (lf 6510092313) (lf 7449731087) (lf 3326223) (lf 114357195898950)) (node (lf 59927477723173) (lf 191323345469524) (lf 3375445) (lf 639588117598289932))) (node (node (node (lf 122891) (lf 8707800032884510294036) (lf 122891) (lf 122891)) (lf 1466519) (lf 1067481769849749676) (lf 1144052854287220860)) (node (node (lf 7895918115861830975622) (lf 129756331606096) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 869299194305118384) (lf 8389566573) (lf 806234503185203220)) (node (lf 88255274414894044227608610) (lf 14430150867) (lf 3277089) (lf 6493884492663606050824)) (node (lf 1062952877965025420) (lf 9371954918371161129118) (lf 3318163) (lf 7674584201973245181964))))) (node (node (node (node (node (lf 286725) (lf 114358605185036) (lf 286725) (lf 286725)) (lf 61027123601455) (lf 794719) (lf 3457383)) (node (node (lf 1155085) (lf 6493992588950267789338) (lf 1155085) (lf 1155085)) (lf 1515577) (lf 62129856929839) (lf 7084387488397454164012)) (node (node (lf 10330428896601853558792) (lf 8707709976285125509168) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 15369674885) (lf 16980549869) (lf 936830091722645524)) (node (lf 125906229469349) (lf 5704933397) (lf 3375401) (lf 6051171642093026263048))) (node (node (node (lf 729663413244969092) (lf 666610814874189838) (lf 729663413244969092) (lf 729663413244969092)) (lf 62125695688749) (lf 15906676963) (lf 3539315)) (node (node (lf 9597722761) (lf 999883785980395546) (lf 9597722761) (lf 9597722761)) (lf 1548349) (lf 62129856716849) (lf 806225706286743560)) (node (node (lf 86322065875085) (lf 8781713142954398154832) (lf 86322065875085) (lf 86322065875085)) (lf 876635) (lf 17114833089) (lf 1062947928685772826)) (node (lf 15503515783) (lf 1108007568553951382) (lf 3522871) (lf 90169080578056))) (node (node (node (lf 1351813) (lf 7674638246268285353998) (lf 1351813) (lf 1351813)) (lf 1482931) (lf 16040911015) (lf 756690509506084888)) (node (node (lf 1812111379) (lf 7674638258362913259556) (lf 1812111379) (lf 1812111379)) (lf 1564735) (lf 16980549845) (lf 693631311851765772)) (node (lf 87421577519247) (lf 15906480269) (lf 3178765) (lf 13959618640)) (node (lf 11879653513) (lf 16846151899) (lf 3162443) (lf 8781442887394336833544))) (node (node (node (lf 22541666164743) (lf 9932685332) (lf 22541666164743) (lf 22541666164743)) (lf 466983) (lf 16846282987) (lf 1135006072613863476)) (node (node (lf 6641530511650192507012) (lf 129754184122416) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362575929) (lf 17114833147) (lf 738668407637180430)) (node (lf 2617548835) (lf 14966972559) (lf 3293461) (lf 130853897093190)) (node (lf 130304007577765) (lf 69825498701855) (lf 3490135) (lf 7674512144379207122956)))) (node (node (node (node (lf 548871) (lf 792710504929165324) (lf 548871) (lf 548871)) (lf 11142328850567662002214) (lf 15101321425) (lf 3244397)) (node (node (lf 11611119757) (lf 8707601877799440515098) (lf 11611119757) (lf 11611119757)) (lf 4362543129) (lf 110621361578709332567834702) (lf 94565516771372)) (node (node (lf 10268876937) (lf 8191291214212866113584) (lf 10268876937) (lf 10268876937)) (lf 15302557828) (lf 1139548161054703804) (lf 1062947928283119636)) (node (lf 8412490009117514285188) (lf 14295916693) (lf 3211569) (lf 639585918575034376))) (node (node (node (lf 1409392645) (lf 738668408912248846) (lf 1409392645) (lf 1409392645)) (lf 11216124835161333678124) (lf 1941733) (lf 3449251)) (node (node (lf 14027202703) (lf 8707800036183045177370) (lf 14027202703) (lf 14027202703)) (lf 68723839311925) (lf 2007219) (lf 12013600776)) (node (lf 86321998758028) (lf 1925325) (lf 17047716032) (lf 16577232932)) (node (lf 26940786663433) (lf 15034138836) (lf 3350935) (lf 8191093033839028895752))) (node (node (node (lf 2617319431) (lf 999877188910628878) (lf 2617319431) (lf 2617319431)) (lf 1482805) (lf 15436906664) (lf 963857192145567774)) (node (node (lf 82814444134824463330082835) (lf 846766894597242916) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8523341871) (lf 991351) (lf 806234502648332300)) (node (lf 122608365592731) (lf 7449747535) (lf 3293453) (lf 16577822828)) (node (lf 33538393350181) (lf 1126021967331868826) (lf 3178833) (lf 1071931485487415304))) (node (node (node (lf 9740205152082650513412) (lf 130851816718356) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 93696104730989123072213014) (lf 68727060930661) (lf 123155772080200)) (node (node (lf 5838675991) (lf 122058407919676) (lf 5838675991) (lf 5838675991)) (lf 106115691421873) (lf 17114816731) (lf 135799216062478)) (node (lf 1017911383462019235) (lf 1513262256791076936) (lf 3195163) (lf 1112519963803762768)) (node (lf 103915460010125) (lf 105785658228184424664121374) (lf 3244381) (lf 693631313126834188)))) (node (node (node (node (lf 77978150488493595035746308) (lf 936825693676290060) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 131403519221903) (lf 15504023779) (lf 3162479)) (node (node (lf 9961448981879698046982) (lf 114359544709146) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 12416622745) (lf 1144045712696983758) (lf 94566053969964)) (node (node (lf 10404368998033136959498) (lf 999913472794427462) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 98531217821735768159698950) (lf 17114816751) (lf 12013748250)) (node (lf 3154452519) (lf 16443416725) (lf 3391797) (lf 666607516339306504))) (node (node (node (lf 10000343173) (lf 8781388847497343172622) (lf 10000343173) (lf 10000343173)) (lf 12953460911) (lf 1876133) (lf 3416479)) (node (node (lf 14027202697) (lf 96768029491236) (lf 14027202697) (lf 14027202697)) (lf 106115557187741) (lf 1728691) (lf 98415418064904)) (node (lf 1302559) (lf 1695883) (lf 3162371) (lf 1112518861339328548)) (node (lf 92919941079177) (lf 15034122392) (lf 3547567) (lf 103363220307976))) (node (node (node (lf 4764852231) (lf 8191048004439824875540) (lf 4764852231) (lf 4764852231)) (lf 103916265447589) (lf 1925227) (lf 864785696924631084)) (node (node (lf 14161240211) (lf 8707800041680603316260) (lf 14161240211) (lf 14161240211)) (lf 12819226783) (lf 2089207) (lf 135799081844748)) (node (lf 4362330137) (lf 5302181903) (lf 3244303) (lf 103366106071100)) (node (lf 59927477755949) (lf 1567320846489043028) (lf 3293521) (lf 5460875833932270125068))) (node (node (node (lf 11342651529) (lf 1062930883168223252) (lf 11342651529) (lf 11342651529)) (lf 1515671) (lf 13429788191944845590572) (lf 123155772276832)) (node (node (lf 14429642899) (lf 15838576710) (lf 14429642899) (lf 14429642899)) (lf 12953559225) (lf 9372081034554964132026) (lf 999877188910473230)) (node (lf 55528894275619) (lf 5839167571) (lf 3440927) (lf 5239505895649074839560)) (node (lf 846773498580074636) (lf 9371954918371161194702) (lf 3162463) (lf 90169349013516)))) (node (node (node (node (lf 1335429) (lf 8191291194421656813580) (lf 1335429) (lf 1335429)) (lf 1071953480082833550) (lf 1876069) (lf 3359091)) (node (node (lf 10671480967) (lf 7674638252865355120666) (lf 10671480967) (lf 10671480967)) (lf 138001394393243) (lf 1144045712428351662) (lf 806221308240166920)) (node (node (lf 8043492070650799079562) (lf 1071978764487606342) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 745551) (lf 17114587327) (lf 936847139119169562)) (node (lf 11745419427) (lf 12618104422856248573974) (lf 3408183) (lf 6051225685288554807304))) (node (node (node (lf 11074117765) (lf 122055320911886) (lf 11074117765) (lf 11074117765)) (lf 434227) (lf 61029808365639) (lf 3539327)) (node (node (lf 114361021612172) (lf 122056797306916) (lf 114361021612172) (lf 114361021612172)) (lf 139101174472877) (lf 8121131061) (lf 1062947927477813256)) (node (lf 4228112399) (lf 15906513101) (lf 3211529) (lf 1466438)) (node (lf 11879653541) (lf 1007707) (lf 3424585) (lf 129751499767816))) (node (node (node (lf 10134610055) (lf 8191093040436098662420) (lf 10134610055) (lf 10134610055)) (lf 9002857885867424759972) (lf 16040960235) (lf 95667981582382)) (node (node (lf 10182981059645284720658) (lf 103365904662576) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1581121) (lf 1693419988264583224) (lf 1112503466565697548)) (node (lf 158333969612824) (lf 14966989007) (lf 3391763) (lf 135803645329478)) (node (lf 59926403915789) (lf 191323345518676) (lf 3391829) (lf 6051198665889813790732))) (node (node (node (lf 221195) (lf 8781587009179482718228) (lf 221195) (lf 221195)) (lf 1564839) (lf 9298226494919463764140) (lf 6862999537914772619308)) (node (node (lf 1253401) (lf 130855843250256) (lf 1253401) (lf 1253401)) (lf 581699) (lf 8389500989) (lf 1112479277846396948)) (node (lf 88255274378863047984037892) (lf 14698586323) (lf 3326241) (lf 630578719320277000)) (node (lf 1062952877763625100) (lf 9371954918370892693662) (lf 3342687) (lf 8707601870102859120652))))))
set_option maxRecDepth 524288 in
private def p16477 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10ec188442d8a6a14cc2738524884f10b4213459f86560cd423e459d8b3a167a4e6c35d139927b62b8832893d7117c23e49e993b6279e231846113cb0e341c984b882370f0408d49e387760f624f0c5510111277e01d89dd872a0c2a4edc343085e11f24ecc03d01d90fde28d83f693af031c08b49d5927202624e9c5710ab202624a5c3651295062607484cb03120a5c4ae49d18bd60f622b4c5690c29273e21b899c939b012c4a6442b82da10aa4e1c43d07320c5a4dcc203014926561e081188b5716ac31f496b805e022a4b4c4470935259e23a8963864e0f6a49ec01102fd249649b83c1124a045a497c55f0c79249600985a0909b034408f463b8052022231bc04b013118d60ec8988885710ac319c443083918be025809a8c53070c03c42d589e20b541514627841224aa2efc1430bbe18960058098892b116410484948c4701fc4b3462186ba213230ec34b1385185e1b489b88c0b10441ba460388ce2652086c037021918061b289968bfb13544b145df80fe25aa220c4d308810e6e26a839a89bf135449744cf899e137a1cec4d50739145626885148a271344289431785fe0c5a08dc07f0235046603f8118862b0bfc18a411780fe045a04ec07d0139025e03e8096813301f404c431385fe0c4a044c07b0111023603d808c8b6f09244b445af924a0d2c2ef45ab8b6e16aa2afc62f0abd15ce2d785728ad316bc2b4455d8b5e15722d1c6350b45160631a85808bcf18042f345c38c02170a2fbc61d0c09170630e85c08bb718dc31040cf8c6e033a2d4c6370b5115d631d85748b5b17f42d640178c52005a2d0c6330b4114de31985368b9718cc30b45c98c6617da256c6270959171e31284ac8b4b188c25644158c0610521bdc5db06f50ca62e583288b47172419445a18b8e0ca2137c5a504dd167e2d1826e8abf168413745398b3e09ba067c55f019d005e29c80168a6f14dc00b492b86ae01f449e43fb81020fea090c08502410476042811c824702140914125810a049230cc0831255029604180a4854b0924152452589ae149208fc085023d0246040809084c3091c130444989b211220b7c24b02dd0e9e26d83a68bf718642fd461b8bfa186a4e5c429086612e20b9c17301b527261b482170935271e02d805d0509271622c84948a8b16bc2a249c386320dc24e0c4ff07b5266e0288982879f0b7c2994195881a14ca0c6c195003e06321bfc37f079d25e60a38284924b266c1a983551249181e4bc84768be3072414245a784de16dc2d3456f8c6a15ba2f6c6070bd9150e2a185f0882f115422984170891028e051849c937f0cf418549bd8a7e152631a85489377011c186498b810a262a4dcc51d04361272207c40f06e915b62b680dd0c6615824dbc2e9045d26d621b8190936713fc23a45938b5e164a310c621095926c601e812701a203b24d3c40d09f2269a4d7c023031d150e30c8542935b0f64306c9930ba1158e30686350ba101ce31a856280e301cc000807093570cf41ba49a98a9a15f40b245bf8c5e16fa4d3c51b0a59159631485648bcb18bc2f249a5833a0872151c2490545268e2b686330af1268628d840d0a59264628d89908aff16bc2bf499f88ce119425c499d80760c324cdc5df12360d6448b45df869e0d3448f456b8ad6177a4ccc0c701b5265e28d849c92d313b4151432386460c7c4b445518b5e15424cac517093915f630c857c932718d42f64991881a0ff24c7c059018526361a28041086e0c324c5c0d10792047a4c4c0290115261e26d84d70801261626d84d707ed260e014806e92cf184c06389668ae318642b84981807601e24bfc5030a1212e24bac975011525f61ca80e892f713fc0f08475126602324bcc3ff0be525de126824b004d25d6499847492e706c40bd45918bfa1642086c1c9021a01e2309c07b005e02221ffc5fd0c250fee1a280908543011c187425f87fe0ccc1fd418584920ae4130825f0542010c0c280d1004d25c601d830e8aa7154c319853c8353111c0d445cd8b9a0ca24b7c36f12db15442d785d88a8318a42a045e18c6a183219bc96d0bc20cc419b837492db10442f046398c7618e24b5c3c30286045a4b4c0c7022d259e08b8965926e151a2ccc62f0b31138626784e0884f109c25c496381e60ddc1ce496185b2126a12ac23f04a9187e31b85de857b091c15e829309920982132c24704c9181e31a857a8b3b1874303456b8c6e15aa29dc53b0c3e12b22cbc6370b2d162629d859d04dd098e2658262841f0a340cb81b50b0e14ec2c4820e92bf22ec0ef88f692bb091c12f4263848e098a4adc10f00f10a6e45b88e703be2002120c241053517860418081017d088631d85e0843f087c13f822084bb091c12e4959898e143a4a0c26f128216c24abc2fb05e60a12426c34f10990e7e26a839e925301044944955845a152431a858e92a715344a8c6190be116162fe8584929f0f1425c494d8412026a4a5c3c9067524c601889310115252627f8476811701ec045409b80fa026a4a3c39b128b12b42f186370c4116e631985b89287129423949418c76167249fc10302c124f602b809a9277151c49cc6330aa524de319856c926b15bc31a85549267184c2fe854e926305fc2a585838c52160a497c377073524b61b2849e92570da40524929868a0c320e2c1c503720a1226ec4cf09b9) (q (ReplayFast.packedGroup 6 0xeec4564119878604ec08c4b05849a092409149fb879a27ea581c5d115912a1e543808896030d9c052495d81a20492265c4cb12b9113e26c844e8a4f1274293823c95ff09640c6496d92da2b42492c07f124906260c48464892b129424a497b80f625ea310c3550c4108fe015823e92e700b44b94a3b805628ea462c1d911891056181841486f70c041bd433f86be0cfa4eec04513b9284e1e28a1295670d9c0a882d901492ab60208ab288cb0d14556442b88ca10aa57ec43108a92bee252849295f30eec1f6448b89160fba244c48907dd25864b0849695ef102c1ec43fb80820fea11fc245047e2bd608180da95e70d144ce4973848608fc4b9431586960c6418a4af1880e2bbe1dd8a9095db28dc03c4aeb95a225b404642cd859a0fba1b7c34d06dd2ba60258a1495cf0eec1ed45f78206285a212c5a50bee1092572c9930bc20f64193847295c7107c4a14371869e128c1b84ae1886e26ea56fc2ff07760d4c2d04add883e0c2256dc343159b10bc1864a6d87722a42519c42f0611139e1a184e68b570d445368a6886df10241b744e382820d6c20383bb159913161a88a68893f0eec51942cd859a138c12085ab0a25126624f833509310d1e1a3809087f30e941fc4261898a0952072c4cd01ca0982261c4c304a92b660ef88bc8b33166412a49d586a225964ea863a822f0f0408b896501192b3656683ec8bff15742ff422f845a0a341174a078062281a56bc1b103a208ca4b7c04d12dd2b56026806a95a72734104858c8d0f0d6c343458d8b1a08b230ec03f0c392b4620583728c3b07bc048454580a20c642a2861c852f0a5c12e460d8c1a0f6a567c053027a02624d7c019135d2b362ff855d013115162a2806e946b28d42aa498b8252262a565ca870c252b26202834d06e5104e0cc8413088127ae1a784a306e526ee19e89ba83e710c41a381f313d52b1e01a8ab2958b101c1dd89c0862b014418a4ac383b2022a560c43108f52afe1ed8abd93c217d255dc0d707050cfe19f840e957325940444ab78a1611ea547ca8f01192ad6115816295670d141854ab18bbe151a557c35f074d2ab6020831094eb29d40364aab821e0eda4b7c04f0b110c4e1aa8312902706fc0c6468d92de0222344c35106dd1a1e0a186368d0b076c045468191a2204a33fc67f0d1a1a1415486888cff19fc34382ad0d0119fe15582af0cfd27661a8809a920f091c12689d88bbf24dc49c835b0bbd03de07b802689430ce419984d909ae1282462c1e103be2312468c8d1120e076c46548d183aa07444684aa9839e1ffa04bc04b012d12fe1a8809c851712fc1454aa786720ccc552c4d909ae125a551c04b00dd018e03189769543271c03c436186c20dd254fc459069e168254ec4a906e52a6e23585a093ab012c4ea8546953311cc20f830e952f07642528474952b189408b4a938782045a548c613151f254c1ec4a8d87760d342d14a8b8782275a544c5730be92a1e4b68372950b01441894a3b8206031c06e8561127224dc51d44818976137223dc47b065e1202541c3c9024113ae0138977033e0a12274c4e909d60cea540c2cf0a2529fe19e899c94fb00c40ef808a925b146c49641e583ca024253dc5d314d10b4e169884c941300ac5044a798792049c4264a778c7625b45344a758a8a0dba1fbc36507ed280e1e083d888fb120423e84e9140529ce21789ea94e3102c09c835114da0dba537c55d0bb129b62e789390c6d29ae09c809894d3102c1b745458a8a1762067c0cf0a71299e02889f9805227e2532c36707f1298e1e085a28b1b24e42c64a6186b6050404e4a5f9272293a52ec02100f1296e1e4815494b3117c24e498b829a262a0c4c0410311292649c8a4894af03fc0754a55872a03aa325c1b10c95109e1e383c5084d294e01e834513b929461e3833a949f015c1ab8098831303444d8818907f52536104809c8b6f048c2db811e899f0d744a6428b8516133a526c2830439292e0638a28949304dc31b42d385a6048a4a0c94105d9256e0a0840712b5291e23289e4948b146c2004a438bc2250a520c9e3142a28fe2ae85f4947b124c30d855a9477012c50c4a39827218da20dc1a1083605ba4a1c459128517c60dd85f0946f044c0858284946b152430949d1878228a4203893713a128ce1ac85a084c30a5c1304a318432086c1424a2f870a278e20389e2945b03440914a2b86160c3421489e4945304ec1e1811682e705cc29b49f993f22822513c05f00c20a124fbc34313ed25e60a58978944b118c19d4a23808a0d0c4ee44df8b4e17a41cd84df077a0f624d1c9a302c128861e0813913a6045a50fc99f1295287608881090509286e09b809892b728540b0857d0ab100de01b895a942b0d6c50a4a1982720c8c04c4a17818e037250ac1410131284e1d083829423015c1ab8139141f026449d8088941b117c4a5c085129516de16985b693ef10ec4fb4a0b809601b2504c10300d9281e0e8808a93e70d0c4f94a0581ce1334074446388c6280e23084b89403132c13243d789f20f5a4ffc343067525f6022897c93eb0d0c4fa4553939a154c03549f5887626ea4cdc1d1036227d44cd49fd83a206c44c489bd130527ee1e584b893f326f404449f788be079c23e49f5937a2622283c507097127ce217899c93e315542a4808c93df10bc49444e7808e) (ReplayFast.packedGroup 6 0x1eb649b8b33002628a23cbc0d1053e2c8a108c1b9015a08441a784a312a61eb43cb4953842206e440287ff869e128c297c96d0c75105e0048a4c864700240444211837202b410887ca847f0be42974211837221d40dc8211102d08d60b08af90b9215e2108c1b90ebe184c2a585410a8e24dc0158103090608441a485af00c204dc0a68323114908460dc875d0c26152c2a085470056040c11a8211122d08d6309854b0aca08fc2a689510a8e01ec22c849f13c62b9c181800f06020e2427d89f90a7616ec18d421186ce06e43af845909061ffc030c2110092018403581ab082d0846052823504211ffe09b814d124a22923d6c2970efd19260df845486ab254c1ef41b981520d540dc864916d61eb43f4842f16ed1eb605687ff011a153c1ff89fb083e1fa2324c0ad0f020114056864915b61f4a324c0ad14ca077c32487ac94cb1164056807b05fe1fa420f84370f5a00c4045854f0a8e0ffc5968adf08ee0f043e884ff0f4a262c47647ff83be1e9c324c437037e2d0a1aac0a906aa19243ff831914ed1ffe0dc8a23037219243ff8355063229a42e985410b9e06e41ca86a10c920c642dc8b0d0732014453387f68fff0c641aa8a690b9e16e458683990ba615042e885e100a227a41ca87e9083e29943ff8a67805a2c5a532c45909462dcc23849e9886e1fa60228395061d19260dc8a23100e06e447e839508b200a403d83550c76151c2a585b915be150432488fa8d4306fc21b8afe8c9310345b8447d883e24a2200c385155906e605481b887530ff41d4840086e3053405243078792053453241b9850606e214bc40b15950a0e0df8275886e11520dcc1b9117a02b413a87790f2200bc04485490ba20d5414187b109462b42141c0ad04ea1ab4355847c84eb0c6402882750fbe040c015828300d909d618c8a6710b107fe4f48a32837306e40ff802d04ea0a5c13a831900a20dc42e9854114121f8214bc31900a20a0c504806f0fd206ac217845485070c641aa8a7a84eb0c641aa8a7683ff07fc4034235846a02920ffc869037207fc13a87450e9211ea13acb5d020601ec016805106aa0bfc241808b0a8e152c2dc85410aca01ac0d58173018a02b40418b5108aa114c20b843d050609d403081a1062e04540138399060e0eca0ffc103005a23b409a81db04a60a5c4c4854f0a9616142b28b6701c600441c28181083e0c241a181fe837319245ba80ad03721a7c32dc6a108fb0d0c2178a33071a0e4c5aa847c837306e41b6c42f156d06e601880890a9217441aa813514d202b401880890a9a25441a18483085e28cc5ab865b06da0e1422a844d037211242308b7988f213e41ef4b75815a1dec5ba8b770062077c2518459011a25d42a484f90ba227ac20182f90a692dd609a8b7516ef02b43df4b758062128c0ef808b0a9e0ffc4fd841f0cb72d5432d447b868610bc519838d08f528ce1a18a3294f7150453d4b7389fe200a20ac16908292dc602883af076e0e6407f831700d610f45b7c1ab08a5192605687ba852f192414b865496db13fc1ef4b6b815a1dea497c2e7125d2da601d897696170f0c09d807b06b22ae404480130a8e15242e48b0b0ba20fbc2428ac88d0b00c43424b6780662d9612980da96c7094c0c045638ac627ea5b0c95115891b3636686c905091b4636986d10509062e01c818a96bf00440c04b5d95b223f25adcb51082d084610884168247296c09142c3858603aa312c1390c4a2a4a5acc2b702492c4e1e083dc89d72c4c47641a389d6068c1424b578f6e076c3d3422384ea09cc111447b83d611ec286847c962f2c5c0364b558472115255bc1eb156d2d4e09c8a92969f0504527405d96a2017420b421384262d3a59fc24d167d2136094884c8317091c125818a96a313642294b4f842a0a1259cc1c508a9282e1238b3887ef10341fb4689811615242e8854712720d44505863702b21a225a6c34f14ed2d2e17c823c96930e941fb4b47810e02ea5a1c1e116850b161628534968b0d6c2d044d789ae12625a1caff0f6d282e4c489bd14152bfe0f18afe94af1164251847493f711642518472899327ec0924435886a13240c644d1945204ec52b448f89a2134c247453388220eda178c2f10a3f147c2994ae7880e2b9a55ccab914512d061d383b2967f091c07543b5881a0e941da425784ae0a1254dca9b07b52cf61cc83b292ab25545614b3b869629da59cc29305092cde0e18454918307444604b35954e261a599c35916112cc626d84d704bd2666081825313312cbe22c849e965b11641aa85a0965711641aa85a294270e3c50944f389e60a92509c0d314252ca61d083f6949b01fc526496783ae13fc4b34a2d824e28b252bc161018a295a54fc2c3032118a601c8628949b0f0454f428185022932593c0d5004d2c960028a92832b146c0ca41c1838206dc1424b238252048a4dbc1d7136d26ce0eb89b28bdb05942f683de9643004407041518436054430c4b1f8376111c2294b1d80fe0f045688a9f0b9d2c6e053880496330e1458bc0ff076515b60818a4b018e15b21f6c13b07860fb24f6c07f078627b4525458f846617842c74b0980fe2c224aec3c912b92c560418059007225da589c1db11792c4609a895d02652c3e0a6861900420492586c3551509265e1b3821708be265a585c34d16130f0c2d04b078782))) (q (q (ReplayFast.packedGroup 6 0x894050872d04e209ec0e586af00c209f413880cd00c604540fa802d03620c8c081808f0c8d018e096806286471c3c38284a90a8902860508061044a033413d827104fa0fec191812d0652072c08a87010d5e040c3254329819a0fec096812b0316012419440a1839a03341fd812d0256062c02480a106530164113c7170dda0d441088700814301840e68323019a0fec096818b044a0dac13d827104fa072c06081150d5e1c04050802b020606c439f864d044e1512191c0cd07f604b4095818b0e261bf420583c1064610041ec4323809217ac2f78939126e150450c86e900b21aac39882fd86322822066c73d13de1d3403089ef044a075c066898d03f1033613c827105fa12d42578249048e143c33f4063872a241a030c739019a018c030418b810201044bb40618dda0d440308323098a062c19485af811200040028a20831707340c5872d03be1d32262c32300c20d4404685af0a8d0ca6191813900c2151c49c8a4f13aa1ada191c0610e7e0bfc02b864306460ca401483190d110ca635484c50d7d0c8e321873f00ae01841a8808d0a8e24e404c80610e7e190c02b82ff026e050419184c506521c942a485d10e4e12d4257840b13d61cac0ca89a105f2143a262c35100fa0924126808d0a8e15342a4893912a2174404c8137098a0492321c0610bca1d340e681df0d5e062c39645e5810e0dac272c065017513161dc840b15362b42194c72714fa1c4c0c581cd01190c8e124824d0e4e0c8c3b8406189ca02c403083510652131402b804b0d6d131649c8249049a026450a8137024a0f243a5432986521c5a030c4e5065215e42e785eb0bca01841f686a90c861312030c4c500c21aa4321c3190e350186205827904fa0924126812702562ab41c283d907be0ee4092813702aa05840b18643081a0182321c6b502061c0a2f2c0b109c915c60198b6289cb0ca429e86e3081613942ac89390afa058c16f85cf081627ac372857107760654370432986a204e419486e3078216bc2b8c40b096e09f42bc85cf0bd605844f583d907b603fc372838509f226845a0432982720d4403e85e50c86031c20583c114422a4c0078571126e175419485eb0cd22b42321c5e50162190a336c5551272173c4c9835100fa102c1e08ad10b4619a623583da8c87190c31e86a68c8704e41a8803d08160f042d785790bd605841ec80ff070a2cfa31ec351027218dc49c85cf0aaa264c025807d08160f045108ad107b6004c23585a28bcb1794529870e8bcb0d440638a2100ae1d8a2d7c939126e1892031c063019a0dac4f980ba8a7b04dc124824d0d861b240a0812507921b82272ca4f0da90fb613c827d0492093408e8a5b16090f8652f85468593092c123843b0325018e39c80cd04f609f405880410102018a0c5c1bd0315033639c80cd07c20b2435083190ec21b54014836b081618ec2a5854d0aca15f44a883ed0ec600543b3821709ca269c1ed44e584920ee41e08b0f0e350fb6124824d144628cc3828385020624fc06e83d9026e031c1dc81250e350f0e1c28a3285931a8416483ed010601144bb80490786092c123824d072a03ac07f84e500da01c401681ab136a1b3a272c34b14f50f0e02283c287db020c022897700921b541e1c0290c76152c2a0806d01fe0f0a164c3ed09ca1b5438287610c26040c4fc854d009215f429e8767042e186409b82c88a7b2d3436a44e587da0dac0dc805116761b8436286e51412085c29e85b9062a10f449643ed815a1a7c35386b70696102c2d743e181521ce21e1c247049a2952164c15f05be0652066c7390c860f82065c3c3027610241a6802916162ae400980cd019618ec2a3854d0a9224dc2e48b090afa174408c83ed07de13940b1836f0592144c18c863d0bca0e721f0c0ad07c202a433480a9015a1abc1a6827b04f209c413e831914ee1b42334c409048e1adc36a871b0c76151c2a689370afa01141ca84d087c309f41f080ad04e2045433486a70d52031c34689d08cd302a405684090d3a15ec2e8836f063219a409d866d0d911a7613d827904e209f42a4856f0d3a1b3452586c48c871ce405686af0e72190c1a6827b04f209c413e8a7701521b42321c6430d420c64123824d008a0e5451189b101da1d8c36a81290c761d5c5b0854c8c8702a432146a1815a1aba321c0ad0c8602b413e8271022a0f8434e854d12a21a344f1469d8c2618ec353466d815a09f41388115077610241f0866d0d4e2a44346c385096e09f45a0466d815a09f4138811507c212dc31d854d12a2278c1c28b408cd324fc38246438d3e0c6436a45af805e1a3220bc05916d10f3e09b832387920492156c66d055a19a2108c0c714410186124824705560abc34e40158372084400a8061100a128c1a78459015a1ffc4bd8ad10f9217442e7898b0a921e8c20b808880c300540dc880509461164056807b0ffe1f3456485d10a920c8c5464015802a06e440b80ad0f9600a43af8211090602242a5854d0a8215f41ca840d06ce0ebc1db80ff00c204dc1fa83cf02bd00560dc8817042201140dc8917090616bc05687cb005201ec22c896d11da1a8446981df0c760eec2038a8f0a9e151c2a685a1070a16143d68951002a22941ed80d1025203b4321824f08de06024b6c91703c201ec22c8ac50bd617d424f85510012022a4a9c57902c1) (ReplayFast.packedGroup 6 0xf8c45f429580ae0d5c51080051421069e5378418830f0a540c384ca834306840d380268d470cf4374469f93e211821b0c1dd06c11a360f0808c8d03146429644878e060504243467980ae138a339c1b911ed19c603087088cd71364226466991e21a345548680851b238c104883c832f0a340cb4235880e08d231cc4a31639179604985e48c3b00ac57a45ff805a26622f3c2ff165517360e380368b470504507456b88d62b7a28bc4cd04c9119e3238ad0884f0d9c04182af878e119a156c343084d0aa615682a9055e19aa27bc51709ed121624285a28a8b085430044dd894a076426e820900022552292c7310c2507be0f783fa80b7021402d8b268a1b02bc0dc437787920d9c2a240ef86ee03bc2b5838a84df135413785e7073d126651380a489130d0c185448787760d4403e840b09122a342438485013a17fc1f742fb8a360654206860109320bcc17d8339088e2d24142449788be125a282c9cd04120d7451e43e78a0a0f9c405450587ce0a6a0c9c03b137d05b6282850d09ce10ec1c8816d03250b0e49c84590b42003c267427384ee09cc0aa40e9858603a2289c12d0c39064e0f88192864f0c9c2384347807a049c1a380c084530d2c18c8a68836b04ac0f483fa832f065c11481b4896f18e4110851309560e7225ac33d06110d1e0f6834681f70eec07d43e38792047a1e7c38515b90dd60ec89430c16185449c8551099e0004561436183a6237a0a9c1d30362054a1a4c31913350a8621b82a082a712945694107874a054a07dc07d168903de07d80f681df03bc083427d89fe295a13cc3850cd109c627c8abe849b11641ae85cc822b1ce408a81f50d1210e2124c38512e107d60fa80ad016e092412680610de61c2401780890a8e24e413887690eb6284452783cf0e3d09c649c85df142a1c7c024808516d1045621c833d0e7207d405781150d4609c402289bf070a19fc20786ba84e30cf40fa808704f209f420786bb02aa104419e840f096a09e425b827d049209341ba836106662abc2928125025e0f8a08ac439069209c413e811486931ce40fa8439015e09f413c865302aa19c413e8739087202bc13c81f50ca6055419e8249049a100c1ba83490666049431d84070a8e1be43928939147119c631d854d12a219c4299c3850a6519c6124824d13c60f641dc83c1024a1c92329c33d081d19461dd8405157d07d603086510db602dc05781f50d861a7c19e86d5149e15642be86530d121b12329c04b020624fc4ad84030e361b82328c0b50e89193e2008a3a8b1b101c57c44dd84120d742c644bd95e6155420f8a42887301843a244278872109a1fec4bd09b906de01c81b685370a6c0e987f687d3108429d43e78d4e0a6a0dbc1b702450c461a1831082db05b425c416b86560cb41fe412382d6063a08ec153024604721f2c1e109fe11421f1c3e307ca19c41f4867887cb0f9c1f2867287c7194432783e30ca51d5e040872a8bf304e42ef895288cf119c19d448982820eec1a8840b0aaa17442fc809d09122b423a6cadf0e9711ac573473f83f20fea39ec04b09c51cc649d8a148cdb26a431d409986a204e45108099002619b220cc1410d51060e1ca8aaa81c30774129803316be03820bec02d00d5001e0c1800702f905be20c816e8e5b05bc20d84190899109e2138a248e57010438bc6b7068a0d9438b4727927a03722b1c56313d51abe02886ae8e370d7c1ba471794a228aa35bc32f0d6d1c4e18181690a6d086e10d86188e1f0f341e589ca8e0b2ac404441158d1204521b7c36f14de2852381ca1514de2b22366c13b0d9910760e8841c8adb00ac2b64189824e062224ac35d09290b4e06882d28e030d9459a46fd83ce2b020b9c03302e51ba62088360881f0d7c20746e5807610dc0e1830f031a03944c0464b8696192c31346e3879205340f246d1886e25c2367c35b00fa24e42d0800f14291b3652584090206268a364c2ff165916be1ae8139124a151c2d746bf951e153c1c283ff153110562d08415077a251a314c0ff0c51191e2e886470b9d1ade2338a2a8d6b17441e889ea8d5f0d2c18c8a748d57116454b4689808a1a22354c35d12991a9e0ec88c08d430764470469d953e063a346c8c511a116362c6809a8287050c5458935149d1a261ca89be8cff278c52085f5000227822eac3cd0f2d08ae0a0840507760f642f585f512a224e42bf85d5013a058c1158ac88cd3107c23243d7870a0f5a326cb111505192e25389390b9e2b42323c56f12721892321c459094a26ca2a2c14d07f914f620584a915a217444c985e112cd143e499808c8a17129c1a78372898b04ac30e44af80b22c02230c139149d1146046854f0a9a0ffc4a8896308ed10760ed88de8327010c12c8192882f118420e43ed86322cea0f2c365132100fe01f81e48653079c0df843103190c8e4d383dc859325bc2d8424b8496062a13dc34314e5092e28581f6848f101457740cd885e1142030c061019a089e041841683eb1b0c09c853c80c7024c05f406186d601841128063017d072e4c7861883170d0c2178478819b018403180a1844a023e1b580c280eb011c0f882c880c7092c1238041019a018c0f784370325018e06680410316018c0478247049a04b403a80e6811f018c0c580590092023c1f68226811f062c02c80cd009204ac113406380c2)) (q (ReplayFast.packedGroup 6 0x4ec07a80cd006604640fc836908160d2c54e85d90afe175c2c884a900b202b4030836b05361b4c07e898101fe042c089850302c103561b48059015a01841b583c9029a072c4c380d483f30d2c254840b153a17442eb861b03f2264c056829b081620344048563083e28bc4b841f9829a12bc101880d138a103428883768233102c07a834b153a17444c9813b019a00cc0fc87ed078204641ed84f9134220220fcc40b06962a742e885e1132612a417f81f90c7220320fcc7f50d961fac363845903a611d423984fb09fa107c21089710fd20e1409789e307b21fcc1de840d0bb619dc31684808277102c0668033069607e43bb87d9063208a401685cf0d5e16e407f8103150a04ec3eb41f9819a00cc12e80a103f21dec18c80510452173c2e985b90a820c54504843d13920cbc4ee87e083f3102c1a5877d0ff20c64114802d0b9e1abc2dc80ff020607e212ec36b011e06e440641f98fc62a1409dc395167903f602c862281eb0334019880a81c323c409a82e904a6195c32a829304b9035610d8219006b2bb451b85f1074a035407e403386de00cc09d847f01ea0d144ce8aad06fa107c205803500c203840da812b0e760fec38781cd0ac613dc47440e1868a2674556837d083e02c41a2840b06c2237c0fc85630c0e132c07088e908ae252a1bec385083e102c1a5837c81eb0d144ce841f01ea02c444980f500ae102c1a5864b09522a740e987030ba2173c2f0893908e624ac22b82031136180444c447f80c211fc05888b688ff015c32584a90e06020439788c30e5622fa09dc03306de11fc1a2834b133a029c556813b070a107c205837d89522a740e98ae50ba104ee058883882330bfc1a5840b153a17441dd85cf0b9215bc29e8a4d02760b3408c403386de134c28f80330162239a07ac40b080216aa019c34b155a0e141158061068a26742b88aad070a107c325840b006a03d4361837d0aaa264c039858107b200cc1dc88f10e9e13da1bec43300c2293c4958137040612841be87010ee50df609b834500c224041b28a1f06fa2912361c64b120903d61a2899d155a089404080f513be2204388872a81eb1dd4441812701ea1cfa2b8c40b155a0e142d5864b069608ac2b845ab88c228fc5014571810222d4394872b11651286250870e8a3f134c1b780610a3e02c4465451f955a0e1439b80810696192c46e822b0e56236a269c36f014e210207ac3910baa272a019c033039e03d2179c2f30a3d125e008857086df0dac205849701260dbc3d387bf09a6137c2d589eb0ba2178413e87b68b5701842d5460789fe01041a28aad061a0e1420f860716d916ae02b87c10d6202043958aad0daa1ef226fc1b50181134e02b80990f41132e5a78a3f15890dbe02b840b063208a42d58a7106de17442e98137132617842a08a0903361b0c269864b0946116444284cb10b606d445c84ff16da09e423844d38336015c18c82290ba6150450485ab06de29c4040806109a6132c43186ff0e56217a265c12701a2132a269c08100c2224438a872b1119066e11485cf127224ac2dc83150336134c18c834b150a174c2a085d1132616ac09e813f00ae0dbc03e840b05fe00b455181550366137a361c861111e29e446d449788160d2c17f86c30e5a125c31c89eb0ba217843d387310ec21e2c3c281b50f1a09f60ee827c8ec30dac0dc87b48e63102c4f585d10bc2074c23e89fa892f1cc424b4745842e135a24bc7c10f6a1e2435884968e630d2c2058a9d0ba21f044c980610d6202043958aad145e1ef2396c7bf0d870c6402882290b9e174c2dc8541062a10f4361802d16de01ba392c38516d91b0e02883190452174c2a08a090d851c261c28a028d870d144ee88588d770d945538984819b27cc06642bb857608f232dc01d14b9033636189ef00c2196c18c80510452173c2e985b90a820c5435d843d005a01bc0d580cc87370ef41cd46e986ca13a437446f984a6037a20bc443082d009e39680268de7106c22646e192b61b8452046e986ca2a944a7833a8dc30e6458c46d5870a2902362c1030d5d1b0e4f989ef011d1aee3bc80510686277450487de88ff029c415407f80fe298a0f8c9af0dc9078e03d865115be11ac564418f838e1152072c1c7007610dc0c789710322078c072416d83e205b423f46b586d602fa086c05900760da404189df021e0e543f4810d006e0cbc0dd844b154a25841d982850c6705bc07b462588b2128c03d803103be29f44ba85470a921ad43644623835606ec0e4822d12f226e2293c3c916b20f8a281ca31026e072a27bc6b714560a7c28184f689eb274c4ca42a589ea0a92283c5ef0aca037a282c9cb0c65135e26c84d683db07b413d449780c20b4a121c2430df90b4e02086b7068a020410b836906760d140208a2b09de1272139c3c50a3609cc221849684e72684280850684870da422f821703ce06fc293418581a2011401341558486091429b40f98782188a070c3fb0166029c487884908162ab41c280e111be04b4095887311420f0409c83d91512275a070c929083e2ab41c280b3121e029c424835108160fec5b685f30bd617bc2c28939126e159431288a1024e21cc4c680e1119103d61298b210ae1039e068803d145a047c169815504e603d407c8a05030a039a071c459094a141206fc0e3000a037a265c1370282) (ReplayFast.packedGroup 6 0x17541f287aa83f300bc14b8a0f094604dc0f287b283c70a540e380f503c61a340e38859021e196c4be88b9025222120f1c05700c20d2c2a389390b72293c09b825e81eb015c030834b005e184c5078547026e16e412f40d5833601841a5836b03c603d435687870f2206e41b389dd0fd2284c3d9832f086610a425c821701a9078e0308297094607e43c387b3042e078a0fcc0ad0dd608dc41b419b833605bc45f419b81ea1e9a0b7c05704b905963c889f310c105563d789f311b504360b785e5006a089408a816f006204340e681df03b6102c04485470a9a24e42be892b040605940aa87be82cb089408a89f3038e00ec4788b51047a0b7c17782f502ca03fc55041558d6207fa086c035044a04540b780310116151c2a6893912a2293c09b840b02aa27cc5198a23070a2bdc08683df077213e40c58335130e279a0aac0310116151c49c8b4f1256080c01a8225022a0554162819b0f7d05561a580310116151c49c8acf169e24ac1018057044a04540e38b51061207e4480834b15d6071c205803100f60bfc045854702aa16e42a8845508a6107c21e8451062e11ac27d84fd09aa1052184c1c7069600c4045854712722d3c52781370b72089408a805704be240c312890084bf114c4e18b5108aa1034214825f075e14644f242f7885e0d0c186801b08be0dbc178c40507760dc2162c1e30f79066e31287c082df0fb401a8225022a00c41b5816f015a06e40cd8a33070a02242a6895108160f7c18484f90d82279c0c5419b833600d20f1c2fb081a1aea0cdc031011215242e885470336085c0568225022a078c35882fa83c700c405687bf03c61ef2123c0d313ba0cb41c1416f806a089408a803102de27cc2178a3306861a941c289e708f2022420584f906a905be0b7803483f30d9401d86b703f105be0b78789006202242a485d10a8e089408a81c716a2210442181e3046e20fa0b7c625108104363de82470f250356290849c811f05a40c04035811e00d41eb405b951a2c0a01ac08f00b6035401a83ed0f8d00d646689f3122a29f42a485d10a9a25442be854703be00c43aa8739062a102c0f18913081a060c086816f070a00d450188a282df10344b883af086610a41d0897f0d0212e201ac40d05e200ec1c2838d07be13e429a852d05be0bdc28c8163138e272c4f28137089a111401a40d5811e03540b783ed0f5105be04780d50c4a00c439c816f068628cc217838507da102c04486b30a9a279c4a88b7882df0fb43e240d5811e035445b410d826a080432c40d5811e27cc31288e6811f00cc06a810d03a2023a086c03301aa016c086816f13e624120b7c1d106960c62086c3490f810356019805b11860354253834b021a27cc3538aea821b0fc4070c40b150d03560ec808f894e0d2c575405b806611d4193805b095e0cdc1f6840b0f160b143e283690fd2117c51989ff0f2a0e14536405b88ea00cc0478327090e0c540b7840b03a200ec4f9806106d602fc08680d5021a016458f8a070a9a254401d89f30ee6220435b80e10c2e28dc57685f106620e145018a9111660ee427b805b060a1bca198c083007625c431983b282df0c9c2438a070a9a25442a3807b13c62b7c22b803b070a0c2c1958aa5066225c40308b1f0942016430b8a3715da05bc1d980f70be112864f98840890f00ec4f98061106a1cdc02c810d0d6e218430985470a9a185c49b8951163e28dc57685f1076a236c4f18a4b070a223c4b8816f00b50fc6014802f0f62288c3c84327864e023c1f8803b0e7211a418a836b0816121c0ef80bf021a239406ac0d5081a04bc0fd8658890f102c01d873900f60c541a582ff105a232408680d510b6221c017861315960f042a385a108d62afa1f8c08f0e720fc4086840900f60d2c25083bb10b600c453e8487150d023e18a808e83f3127424d8521088607e2257c9f311cd128620283bb069600bc3098acb090f2afc2b5854688ff117c300447581260fc618a86b487b72aec4e5432786960c9a1ebc31510010f1620f824886fb0cb41e289cb13390c2622f8343085e062c18484f9070a0f7a1b8c343085e062c1eb830886df117c1a1842f03160c2418684c7003e105c37486bd0a022792125c24b04f50c9e0ec831989522baa18ac08704510bf61dd84050c1a2b22162c42f0f8907a6015840b0d8904b60f4812d07f50abe1b282ae85370d9c1b8422980660a4c11441fd93e607f43724293838609d213fc1c315f908a62058033131a0d2c13f8229086e27d43c18a9d0c921df213fc033131a1dec2e985410066263402882fd0fc227a40194237832a08dc17d427987920fda07ec0fd04f22db213ec36b0175066e1b581b9015a1f0207ec4ff064e270207ac0ad1055033613f8b5a813327cc3d9403381fa033401980f504fa1fdc14d809900c2066c02b825d1011066e0cd86d30ef604ee0c7813b046e065204cc05701321fb213ec0cd006603f407a8293053609f402b82ff101a121c404427d83361dec0e3840b101a128c4f585d10b9e178449c827d1256200c101840d16960be416286748537024c35a4293819a00cc3fb413b80761adc4a5830502750976370867883f3279409dc365093612742238523146e0ecc1f883b68233043c068812912f9038611286690402038207ec0cd00661f6c09d80cd006603f4056880081fb)))) (q (q (ReplayFast.packedGroup 6 0x72a0fdc033107506662a781990a8d05be17f816e80870ce4021899e813b0f84046405586b6101c1dd8ac500aa17ac22c86ce80ab05041dd8ac50bd617d449c85c90d9e15fc50a8acf013a0fbc22e816300aa2a04167892e801300240df41ed80662382001c409069a2bac54382fd08da000a0f5c5eb13c5075e019880e8333164430d89390331072e0ec896a834f10240d3850a8377155404e416f83fa189a00ec35b00b50026004801d00f300cc47b405b80520ab2004c079003a08bc2548aad070a0682001c0030012016a03cc01d022600740ec84a900f208ba089c033100901e61a68aea803b007447e40778776101c547402780ae149200ec113131a044c00e822f0f7601e45298aad070a24a420f8027068a01040b78429010201dc1b481bb0e661cd442e89e50d6e15b419d83cd111506ee0d8838510d200b408189e30be617bc2c285650e4d05be48d88d910fe01440d8810313c6150c0be402786b2116401381cd03a6075c1fd88d310ba23b409582ff13da222a013c943004e1842089c0c3003b007411780a700ed01e60e988bc80ef20f40b788f2803b0a4c40381fb045e007405f810f0452042c08984a50076020c113805900ee2d4456180791462072c0dd83690d6e12740f58a2a83770cac197849b03da111c0f840798a9a25442a3807b0e9a246a00ec0bf0076016403c822f003a0ecc1c2839504522b0c2a6802792a2278a00ec1bb00b2020c01d801d004d07ee14981fa8403138414583fd0522037a0fdc24d00ca080418e81fb0d1d080605f822f080e170c318824d04c623b410084ff0d261a6429586970d160b9427042638b8618c41268263010600ec1ca810f07660074074869707fa1a4200ec0250039098e2e18631049a07ec34b848109c20a2c34a828704c61a0a126c1d303b21ff2117c22f11f5091e20f81d30ac508be01988f483330764252845904120d741ba84dd099e125431386a9045e124c0cc841300a60b442ce4245870a0a82121c6a903fb157405e41f3885e28cc33589e683d713bc19d41e7928a0e720f1c0330f7106fe0f188e080871034594401b803610c459b80430036090c0f980c2837b0f1c1be40f7931a07f200ec01d01ed04360e1810c81ab0e54123407580ea03520c2c10b076905960428184824701f416140cf848a033a05ec07d0499010e00d8431166e010c00d81f30179010e0f5801b0862079c2cf81bd00360ca421881bf089e079c37e82bd0086048c50584350856059413885010a5612e450e838f07460ec20f5c01b04fe006c0f980bd003607cc0f381bf03d509c6030875a84bb148c16e41d591d623840ea880481ef0e0407b83a6849704bc15b84c8842b0aa43318667055619920f6c2db05ae12720f5c23d042e02ea0dec2150a3a296201ac1030096256a00dc9ef003607b200fc9bd0115006e00d81651175006e13a801b0062117c1b48083081627fc0c583b904e1006e4f98165003e00d40b289f3037a018422f81eb0496006c427424b940e15344a88547127201841a886370c5e04dc10184d708be062c00d8a3309f2092c4538385162507ae503854d12a20bc20deca070a9217442a6857d0a8e24e403086b90f1e06f43e6836508fe09cc101825d03c906f65648405052d00d63ee877f006a1fbc030845f00362064343855513260bc201ac45f03160d0c1a886d700c2283440c82f10bd62924125401f93e60594402801f006a0594030845f04f607ac31d83c10a9a25440de818a84f7018400d87cc83d7006c453403582ca00c401a83bb080a117c13d863a806b1e8c382878e803f059422f81eb003e00d4484401f80c2117c00f42ad8096168a0f5c3bb080a00c422f81eb011609ee2a6895106e107ae0e6827a803f276c0f5801e81330ab404c42c58af615e42b7893915290a5e0a08ab5097d09d60b2880484bf0d44233889c84bb04dc25f41ed82ca23ca0d0c405077626b4564416582ca07b40d04165834227dc0d0816503d609ea0b2c1650342089408a801f88be062c217834313ba28cc09a830d003a007c2db8417079a2a9c4f2424b885e0d0c519830d003a007c20b84c713ca13b426441658066225c019880703420594019824b132e20f2125c03309d61a7a0b2c1650066201c019845f052a20f40418369068610bc0c5804513fe0c44274837e82cb00cc40381a1006623b423484eb02ca151c2a589390aca118441e80ad117a21a42ff87ba845300c4017885c82cb022c4c48031005e05920fcc087017d07c62f88aec83c700cc47141bd89f20f0c1ee41a193ea27bc22f824a83370ef42ed416d83a222f2019c22907da00cc4f481a1069608a40b681bd0f26066c3da41bd82da00cc4fa87be83430a0c019419b89520a5a0b6c293006505560d08448821b10dc0f840f5837a09d206ac4e7072e0e442318343087605b204cc343133900d61a1894a803710bc1a1830d003e006c519839308be105c374818a806700cc1f68035021a018418a80d5013203d435683f10f6228442178a330686288c23d816f0f3e279c186813502aa0f240c5801d0b6d03d60e3816f02aa03d40b2840d03050266086803501aa01841b5819b0f0e0fc43d881b9011202642a6895105ed066e05689f3106903560cd80d500ae01841a5840b052a078c356879f079207e43c887e91426107c21984290972) (q (ReplayFast.packedGroup 6 0xc6a155c00306390aa600189108543000c3a942978006207a149c0030fa10a46001870a8517000c4344287800621ea141c00310fd09fe001879884fb000c3f3427580061c32139c0030e0d097e00188708497000c487424780061d2211ec00310a908d600188968463000c457422b800622c2111c0031115083e001871e83f7000c45641f980061e920f9c003114907b6001889e83d3000c3dd41d580061d0a0e6c00311e50716001883c834f000c47f41a380061d1a0d0c003122d05ae00188748227000c3e5410d8006205a07ec0030ebd03d600188d481d3000c46340e1800622f2065c00311b1028600186de80f3000c418407580061bc2030c003108d017e0018806806710340b5400386d601d400d803311ee000c070805f03d9000e0018113014e000c03c80330952044c050806100ea1bbc563838503421d5c427407980f2044a050c36b00be024c0fc8003022601e45638385014200cc1a8822b11e90286019806103d201d203cc03300be0dac03a801b01d2017c3a880610eae01d202fc05f06d601d400d807880bf000c05681fb00be03d4001405f81420dac03a801b0066257c046805f0a8e15344a880cb0e8223d403a836b087208da050c0030162044a03ac00313e600cc03a8003014202b4486892101c2029c40e40e18952076402f40758066000c4f98003014202b407e8075069e04340ea8aeb01c1043600180a70141038640788150a7a206a03ac0330142000c08680ad01fa068c1a7840b01c200c4565807483470d3c00180ad15d61a8447b40fd894e128c07e890a821b028458d800281fb27cc00140a1800627cc050407590ce22ec3a08074814300cc47c80330142102c001834f01fa242c42884a70a16069c10486470ba2175c2e7891d11521524039859112721aa42678137009200040058089103629e443b8ac7070a037407f8157130206ac11840fd80660284205810d01fa21141a28033000626344ce8247105d03f620584a313d617442f0899301fa0d3c3238345094600cc001898d133a107c2b181cd07f6068c0958361119d068e12f81d31111043635a80a1841e028425180788143028405880028143028421b834f081600cc001811315962bac0e68813021a096443340a1869e102c1b985d10a9200cc0d180a10ff5068e4af8aea814323dc53e880480bf02342a485d108160dcc18f8321000600ec35f808c800707cc0e28033100a2634494841f0142102c001803300be068c0e9856311f10286050803300c207a20f9c00300be089423480e8838b021c050c0a10005017e01987b9006623dc4f781c5000600cc253805f1009078e010804914360f8a0e2c03306d6006c47c41a3806622ea0c5c1e112d506262b480de8007000c0f6416585820fea074c36b0011000e00181e281ab15242b78b250111032e3a5824c8033088c0d140038032000a04fc8bf13ea240200cc09f00320dac0dc409f8032045404f80a91009027e1b58087002a102c31d854d12a201e4519838507be13e40f9818a8033006404f84a3069e2b442e885e1132600cc205836b01961f7407e884b09be20a42008a028197128c1a78ad10ba217844c98033081618f440280fd11d600cc1b584df1129027e3ff801880bf0d3c2974019803200cc03c89ef100900661b58b468007083c0c4800304ea00640198115042e135c16982fb103100661418115003200cc10b836909ae0b4c3f786cd0fca01141ca87e913ba180c35b89cb065a126c30b80d30706111c22583a312ae2874011c23d12fa03a4099401987760d34019840b042e0da426b82d30c06008c40a8ac50bd617d42e4857f003204dc0a5814704e624fc59c83990fca03544e5401986d2085c30184d7014a008400c805f0d6e28ac24e849b0c2e0cb4288844316720fac4f2839904fd008e1b482170c06135c1698023026e052c0a381c51672114c38784291396106c04f89e501ae0e0c0b283990fca040c11a4023842e135c1698369014a092c00c8023071a279435b8504800706242058275042e04540018033042e045426b82fb11e9000e31d80290a9a15f44a885470b9201ec0198369069a0eec06589e3000619441c284fd09f611ac26b85a106060c0413e8137014a008400c830b061e0cb4197849d0a220fac1cc84d50bfa09fc2f187190bb509fe09284f107b509f61dd834d006624fc0b0816304e60fbc1c58101059612dc2ee424b842e135c1b480a500420064185830f0d6e0cb4219842913920494426811f0496112c15d427b93961fa213ac03306d6006c47b4273869a101457c420f806623e20c4c18904f907a63a08756831306240f4840b041e0d4451c8555155a264c384420f80660dac13941e9831218f442181e9068a00cc4ee882683d3045436681e9109e1bbc3ab4189822a083c0c48033115600cc1b5801b115106261b5818903d2040c139804b12b609d447c4189836a0dac019827300960624490834710f106261a2801b0eca21dc0c48385072e0e445208a1f123909d600d87650eae2472139c85300362142107c20f00662252107c20f00660d144ee8866841f00ac0da840b03d2040c47584ff1076012c556838516da17b413185eb0bde0b8412989390a822764107806a84c7141c5b6424d87761b3a0fec4a50c86082430a8593136d075e1e4864c8397075c40841998332) (ReplayFast.packedGroup 6 0x2742a381111272273420c87cc813b007c0c98385013619fc47a409b8ca6007a02dc001003e026c19e840f123e0dbc1b5805a81370004017835700ae168c00f86531205009e20383bb028209342458a60803f007c01389f303d1007e000802f0096026c0508103013a032c15481b1003d027604d809d037d02864fa8026812b040c1a189f5012a032a04dc02713ea0d0c0708103012b0cd41b68308804f009c160404980020c64104892b0585009e042802701aa028406b835d005e184c2a389390092283c04a809a8093152c2b2854f07fe15440e38459005e0124005800f130202f407f80dd070a0f4c4b886d1083e0c8423b4095826e11643098547049a071c06c81f5010e04bc03e8203012a091c11781bd039a0bfc36482bb0c26152c2b2854f07fe071c22c802f00fa0094062865b01ca005c07f832101c2037406d83d302ee11da06ac0a1004e035406bc1bf03aa068c0cc40d5838e03640fa845906ba00bc30982470a8e152c12685af127215941178235037a078c0e68981149e03fc09b811f1506031406b829f01ba272c12440a188b20c240f0818b09fe153c1ff8477083e02840f2818f03d10286043809309c9027651a89cc812f000448140858002069a031c0010f81015618482c103c2017a029c6730631010e252864305d2163a01fc253051500de11281150043272c59c4001807e0004043802100c500060008653012600840608001006e09c408680fd0ead00de01b803b00be294c02b835700a6010c3388211041d014e18a821104e9010e0408717000100de02f8001068a091c21c8036807f194c0004021807e021c00086530036024c0108043061204cc0428055010e014a02ac2c303e6078409c80f9022e05ac062810f12f9010e000803f0042194c04e80550652194c1128115014203542aa840d0a360be435d85310a12010c3008203012e044a050c65303e50276000803f0042194c049808503e604e407c816b13be0cb41978545020d021601f80010042015632982950469008601f80010042021c04980538ca602ea010c0010ca6089408a802101fa04ea010c0010ca60084184803f0036089408a8053062204ea029c08703c213fc046809d0a9e153409b85ad12a2075c14c82b102b60d32010c03f0002021c32980930176194c0e681190ca60a2c112811500ae0d5c0178613141e151c09b89391256080c010403f8002194c00083650036014c02f8081068a0abc02a830913ba0d14040813107f600fc11d8265054a08544ac8aac80ab02c404980a10451014e000805f00a6136c13c4053844a04543ab4037807602144a5830b055e291a000c6a300020154013c093168d0006000801b057a0154013803703f60a540d04037872a25c420f811906120f94201818280030154000801d03d100060138055006e000400d8231052a0b0a000c06502820364203867f00a6151c2bc85eb011205840b18ae700020a3c27e80ec80a724e42ef8354806f009c1ca8971021e0154022801b01a204640758309030e00dc0248a150aaa152404681e10581009e02a822f0036014c15b80270585014e06f867f080e0eec0a0835b02d60b9416e802f0c2614941c48387157e151c007805309f6172407d858d08b6079a06fc0570a4a0a2a02ac0df14a60152050c12d0181015606f801b09060a5c17882f505f60d6c0a083bb080e028416b80ef05b6012c57484f50ab217ec02a82cc81df028416b80d900ca101c1dd814106b6177c16285f9067617ac0b1856f14062b9c1478a930982002c076c0ef09c5028617e80a100360bc41ca804501a2050c16d8ae90e7a15541cc899306722b1418485d5025203b412d84b908520c3a0a1c01b05e204641848ac513260cea06fc14303f2019406f8351006a0a2a06fc0650036024c26f830904e60a1c00d82bd09fe040c0d08041068a0c2c1c2898d01ea0774129826301be159c2b085ad12720ad40ad8a4e84e700d415b829104e601520fcc27d006a0a5a0a1c01b01260dcc16d82cf052609fc08984cb0612137c0a181f886e7017c5638385045e2904109c057039904463e1801d121104260848111143a084c4b441e5810e018a083c3f7020e07921b8c4110a690cee0a08555149e0432177c0b103d1097607f853283530d0430240218792135c0e382bb0042009432d81a9146e0a74177825c803f074400f817c854b13cc152833a80b70d6c02d87ce86df19fc48f436b870a064a1b0c1d900bd0d5652781f286a30a4c143864f03f50d3e0bc84768577047c092852705750d361f283c516d90d2e31383290d5106260c4847684cb280413284cd08c90d2603f855514d50d1e22c8afa81cf049c073433987962aea073c08501cd048e1ae8122866f0764160433583b61a142a7854b0b0a159437c83cf092e00c45b24331805a012c0d88552865304e40f94229851607a432782348007000c114432780062c1a0b6c00302d90a36001828c8643000c56c431d80061c8218dc0030e390c660018926862b000c391431180061db2184c00311d90bf600186da85f7000c36c42f78006208a17ac0030db90bc6001882085cb000c3ae42e180061bd216ec0030eb10b6e001878085af000c3f842d380061dba168c0030ed50b3e00187d28597000c46b42c380062462160c00311f90af60018922856f000c43e42ad8006))) (q (q (ReplayFast.packedGroup 6 0x3763718034811700bc0198385006a02b4046808b0a96159450b8234807f07a41538035007e038402c80ad01ed036e03b822e807f07a401f8395006500fe0f48035014e0a9c09a8035015a036c0b881f7054e05c40198517007e195206dc2a7083a073c0e540d995e208ba06bc0a700bd03564d082bf0329034623480088003000437b40cb80021bea060c00105c102f60008144816f000410640b180022142052c0011049028e0008852813f0004413409d800220aa04bc0010fb502560008842812700044254091800220fa047c00110890216000878880f3000403c4081800220da03fc001106901f6000882e80eb00044194073800201d2030c0010dcd017600086ec80ab0004030402b805600d2025c1c1036e095c0c6404983960d8417840338da200ec0198049158e25c4185848906560cbc01a80ad07ce107c051805f00aa143c0254055806a02b4018808b0a9e06fc16083ff1286069a025c0e90596250c0654049806a00cc056803b091200241f983f5075d00ce01a804900760c2c025805906560294019819d034a114a019c035015a0cac02c80a5043a0b64019404b8076122401a80ad0011012601a80590076012c30c8219043601241138b5103e1012e01a80590c3208641b4821b0092089c01d830b065e07245528284809300ec01a80ad0912002408583a5076500f6210808e806b00040e2402b815a06fa002c089000a00c41118a2901e9009e00d80ad03d206e404a82f6803f0adc0b5801b03720a0a00ec02b009100660008840802720e4000c019003a02d400e89ef004e004c000801d0032007c05987d4803f0004009804b1166006401a801f003a0d040498605066600f444081030662263446d403d807a049c07380908097012c00980190002007c1ae82110d122202009c0350002007c00c801d068207f40098055009627340a980e30aae10f42a0802711de0174446851310ae040c0158b6f00d5017600f803503fa000402a802711de054c00c801d0682131445f4055803200741a0840f0002006400e80b30f79012608180dc806b009c47280018002006400e80b30f6a00d434488648003024c0a0801f0412101c00c84110002087c32283bb06ba1aa42ac85fb07de155403e84850d35007e00c8689003e00040138902803f007c01a800110dd009e00c835f0352007200fc0010f8200740598018803b007c00e80011019007e00c8653003e00642038141004e15e42f589e304ba058200fc01d1011006600f8055009200641144057881a0bca02ac0570092015400c828a809302c4024405780fe021202ac1e9006a08ba00cc049003204b41844019810a0174009823500ae017401e80d1010a116402a84ff045e0a9c0248225022a0204042800101260f8c1e4814f029204742db82a305aa12c4259867d0032198424681550cf5015e093823500ae0214160801380e6003c1ae801300e70f0422c835d069202f4005857316a5012602b804880ab2b1412685ea8093015418481bf00e6182c49c804903fa0212039c0850c86017202ac05d037e015404b809d010a074c03984bd069501ce0398084812f06fc02a809703a60214091860b08fa250a04ec0930181025e1dd822e80ab01540df808504120004049821f012e0eec0a08243046a04ac3204097812e07bc0958234812f021407a8073044501560df808508b208241ae8055001e004e0098a2080ff0174039830903fa007c0df8a5305160bbc27f8459020624a4556898d083e0e14070825303ba0622039c01f00e6294c14540738426073400f812b036a07540d1805d08b20d740008093043e06fc14684a502de133c1de83bf0aaa156c2f080730c3610341a3865d0cbe10fc1e8820108e218ac25d853a80bb0b0402bc9ef003d015609c807f0375007e02f801d80aa015c00e833f003e0a2c511805580ae01540f480570ca6007202ac05505821a2404f805580ae0074329801f0516017422c802900960d7402b801d010e068c0ea863b0b5e25942a785470a9608d409b813d027e16b449c854107922574317884d0532082c1848055013a13fc04b40a187aa11da04bc2b105660b9c0ab858900d6161c0bc819680bb015c00e86530109015e04b800100ae071c02e85cc813b078428780cc812f025c05b8056811b0cdc0df4057803e0794344886503ca29fc20f868900ae007c1ba89f310d9018e044808d000607644fa82b680af021c04980bf0002007c344886e803b018c3448057003a027204fc01f10d9027600f886a80c7018c1174097803e0a2a031c01d00af07a43dc801f012e015c344879c80af1a24031801f0f36015c03e8a150aaa0eec2f3409780ae018c1ae801f0d121e6c00f868913ea1e4401885a280c7018c00e809681370ef41df85a480b70cf4302401f8136016c017801f0112151c47a80278b9224e41ae8026803f00bc02b805b06ba007c19e809d0b460284234836d11de027c19a8103016e1ef2050c01f15c20282066c45903c22522050c02f00b6015c1ae8a0f0b46007c04e833d016e028447788bf005e02242a785ad03b60cd4129810302ae1f5427f82b48143007c04e805b090602dc01780890a96150402b835d0b4622fc3de810302fa104417c81ab019a10b204ec01f0ca6027402b805b06ba00bc04485a30a8e24e426788e4813b016c017809b0112) (ReplayFast.packedGroup 6 0x25422c81df0a9e0ffc03a854d12a216142a8854700f609a408281b300d601c4006800b001e0144156817b126216ec2de85c104a2107c2108221013601e41cf85a106f618841c284b4800f01ec01481df0112151c2a783ff0b0a152c2a0854d0afa013c22c807512a2159449b800700160144026896f0a72157c2ca85bb0b5215dc15680170cda057c03880bd023600741e0803d0956090200ec61d003a05e4050403d84aa00f403c4017801a040c033825502f5001e03d802903be02242a3854f07fe16142a585410a9a15f4027845900ea25442b28551000e19b40af806b00da01540318325077e0f4423b842102ea176c00b80f10a71018e22c80750d920ab42dd85bd0b861624078871300f2171c30e84fb069d015622c8301077a1b2415685bb0b1203c4079853706f605d4050400780f600a40ef80890a8e153c1ff85850a9615042a6857d009e116403a89510206040429c85a70abe165c2d4863f0c1217142f485770b160954003806900c609bc037803d088201e418084ab0a2a01f423b83dd02ea015203ec4ab011215342be8547126e15442a781df00fa0dec12083d5023602f40b1407d8c36161422c8011030211bc05b849080f3187c1c585db09f60f72037c5a707820efc1de80cf0e2612b2031c5b90d920e6c1894007800e01bc21082ad0d920efc0cd404f88b201d4133826d035a059c027806b02f601bc08182550b2a166c2ba85c1055a018c3648163078202f2021c09708b2077c01480890a9e0ffc03a854b0a821614021826b04ce06b40b3804f05da01ac0bd85b502061662021c2df012e010c163803500ef104402e842c80eb13f4211847680ab0de400b4043805202242a6857d0a9615042a7858507fe151c0ef807b00860154035806d03660bb42da85b10b6616fc2af806302c203c403a84fb077e2afa03ac07b0112151c2df807503be01ec19283bd0a6e05a40ba85db09fa1142031c459055a1b241df83bd07a211dc21183e880ab003402a81b3051205ea02ac2c905d9010e1478101128100fe002809500321164012809700b600a403d863503b212944bd89750a9e151c2a584fd09f60ffc2c885850a8215942398055005e25cc56b81b1084208b4103806100c605ec006898300d60a3c01f80430b12176c2dd83bd00eb1b24156406380520a2401f8589008616542ed8261070e032400e40618182194c065402f800a00bc03c865300e9015610281af0459010e1758539007f040456a4005812a006422c8025012e016c014807b07760d64002863503b212944ba854f0a8e13f427d83ff0c361b2424f8473091e0c0c0078301083e00fc21280731376018201fc6350a9e16140ec8973008627f2002c05b012a009404b80190c76025c002803f0069010e29d8054807f15344a8809700f60eec2a386c9007e2b14049403f812e01ec1dd85470d921a2404f809708b2151c1dd854f07fe010c1c284b5137e107c023803f03be11dc27c806280ab16ec156403f812e01ec01f404395e2025a002c3bb00f600142a386c9011d001602a8689014a00144b54019806a009400c8043085e02e422a844d047213640ff4025812a00944f7801880b702140f4836300b607a2031c2f906e1017619e871a809302340244033817e00cc05d405986c61812021c41100ba0d8c4d5402b80560d8c0218407012100ae021802a8097069c28681cc80870d9c1af8034807f0204364807c806702b401a4025806a004e22c8033002612940e98025005a06c4021847d1286182c30786110c2a172c2a0858312a2164c4b9800702fe08cc006816705d60b8c035810302ba040412e83df07b2130c18f8595091e1622009c0b5002500ce017809c804b0094042402f95c200d2012c0b3006900160ec8012800707a401a80a7005e07a401a80590066000c002814d07920a6c01280ad06ce01644c083a915662692012c3ad07560c1a002c05f004a07a401a80ad037e07a4019838502da036a001c05f004a07a4019838500060c9c002802b07b100162f585f5126e1544002402b880e08ba001c1e9006a0d9c015807b004a00bc0418033044e0e541c6812f000602242a785470a9615341ff856512a200fc18d831503e608ac18e822303a2026411886c912861aac1de83bf07a21084211853b0b761034155866e807f07a4019838d072a00d4113836700f600bc1c280830782280c0688275050605ac3648099056d00ae01581e880732af44f1402583d2017c4fa8033072a009414581e9006a0164314808a804b07a401a89f50066017c1c280ad004a0c4415081d900ee0b44206814d1661009602f802f03d200d44fa8033070a02b401f8309011a009403b8437133a0cb41178039162a0164056814d05360a0410e89a50096067c34e819105720482012c1e9139e07a401a814b007e0c2414e803300720cb41828125024200940e1869c805f07a401a80d703d200cc01a8395070a02b4031825f005e184c2a5854d0aca25444f1824b0dc6037c0f640d181f2056450b406381a207a401a801b00660e541c282b700c607642a6807712a20a1c371823d07820c8a068c1e9003600ec01986130a9615942a6895101b20344017838501ba037e50b8a0302b203e206ec03500b205441138315030a2c7c0f840d1806a00cc1c280ad13c6034415e40d981ba07a4019838501b1)) (q (ReplayFast.packedGroup 5 0x340e9898d01c1004e00280078016001a007c065001d002600d800880230a2c529805f00060194043800e800f001c0244009800e0022000c4270001003e00380c2801b001c0df400b80020cf402c4007800e00340058234801b001c0078007058200340038021003a03840008015015a016c0148089002e2ae400880c50a9e16140ef8001008a0e541b480ad00b600540038225022a00a44ee87e900260cbc20f8181049e03ac00c8108803b000400a80ad00b600a40448547126e003401080171496001c1454017800202b402d80150052022400e800701ea005c1438103018e0684000854b0aca15042a3801500f602b402d82ff00a2007a00bc001042e005c003801d008a0e541688369044a045400a80870016006435b87e904f62724084849d0896034c1db852900450086006801d000e00844f48001015a016c00a80290112152c2b28287048a17da010c001015a016c00a80290112151c49b800714960a2c00080ad00b600540148007072a02242a6895100422b141844021808e15342be8547126e096420384d0803f05cc0be400d800e003200ec225000e045400982368033000435b8616802f00041b486028017001c005800f801e07340008469004e288c00f400b8002001c0098225022a002c1b3814d0792103418383770a32015c1fc83a10041002e0058015801e001c02f400b800e08bc00080ad00b618ec2a68951002e002c1b482170c06001c0098225022a2b14573830909f208fc288851d002a09dc0a38498802b000400380ad00b618ec0148039070a151c2e48013002a0d4c0e64015880e0eec1f583990029005e000800b06d2085c30180070026089408a800f015a016c17882bd058601ec014863b00720eec17f805106a6151c1c285b90b42115c30b89c9087a111c18b8017073209dc00ac339006d002e003800b0002001c0078015000e069a00bc00112f21262009c00101fa06e43a282d2801f02a4000400d80960002005c0530001001e0578000800b02ac000c0350d1200d43298091000e00d400280a30002025c4f780130161000604f80350002064c1c28af0800f0014003800b004a025a005c035070a002c57082ff001a00c401c400d80f6020403f8b2f03d5002e01a833d159a00ec0004007806a064c00080058d4600d2000c00500c200bc002801900b6009404b8029012a02242a783ff0002001c066841f006600a4044854d12a20034201800a801b26ac015800b8e4a12d2000c0730ca60002003c05b004a025c002803f00320254021800b000e0b1c0198005004a104403b805d01720be4477400b80b6009404b8005005202242a585410032) (ReplayFast.packedGroup 2 0xb0006003c4f78005058200140038345001200040ca89a1155a256406a8164800f00140018011131a0014001801301c200b4003806b00a20732003c005000e14fc2f081a7068a01040068ae30619004e001800d03620382008c1030021001e00380130582)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16477 : (runProg 6 (evenMask 217) (s16477,get4 s16477 0) p16477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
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
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h8 h14 h16 h21 h38 h46 h52 h72 h80 h85 h98 h99 h108 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u116 (R u108 (R u98 Z1858 98) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s16477 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6959 u21 21) u85 85),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1147,Z2434,Z3763⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z7284,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R u91 Z1388 91),(R Z2805 u120 120),Z5432⟩,⟨⟨(R u16 Z570 16),(R (R Z7624 u21 21) u85 85),(R u16 Z570 16),(R u16 Z570 16)⟩,(R u37 (R u1 Z1677 1) 37),(R u128 Z3186 128),(R (R Z6182 u21 21) u85 85)⟩,⟨Z908,(R u121 Z2106 121),Z3489,Z6723⟩⟩,⟨⟨⟨(R u65 Z25 65),Z7013,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1198 u85 85),Z2548,Z3835⟩,⟨⟨(R u72 Z332 72),Z7338,(R u72 Z332 72),(R u72 Z332 72)⟩,(R Z1494 u85 85),Z2858,Z5956⟩,⟨⟨Z668,(R Z7794 u99 99),Z668,Z668⟩,(R u37 Z1880 37),Z3251,Z6263⟩,⟨(R u91 Z977 91),(R u108 Z2197 108),Z3575,(R (R Z6766 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z7104 u21 21) u85 85),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,(R u57 (R u27 Z1267 27) 57),(R Z2618 u52 52),(R Z4135 u14 14)⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R (R Z7498 u21 21) u85 85),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,Z1542,(R u57 Z2952 57),Z6024⟩,⟨(R u16 Z733 16),(R u101 Z1935 101),Z3353,(R (R (R Z6416 u21 21) u85 85) u99 99)⟩,⟨Z1029,(R u46 (R u37 Z2285 37) 46),Z3656,(R (R Z6816 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7212,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1356,(R u101 Z2732 101),(R Z5113 u14 14)⟩,⟨⟨(R Z484 u14 14),(R (R (R Z7569 u21 21) u85 85) u99 99),(R Z484 u14 14),(R Z484 u14 14)⟩,(R u16 Z1609 16),(R (R (R Z3077 u44 44) u52 52) u64 64),Z6082⟩,⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R u101 Z1987 101),Z3412,(R Z6582 u99 99)⟩,⟨Z1115,Z2382,Z3716,(R (R Z6904 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6966 u21 21) u85 85),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1158,(R u16 Z2444 16),Z3792⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R Z7311 u99 99),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,(R u27 Z1395 27),Z2815,Z5452⟩,⟨⟨(R u108 Z595 108),(R Z7655 u99 99),(R u108 Z595 108),(R u108 Z595 108)⟩,(R (R u98 (R Z1759 u97 97) 98) u100 100),(R u128 Z3197 128),Z6202⟩,⟨Z927,(R u46 Z2136 46),Z3536,(R (R Z6735 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z7059 u99 99),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1206,(R u116 (R u98 Z2570 98) 116),Z3854⟩,⟨⟨(R u72 Z382 72),(R Z7367 u99 99),(R u72 Z382 72),(R u72 Z382 72)⟩,Z1501,Z2875,Z5966⟩,⟨Z703,(R (R u37 Z1888 37) u38 38),(R u128 Z3300 128),Z6284⟩,⟨Z985,(R u108 Z2250 108),Z3591,Z6794⟩⟩,⟨⟨⟨Z88,Z7113,Z88,Z88⟩,(R u121 (R u91 Z1293 91) 121),(R Z2646 u99 99),(R Z4906 u14 14)⟩,⟨⟨(R u1 Z415 1),Z7507,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u27 Z1554 27),(R u121 Z2979 121),Z6038⟩,⟨Z763,Z1958,Z3373,(R (R Z6420 u21 21) u85 85)⟩,⟨(R u116 Z1035 116),(R u101 Z2317 101),Z3663,(R Z6830 u99 99)⟩⟩,⟨⟨⟨Z161,(R (R Z7219 u21 21) u85 85),Z161,Z161⟩,(R u27 Z1365 27),Z2753,(R Z5127 u14 14)⟩,⟨⟨Z507,(R (R Z7576 u21 21) u85 85),Z507,Z507⟩,(R u16 Z1620 16),(R u121 Z3136 121),Z6114⟩,⟨(R u1 Z840 1),(R u101 Z2000 101),Z3420,Z6610⟩,⟨Z1135,Z2401,Z3724,Z6914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6974,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1180,(R u128 (R u108 Z2478 108) 128),Z3814⟩,⟨⟨Z298,Z7318,Z298,Z298⟩,(R u27 Z1404 27),Z2828,(R Z5477 u120 120)⟩,⟨⟨(R u108 Z607 108),Z7665,(R u108 Z607 108),(R u108 Z607 108)⟩,(R u98 (R Z1763 u97 97) 98),Z3211,Z6224⟩,⟨Z933,(R u98 Z2152 98),Z3550,Z6750⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7087,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1226 u8 8),(R u116 Z2580 116),Z3863⟩,⟨⟨(R u72 Z391 72),Z7375,(R u72 Z391 72),(R u72 Z391 72)⟩,(R Z1524 u14 14),(R u121 Z2935 121),(R (R Z5980 u21 21) u85 85)⟩,⟨(R (R Z720 u80 80) u110 110),(R u101 Z1893 101),(R u128 (R Z3314 u120 120) 128),(R Z6366 u99 99)⟩,⟨Z1001,(R (R u108 Z2272 108) u124 124),Z3614,Z6803⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7142 u99 99),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1321,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R Z5066 u14 14)⟩,⟨⟨(R u65 Z437 65),Z7519,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u27 Z1572 27),(R u57 (R u27 Z3012 27) 57),(R (R Z6050 u21 21) u85 85)⟩,⟨Z770,(R u37 Z1962 37),Z3380,(R Z6460 u99 99)⟩,⟨Z1107,(R u46 Z2332 46),Z3690,Z6858⟩⟩,⟨⟨⟨(R Z166 u8 8),Z7230,(R Z166 u8 8),(R Z166 u8 8)⟩,(R u91 Z1378 91),(R Z2774 u38 38),(R Z5165 u14 14)⟩,⟨⟨(R u27 Z524 27),(R (R Z7585 u21 21) u85 85),(R u27 Z524 27),(R u27 Z524 27)⟩,(R u128 Z1636 128),(R u121 Z3144 121),Z6137⟩,⟨Z883,(R (R Z2034 u8 8) u38 38),Z3446,Z6678⟩,⟨Z1139,Z2414,Z3746,Z6924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7004 u99 99),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1193,(R u121 Z2523 121),Z3823⟩,⟨⟨(R Z322 u8 8),(R (R Z7327 u21 21) u85 85),(R Z322 u8 8),(R Z322 u8 8)⟩,Z1447,(R Z2854 u120 120),(R Z5504 u120 120)⟩,⟨⟨(R Z642 u14 14),(R Z7773 u99 99),(R Z642 u14 14),(R Z642 u14 14)⟩,Z1825,(R u128 Z3240 128),(R Z6257 u99 99)⟩,⟨(R u27 Z945 27),Z2170,Z3566,Z6756⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7095 u21 21) u85 85),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u72 Z1239 72),(R u98 Z2584 98),Z3880⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R (R Z7490 u21 21) u85 85),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,Z1531,(R u121 Z2945 121),(R Z5996 u99 99)⟩,⟨(R u16 Z726 16),(R u101 Z1901 101),Z3321,(R (R Z6402 u21 21) u85 85)⟩,⟨(R u116 Z1022 116),Z2276,Z3642,(R (R (R Z6809 u21 21) u85 85) u99 99)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7202 u21 21) u85 85),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1350,(R u37 Z2703 37),(R Z5095 u14 14)⟩,⟨⟨Z459,Z7544,Z459,Z459⟩,(R u91 Z1597 91),(R u121 (R u91 Z3040 91) 121),Z6069⟩,⟨(R u16 Z784 16),(R u37 Z1972 37),Z3386,(R Z6569 u99 99)⟩,⟨Z1111,(R u46 (R (R Z2351 u14 14) u38 38) 46),Z3696,Z6887⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z7263 u99 99),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u91 Z1383 91),(R Z2800 u120 120),(R Z5177 u14 14)⟩,⟨⟨(R u91 Z555 91),(R (R (R Z7603 u21 21) u85 85) u99 99),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u128 Z1647 128),Z3158,Z6150⟩,⟨Z898,(R u57 Z2074 57),Z3469,Z6717⟩,⟨(R Z1143 u85 85),Z2430,Z3752,Z6947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z6960 u21 21) u85 85),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1148,Z2435,Z3774⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z7290,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R u91 Z1390 91),Z2806,(R Z5439 u120 120)⟩,⟨⟨(R u16 Z576 16),(R (R Z7625 u21 21) u85 85),(R u16 Z576 16),(R u16 Z576 16)⟩,(R u37 (R u1 Z1678 1) 37),(R u128 Z3188 128),Z6190⟩,⟨Z909,(R Z2112 u97 97),Z3491,Z6728⟩⟩,⟨⟨⟨(R u65 Z26 65),Z7014,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1200 u85 85),Z2559,Z3839⟩,⟨⟨(R u72 Z334 72),Z7341,(R u72 Z334 72),(R u72 Z334 72)⟩,(R Z1495 u85 85),Z2862,Z5958⟩,⟨⟨Z669,Z7809,Z669,Z669⟩,(R u37 Z1881 37),Z3257,Z6264⟩,⟨(R u91 Z979 91),(R u108 Z2200 108),Z3577,(R Z6770 u99 99)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7105 u21 21) u85 85),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 (R u27 Z1269 27) 57),(R u116 Z2621 116),(R (R Z4175 u14 14) u120 120)⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R (R Z7499 u21 21) u85 85),(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,Z1543,(R u57 Z2953 57),Z6030⟩,⟨Z739,(R u101 (R u98 Z1937 98) 101),Z3355,(R (R Z6417 u21 21) u85 85)⟩,⟨(R u116 Z1031 116),(R u37 Z2291 37),Z3658,(R Z6820 u99 99)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z7213,(R Z139 u99 99),(R Z139 u99 99)⟩,Z1357,(R u101 Z2734 101),(R Z5115 u14 14)⟩,⟨⟨(R Z485 u14 14),(R (R Z7570 u21 21) u85 85),(R Z485 u14 14),(R Z485 u14 14)⟩,(R u16 Z1614 16),(R u57 Z3118 57),Z6090⟩,⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R u101 Z1988 101),Z3413,(R Z6590 u99 99)⟩,⟨Z1132,Z2388,Z3718,Z6905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6968 u21 21) u85 85),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1167,(R u46 (R u16 Z2450 16) 46),Z3810⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z7312,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u27 Z1398 27),Z2821,(R Z5460 u120 120)⟩,⟨⟨(R u108 Z600 108),(R Z7657 u99 99),(R u108 Z600 108),(R u108 Z600 108)⟩,(R (R u98 (R Z1760 u97 97) 98) u100 100),(R u128 Z3199 128),Z6203⟩,⟨Z930,(R (R Z2141 u34 34) u44 44),Z3539,Z6736⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z7082 u21 21) u85 85),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1210,(R u116 Z2571 116),Z3858⟩,⟨⟨(R u72 Z383 72),(R Z7368 u99 99),(R u72 Z383 72),(R u72 Z383 72)⟩,Z1504,(R u57 Z2924 57),Z5974⟩,⟨Z705,(R u101 Z1889 101),(R u128 Z3306 128),Z6286⟩,⟨Z989,(R u108 Z2253 108),Z3596,Z6795⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z7119 u99 99),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u121 (R u91 Z1295 91) 121),(R u116 Z2677 116),Z4937⟩,⟨⟨(R u1 Z417 1),Z7509,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u27 Z1560 27),(R u121 Z2981 121),Z6039⟩,⟨Z764,(R u37 Z1959 37),Z3375,(R (R Z6430 u21 21) u85 85)⟩,⟨Z1036,(R u101 Z2320 101),Z3666,(R Z6848 u99 99)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z7222 u21 21) u85 85),(R Z162 u8 8),(R Z162 u8 8)⟩,(R u27 Z1371 27),Z2755,(R Z5136 u14 14)⟩,⟨⟨Z509,(R (R (R Z7579 u21 21) u85 85) u99 99),Z509,Z509⟩,(R u16 Z1623 16),(R u121 Z3137 121),Z6116⟩,⟨(R u65 Z859 65),Z2011,Z3433,Z6612⟩,⟨Z1136,Z2403,Z3742,Z6918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6979,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1181,(R u57 Z2490 57),Z3816⟩,⟨⟨Z300,(R (R Z7320 u21 21) u85 85),Z300,Z300⟩,(R u91 Z1421 91),Z2829,(R Z5490 u120 120)⟩,⟨⟨(R u108 Z611 108),Z7680,(R u108 Z611 108),(R u108 Z611 108)⟩,Z1787,(R Z3233 u64 64),Z6238⟩,⟨Z934,(R u108 (R u98 Z2157 98) 108),Z3551,(R (R Z6751 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7090,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1227 u8 8),(R u116 (R u98 Z2581 98) 116),Z3866⟩,⟨⟨(R u72 Z392 72),Z7389,(R u72 Z392 72),(R u72 Z392 72)⟩,(R Z1525 u14 14),(R u121 Z2939 121),Z5984⟩,⟨(R (R Z721 u80 80) u110 110),(R u101 Z1895 101),(R u128 (R (R Z3315 u120 120) u124 124) 128),Z6370⟩,⟨Z1003,(R (R u108 (R Z2273 u100 100) 108) u124 124),Z3615,Z6804⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z7143 u99 99),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1324,(R (R (R u116 (R Z2698 u100 100) 116) u120 120) u124 124),(R Z5072 u14 14)⟩,⟨⟨(R u65 Z441 65),(R Z7531 u99 99),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1591 91),(R u57 (R u27 Z3014 27) 57),(R (R Z6052 u21 21) u85 85)⟩,⟨(R Z771 u80 80),(R u37 Z1969 37),Z3382,Z6464⟩,⟨Z1108,(R u46 Z2335 46),Z3691,Z6860⟩⟩,⟨⟨⟨(R Z167 u8 8),Z7233,(R Z167 u8 8),(R Z167 u8 8)⟩,(R u91 Z1379 91),(R Z2776 u38 38),(R Z5171 u14 14)⟩,⟨⟨(R u27 Z531 27),(R (R (R Z7597 u21 21) u85 85) u99 99),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u128 Z1641 128),(R u121 Z3149 121),Z6138⟩,⟨Z885,(R (R Z2035 u8 8) u38 38),Z3449,Z6680⟩,⟨Z1140,Z2418,Z3747,Z6927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7006 u99 99),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1194,(R u121 Z2529 121),Z3824⟩,⟨⟨(R Z323 u8 8),(R (R Z7330 u21 21) u85 85),(R Z323 u8 8),(R Z323 u8 8)⟩,(R Z1469 u21 21),(R Z2855 u120 120),(R Z5568 u120 120)⟩,⟨⟨(R Z643 u14 14),(R Z7774 u99 99),(R Z643 u14 14),(R Z643 u14 14)⟩,(R (R (R Z1839 u34 34) u44 44) u52 52),(R u128 Z3245 128),(R Z6258 u99 99)⟩,⟨(R u27 Z954 27),(R Z2193 u44 44),Z3568,Z6759⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R (R Z7098 u21 21) u85 85) u99 99),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,(R u72 Z1241 72),(R u98 Z2586 98),Z3881⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R (R Z7492 u21 21) u85 85) u99 99),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,Z1534,(R u57 Z2948 57),Z6010⟩,⟨(R u16 Z728 16),(R u101 (R Z1904 u97 97) 101),Z3341,(R (R Z6404 u21 21) u85 85)⟩,⟨(R u116 Z1025 116),(R u46 (R u37 Z2278 37) 46),Z3652,(R (R Z6810 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7203,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1352,(R u37 Z2706 37),(R (R Z5098 u14 14) u120 120)⟩,⟨⟨(R Z480 u14 14),Z7558,(R Z480 u14 14),(R Z480 u14 14)⟩,(R u91 Z1598 91),(R u121 (R u91 Z3041 91) 121),Z6070⟩,⟨(R u16 Z787 16),(R u37 Z1973 37),Z3388,(R Z6570 u99 99)⟩,⟨Z1112,(R u46 (R (R Z2353 u14 14) u38 38) 46),Z3706,(R (R Z6888 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z7267,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u91 Z1384 91),(R Z2801 u120 120),(R Z5185 u14 14)⟩,⟨⟨(R u91 Z558 91),(R (R Z7607 u21 21) u85 85),(R u91 Z558 91),(R u91 Z558 91)⟩,(R u128 Z1650 128),(R u46 Z3166 46),Z6151⟩,⟨Z904,Z2086,Z3470,(R (R Z6718 u21 21) u85 85)⟩,⟨(R Z1144 u85 85),Z2431,Z3754,(R Z6950 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z6962 u21 21) u85 85) u99 99),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1155,(R u46 Z2437 46),Z3780⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z7307 u21 21) u85 85),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R u91 Z1393 91),Z2808,Z5441⟩,⟨⟨(R u16 Z582 16),(R (R Z7630 u21 21) u85 85),(R u16 Z582 16),(R u16 Z582 16)⟩,(R u98 Z1755 98),Z3193,(R Z6198 u99 99)⟩,⟨Z914,Z2117,Z3495,Z6732⟩⟩,⟨⟨⟨(R u65 Z31 65),Z7041,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1201,(R (R Z2565 u34 34) u52 52),Z3840⟩,⟨⟨Z352,(R Z7362 u99 99),Z352,Z352⟩,(R Z1498 u85 85),Z2863,Z5960⟩,⟨⟨Z670,Z7810,Z670,Z670⟩,(R u37 Z1882 37),Z3263,Z6274⟩,⟨(R u91 Z980 91),(R u108 Z2203 108),Z3578,Z6771⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z7109 u99 99),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,(R u57 (R u27 Z1270 27) 57),(R u116 Z2624 116),Z4395⟩,⟨⟨Z406,Z7501,Z406,Z406⟩,Z1546,(R u57 Z2955 57),Z6034⟩,⟨Z750,(R u101 (R u98 Z1938 98) 101),Z3359,(R (R Z6418 u21 21) u85 85)⟩,⟨(R u116 Z1033 116),(R u101 Z2313 101),Z3660,Z6826⟩⟩,⟨⟨⟨Z141,(R (R Z7215 u21 21) u85 85),Z141,Z141⟩,Z1358,(R u101 Z2738 101),(R Z5116 u14 14)⟩,⟨⟨Z501,(R (R Z7573 u21 21) u85 85),Z501,Z501⟩,Z1617,(R u57 Z3123 57),Z6094⟩,⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R u101 Z1998 101),Z3415,(R Z6592 u99 99)⟩,⟨Z1133,Z2389,Z3719,(R Z6908 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6969 u21 21) u85 85),(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1169 u21 21),(R u128 (R u108 Z2467 108) 128),Z3811⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z7315,(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,(R u27 Z1399 27),Z2824,Z5462⟩,⟨⟨Z605,(R Z7658 u99 99),Z605,Z605⟩,(R (R u98 (R Z1761 u97 97) 98) u100 100),Z3202,Z6204⟩,⟨Z931,(R u108 (R u98 Z2145 98) 108),Z3545,Z6737⟩⟩,⟨⟨⟨(R u1 Z38 1),Z7083,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1224 u8 8),(R u116 Z2578 116),Z3859⟩,⟨⟨(R u72 Z385 72),Z7372,(R u72 Z385 72),(R u72 Z385 72)⟩,Z1507,(R u57 Z2929 57),Z5976⟩,⟨Z714,(R u101 Z1891 101),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R (R Z6350 u21 21) u85 85)⟩,⟨Z992,(R u108 Z2262 108),Z3603,Z6798⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z7137 u99 99),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u121 (R u91 Z1296 91) 121),(R (R (R u116 (R Z2694 u100 100) 116) u120 120) u124 124),Z4938⟩,⟨⟨(R u1 Z424 1),Z7510,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u27 Z1566 27),(R u121 Z2982 121),Z6040⟩,⟨Z765,(R u37 Z1960 37),Z3376,(R (R Z6438 u21 21) u85 85)⟩,⟨Z1095,(R u101 Z2322 101),Z3670,(R Z6851 u99 99)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z7224 u21 21) u85 85),(R Z163 u8 8),(R Z163 u8 8)⟩,(R u27 Z1374 27),Z2762,(R Z5146 u14 14)⟩,⟨⟨Z510,(R (R Z7580 u21 21) u85 85),Z510,Z510⟩,(R Z1628 u64 64),(R u121 Z3138 121),(R (R Z6118 u21 21) u85 85)⟩,⟨(R u65 Z866 65),Z2028,Z3441,Z6620⟩,⟨Z1137,Z2404,Z3743,(R (R Z6919 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6983 u99 99),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1183,Z2511,Z3817⟩,⟨⟨Z317,(R (R (R Z7323 u21 21) u85 85) u99 99),Z317,Z317⟩,(R u91 Z1422 91),Z2830,(R Z5495 u120 120)⟩,⟨⟨(R Z612 u80 80),Z7685,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1788,(R Z3234 u64 64),Z6240⟩,⟨Z935,(R u108 (R u98 Z2158 98) 108),Z3563,Z6752⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7092,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u72 Z1233 72),(R u116 Z2582 116),Z3868⟩,⟨⟨(R u72 Z395 72),Z7395,(R u72 Z395 72),(R u72 Z395 72)⟩,(R Z1526 u14 14),(R u121 Z2941 121),Z5986⟩,⟨(R (R Z723 u80 80) u110 110),(R u101 Z1896 101),(R u128 (R (R Z3316 u120 120) u124 124) 128),Z6372⟩,⟨(R Z1011 u52 52),(R (R u108 (R Z2274 u100 100) 108) u124 124),Z3616,(R (R Z6806 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7180,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1330,(R (R (R u116 (R Z2699 u100 100) 116) u120 120) u124 124),(R Z5089 u14 14)⟩,⟨⟨(R u65 Z443 65),Z7541,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1592 91),(R u57 (R u27 Z3015 27) 57),(R Z6066 u99 99)⟩,⟨(R Z775 u80 80),(R u37 Z1970 37),Z3384,Z6488⟩,⟨Z1109,(R u46 Z2341 46),Z3692,Z6875⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z7257 u99 99),(R u72 Z172 72),(R u72 Z172 72)⟩,(R u91 Z1380 91),(R Z2777 u38 38),(R (R Z5174 u14 14) u120 120)⟩,⟨⟨(R u91 Z544 91),(R (R (R Z7600 u21 21) u85 85) u99 99),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1643,(R u121 Z3150 121),Z6139⟩,⟨Z887,(R (R Z2058 u100 100) u120 120),Z3460,Z6704⟩,⟨Z1141,Z2427,Z3749,Z6930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7007 u99 99),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1196 u85 85),(R Z2537 u97 97),Z3830⟩,⟨⟨(R Z324 u8 8),(R Z7334 u99 99),(R Z324 u8 8),(R Z324 u8 8)⟩,Z1476,(R Z2856 u120 120),Z5591⟩,⟨⟨Z665,(R Z7788 u99 99),Z665,Z665⟩,(R (R (R Z1844 u34 34) u44 44) u52 52),(R u128 Z3246 128),Z6261⟩,⟨(R u91 Z967 91),(R Z2194 u44 44),Z3572,Z6761⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7099 u21 21) u85 85),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1249 u120 120),Z2594,Z3883⟩,⟨⟨(R u72 Z402 72),(R (R Z7493 u21 21) u85 85),(R u72 Z402 72),(R u72 Z402 72)⟩,Z1539,(R u57 Z2949 57),Z6012⟩,⟨(R u16 Z729 16),(R u101 (R u98 Z1932 98) 101),Z3351,(R (R Z6406 u21 21) u85 85)⟩,⟨Z1027,(R u46 (R u37 Z2281 37) 46),Z3653,(R (R Z6813 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7207,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1354,(R u37 Z2708 37),(R Z5108 u14 14)⟩,⟨⟨(R Z481 u14 14),Z7564,(R Z481 u14 14),(R Z481 u14 14)⟩,Z1603,(R (R (R Z3073 u44 44) u52 52) u64 64),Z6071⟩,⟨(R u16 Z796 16),(R u37 Z1974 37),Z3390,(R Z6571 u99 99)⟩,⟨Z1113,(R u46 (R (R Z2354 u14 14) u38 38) 46),Z3707,(R Z6892 u99 99)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z7269,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u91 Z1385 91),(R Z2802 u120 120),(R Z5192 u14 14)⟩,⟨⟨Z560,(R (R Z7609 u21 21) u85 85),Z560,Z560⟩,(R Z1653 u80 80),(R u46 Z3175 46),Z6178⟩,⟨Z905,(R u121 Z2093 121),Z3472,Z6719⟩,⟨(R Z1145 u85 85),Z2432,Z3756,Z6951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6963 u21 21) u85 85),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1157,(R u46 (R u16 Z2439 16) 46),Z3789⟩,⟨⟨Z247,Z7308,Z247,Z247⟩,Z1394,Z2810,Z5443⟩,⟨⟨(R Z589 u44 44),Z7640,(R Z589 u44 44),(R Z589 u44 44)⟩,(R u98 Z1758 98),(R u128 Z3195 128),Z6201⟩,⟨Z924,(R u46 Z2124 46),Z3508,Z6734⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z7044 u99 99),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,Z1205,(R u116 Z2568 116),Z3841⟩,⟨⟨(R u72 Z380 72),(R Z7365 u99 99),(R u72 Z380 72),(R u72 Z380 72)⟩,Z1500,Z2869,Z5962⟩,⟨⟨Z702,Z7815,Z702,Z702⟩,(R u37 Z1885 37),(R u128 Z3294 128),Z6282⟩,⟨(R u91 Z982 91),(R Z2222 u99 99),Z3579,(R (R Z6793 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z7110,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,(R u121 (R u91 Z1284 91) 121),(R u116 Z2627 116),(R Z4905 u14 14)⟩,⟨⟨(R u1 Z411 1),Z7504,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1553,(R u121 Z2978 121),Z6037⟩,⟨Z761,(R u101 Z1941 101),Z3372,(R (R Z6419 u21 21) u85 85)⟩,⟨(R u116 Z1034 116),(R u101 Z2316 101),Z3661,Z6827⟩⟩,⟨⟨⟨Z149,(R (R (R Z7218 u21 21) u85 85) u99 99),Z149,Z149⟩,(R u27 Z1364 27),(R u101 Z2740 101),(R Z5125 u14 14)⟩,⟨⟨Z506,(R (R Z7575 u21 21) u85 85),Z506,Z506⟩,(R u16 Z1618 16),(R u121 Z3132 121),Z6113⟩,⟨(R u1 Z833 1),(R u101 Z1999 101),Z3418,(R Z6594 u99 99)⟩,⟨Z1134,Z2392,Z3722,Z6909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z6973 u99 99),(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1170 u21 21),(R u128 Z2469 128),Z3813⟩,⟨⟨(R u72 Z287 72),Z7317,(R u72 Z287 72),(R u72 Z287 72)⟩,(R u27 Z1400 27),Z2827,(R (R Z5469 u100 100) u120 120)⟩,⟨⟨(R u108 Z606 108),Z7662,(R u108 Z606 108),(R u108 Z606 108)⟩,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R Z3209 u110 110),Z6222⟩,⟨Z932,(R u108 Z2147 108),Z3546,(R Z6739 u99 99)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z7086 u99 99),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1225 u8 8),(R u116 (R u98 Z2579 98) 116),Z3861⟩,⟨⟨(R u72 Z389 72),Z7374,(R u72 Z389 72),(R u72 Z389 72)⟩,Z1513,(R u121 Z2934 121),(R (R Z5978 u21 21) u85 85)⟩,⟨(R (R Z719 u80 80) u110 110),(R u101 Z1892 101),(R u128 (R (R Z3312 u120 120) u124 124) 128),(R (R Z6352 u21 21) u85 85)⟩,⟨Z995,(R (R u108 (R Z2270 u100 100) 108) u124 124),Z3613,Z6801⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7140 u99 99),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1307,(R (R (R u116 Z2695 116) u120 120) u124 124),(R Z5065 u14 14)⟩,⟨⟨Z429,(R Z7513 u99 99),Z429,Z429⟩,(R u27 Z1571 27),(R u57 (R u27 Z3003 27) 57),Z6046⟩,⟨Z766,(R u37 Z1961 37),Z3378,(R (R Z6440 u21 21) u85 85)⟩,⟨Z1106,(R Z2325 u110 110),Z3689,(R Z6854 u99 99)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z7225 u21 21) u85 85),(R Z164 u8 8),(R Z164 u8 8)⟩,(R u27 Z1377 27),Z2764,(R (R Z5150 u14 14) u100 100)⟩,⟨⟨(R u27 Z522 27),(R (R Z7583 u21 21) u85 85),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1634,(R u121 Z3143 121),(R Z6136 u99 99)⟩,⟨(R Z878 u85 85),(R (R Z2033 u8 8) u38 38),Z3443,Z6624⟩,⟨Z1138,Z2406,Z3745,(R Z6923 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7001 u99 99),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1184,(R u121 Z2516 121),Z3818⟩,⟨⟨(R Z321 u8 8),(R (R Z7324 u21 21) u85 85),(R Z321 u8 8),(R Z321 u8 8)⟩,(R u91 Z1423 91),(R Z2853 u120 120),(R (R Z5503 u120 120) u124 124)⟩,⟨⟨(R Z640 u14 14),(R Z7771 u99 99),(R Z640 u14 14),(R Z640 u14 14)⟩,Z1791,(R u128 Z3239 128),(R (R Z6242 u21 21) u85 85)⟩,⟨(R u27 Z941 27),(R u98 Z2163 98),Z3564,(R Z6755 u99 99)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7093,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u72 Z1235 72),(R u116 (R u98 Z2583 98) 116),Z3875⟩,⟨⟨(R u72 Z398 72),(R (R Z7489 u21 21) u85 85),(R u72 Z398 72),(R u72 Z398 72)⟩,Z1529,(R u121 Z2944 121),(R Z5994 u99 99)⟩,⟨Z724,(R u101 Z1897 101),Z3317,Z6392⟩,⟨Z1018,(R (R u108 (R Z2275 u100 100) 108) u124 124),Z3620,(R (R Z6807 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z7183,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1344,Z2700,(R Z5091 u14 14)⟩,⟨⟨(R u65 Z450 65),Z7543,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1596 91),(R u121 (R u91 Z3038 91) 121),(R Z6068 u99 99)⟩,⟨(R u16 Z783 16),(R u37 Z1971 37),Z3385,(R Z6498 u99 99)⟩,⟨Z1110,(R u46 (R Z2350 u38 38) 46),Z3694,Z6884⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z7262 u99 99),(R u72 Z184 72),(R u72 Z184 72)⟩,(R u91 Z1381 91),(R Z2778 u38 38),(R (R Z5175 u14 14) u124 124)⟩,⟨⟨(R u91 Z554 91),(R (R (R Z7602 u21 21) u85 85) u99 99),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u128 Z1645 128),Z3155,Z6149⟩,⟨Z892,(R u57 Z2067 57),Z3463,Z6713⟩,⟨(R Z1142 u85 85),Z2429,Z3750,(R (R Z6946 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7011,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1197 u85 85),Z2541,Z3833⟩,⟨⟨(R u72 Z331 72),Z7335,(R u72 Z331 72),(R u72 Z331 72)⟩,Z1483,(R Z2857 u120 120),Z5954⟩,⟨⟨Z666,(R Z7789 u99 99),Z666,Z666⟩,(R u37 Z1879 37),(R u128 Z3247 128),Z6262⟩,⟨(R u91 Z973 91),(R Z2195 u44 44),Z3574,Z6765⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7102 u21 21) u85 85),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u57 (R u27 Z1258 27) 57),Z2606,Z3886⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R (R Z7496 u21 21) u85 85),(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,Z1541,(R u57 Z2950 57),Z6018⟩,⟨(R u16 Z732 16),(R u101 Z1934 101),Z3352,(R (R (R Z6414 u21 21) u85 85) u99 99)⟩,⟨(R u116 Z1028 116),(R u46 (R u37 Z2284 37) 46),Z3654,(R (R Z6815 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7210,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1355,(R u101 Z2729 101),(R (R Z5112 u14 14) u124 124)⟩,⟨⟨(R Z482 u14 14),(R (R Z7567 u21 21) u85 85),(R Z482 u14 14),(R Z482 u14 14)⟩,Z1606,(R (R Z3076 u44 44) u52 52),Z6072⟩,⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R u101 Z1986 101),Z3403,(R Z6572 u99 99)⟩,⟨Z1114,(R u46 (R (R Z2355 u14 14) u38 38) 46),Z3708,Z6903⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z7270,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u91 Z1387 91),Z2804,Z5431⟩,⟨⟨Z565,(R (R Z7610 u21 21) u85 85),Z565,Z565⟩,(R u37 (R u1 Z1672 1) 37),(R u46 Z3178 46),Z6180⟩,⟨Z906,(R u121 Z2096 121),Z3475,(R Z6722 u99 99)⟩,⟨(R Z1146 u85 85),Z2433,Z3757,Z6956⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16477 ok16477)
