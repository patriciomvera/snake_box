import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s20319 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 109960491696200) (lf 1138823) (lf 1138823)) (node (lf 132503030833297) (lf 630578723212591112) (lf 132503030833297) (lf 132503030833297)) (lf 136353804878024) (lf 3490073)) (node (node (lf 10403111059) (lf 86871083057182) (lf 10403111059) (lf 10403111059)) (node (lf 855787295844221082) (lf 891789696731037708) (lf 855787295844221082) (lf 855787295844221082)) (lf 9003074083391570215076) (lf 3195245)) (node (node (lf 86322065875085) (lf 1080962878159061044) (lf 86322065875085) (lf 86322065875085)) (node (lf 6778593349) (lf 999895880608120846) (lf 6778593349) (lf 6778593349)) (lf 17114652847) (lf 1135014318682636312)) (node (node (lf 26940786647049) (lf 103366105989134) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679501) (lf 7674692301558441803812) (lf 1679501) (lf 1679501)) (lf 2056315) (lf 125357413204068))) (node (node (node (lf 303117) (lf 1144030866671910996) (lf 303117) (lf 303117)) (node (lf 93091568025198314593337364) (lf 7674512142180183867400) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 16980287645) (lf 3309867)) (node (node (lf 5838675991) (lf 900818891184865332) (lf 5838675991) (lf 5838675991)) (node (lf 106115557187757) (lf 7231862344203410636812) (lf 106115557187757) (lf 106115557187757)) (lf 16711999689) (lf 3309953)) (node (node (lf 10551960982613777399830) (lf 9150666030031676768320) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 44535120453701) (lf 999913472794427406) (lf 44535120453701) (lf 44535120453701)) (lf 1974449) (lf 1144000076588236828)) (node (node (lf 11879653513) (lf 792718204798894106) (lf 11879653513) (lf 11879653513)) (node (lf 62128917192777) (lf 1062939680603734052) (lf 62128917192777) (lf 62128917192777)) (lf 139104664527037) (lf 1080971124630487086))) (node (node (node (lf 756688309946753158) (lf 138547794247776) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 2023609) (lf 6936768480020026228744) (lf 2023609) (lf 2023609)) (lf 140202699579551) (lf 3506491)) (node (node (lf 1253527) (lf 1144024266179592264) (lf 1253527) (lf 1253527)) (node (lf 9298023808194401632412) (lf 8191201122429109239820) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1117019166727536808) (lf 107215269789760)) (node (node (lf 86871888822416) (lf 1112485874110955528) (lf 86871888822416) (lf 86871888822416)) (node (lf 13490495625) (lf 7231970434992514236436) (lf 13490495625) (lf 13490495625)) (lf 8121131093) (lf 1116979578335592478)) (node (node (lf 846773498580074636) (lf 936847140595564592) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1531287650685304900) (lf 1062946277673500720) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 70927023743073) (lf 864793392365174842))) (node (node (node (lf 148437157003279) (lf 1135039060579942512) (lf 148437157003279) (lf 148437157003279)) (node (lf 8120705081) (lf 8707745983091911983112) (lf 8120705081) (lf 8120705081)) (lf 13134604257418382426180) (lf 3473749)) (node (node (lf 102815008792731) (lf 1080947480969609240) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325151) (lf 1062926486464200716) (lf 17114325151) (lf 17114325151)) (lf 132507057823917) (lf 136352529252472)) (node (node (lf 1026915284316102818) (lf 806241099718197260) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1925327) (lf 7231916395095520575514) (lf 1925327) (lf 1925327)) (lf 16443416757) (lf 1135014319756378152)) (node (node (lf 62126769446959) (lf 936857586157355078) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967038163) (lf 891820486949388356) (lf 14967038163) (lf 14967038163)) (lf 3449251) (lf 954870336271843392)))) (node (node (node (node (lf 1204363) (lf 1080973874818842696) (lf 1204363) (lf 1204363)) (node (lf 8855301943827497320616) (lf 792708304429236232) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 136353670561944) (lf 3326235)) (node (node (lf 29139004497941) (lf 1144001176435408926) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126004372998078618) (lf 6493920523659648335884) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1612353544697462822) (lf 3391859)) (node (node (lf 12684861589) (lf 136350985551968) (lf 12684861589) (lf 12684861589)) (node (lf 1026937276696404162) (lf 936852081955274766) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1144046262452601006) (lf 107213927710748)) (node (node (lf 92919941079177) (lf 135805524606990) (lf 92919941079177) (lf 92919941079177)) (node (lf 6376005711) (lf 7674728330355460833316) (lf 6376005711) (lf 6376005711)) (lf 16980599003) (lf 136350985707640))) (node (node (node (lf 565285) (lf 1117010368419266646) (lf 565285) (lf 565285)) (node (lf 134702322458773) (lf 6051225685288554807304) (lf 134702322458773) (lf 134702322458773)) (lf 138553096503452) (lf 3309873)) (node (node (lf 10671546503) (lf 102264245846074) (lf 10671546503) (lf 10671546503)) (node (lf 139100906021037) (lf 8707601870102859120652) (lf 139100906021037) (lf 139100906021037)) (lf 16175112393) (lf 86871083409438)) (node (node (lf 14966579351) (lf 1144046255204073568) (lf 14966579351) (lf 14966579351)) (node (lf 1477220814650114056) (lf 7231817312605183361044) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 958563) (lf 107213927727134)) (node (node (lf 163834346553390) (lf 806241101328810020) (lf 163834346553390) (lf 163834346553390)) (node (lf 1513271053890756686) (lf 846773495559323696) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2089087) (lf 864790093830291508))) (node (node (node (lf 900812294652559497) (lf 1080989264223535204) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1564839) (lf 8191147077034557440008) (lf 1564839) (lf 1564839)) (lf 1144036915530023070) (lf 3162439)) (node (node (lf 10268876937) (lf 1135024763506229334) (lf 10268876937) (lf 10268876937)) (node (lf 4362592287) (lf 7674728317161321299980) (lf 4362592287) (lf 4362592287)) (lf 893035) (lf 116561319952468)) (node (node (lf 105563586494608) (lf 891811141637423112) (lf 105563586494608) (lf 105563586494608)) (node (lf 1646729) (lf 7305793440084505690132) (lf 1646729) (lf 1646729)) (lf 7852564565) (lf 107213927809064)) (node (node (lf 1062952877763625100) (lf 891816092325429308) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916741) (lf 8707746011679214305340) (lf 14295916741) (lf 14295916741)) (lf 70926889590881) (lf 107214866743354))) (node (node (node (lf 1216014783430770703) (lf 1135043458626453624) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12953526453) (lf 8707754990291166740488) (lf 12953526453) (lf 12953526453)) (lf 15906676963) (lf 3440993)) (node (node (lf 8043618171440365453450) (lf 9298023790048298139676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575613) (lf 891794094777597966) (lf 12953575613) (lf 12953575613)) (lf 9298240007368016167116) (lf 139651064135806)) (node (node (lf 1368103) (lf 1112497969007476748) (lf 1368103) (lf 1368103)) (node (lf 1925339) (lf 8191201130125690634266) (lf 1925339) (lf 1925339)) (lf 974935) (lf 107214062059566)) (node (node (lf 1369155863667154984) (lf 135804585246814) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 122609976631495) (lf 999906878006476868) (lf 122609976631495) (lf 122609976631495)) (lf 3383707) (lf 107215269396544)))) (node (node (node (node (lf 1597587) (lf 1135017070347386952) (lf 1597587) (lf 1597587)) (node (lf 434227) (lf 936823494652575752) (lf 434227) (lf 434227)) (lf 1794259) (lf 3490079)) (node (node (lf 117110136316053) (lf 1080956279210246184) (lf 117110136316053) (lf 117110136316053)) (node (lf 68723839311931) (lf 8707529812508821061644) (lf 68723839311931) (lf 68723839311931)) (lf 1892519) (lf 3424633)) (node (node (lf 1548445) (lf 1144046258291196016) (lf 1548445) (lf 1548445)) (node (lf 1468220762757857351) (lf 936856480001851406) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 70926084186193) (lf 900805696709787676)) (node (node (lf 11342766217) (lf 806241100255068180) (lf 11342766217) (lf 11342766217)) (node (lf 6375989263) (lf 7674737337554715590692) (lf 6375989263) (lf 6375989263)) (lf 9372081034554964132026) (lf 139649520590974))) (node (node (node (lf 13355901063) (lf 125353654517856) (lf 13355901063) (lf 13355901063)) (node (lf 9002857884217955877012) (lf 7674539163777948139528) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 53332690034775) (lf 3506485)) (node (node (lf 10330428896601853558792) (lf 900825488254632000) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115557073053) (lf 7305703363693911605260) (lf 106115557073053) (lf 106115557073053)) (lf 15369576617) (lf 11543904395)) (node (node (lf 12953313437) (lf 630578722608611336) (lf 12953313437) (lf 12953313437)) (node (lf 114912455614601) (lf 8191093040436098662420) (lf 114912455614601) (lf 114912455614601)) (lf 811091) (lf 878307491057238046)) (node (node (lf 130304007577765) (lf 936847139790258212) (lf 130304007577765) (lf 130304007577765)) (node (lf 8855378520966094717072) (lf 8707746005082144538672) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1148555360443547838) (lf 107214464090164))) (node (node (node (lf 17985404941) (lf 1144039662764933220) (lf 17985404941) (lf 17985404941)) (node (lf 2023591) (lf 7305757404690416893960) (lf 2023591) (lf 2023591)) (lf 193522637217886) (lf 3162443)) (node (node (lf 1269787) (lf 136349106503776) (lf 1269787) (lf 1269787)) (node (lf 12953575599) (lf 7674737324360576057356) (lf 12953575599) (lf 12953575599)) (lf 2056427) (lf 13087408224)) (node (node (lf 55528894308389) (lf 999897532694511624) (lf 55528894308389) (lf 55528894308389)) (node (lf 181426532859982) (lf 882786899415564308) (lf 181426532859982) (lf 181426532859982)) (lf 16712114405) (lf 963877533915988008)) (node (node (lf 3154436111) (lf 135802303545404) (lf 3154436111) (lf 3154436111)) (node (lf 1745045) (lf 891816088902877244) (lf 1745045) (lf 1745045)) (lf 70926889394241) (lf 1116999922454822970))) (node (node (node (lf 14026940557) (lf 94568470151196) (lf 14026940557) (lf 14026940557)) (node (lf 12953526441) (lf 936823497874341896) (lf 12953526441) (lf 12953526441)) (lf 16443613413) (lf 3391845)) (node (node (lf 33537051025429) (lf 864783493874843688) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953526449) (lf 891797393312530446) (lf 12953526449) (lf 12953526449)) (lf 9298226494919463764140) (lf 878307490654584856)) (node (node (lf 11342766243) (lf 1112511163147206668) (lf 11342766243) (lf 11342766243)) (node (lf 14027432133) (lf 882790197950447642) (lf 14027432133) (lf 14027432133)) (lf 2023639) (lf 107214867365946)) (node (node (lf 106114751783081) (lf 6051162634893771505672) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711868629) (lf 936857582734803014) (lf 16711868629) (lf 16711868629)) (lf 3162383) (lf 1080969473014235200)))) (node (node (node (node (lf 172041) (lf 116561319559252) (lf 172041) (lf 172041)) (node (lf 1466531) (lf 6051198663690790535176) (lf 1466531) (lf 1466531)) (lf 16846151899) (lf 3522857)) (node (node (lf 954862087250813074) (lf 131952939237488) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35738221977629) (lf 7305604284502109274124) (lf 35738221977629) (lf 35738221977629)) (lf 15504023721) (lf 3187075)) (node (node (lf 12684861581) (lf 9298239976024551850036) (lf 12684861581) (lf 12684861581)) (node (lf 8486430125394151096454) (lf 936857579513495566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1974509) (lf 1080949681804935196)) (node (node (lf 12416524453) (lf 1062947928283119636) (lf 12416524453) (lf 12416524453)) (node (lf 14966972615) (lf 8191291207615796346916) (lf 14966972615) (lf 14966972615)) (lf 16980599021) (lf 878307492130979886))) (node (node (node (lf 40134926082057) (lf 131950724382816) (lf 40134926082057) (lf 40134926082057)) (node (lf 1515699) (lf 7305649318299359805448) (lf 1515699) (lf 1515699)) (lf 69825498701855) (lf 3522871)) (node (node (lf 1261038683667202056) (lf 1116998270368809024) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 139100905971885) (lf 792710508821479436) (lf 139100905971885) (lf 139100905971885)) (lf 16711753897) (lf 107214464483380)) (node (node (lf 10537345169) (lf 806234502379896840) (lf 10537345169) (lf 10537345169)) (node (lf 14027399365) (lf 7231916391796985692180) (lf 14027399365) (lf 14027399365)) (lf 2056371) (lf 86870747512862)) (node (node (lf 103915460010125) (lf 846775148047990832) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430150867) (lf 8707755012281399296048) (lf 14430150867) (lf 14430150867)) (lf 70927023841345) (lf 1116999922052169780))) (node (node (node (lf 918820095555379338) (lf 1144040762276560998) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3825639449) (lf 846751505326768136) (lf 3825639449) (lf 3825639449)) (lf 1876069) (lf 3211601)) (node (node (lf 1270064574955225115) (lf 1117024658647875696) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12819325087) (lf 8191291194421656813580) (lf 12819325087) (lf 12819325087)) (lf 1639371844329750628) (lf 126456924602470)) (node (node (lf 125905692598437) (lf 98415686041612) (lf 125905692598437) (lf 125905692598437)) (node (lf 1925325) (lf 6493992588950267789338) (lf 1925325) (lf 1925325)) (lf 16980549845) (lf 1080971124227833896)) (node (node (lf 104465417232550) (lf 999906881429028932) (lf 104465417232550) (lf 104465417232550)) (node (lf 14295802005) (lf 1062952874743267388) (lf 14295802005) (lf 14295802005)) (lf 70926084087873) (lf 1144021520219095098))) (node (node (node (lf 936845489248239752) (lf 1134992877669023772) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 9150449853405299277976) (lf 666609712007069708) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 16443547813) (lf 3408231)) (node (node (lf 10537361557) (lf 837765199745728558) (lf 10537361557) (lf 10537361557)) (node (lf 1728707) (lf 936838887815544846) (lf 1728707) (lf 1728707)) (lf 16175128751) (lf 1080971123154092056)) (node (node (lf 15503581351) (lf 98416222961678) (lf 15503581351) (lf 15503581351)) (node (lf 1679557) (lf 7305703376888051138596) (lf 1679557) (lf 1679557)) (lf 1693423836756623416) (lf 116561320181844)) (node (node (lf 106114751766697) (lf 7305541231908302716936) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711852233) (lf 1062963869859545168) (lf 16711852233) (lf 16711852233)) (lf 3326223) (lf 1135012668542779456))))) (node (node (node (node (node (lf 1204359) (lf 109964249792584) (lf 1204359) (lf 1204359)) (node (lf 106114751733905) (lf 666607512983814152) (lf 106114751733905) (lf 106114751733905)) (lf 117661972889752) (lf 3522841)) (node (node (lf 14161240211) (lf 1026907586123563038) (lf 14161240211) (lf 14161240211)) (node (lf 1126004373065261234) (lf 936825693675831308) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1892455) (lf 3309933)) (node (node (lf 10537361557) (lf 1080966176693944378) (lf 10537361557) (lf 10537361557)) (node (lf 125908377215173) (lf 96765613572110) (lf 125908377215173) (lf 125908377215173)) (lf 1144046262452797646) (lf 1143997877564981272)) (node (node (lf 10920724719606218145828) (lf 107764152565774) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 15906480269) (lf 8191201135623248773156) (lf 15906480269) (lf 15906480269)) (lf 8389615675) (lf 126456924831846))) (node (node (node (lf 565261) (lf 117657073090646) (lf 565261) (lf 565261)) (node (lf 93091568007182266614972436) (lf 8191020976244990836744) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 138553096569036) (lf 3326251)) (node (node (lf 5838725143) (lf 98965710962740) (lf 5838725143) (lf 5838725143)) (node (lf 139101174472891) (lf 7305649320498383061004) (lf 139101174472891) (lf 139101174472891)) (lf 16711999657) (lf 83572548526104)) (node (node (lf 10671579287) (lf 9372026958916594040896) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 1062963868517138446) (lf 40136939708425) (lf 40136939708425)) (lf 16175177937) (lf 1144021518205829148)) (node (node (lf 12416524425) (lf 882803943590625306) (lf 12416524425) (lf 12416524425)) (node (lf 12396716473473078771784) (lf 7231970450385677025328) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16980549821) (lf 1116999921649516590))) (node (node (node (lf 900803498022609030) (lf 138551552344160) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1564851) (lf 7231916385199915925512) (lf 1564851) (lf 1564851)) (lf 1144036915530088654) (lf 3350935)) (node (node (lf 10268876937) (lf 1080980468466057300) (lf 10268876937) (lf 10268876937)) (node (lf 1564735) (lf 8707709956493916209164) (lf 1564735) (lf 1564735)) (lf 1117024664419893416) (lf 109960827592776)) (node (node (lf 105563720745112) (lf 882803942382665736) (lf 105563720745112) (lf 105563720745112)) (node (lf 1712329) (lf 7305757411287486660628) (lf 1712329) (lf 1712329)) (lf 8121131061) (lf 1116999920575774750)) (node (node (lf 1062952877965025444) (lf 999897535378866224) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1531270608053633044) (lf 7305793462074738245692) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 70927023743041) (lf 878307492936286266))) (node (node (node (lf 148439304486927) (lf 1144046256076603504) (lf 148439304486927) (lf 148439304486927)) (node (lf 3825541145) (lf 882780302345797640) (lf 3825541145) (lf 3825541145)) (lf 13134568224772871192612) (lf 3424599)) (node (node (lf 6862900449933387776138) (lf 9298239960631389061144) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581121) (lf 738671705165299726) (lf 1581121) (lf 1581121)) (lf 139104396091565) (lf 138548129915004)) (node (node (lf 1026919682362613922) (lf 882803942651101196) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1695883) (lf 8707655920994969059354) (lf 1695883) (lf 1695883)) (lf 991351) (lf 1144006673658003496)) (node (node (lf 62126769446953) (lf 999913478498795600) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430134471) (lf 8707800059272789360708) (lf 14430134471) (lf 14430134471)) (lf 3482023) (lf 963875882702389312)))) (node (node (node (node (lf 1335435) (lf 1117002668079775816) (lf 1335435) (lf 1335435)) (node (lf 8855234388183685070992) (lf 846751500762988552) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1794139) (lf 3490077)) (node (node (lf 46732801155093) (lf 954855489643642920) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548349) (lf 7231790286609372577804) (lf 1548349) (lf 1548349)) (lf 1892579) (lf 3252619)) (node (node (lf 1286293) (lf 139649520484448) (lf 1286293) (lf 1286293)) (node (lf 1026937276964839618) (lf 999902477677985806) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1144046262184165550) (lf 878297595318222876)) (node (node (lf 11342766245) (lf 12013535246) (lf 11342766245) (lf 11342766245)) (node (lf 5436465167) (lf 8191237164420267802660) (lf 5436465167) (lf 5436465167)) (lf 16980598971) (lf 136352529481848))) (node (node (node (lf 10134560903) (lf 1135024766928781398) (lf 10134560903) (lf 10134560903)) (node (lf 9002857885867424759972) (lf 6493947543058389352456) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1135026967093543068) (lf 3375413)) (node (node (lf 14429708439) (lf 1080966174814896186) (lf 14429708439) (lf 14429708439)) (node (lf 106115557138605) (lf 738667313292935180) (lf 106115557138605) (lf 106115557138605)) (lf 16175112361) (lf 107212988088350)) (node (node (lf 14966841503) (lf 1144050653250650208) (lf 14966841503) (lf 14966841503)) (node (lf 13490512069) (lf 6936714443421567451156) (lf 13490512069) (lf 13490512069)) (lf 958547) (lf 878297595452440606)) (node (node (lf 19999309882) (lf 882803944261713956) (lf 19999309882) (lf 19999309882)) (node (lf 1513271053890756680) (lf 7305793455477668479024) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 70927023595583) (lf 878307492533633076))) (node (node (node (lf 1155211) (lf 1080989267981631588) (lf 1155211) (lf 1155211)) (node (lf 1564823) (lf 8707655911099364409352) (lf 1564823) (lf 1564823)) (lf 1144036915261587614) (lf 3211591)) (node (node (lf 12416393353) (lf 1144031962760986710) (lf 12416393353) (lf 12416393353)) (node (lf 4228341791) (lf 8191237151226128269324) (lf 4228341791) (lf 4228341791)) (lf 1941739) (lf 117657408987222)) (node (node (lf 11208532131) (lf 1112497968739041288) (lf 11208532131) (lf 11208532131)) (node (lf 745551) (lf 7674728321559367811092) (lf 745551) (lf 745551)) (lf 7852564533) (lf 878297596123529256)) (node (node (lf 8707709976289488437388) (lf 936852088599216188) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916693) (lf 882808889648119868) (lf 14295916693) (lf 14295916693)) (lf 70926889590849) (lf 1080966174479351866))) (node (node (node (lf 9731940489) (lf 1144050654123114616) (lf 9731940489) (lf 9731940489)) (node (lf 12416622761) (lf 891787501600555016) (lf 12416622761) (lf 12416622761)) (lf 15369789637) (lf 3514795)) (node (node (lf 8043618172539877081226) (lf 9371810766343270563868) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575601) (lf 936830091722391566) (lf 12953575601) (lf 12953575601)) (lf 9298240007368016167084) (lf 94568201674776)) (node (node (lf 3154452519) (lf 936847138179645452) (lf 3154452519) (lf 3154452519)) (node (lf 1794187) (lf 846761400931418138) (lf 1794187) (lf 1794187)) (lf 2040055) (lf 98967590363188)) (node (node (lf 97318524526761) (lf 630578715562180616) (lf 97318524526761) (lf 97318524526761)) (node (lf 122609976533143) (lf 1062957272789778500) (lf 122609976533143) (lf 122609976533143)) (lf 3178765) (lf 1026926277485690944)))) (node (node (node (node (lf 1597603) (lf 1144024265844047944) (lf 1597603) (lf 1597603)) (node (lf 483379) (lf 999873890375286792) (lf 483379) (lf 483379)) (lf 2056411) (lf 3375401)) (node (node (lf 117110136348821) (lf 95669055520814) (lf 117110136348821) (lf 117110136348821)) (node (lf 33539064504349) (lf 6051225687487578062860) (lf 33539064504349) (lf 33539064504349)) (lf 15503777959) (lf 3449251)) (node (node (lf 103914386137229) (lf 1144050656337707128) (lf 103914386137229) (lf 103914386137229)) (node (lf 1468229558850879559) (lf 999906875724562446) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 70926084186161) (lf 900827138327379996)) (node (node (lf 97318121808009) (lf 882803943187972116) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027448519) (lf 8191246171619522560036) (lf 14027448519) (lf 14027448519)) (lf 2072701) (lf 139651064365182))) (node (node (node (lf 13356032135) (lf 125357412614240) (lf 13356032135) (lf 13356032135)) (node (lf 466967) (lf 8707556831907562078216) (lf 466967) (lf 466967)) (lf 53332690034719) (lf 3522869)) (node (node (lf 1261021641035644936) (lf 963875883037933632) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 139101174472877) (lf 7674638245168773726220) (lf 139101174472877) (lf 139101174472877)) (lf 16712081609) (lf 13087637648)) (node (node (lf 10671562897) (lf 1112466082901360648) (lf 10671562897) (lf 10671562897)) (node (lf 1646791) (lf 8707601874500905631764) (lf 1646791) (lf 1646791)) (lf 111830139851395718072385586) (lf 900827138461597726)) (node (node (lf 103915728511117) (lf 1112503468176310308) (lf 103915728511117) (lf 103915728511117)) (node (lf 1080978823360086160) (lf 882802292578353200) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 70927023841401) (lf 1080962875944468532))) (node (node (node (lf 95118293082253) (lf 1080990367493259366) (lf 95118293082253) (lf 95118293082253)) (node (lf 9076653869361316282518) (lf 7674692286165279014920) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 6913040483) (lf 3195211)) (node (node (lf 32437673631771) (lf 138548129792096) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953575583) (lf 8191246158425383026700) (lf 12953575583) (lf 12953575583)) (lf 1941613) (lf 125353990381668)) (node (node (lf 95119098552483) (lf 1062947927477813256) (lf 95119098552483) (lf 95119098552483)) (node (lf 1695949) (lf 7674737328758622568468) (lf 1695949) (lf 1695949)) (lf 16712114389) (lf 92368305651752)) (node (node (lf 4228243471) (lf 891820490371940420) (lf 4228243471) (lf 4228243471)) (node (lf 16443416773) (lf 936852085176664124) (lf 16443416773) (lf 16443416773)) (lf 70926621089889) (lf 1135009370007896122))) (node (node (node (lf 11879456905) (lf 837755302262030364) (lf 11879456905) (lf 11879456905)) (node (lf 12953526425) (lf 8707863076682223829000) (lf 12953526425) (lf 12953526425)) (lf 15906676933) (lf 3457381)) (node (node (lf 33537051025421) (lf 1080956277062631464) (lf 33537051025421) (lf 33537051025421)) (node (lf 869299194305118384) (lf 936833390257324046) (lf 869299194305118384) (lf 869299194305118384)) (lf 9298240007367613317292) (lf 83572212629528)) (node (node (lf 11745435815) (lf 1062947927746248716) (lf 11745435815) (lf 11745435815)) (node (lf 1712333) (lf 7674737332057157451802) (lf 1712333) (lf 1712333)) (lf 2039929) (lf 105564660129856)) (node (node (lf 97318524493969) (lf 6493884492663606050824) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430150809) (lf 999907977518104646) (lf 14430150809) (lf 14430150809)) (lf 3211535) (lf 1080971125838446656)))) (node (node (node (node (lf 303113) (lf 1080980471888609364) (lf 303113) (lf 303113)) (node (lf 1466515) (lf 6493920521460625080328) (lf 1466515) (lf 1466515)) (lf 14967070875) (lf 3162411)) (node (node (lf 954862087519248530) (lf 900815592649981998) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 68723839311925) (lf 7674539165976971395084) (lf 68723839311925) (lf 68723839311925)) (lf 16712081639) (lf 3219847)) (node (node (lf 1302559) (lf 1080969471202164800) (lf 1302559) (lf 1302559)) (node (lf 8486466154191170060422) (lf 999907975236206606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175177937) (lf 1080971123422527516)) (node (node (lf 11342749833) (lf 806234503587856410) (lf 11342749833) (lf 11342749833)) (node (lf 1695943) (lf 936838891037130788) (lf 1695943) (lf 1695943)) (lf 139105067180221) (lf 95666840535086))) (node (node (node (lf 110510650499207) (lf 131954482479200) (lf 110510650499207) (lf 110510650499207)) (node (lf 1564857) (lf 7674584199774221926408) (lf 1564857) (lf 1564857)) (lf 52232909938719) (lf 3359035)) (node (node (lf 10268893333) (lf 1144019868133081152) (lf 10268893333) (lf 10268893333)) (node (lf 139100905971869) (lf 7231970430594467725324) (lf 139100905971869) (lf 139100905971869)) (lf 1117024664420122824) (lf 102264246198330)) (node (node (lf 12953297049) (lf 792708304630841352) (lf 12953297049) (lf 12953297049)) (node (lf 14027399365) (lf 8191147083631627206676) (lf 14027399365) (lf 14027399365)) (lf 9224480056518695862450) (lf 107212987695134)) (node (node (lf 130304812884133) (lf 882803945067020336) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430134419) (lf 891809491833110576) (lf 14430134419) (lf 14430134419)) (lf 70927023808625) (lf 1135014320561684532))) (node (node (node (lf 918828891648401546) (lf 1117024658312331376) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8120639541) (lf 7305793433487435923464) (lf 8120639541) (lf 8120639541)) (lf 59930162520133) (lf 3293521)) (node (node (lf 10404369013426501156891) (lf 1144046256412147824) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 17114325179) (lf 8707800028486463782924) (lf 17114325179) (lf 17114325179)) (lf 1639378441600868458) (lf 131951060148336)) (node (node (lf 125906229469349) (lf 135799081385996) (lf 125906229469349) (lf 125906229469349)) (node (lf 1679499) (lf 7231862351899992031258) (lf 1679499) (lf 1679499)) (lf 16980549813) (lf 1116985075893731368)) (node (node (lf 1450033) (lf 1062957276212330564) (lf 1450033) (lf 1450033)) (node (lf 16443416725) (lf 7674737355146901635140) (lf 16443416725) (lf 16443416725)) (lf 116061638510497148122693696) (lf 900825487919087680))) (node (node (node (lf 10134659219) (lf 94568604368926) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 738667307118739468) (lf 1531963) (lf 1531963)) (lf 15369543845) (lf 3457383)) (node (node (lf 10537361549) (lf 900815594529030190) (lf 10537361549) (lf 10537361549)) (node (lf 1859779) (lf 1062939679260966926) (lf 1859779) (lf 1859779)) (lf 17114734799) (lf 1116976279800709144)) (node (node (lf 8486285992611741450374) (lf 98416625664014) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906480325) (lf 7674638258362913259556) (lf 15906480325) (lf 15906480325)) (lf 2040053) (lf 11543863392)) (node (node (lf 132503030833321) (lf 7674476113383164837896) (lf 132503030833321) (lf 132503030833321)) (node (lf 14295834777) (lf 1062971566440939614) (lf 14295834777) (lf 14295834777)) (lf 3375385) (lf 1135014321366990912))))) (node (node (node (node (node (lf 1335431) (lf 1026930675532202056) (lf 1335431) (lf 1335431)) (node (lf 132504104607913) (lf 693629111150690312) (lf 132504104607913) (lf 132504104607913)) (lf 136353804877976) (lf 3162395)) (node (node (lf 7748434236364146507923) (lf 1116979578671136798) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 76974403993612) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1612353544697692198) (lf 3342701)) (node (node (lf 10537361549) (lf 1080969475228827712) (lf 10537361549) (lf 10537361549)) (node (lf 954875284611965122) (lf 882808885621522446) (lf 954875284611965122) (lf 954875284611965122)) (lf 1144046262452797614) (lf 1144021517937393688)) (node (node (lf 10920724715757726105608) (lf 114361222430734) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1695823) (lf 846766898489557028) (lf 1695823) (lf 1695823)) (lf 17114833147) (lf 131952939196528))) (node (node (node (lf 303125) (lf 117660831187030) (lf 303125) (lf 303125)) (node (lf 103916265447589) (lf 8707529810309797806088) (lf 103916265447589) (lf 103916265447589)) (lf 119860996178076) (lf 3178801)) (node (node (lf 10671546515) (lf 1080962876280012852) (lf 10671546515) (lf 10671546515)) (node (lf 103916399665325) (lf 7674584201973245181964) (lf 103916399665325) (lf 103916399665325)) (lf 15503794345) (lf 107212585435160)) (node (node (lf 12819095707) (lf 9372062987713613070400) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453641) (lf 114357799878670) (lf 44535120453641) (lf 44535120453641)) (lf 16175177905) (lf 878294296917508126)) (node (node (lf 6789194545579406164104) (lf 936847139119169562) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1513262256791076936) (lf 7674692308155511570480) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980484285) (lf 1135014320159031342))) (node (node (node (lf 900812294115631238) (lf 139647305891936) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1466535) (lf 7305703361494888349704) (lf 1466535) (lf 1466535)) (lf 1004422578034032798) (lf 3440961)) (node (node (lf 12416393365) (lf 117657408634966) (lf 12416393365) (lf 12416393365)) (node (lf 4362592315) (lf 846753704350023692) (lf 4362592315) (lf 4362592315)) (lf 1117024664285675688) (lf 109964250185800)) (node (node (lf 105563720745104) (lf 1112496869227397128) (lf 105563720745104) (lf 105563720745104)) (node (lf 14027399305) (lf 7674692292762348781588) (lf 14027399305) (lf 14027399305)) (lf 8389566565) (lf 1144021518340046878)) (node (node (lf 1062946280693858444) (lf 882808893070671932) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531287650685190164) (lf 7674728343549600366652) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 70927023611969) (lf 900827140340645946))) (node (node (node (lf 148439304617999) (lf 1144046259834699888) (lf 148439304617999) (lf 148439304617999)) (node (lf 8120639529) (lf 7674737322161552801800) (lf 8120639529) (lf 8120639529)) (lf 13134604253569890156580) (lf 3162463)) (node (node (lf 8043492070650799079562) (lf 1080958479038808092) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 70922862567473) (lf 792714901499052046) (lf 70922862567473) (lf 70922862567473)) (lf 132507057627309) (lf 138551552508028)) (node (node (lf 1026919682631049378) (lf 1112496869495832588) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1794243) (lf 792718205402873882) (lf 1794243) (lf 1794243)) (lf 1040503) (lf 1144021519011135528)) (node (node (lf 1369155862660497448) (lf 1062963873282097232) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14967038151) (lf 936856483223175236) (lf 14967038151) (lf 14967038151)) (lf 3514795) (lf 963877535526600768)))) (node (node (node (node (lf 1597579) (lf 1117002671837872200) (lf 1597579) (lf 1597579)) (node (lf 8855301943827497287824) (lf 882780298318823432) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 6376087579) (lf 3408159)) (node (node (lf 46732801187861) (lf 963862688898400296) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738222026805) (lf 7305577262904345001996) (lf 35738222026805) (lf 35738222026805)) (lf 15504007367) (lf 3375481)) (node (node (lf 12684861581) (lf 1117024660526923888) (lf 12684861581) (lf 12684861581)) (node (lf 1630279) (lf 103362683437070) (lf 1630279) (lf 1630279)) (lf 1144042963649282222) (lf 864776899690758172)) (node (node (lf 97318121824393) (lf 806229005626982420) (lf 97318121824393) (lf 97318121824393)) (node (lf 6375989319) (lf 8707745998485074772004) (lf 6375989319) (lf 6375989319)) (lf 17114816731) (lf 138550008963196))) (node (node (node (lf 11208302727) (lf 1144031962425442390) (lf 11208302727) (lf 11208302727)) (node (lf 9002857885867424759956) (lf 7231817306008113594376) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 138552693850268) (lf 3391797)) (node (node (lf 14429642887) (lf 1116994971833925690) (lf 14429642887) (lf 14429642887)) (node (lf 106115557138589) (lf 6936768482219049484300) (lf 106115557138589) (lf 106115557138589)) (lf 16711983305) (lf 92368641548328)) (node (node (lf 999903581552459926) (lf 9372063014101892137072) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13490512069) (lf 7231862348601457147924) (lf 13490512069) (lf 13490512069)) (lf 958515) (lf 837756401438113822)) (node (node (lf 103915728511141) (lf 1112496871106445348) (lf 103915728511141) (lf 103915728511141)) (node (lf 1080978823360118984) (lf 7674728336952530599984) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 17114816735) (lf 900818890849321012))) (node (node (node (lf 1269899) (lf 1117018065000661092) (lf 1269899) (lf 1269899)) (node (lf 2023615) (lf 792708309798223880) (lf 2023615) (lf 2023615)) (lf 70925010329681) (lf 3227975)) (node (node (lf 1253513) (lf 125353990062176) (lf 1253513) (lf 1253513)) (node (lf 8523341883) (lf 8707745985290935238668) (lf 8523341883) (lf 8523341883)) (lf 15906726115) (lf 117660831580246)) (node (node (lf 15235063971) (lf 936847137911209992) (lf 15235063971) (lf 15235063971)) (node (lf 876623) (lf 8191237155624174780436) (lf 876623) (lf 876623)) (lf 7852433461) (lf 864783496760524840)) (node (node (lf 1433647) (lf 1112503469786923068) (lf 1433647) (lf 1433647)) (node (lf 1745093) (lf 7674737350748855124028) (lf 1745093) (lf 1745093)) (lf 70926889525345) (lf 1080971125435793466))) (node (node (node (lf 114908697043081) (lf 1144050657881211000) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416622745) (lf 8191291192222633558024) (lf 12416622745) (lf 12416622745)) (lf 15369789605) (lf 3539297)) (node (node (lf 1286173) (lf 1080949679992864796) (lf 1286173) (lf 1286173)) (node (lf 12953559225) (lf 1062930883167813646) (lf 12953559225) (lf 12953559225)) (lf 8855504637150434525356) (lf 107213927677976)) (node (node (lf 6912548903) (lf 1112503466565697548) (lf 6912548903) (lf 6912548903)) (node (lf 1925259) (lf 7305793443383040573466) (lf 1925259) (lf 1925259)) (lf 2089207) (lf 107214464712756)) (node (node (lf 106114751783085) (lf 5460866824533992112136) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798001593970114710) (lf 8191291226307494019142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195149) (lf 1026927930309902400)))) (node (node (node (node (lf 873787397950750854) (lf 1144024269602144328) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 1482931) (lf 1062924286097997832) (lf 1482931) (lf 1482931)) (lf 1794203) (lf 3424553)) (node (node (lf 810733705035423890) (lf 98967590404148) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 68723570860085) (lf 6493947545257412608012) (lf 68723570860085) (lf 68723570860085)) (lf 16175128805) (lf 3473785)) (node (node (lf 10537312397) (lf 1080959575597514798) (lf 10537312397) (lf 10537312397)) (node (lf 8486466157489772093634) (lf 1062957271447273486) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 62129722499121) (lf 85771235885084)) (node (node (lf 11879653541) (lf 891811142442729492) (lf 11879653541) (lf 11879653541)) (node (lf 14966989007) (lf 8707755005684329529380) (lf 14966989007) (lf 14966989007)) (lf 68727732019261) (lf 878304193596047406))) (node (node (node (lf 891803995751907463) (lf 126453166162016) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 319511) (lf 6493992579054663139336) (lf 319511) (lf 319511)) (lf 69825498701911) (lf 3359031)) (node (node (lf 1261038683667218452) (lf 105562780729408) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 139101174472861) (lf 8191147079233580695564) (lf 139101174472861) (lf 139101174472861)) (lf 16712081577) (lf 95667176431662)) (node (node (lf 12953313433) (lf 98415417606152) (lf 12953313433) (lf 12953313433)) (node (lf 13490512009) (lf 738671711339446292) (lf 13490512009) (lf 13490512009)) (lf 2007219) (lf 954870333990141982)) (node (node (lf 130304812916909) (lf 1062947929356861476) (lf 130304812916909) (lf 130304812916909)) (node (lf 1080978823225868432) (lf 7674737344151785357360) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 70927023841393) (lf 1080971125033140276))) (node (node (node (lf 112711552868493) (lf 1135033563021803622) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362543157) (lf 8191201120230085984264) (lf 4362543157) (lf 4362543157)) (lf 15504023779) (lf 3342667)) (node (node (lf 50031738724379) (lf 139647641436256) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114341567) (lf 8707754992490189996044) (lf 17114341567) (lf 17114341567)) (lf 68727060930661) (lf 125357412974692)) (node (node (lf 99517145063587) (lf 1112518859460280328) (lf 99517145063587) (lf 99517145063587)) (node (lf 1679555) (lf 891794098670321684) (lf 1679555) (lf 1679555)) (lf 16712114357) (lf 107213658783784)) (node (node (lf 11879702695) (lf 1112497972765573188) (lf 11879702695) (lf 11879702695)) (node (lf 14295802005) (lf 8707863105269526151228) (lf 14295802005) (lf 14295802005)) (lf 70926621089857) (lf 1135014320964337722))) (node (node (node (lf 14026940553) (lf 85771571429404) (lf 14026940553) (lf 14026940553)) (node (lf 16711688377) (lf 999873892657643528) (lf 16711688377) (lf 16711688377)) (lf 15906676901) (lf 3539301)) (node (node (lf 33537050976269) (lf 1144006672785342504) (lf 33537050976269) (lf 33537050976269)) (node (lf 1614019) (lf 882795691481792526) (lf 1614019) (lf 1614019)) (lf 17114734827) (lf 107212585041944)) (node (node (lf 11342766215) (lf 98415686975500) (lf 11342766215) (lf 11342766215)) (node (lf 15906513101) (lf 891797397205205018) (lf 15906513101) (lf 15906513101)) (lf 1693423836756623476) (lf 107215270019136)) (node (node (lf 106114751783057) (lf 6936606350433440595976) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711868617) (lf 1062958372301406278) (lf 16711868617) (lf 16711868617)) (lf 3244303) (lf 1116998270033264704)))) (node (node (node (node (lf 565257) (lf 1117009268907638868) (lf 565257) (lf 565257)) (node (lf 33538661720085) (lf 7231790284410349322248) (lf 33538661720085) (lf 33538661720085)) (lf 14698569883) (lf 3195179)) (node (node (lf 954862087519273109) (lf 954858788178526254) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 68723570810909) (lf 6493992581253686394892) (lf 68723570810909) (lf 68723570810909)) (lf 16175128777) (lf 3416479)) (node (node (lf 17044242358287) (lf 1116998268757999680) (lf 17044242358287) (lf 17044242358287)) (node (lf 8486466157489704943750) (lf 1062958370958917646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175177905) (lf 1116978478823964700)) (node (node (lf 101716705222793) (lf 792718200235491354) (lf 101716705222793) (lf 101716705222793)) (node (lf 1827023) (lf 8707863092075386617892) (lf 1827023) (lf 1827023)) (lf 16980598973) (lf 107214061436974))) (node (node (node (lf 92919001391241) (lf 136348770959456) (lf 92919001391241) (lf 92919001391241)) (node (lf 1515687) (lf 8707601867903835865096) (lf 1515687) (lf 1515687)) (lf 69825364418591) (lf 3391803)) (node (node (lf 84122774184073) (lf 109960827240520) (lf 84122774184073) (lf 84122774184073)) (node (lf 139100905906333) (lf 7305757406889440149516) (lf 139100905906333) (lf 139100905906333)) (lf 1117024664420122792) (lf 107214867136570)) (node (node (lf 12953297041) (lf 806241099449761800) (lf 12953297041) (lf 12953297041)) (node (lf 114912455598217) (lf 8707655917696434176020) (lf 114912455598217) (lf 114912455598217)) (lf 2007157) (lf 1026927928028200990)) (node (node (lf 130303739076749) (lf 1112496871911751728) (lf 130303739076749) (lf 130303739076749)) (node (lf 8043744303020015894674) (lf 936845488106897456) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 70927023808609) (lf 1144013270727770164))) (node (node (node (lf 7527046286980976582794) (lf 1117024662070427760) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362543145) (lf 7674728314962298044424) (lf 4362543145) (lf 4362543145)) (lf 64328745918533) (lf 3342673)) (node (node (lf 1270064576834273307) (lf 1144050654458658936) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819226783) (lf 936825696897597452) (lf 12819226783) (lf 12819226783)) (lf 1639378441600868452) (lf 131954482741360)) (node (node (lf 125906229502117) (lf 806234502648332300) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695939) (lf 7305649328194964455450) (lf 1695939) (lf 1695939)) (lf 16443547861) (lf 1116999921246863400)) (node (node (lf 35737416622121) (lf 1112518863486812228) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761367) (lf 8191246189211708604484) (lf 1761367) (lf 1761367)) (lf 3318163) (lf 900827140743299136))) (node (node (node (lf 10403094675) (lf 864777999537930270) (lf 10403094675) (lf 10403094675)) (node (lf 4094124059) (lf 846753699786244108) (lf 4094124059) (lf 4094124059)) (lf 130307497435301) (lf 3539303)) (node (node (lf 12684861595) (lf 837768498280611892) (lf 12684861595) (lf 12684861595)) (node (lf 1613893) (lf 882802288551657486) (lf 1613893) (lf 1613893)) (lf 17114734767) (lf 1116999920173121560)) (node (node (lf 1384489) (lf 98417296834574) (lf 1384489) (lf 1384489)) (node (lf 13758931085) (lf 7231970443788607258660) (lf 13758931085) (lf 13758931085)) (lf 16712114361) (lf 13087637600)) (node (node (lf 106114751766673) (lf 8190984947447971807240) (lf 106114751766673) (lf 106114751766673)) (lf 16711852185) (lf 3408153) (lf 1144019867797536832))))) (node (node (node (node (node (lf 1597575) (lf 1080973871060746312) (lf 1597575) (lf 1597575)) (node (lf 132504104607889) (lf 738665108095483912) (lf 132504104607889) (lf 132504104607889)) (lf 136353804779672) (lf 3195163)) (node (node (lf 1220629) (lf 1134993977180651550) (lf 1220629) (lf 1220629)) (node (lf 1126003273486450842) (lf 6051198665889813790732) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 13208400238163494748198) (lf 3482023)) (node (node (lf 10537312397) (lf 131952938975328) (lf 10537312397) (lf 10537312397)) (node (lf 1026932878649893058) (lf 891816085010481166) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1080992568866095278) (lf 94568470110236)) (node (node (lf 10920724719606218145800) (lf 122057803939854) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 5436465223) (lf 7305793448880598712356) (lf 5436465223) (lf 5436465223)) (lf 16980599019) (lf 131954482970736))) (node (node (node (lf 565269) (lf 1080981567642140758) (lf 565269) (lf 565269)) (node (lf 101716973625493) (lf 666607520231620616) (lf 101716973625493) (lf 101716973625493)) (lf 138553096568988) (lf 3211569)) (node (node (lf 14429642899) (lf 900822189719748666) (lf 14429642899) (lf 14429642899)) (node (lf 139100906021045) (lf 8191093036038052151308) (lf 139100906021045) (lf 139100906021045)) (lf 16712081637) (lf 107212853870620)) (node (node (lf 14966579355) (lf 1117024657037197408) (lf 14966579355) (lf 14966579355)) (node (lf 44535120437257) (lf 122054381387790) (lf 44535120437257) (lf 44535120437257)) (lf 16174948529) (lf 94568604327966)) (node (node (lf 19999309870) (lf 1112511164086730778) (lf 19999309870) (lf 19999309870)) (node (lf 1513271052884099144) (lf 8191201142220318539824) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 1139548161054703804) (lf 1144021519413788718))) (node (node (node (lf 900812294652502150) (lf 139651063988320) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1466519) (lf 7674638242969750470664) (lf 1466519) (lf 1466519)) (lf 1144036915530088606) (lf 3547567)) (node (node (lf 1253525) (lf 1117010364996714582) (lf 1253525) (lf 1253525)) (node (lf 4362592303) (lf 7305793435686459179020) (lf 4362592303) (lf 4362592303)) (lf 1925227) (lf 116557897359444)) (node (node (lf 105563720712336) (lf 891787497708085256) (lf 105563720712336) (lf 105563720712336)) (node (lf 14027399305) (lf 8191201126827155750932) (lf 14027399305) (lf 14027399305)) (lf 8389566517) (lf 94569275416616)) (node (node (lf 1062952877965025420) (lf 1112496872717058108) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1745107) (lf 8191237177614407335996) (lf 1745107) (lf 1745107)) (lf 70926889590897) (lf 102263910301754))) (node (node (node (lf 1216014783430770703) (lf 1135043454868357240) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8120639513) (lf 8191246156226359771144) (lf 8120639513) (lf 8120639513)) (lf 13134604257418382180388) (lf 3318163)) (node (node (lf 8043618172539944263818) (lf 9150449837458353291292) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11806208975238779568176) (lf 882786895388639246) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 139104127590573) (lf 139647641542782)) (node (node (lf 1026919682631073957) (lf 891811141905858572) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1925315) (lf 7231970438291049119770) (lf 1925315) (lf 1925315)) (lf 974951) (lf 95669055479854)) (node (node (lf 1369155863667154990) (lf 114361222824016) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14967038103) (lf 8707863109667572662340) (lf 14967038103) (lf 14967038103)) (lf 3547567) (lf 105562445185088)))) (node (node (node (node (lf 1335443) (lf 1135017066589290568) (lf 1335443) (lf 1335443)) (node (lf 8855301943827363070096) (lf 891787497707782152) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1827035) (lf 3440927)) (node (node (lf 99516339658901) (lf 92368641196072) (lf 99516339658901) (lf 99516339658901)) (node (lf 35738222026781) (lf 7674512144379207122956) (lf 35738222026781) (lf 35738222026781)) (lf 1892551) (lf 3408249)) (node (node (lf 1286285) (lf 1135039059036438640) (lf 1286285) (lf 1286285)) (node (lf 56630687899719) (lf 891820483057057806) (lf 56630687899719) (lf 56630687899719)) (lf 1974385) (lf 878307490923020316)) (node (node (lf 11879653543) (lf 806234503185203220) (lf 11879653543) (lf 11879653543)) (node (lf 5302181903) (lf 882795695508586532) (lf 5302181903) (lf 5302181903)) (lf 17114816699) (lf 138551552737404))) (node (node (node (lf 13355786375) (lf 1144031966183538774) (lf 13355786375) (lf 13355786375)) (node (lf 9002839869819446395028) (lf 7305604282303086018568) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1826911) (lf 3473717)) (node (node (lf 7895918115861830975622) (lf 1135009370343440442) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139101174472885) (lf 7231916387398939181068) (lf 139101174472885) (lf 139101174472885)) (lf 16711983273) (lf 107213659177000)) (node (node (lf 10671595665) (lf 806221308240166920) (lf 10671595665) (lf 10671595665)) (node (lf 14027399367) (lf 7674584206371291693076) (lf 14027399367) (lf 14027399367)) (lf 1007699) (lf 864777999202385950)) (node (node (lf 97318390243469) (lf 891811143516471332) (lf 97318390243469) (lf 97318390243469)) (node (lf 941365585509941392) (lf 8191237171017337569328) (lf 941365585509941392) (lf 941365585509941392)) (lf 17114587327) (lf 98965375418420))) (node (node (node (lf 1155085) (lf 1135032463510175844) (lf 1155085) (lf 1155085)) (node (lf 1368215) (lf 7231970428395444469768) (lf 1368215) (lf 1368215)) (lf 193520556818512) (lf 3424585)) (node (node (lf 1515673) (lf 131951059927136) (lf 1515673) (lf 1515673)) (node (lf 12953575611) (lf 882782501369053196) (lf 12953575611) (lf 12953575611)) (lf 1925347) (lf 9664815200)) (node (node (lf 1351717) (lf 1112503466297262088) (lf 1351717) (lf 1351717)) (node (lf 876635) (lf 8707745989688981749780) (lf 876635) (lf 876635)) (lf 16980582645) (lf 878307491728326696)) (node (node (lf 3288719375) (lf 103366106546236) (lf 3288719375) (lf 3288719375)) (node (lf 2007253) (lf 8191246184813662093372) (lf 2007253) (lf 2007253)) (lf 70926889525313) (lf 1116994971498381370))) (node (node (node (lf 11879456909) (lf 1144052856904466556) (lf 11879456909) (lf 11879456909)) (node (lf 16711622837) (lf 8707800026287440527368) (lf 16711622837) (lf 16711622837)) (lf 125909316706469) (lf 3375461)) (node (node (lf 15944730714125) (lf 9298239962830412316700) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559217) (lf 792718200033984526) (lf 12953559217) (lf 12953559217)) (lf 9298240007368015970476) (lf 864774700667502616)) (node (node (lf 6912598055) (lf 999897532962947084) (lf 6912598055) (lf 6912598055)) (node (lf 8634058124478226382986) (lf 8707745992987516633114) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 2023655) (lf 102266125246522)) (node (node (lf 97318524526737) (lf 5682227753418909384712) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430150857) (lf 8707800060372300988486) (lf 14430150857) (lf 14430150857)) (lf 3293453) (lf 1035935129564659776)))) (node (node (node (node (lf 106505) (lf 116557561462868) (lf 106505) (lf 106505)) (node (lf 1532083) (lf 74775380738056) (lf 1532083) (lf 1532083)) (lf 14967070931) (lf 3457321)) (node (node (lf 954848893111279762) (lf 102266125287482) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 68723570860061) (lf 7231817308207136849932) (lf 68723570860061) (lf 68723570860061)) (lf 16711999717) (lf 3506553)) (node (node (lf 12684861589) (lf 1080962874132398132) (lf 12684861589) (lf 12684861589)) (node (lf 7896134315035445444742) (lf 107760730013710) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 70926083956785) (lf 107212853477404)) (node (node (lf 101716168319113) (lf 936847138716516372) (lf 101716168319113) (lf 101716168319113)) (node (lf 1712335) (lf 891802894763343908) (lf 1712335) (lf 1712335)) (lf 70926889492541) (lf 864786795295408174))) (node (node (node (lf 1122313) (lf 126456924258400) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123072213014) (lf 7231862342004387381256) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 53332690001951) (lf 3424567)) (node (node (lf 1261038683667218440) (lf 1080969473349779520) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 103915996946589) (lf 8707655913298387664908) (lf 103915996946589) (lf 103915996946589)) (lf 16174882985) (lf 107214061830190)) (node (node (lf 12953313425) (lf 806225706286743560) (lf 12953313425) (lf 12953313425)) (node (lf 13490512009) (lf 6936768486617095995412) (lf 13490512009) (lf 13490512009)) (lf 2056403) (lf 963877533244899358)) (node (node (lf 130304007577741) (lf 98417297588260) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107619411) (lf 8191246178216592326704) (lf 6107619411) (lf 6107619411)) (lf 70927023841377) (lf 1116991672963498036))) (node (node (node (lf 774704907479523466) (lf 1144040758518464614) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3825639465) (lf 8707709954294892953608) (lf 3825639465) (lf 3825639465)) (lf 8634112179769926238370) (lf 3178833)) (node (node (lf 1270046982769180699) (lf 1144039659342381156) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12819325103) (lf 891789700623810572) (lf 12819325103) (lf 12819325103)) (lf 13429788193594314408036) (lf 126453502009446)) (node (node (lf 99517413531813) (lf 98415418540040) (lf 99517413531813) (lf 99517413531813)) (node (lf 1794253) (lf 8707863083279293595668) (lf 1794253) (lf 1794253)) (lf 16980549861) (lf 1080956278874701864)) (node (node (lf 12819243183) (lf 936856486645727300) (lf 12819243183) (lf 12819243183)) (node (lf 16443416773) (lf 999902479959965756) (lf 16443416773) (lf 16443416773)) (lf 70926620958785) (lf 1144016569262653498))) (node (node (node (lf 14027202705) (lf 1116978479159509020) (lf 14027202705) (lf 14027202705)) (node (lf 16711622825) (lf 1062924287440945160) (lf 16711622825) (lf 16711622825)) (lf 16443547845) (lf 3359079)) (node (node (lf 1279055281468424212) (lf 810743601981456430) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1630403) (lf 891802890870751246) (lf 1630403) (lf 1630403)) (lf 17114734823) (lf 1080947482781679640)) (node (node (lf 15503532199) (lf 135799082319884) (lf 15503532199) (lf 15503532199)) (node (lf 14027432077) (lf 7231916400593078714404) (lf 14027432077) (lf 14027432077)) (lf 1693419988264583224) (lf 109964250415176)) (node (node (lf 132504104607919) (lf 7231754255613330292744) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711868569) (lf 999913475076243536) (lf 16711868569) (lf 16711868569)) (lf 3293455) (lf 1116999922857476160)))) (node (node (node (node (lf 172045) (lf 1135023667417153620) (lf 172045) (lf 172045)) (node (lf 93091568025198314593337380) (lf 7305577260705321746440) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16980287693) (lf 3244331)) (node (node (lf 2080579607) (lf 837768496401563700) (lf 2080579607) (lf 2080579607)) (node (lf 106115557187765) (lf 6936714439023520940044) (lf 106115557187765) (lf 106115557187765)) (lf 16175128745) (lf 3383707)) (node (node (lf 52228882915343) (lf 1144019866924875840) (lf 52228882915343) (lf 52228882915343)) (node (lf 1646665) (lf 108860241657870) (lf 1646665) (lf 1646665)) (lf 1974481) (lf 1116999920441557020)) (node (node (lf 12416589993) (lf 806241100657721370) (lf 12416589993) (lf 12416589993)) (node (lf 1712209) (lf 999889285820432420) (lf 1712209) (lf 1712209)) (lf 16980549869) (lf 1080959577409585198))) (node (node (node (lf 110512261177481) (lf 136352529055840) (lf 110512261177481) (lf 110512261177481)) (node (lf 1515671) (lf 738665114269679624) (lf 1515671) (lf 1515671)) (lf 105784551419033653416149022) (lf 3440955)) (node (node (lf 10268893321) (lf 1080973871396290632) (lf 10268893321) (lf 10268893321)) (node (lf 7084401006900703232156) (lf 7674692288364302270476) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1080990369708572840) (lf 105562781081664)) (node (node (lf 12953264273) (lf 792708309194244104) (lf 12953264273) (lf 12953264273)) (node (lf 1646789) (lf 792714906867990548) (lf 1646789) (lf 1646789)) (lf 8389599349) (lf 1080971123556745246)) (node (node (lf 130304812884109) (lf 891811144321777712) (lf 130304812884109) (lf 130304812884109)) (node (lf 1744981) (lf 999895882890199088) (lf 1744981) (lf 1744981)) (lf 70927023808577) (lf 1144021519816441908))) (node (node (node (lf 918828892453707914) (lf 1135039056821846128) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4362543129) (lf 8191237149027105013768) (lf 4362543129) (lf 4362543129)) (lf 59930162274341) (lf 3391829)) (node (node (lf 1270064576834289691) (lf 1080958478770372632) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 17114325167) (lf 999876091680899084) (lf 17114325167) (lf 17114325167)) (lf 139104396091621) (lf 136349106659448)) (node (node (lf 810742502202319010) (lf 1112479277309526028) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1794255) (lf 7674584209669826576410) (lf 1794255) (lf 1794255)) (lf 16443547829) (lf 1134999474403246120)) (node (node (lf 62125695688745) (lf 107764153057348) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104422856248672278) (lf 8707755023276515573828) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3416479) (lf 954868683447631936))) (node (node (node (lf 14161191059) (lf 963857191340261406) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 882782497342078988) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 134705543946405) (lf 3178861)) (node (node (lf 1286299) (lf 900818893063913524) (lf 1286299) (lf 1286299)) (node (lf 55531042054213) (lf 936845484885409806) (lf 55531042054213) (lf 55531042054213)) (lf 17114652879) (lf 1134990678310223896)) (node (node (lf 31339370061861) (lf 98418102239246) (lf 31339370061861) (lf 31339370061861)) (node (lf 1941709) (lf 7305757420083579682852) (lf 1941709) (lf 1941709)) (lf 2039993) (lf 125355869429860)) (node (node (lf 132504104607917) (lf 8707493781512778776584) (lf 132504104607917) (lf 132504104607917)) (lf 16711753881) (lf 3473689) (lf 1144021520621748288))))))
set_option maxRecDepth 524288 in
private def p20319 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x180435186b50dc61bfe42285c30fcd1b8e2ec85c10ff91ad6371813f0d691b8e3fa86e30d6a07f43c885c10ef51b8e02580790d6b1b9c2e086ce8d471804115836b06b6012c35a82d50fd61fd435186ff00f21b7c367857f07f2173417986e3056a109237fc6a30fd61ad411586ff0dbe07f43c446ff8a1e15fc25083f907ea0dac1b1800900021b0c37d8131088a02bc3ab46fb86d60d6c21246c386da0d8c28345ff8c2e1a1c2ff46a38fd61fd435a860104561bec35186c30d9e07f43bd46c3809601e436746a38afe1fd416a804d0b9a1a8c2c785850dfe203c3ef87d300722014518827d05de294a351c5cd0afe1fd416a856d0a1e0db41b1804b0b621eb428386a307421b0c0fa80788d470db41b1850f0a0e1a8c40281d51002094a402c04b05e601e437182b30d612006004800107ce2002351c245129a07640fa86a28f5b00041b1800d0ada0b542d88c270af615fc3fa835b0016125c2458491060e202c10a816310621eb44f089d713620c8c0c0877f0d8607f44e047ad842a143c1b6835b009614441d086c3100a1eb403c815103fa13b44da4831842a0d6c00683071286252449c894d06421dfc28b86c303fa24f2405c009000214ec12983e1100304a405746fb8fea15b4287883d080e1bec20484c3098a202c2e6855d077211541d0803910ce25342c2853a8feb000462747eb8d6a04fc16a856d04561b7c1fb87a90b62161436785cd0dc51f7e2e683a1101d1f6e4118835061e20023d4c36b06c604d422246ef8922094a35ac6ef0d691d5e2b682df0b6214e40ea82528ddf0004363c34918911ad611586b50b0a18542bd857f0ada1804287836d06d60d8c1ad800d00121d5c3638209041a1ea42d882430a0e122c25084970a760c1c1e383bd084a0fdc15e810b0b4e08b40d887f50bb21bbc3ef87eb0fb60bfc1d0803914b91fd61ad800d060e1bcc40b88310f5e200417f815118711ea63fa85af0d6a16142bd857f0ada143c1b683630016141c24584a1092e12444cd83c70a7608540b18c570bb21fac3d487db02a20e844d84c57842a1bcc41887af1002054401c893893370d6c006830708060f9c1298c570bb21bcc40b88311336200262bc35b001a0c1c37787df0fd61f6c4cdc2ff0072250a363c6c703de21263b985d90ef5201e19089488feb0dac1b1813307ee11123abc04b00f21b1e35f85d90d9d1ad635a85d90b9a1fe235ac7e70b9e210230ac7f50bb220f2300c22b0a1e178e1b1835b09f30d0c1d6422b8d8e076c27c836d06c61ad4290875710b6141c0b5857f0af6128424b87850c021fc412e85e3109218540a887b3042a08ac15c885f0ba220e230ac2c704ba05ac1b6835b009a012c0c186150bc21914173828b039213a414387cb051a09f43d9899b0455178e403875703b6002c0a781ad02c6060c10a8617045a178c04385ff018e1bdc01c80b88c0307f436d45e58bca18023cfca3b064228da35ac79f0d6a08043b34c55888204b2629c3cd0609314610b856d0b1e14ea3bfc77f02a21daa626c215045508be10a822e988704e421246c789f2310c28f86c698970fcc2124c418096002c0b181610572071a351c6c300721a8a369c1c50556058a363c04b00021b1c24e849b0dbe01e462380468d970d2402246c79882012c0008c4b18a20d8c1ad800d0002010435a86df0dae129c25983070da60c643618c4d061e1b2c1f886c705fe28340e78a42989b283c0e78a4498970d8c1ad800d0002311c36f84a709660fdc1fe83070632312a620c36306b6012c0068001006e01e436f86ad0d6a129c24d84b3060e1b4c36b83190d8600e435183f707fa1b2c363830f05fe2c3c0e78baa89f3012c6208c430a3213e427e851f189a00dc03c86ad18a61b7c35184b300721b0a629c04b006e01e436b86e706d60d8c1ad800d0002314c18c86df094e0fdc1fe830708861b0c36986cb0d8e1b3c21a830f05fe2f72629c04b006e01e425986de989b31346298c470dbd314e02580010dbe314603c8c4f8692011a626c04b0002129c2598c4d008e01e435686d30dae159c025807902da121433b85e90c26313c13186a2989f012c03c8185029e07143584c4d80020d8c18c835b001a0c1c1fb83fd188e312e02286c30da61b5c36586c705fe0c3c52d4c478096033403c4c438002310c6238c49819a011a623c36306b6012c36d8c45875a01e2621c04b06920d0c03c86da9883148436d81ef0f0930fe2e287f0987b132426d4c3b93f627dc19089f8987300e451b4c37818e042c0a44c35829605ea619c41501c90a1e10b858b050d30c610b82809253247c49485d5125530be08583d9084901660878058985b0b542d84c2b820e30a60258058984f0f9418b4c25809606f41c1805a984709241794c218702045402c46378d2618da18cc2f70631307e025837d00b53076435883d0b8a1fd260dc1af00b50ed602583b48c431a6430d45dd8bba188260cc0c30129187634d861c982f0194601cc030c39305620d836e98270e5c28f83b09823068402246498d321922607c4c909b1303634f863498171a642f84c09817e094a603c6990c0930163038c038d3617ca600c6830cce17ba1dac37700b50ece1d98353076905de2b7817704a52ffe16d858f0509067e1be8306831f067c0c78252890b114c2424bfd82a600522bac5630ae9) (ReplayFast.packedGroup 6 0x2c255849f08ae12dc25a82770096148428c851f059210841e38c51057e07140cd80790cd90b261b5835b0812109462382bd0d9e1afc2eb8788858700341b6800b045612ac24f8457096a09dc1b5835b042a0abc15d85df0b0a14ec1e3842484ef08ac13b821504d6156c116836b06b60f44147c10b084909de115836d06d60d8c1ad800d0016002414782e704ee153c25c84b5095e0eb41648573107214b416187848ae70d8c1ad83ad0ae60b0c29686fe8593153c2b584a3096a16142d382c9077a0f842d885e185be141a161c04b03f2070417982d5058515ce1ad836d09da169c3bd85850b821e42173c22b0bc2185413886370ae620f42e082e710d515ce11585e10c2a09c42b946378456178430a827110b615ce2b982d505e607e434846158c2a20e442d85d70fe1185630a86370ba61f9a348c5e10f121dec2e987848c6f17542eb88388c5b155c31645e1851e0dac1ad84250c6e08ac322828f0bc204e4336c6df0d9e175c35f464584e20b5410282f28c6f0a3c11585df0df604ec2f0c4b70811177e3b18c1c851f108414745738bbe174c2de8862862f14b43f38317108914b63718c3f10c50b0e025819b032a01e436786e70b821b6a147c559009a0a1c115836d06c60d6c006800b051e0b0c2c285a7078e0b2429684e30f1114b642d861504e20b9e16a82f304061b7a164c56d096a128c257845709da14ec12182450a0e07ac0ec42c384560dac1b18009058630741fc83fd07e2025422184b509460b9c16487e7062f170c41c42c384560dac1b1800d00021b0c16183f907fa0fc418b8443096a128c17382c90f8e1ebc38a86f30fb60a4c0448b4285cf0d8c000800d062e1f5c3de8721105a204c3818857052602241878b428593170437b88270f661c643e58089086a0a4c5a342c384e20dac1b1804d107a1f3c3db871d10d60a4c2e0885b040a0bcc1698741089210e40698b68851f08ac2ac82c300960a3c2c28599059221142dd8839040a071c3bd42c98096174c2de8863040a071c3c8428f8ab20b0c11585a705920a3c2e985bd10c608143d6428f908a16ec14742c9845609c41b6836306b60b5417981f10a3a07e4283849909d90b0e3b185850b4e19b43f385d5051f20e4271877a84571d6c2b9822b0ac6033c06386a30ec60b0c3a987e704ca175441c86370e5e0a3c296853d0a82150c38688170f5e04cc1f9822f0e72208c0a782c90146060c11b8c0d0c250a3e39782650ac601342bb86910d9e178409c81330c8a1c5439c82c905ce0a2c14782870f8d1cbe0ee84fd0f351c3616186ce8c6f05b427b8834858708ac35185d70d7e08ac2eb86a30ae61d6c3b182c307e60dac1ad8c4285871d3413285850ada158c1b583630fc61afc09c81330e1a1cbc2228437014616c416182db05be1f043cb821301a605ac09082370c6e183a3b1c80f0ec51a8e2b9813f0eb608ac3f586a30ff31b3c2de86e68fd715cc09d836b06b6312a3adc22b0eb615cc1b5835b0f5304ec214463385b61ea22f3c5e70c65088610882208cbf1a7432f47df842a0abc134855b04591f4e10081c48f1b158c3c646178d0e185a3d4c04d0513085c2c782888f1b1a342bb477384d20bca3b1c7fd0bae21123a3c6930d21177e41c85bb108915ce1b5835b0bbe1094085822b0ae6177c202835b06d6108c21287470ec604f43b985d30d62012c3f581c70b3e1ea43ef477386b60dac21284230e8e012c3bd87f90f1a167c0e347638096203c3b1877b108a1f9c33d85d50fa6051a3b1c04b0016175c33687730ab6155c2cf816303911d1e15a82bd0ec51a5e05b86038bca1a5a118c2150461177e11583d1079e1d1c08886030b4a177c0a181491016203e2de85bf0fcd202e11585730096202c3bd87e7108a175433d8839080e08040e284a91881202e11585730096174c2eb87730fe21ff4100867b038a310425484068bbf0a2c1158563055e0acc383876b0dd60224108825b0a86177a402c5850b4d1d1e02587470ef61fe43ad87e7084217540a487d3907208043e947f98096002c3d4878d0382071c0b187df09c221042e388388f1b07f4367477f8c2e1a1c34a474786d60d6c2e985c90b7a19b43d4878d01da10a43a3877f03fa1fae0ff86da8eff1e1410386b08e8f0134143800b0f5a16142d387df0e8e1bac3b787850ed6057c044829309be1dfc59547df8096002c0e084e702c51eb602588630fa61e423c6c7ad0f191ea610a8269045919b63d4866c8f1b012c3c684210e321c1c3e9c4e3038d1e36025800b0f1a217c0e081c709c2058a3d6c7ad08421e340ff885e8f5b1c640ff87068f53174c2de85d70ffa1dcc3f8858509c6169a316c4df0b4d177e110862d0bbe1a3c2bb47638ee6175c3bd460386d60d6c214875b0562180a3afc6350d1d1d6e33688410b961f9a336c5c90bae1fe2301c77b0b921e32227c603089e179c33646c380121ad61e8809a8d4715b435a467b85c201340558c548cef1a1c33d45fd816a17f431ac69d0c5918062c785b08bd317a431a82368bf71a7c33b45e3846e30342fd422b845618043ad86a30d86178c35646c38ad60fdc3a985d90b9a1d343af86b585aa16143d485b08bc7143c35185e30af60db41ad804b0fea01e43a985d90b9a1d343af81f503fa0bbc2c286c30b4e125c27646a38ec617043a946018456)) (q (ReplayFast.packedGroup 6 0x20060608800907b15b46164839809a30ca073c04d01cd038e02680e281d3013407440eb809a03aa18ec2f706390c5617b831481cb013407243bd85f20ef202ec04b00b9017e025805e80af012c02b430585ea0c12042c21b010908b610a822c86370bdc18d445785f6115a185c2f506150c2617a8308860f0bd4183405b8096016a1f6c57107d90f5e17a83d68de70bd4379419f85ea067a23fc4150eb50f5e1bc83d708fe0c2a41ac39b06dd18e6209863890630bdc19586f28eb70de43ad436b87320daa416c35306be1092413c46b08ee14ea411c2f5079a0c2a40bc2f11015204e03987d786921f5a405c02b1015083617581d70419203e035861a901700b412945ed8d3617b402845f1809601bc2f847fd8b26116426e405986f2012c03780588ff30e7420784448fd701ac3f3c01d14811f8e0118bc48e2b0de438a47db864a0e9a3ebc0cd034201223e7c2f506f2314a31cc4110a75068e0d18252846f08dc32386388c0f1a6c30347cb8a9e169a3e3c19b02cd1f0617a83790682314a3dec69b0bd91ede17c836e8f5f085c5ff47538fd21ffc2de87f68e3b103c212470384e20522302c58d0b6117ae3cd8428850b085c16c8284870b014c360434b8a760cf417d836e80c301841c7838706962c221a6c47b02c50d2e030838f071a0e1c5908b23070a049c579834b01da03cc0788a8315d60e04207866486970e1c1c7838d16420d2c0938af302360d341c0810f0e32164c26d867f0d3218143a9434b824e2bcc08d834b15050e16030838f070e0e3459083850bd61c0c07680f301ea2bcc38e8aea8bd701841c7838716460e3459083850bd61c0e39c8a828d13041c06381408bd70d343448b2486970d2c2f546898b2e1c0a299c6890a651a4e080807d01351846002816081b719ac30840618d26036c030859306e61ebc55e810f0e322f3c1c88b068f5f0dcc5838391179e1c64085801f16851a06340869b0cb11a4e06d8bcd07162c1a06dc0db06e6147c1c284f88c9f1a4c3274791803e00644fc474d8e8e19a2331c6930cc50a0e10b82828e33103c21446eb86de0cf626884cf0a75036e03080db0e320e2c0308597163d036e5f7859717e1018606d8061179a0cf43908abc8d0719fc26d433d802e008c00f8a5117862d0c17a833d06e21baa030c68300c21c8603883770e2b012c02c461b809617c61c0805880c30d3406d8bef09b619fc34c861b0be21a0c58c839117da012c1a687910e9a06a40308b7304f6046c07d841b01cd1a0e06d83850d061edc1a287148b5f16bc224434586e60d1238ac7150d36189c39087ae8f6f036c34180750e2a1a6c31387b70f5f079c0e787ae8f6f036c34180750e411ebe5408017141d1a0e568868301e603d40118b7316a62f6c20a87ad86f230ba3cdc58b05051e5e17d853a868b0d141d74791839e2c623c4c51f09f11dee0e781e68edf09c4179474d869a1d323b5c6210cfd1d4e1a580d88e430b943a98a6a8d070d345f7870315a1036e1a6838b0e422c7458384db0d06199c2f7867f0d3218141c583891636049c578875f1502012c06d80f115d2103c1c08c21185e01ac587801d141d036e1c583891636049c578811b0696036a3b1c0c3012d1d7e07980508eb70f342124753802e2b5a3a6c27d03511d0620784488e430e241c583850e422c6c39cc381021e103c2248425085216b4397c5590b4d1c9e17a837d08f60c1a390c34d0e32136c34186670bde0e2c5408b0700a203cc00f80ed15e22ba438ec04d00fa30ca38cc38b16391c56340834d09b629a400b8ad48e1b0d5c1a987078ae215b4221457d8afa14ea2f5c0510bd61a6430280db84fa036a381c4db1802014237fc21b0432005237dc59309b518a633386288def00241c1805e8de70de4375c3d906091b9e0b6848489f7199c341444b86fa017a223c44b06be111a27ac4fb09ea0dba300c56d05b618022d8c56d0b61023e10a808f04da08b2140c21705011b8e11f823b02591b7e248817a8d87146427446558caa0d42140c2d905011afe13a82d505e51ac62f986a38d361a0213fc21301a609fa34fc21304fd1a46206811f01b119b628f83ac8ccb0f4421245f58c9a1a2c2fa463b822210a231bc6650d32195a30ac69f0c7515e62b185788bfb0b740ec42a7854e0a1a296c009018e025a0f8c2d103e10c5e234853a84ef1d7c110424f8bfa08820f9c4a30a0507ae1278277062e0d8c115824f04ee1854251836d0a0e0b7c0b981d903d607cc42486da83e305cc0f881d884ef09dc159824f0f0a09dc159852d0f12174c3bd452d845609dc127835b06da0acc1b1804b0972128c1d6852d05d21ac403c81910bbf07642834573819a010a296c36309460db40f8850686d70f9422242e7819a050a164c3c70a750b0e0b981d8849f09dc2d1822b096a093c138826b0592177a127c22b096e12d4127856d0ae2177c203813f0ae5093e0008363045612dc24f8319095612d413b836b00160b0c17385df040a0acc0b2852d034a093c2b9813f026e1024203844907720fb22b9c7f90dbd14b6102849f03220db41b182e903b21432173c2c3001a0db4005822b0956127c22b84b704ee0dac1ad80010b0a148416482a305660ad40b286c3084a0f1c29d8245034a03340218137009a1bac3b5876f0e0e1c9c04480d313190b26115800d06da) (q (ReplayFast.packedGroup 6 0x30a218dc03306352dce0188b7299870df41824cc185c203aa5dcc1a3177132fe1c58b14997b04ac2d7420384061dba65dc3730f130e5c3c4477f83061dfc10f4cb98c2e088a65bc5170755266e1cd899a996b058c0e1477b8c521dea659c327074932c61ca83ae995f003c0b14cad871e0c42655c1a317e932a61c583a490b7105442d4ca7882a31aa652c3790615328e00e8a7699430e0402d4c9f822e027264ec3810232017a455c5150a222ea2452c8a5116e0a344554c9b842a086c35a4c99932208744d442c182220b02646c0911919325e08583d9013532561c580649927007400d89aa9923195c1d34c8f8cae0ea2603cc070d21029e0538014991b15841174069871e01a2645c38b074d32261c383a686bf0da41af8c878ade15b42814c5f990e2dba030c1e700c218a462f4c87969e2f245f38b1501e2019c642cc050d21313e04e8097042a313a641c80b008d320628a83a89073046c222442d80d6010a213c42706ae10b2070c58b01c10bc607f8838818b0314178814898ff0e0c61442d98006105408280e91072017c21482d90552190a2c4c16d030913ce253816089d713ac1ac84f28b0f161c2c4836e98fb0c841d24c6b870231aa142c543043d0386070828498f714543354c7987160e9c2fc806498ef132c2774c758b0a16c2639c52306ea0eb262ac11f081a31540314a41881e0e741b740cf819e00745208c6e98e306bc02f4a418be22902637c02313e931b62c9842298cf102c6334683884a10b420585930ca21a0a635c10f0849185e30b862e98d303fc20a842495d30da4212484982022122067c0cf15d10d4608787e2819f0d44067833f18c22e8a067c33f00322d02060c0cf0182094a633c59308510d466338ae881ab18743de84c906a2014406a81aa98cf005c19f8aba98cb15ac25e4ae9867e293a32ecae90cad17e62fc865c98c7194432b4c6180de30aa62fc65b074d1896605862498bb00bc0ce46eb85ee1baa62dc003008d31660ae809c98af132c2844c558bf21952629c4730385313e03d825298970f5404c4c4786fa2e92621c41906dd31061c78062987f0d240244c39881e04543324c338682272a5d2c33f174930be19f86f2981b0f5460646eb87361baa0d3c4c9034d11f6074847d01c930b60cd8162984f00bc17b83350aed068e01781a298430e040828c28983b10a421285590b0e14ea60dc3330339305e0db805a982b0f34606c32b060930261be8c01879a0cfc18241a3866e06720c8c19103452ffe136822c97df0bfc3f64bcd881e108a105c305060e11ac10546618ce219825e2c5550afe31325d2c3d50609184e00281628bd317a43098186892b142424a850c9703013420a883585ee20d25b9c03304a52da61cc83e513352afe03e876387a21d8a529c3e1077921ae265804d10d51a8621580e908fb0b643214041808211f43508383168a2afc529419d873606725a2c06b185112fe24784be96870e0c0de805e957f1a8423e83830082006c02f81bd170120d626588348fc70e0c03781b700b90c6e249831a88fb11f455f86a113961f8a23ec34908f9019e1c8811f00cd2cae04a8561012d2c8616882f2963b025404b8561189903be077869096370c4c0e684830a0d273628c84cb16351f6e265839b0a321f6a246c391139905360a6848d08ad272e1bf89ca963711d433c8b1986fe13a4584c59f0f6f166431c87b70a7511a61bf847108d218e421484250b320b22583c2d70c85083e26581b1041d273608f80628083043c5848b0700822f34017839b033a0cd458349cb88e60c1a020cabf160e03b435089cb139a2c6c5d28b190362010258dc68b0bdb17b42f94b1980422e02583c10f08f9208e1968306862f11c418b447d94a6005c55f43d3899614641bf84ec87930dec23e8822841f1474276420d89961464276420b87920f4c29d40418a3a01cc0c9820b041a083c0ea80410197032c6044573863e15ca579c47502c12bc6292847509d902a60d78056814b0294054801495d3302c03146a18d422afc4078a5315d200745e245eb824a17ac0744aeb9806069a574c6a1157e043c1c0805900be070c23d8a318702208a4dac55d0901266e247831490d70e7460a4867805e0052431c3e50629217e26483508d37073c60b869a8e730e7439c476b819a012222fc45f034e1dac26c47ad86fa30a233cc14d0f5914ce299867890b703e442446e781f21b9a05fc0bf0319215e1a08048909301f4072481785d6205a422c37907b20c2a3edc48f0a0d010640b80408f5b11b424584568f3713240d546e780fa025a350c9cb139a007c0118021168a2f145c0869d87b20de43d683d706161044209846f0a751a6e264858f839e06a216dc19b008d0a0e2c782db05051a66207839d089106762478318831b06340ce82528d17073c4204687981619ce0e780648bd7085c2f5466b870e1f6a2d7c39d0b5d191e2b386e68aef0e6461345638096306a242c5670909121e2b384868913159c24443df8ad20f7a10fc5630aed0846108821e844708441114643842e1e6a30cc6470c31188e32186228c13190c30445f98c8617e21a8c69b06a1182e335860a8ce31a1c33945338d3a14ca333c69d0ce118f634e863c8ca7199c350464d8d161932328c6990ca10d4632983508ca319441a84841871e0192225c04b0895) (ReplayFast.packedGroup 6 0x342610a821902bd341e0eb82529a0b020c29d4ced842a33b2681cd0317e20c8c5384d0386420c9c5354d0193c20c8c4a6477f84ca1dfa1d1c44d074511e62478c1b0736266c25f84c307c611e42bf833d1a01082617781ad041134060c68b7287d72dcc1f5831c99ff0dcc2144cfd8ada0d8262ec0c702160f4462e8cf699f701f466b44bf866612fa3b5c31f032701cc0c9876a88ab1314261845509010b261e782c899f3032416d409d87a2027261cc0ff187133de1e8842699eb031c08584270286274404e42798afe09e266bc0c707a2335a679c215013133c62ab848099df04442134ced84d2094a675c57f080d16be20785ae99d3031c673c1070129339627e85010979015e0838056844f089c04e4cdd8ae215b42234cdb83462b5266bc10b012d331660a83a6991b11345004c658ad6101a62ecc4d013930d608d885a8df717ec24243e187c214ea299c6fb18690ede1db853298ab19e429d4c358702045421548ff8cee1a523c6c5fb0f191b3e2d4850c8cff0adc0b142db86920b6a310c67f0c42069a349c2150432058a336c21d11fd02f605e807b012d065e25a85088313065c0c48252837306e402041018d2604041c0841501961b3c336445f8992117a08cc381081e04642124491892230d261cc41501cd307660e836e8b47304c21285a30c71304e2148427079e18e2608ca6b089a299a5ecc3870712299a328c389081a19421d7c525075d2f4e10d821701d12f4619083a697970c84644476382221d8a153c55b054e216c1164ba9864e0e9a5c0c01302bd2c362b78c64808701cc0214af187223152105c33f04150b661c082d8958b06c45784a5384b63372189c38f06250a1612d8284882f105c5294abf870230e252cc38119ad27461578cda939f0df418549cb84da323233cc4cf0cf106d60da83b49157301406f43b586fe0ed244dc37f1701083e1bf8475041d205e0818abe8ec7105421445e18b2610aa285c19b00910d1e08d80ea831b1784281414585d60512065c115017f0e0402f40438196010c05f8044819700b401580cb031a0122198c34706ed048e064876281530d04608406981522964662806900462b12036c1c1041901a603480a906922962034c50b17a62f2c0548a5900da2c341988123019a01241d981fb00d1142e5e5850b015229644e889cf161a22ac08d80cd028e01240218271102e202c5d482d1039e226a455c0a914b22f2c45587d7175122ae0ed838b0a16018c6058657074e22ac5ec8c251396304a5e5c0a900d62962285c50b008202a452c8b6b17960c8462e8bd08a1702a42858a58998b1f045e546878d0e195a036c06d198932c61d28c1590be1962054c0a9003a2f2a424c37f08491e5e1f2833313350f161a183c48d430be43cb466d8702045403e84150d42212219dc1bd09e102a619d804101520c9465840a9982a043c054433b982a0cec1be83970cd932c63908bd0982b005c5624b85882a03fc3ad47ad88e615da054c0a916191c861bc8c14815302a43908bd2815302a45d487ad17b20e0c5a18b45170a006c52c47ad839e22ac63c40a980de02a43d68c13970a00a45e54bd7870210a25b5c3cd19852c1e1c8806286ef147c1b9839707590dc61cb83710a3e0cec1d64069975203b41bb8bd101f62dac6588bd7039e01a2285c06d068e0ddc609450585522c1a1b0c50b06c214121f3c3e708892ffe2b0809117fd338e1e8822c85470a8c1434ce187fa02520c3c039030d337e2a3822099bb150c1084cdb84d231362ad8c4c93eb013402589ef04fa27d265fc5830d3d2776137822c87270e3c1c946cf857210aa2f6c68109b50ed62d284ee868b1b443678014824701b41da407582460e5c09189dd14c201d41a24069823e1a446028068824727745308521162a33745668123184e32fc5ef80ed0bda336a65fccdd159a277453080cd13ba29841a48021003e2e345a7819b0ec7316c3b1412397c632fc2878be719be195c0914cdf97c62c5465f85210d0e2ec2091c123075133764ee880f14c1336e3458bb099af046443149dd93ba334600b8acc96d3168c29d49dd96d22dbc07d8cd1162a14845d88be3071619cc4ee8b1519ae2f8a4eecbe316d22dbc07d804b13b627741928bdf19b60e0421484250ab20f1c3754cdb96d210545b74cd78716143c66acc0b19212da658a850f19aa2f2466b8b4f01e2147c5f1838b19b617cc60586070cae1a445f383a717c60c7c1928b6917bd336e58a851f17c60e2c2908673176133661c5867299af045466a8b1519a22f8c1c58cd700c6046c08f873917cd335e66a8bc90a422ec458a850f0bee18a40e781e705ca2faa66ac3810232218c2494625839e0796339862503c9334e0e781e499a30ddc0388c28999f0ddc0388c2a999b0d9c28648638372017a249c01b17190c66249831887330e644314ca1836601bc6504c6398c60e8a047c555011d048e2268bea8103020409180e49997084c1658236999305b4243c453090d14ae1c7852a998f148c1ba83b09637132c1bf8a410c0a0dba41cc475070606f410643939816192458d806480bb0e0c0df805c86630e4c1984577867e0f34184452b8c92302c188806307ba20e21e2c37307590f0e2c984d6875f11d4275433186ee0cc403683ae84670bdc2bb40b9878a14ac1e140b3817208cc0594cc586ee)))) (q (q (ReplayFast.packedGroup 6 0x20c45d94311931a2ae449b8b3f062210345b2810187a20402188c98d157224dc59f8ccf07aa196432585f3177a0c44526898d101e2ae2188c38d064a0c441d28437160e2c0a1eac937167e263455c838d07aa2ecc083899912550f5619f898d157224dc59f897907aa2eca495cc7f12552666035897a8cdb025c03f807b07da100a05ec3d1021602f468783ed0cd926364c6802317652656063809d075e30dc0a082af04d2263e16982f2931b1f0400b8a4c81df03bc602848c926f263400f8ab88897112c1be839d126d26360138c0917650e4e2958369072525e64bc897b803a29324bcc80f00462ae24b9c3cf179924de17a8c430415112e1ac844a9257217c5e0426b84d63132492c26f19c51dae0ab8bc489230de43b5441d87a233d20d9c18b0921043608681b281071074041491f804634422d7c12b0b5d0ebe0858cf6836306c41d7491d80762792030c39f00c118960c08624815301cc05448fd91fa2f2448e8c091585247648e801714ad247647e87c1179123f647e801d14ad23f64078023158519761c5865d1965067e21b816782ce23f40cf8023158123f63e08bc68e4f01ac06683490a150d061a08726833f203c0b3ca5511fa24ac48e8bd5033e295465d8079123e2f1c00d801917062d1c0de8166923f007452a491d961629544928bc7123e24745d3491f923e2b04495c06f033d249648f8c091581247e00b8a5488971344105419f94aa067c00e844a923b32ec0208563864e3472225c379178d067e225819f1582008c3d68bc6833f067c5d38c17089732ec0208bd5089629540cf8ba70ac62f1c65d8041123a0c943908bce923b067c5d38521019e22fa2b1c0231582158c0148b82833f29540cf801d178d067e52a819f11fb005c560419f983e076c19f819f0e4e314a47dc18d03b10dde281818d0c090cbe19783768dd70f3c37545f58bea32b247cc649195923de5b08baf023e2bf233fc67f02c1229e167820281f703ec5a24867837e32723b5c3d9051d0d1e20583468d0b049c17846178422185c0c246238c461a1448e85c312551a162e085d91249188e2ea85d30b76247a266c4cd08ad112e2888068835b184c0234167820e112a07cc2cf0b21017607c8023057e1dac02e40f98042008c07c81ad0046059a0d6c03b0a2226dc15f89de82cf00ec1c58c8b0cb203540b340f98076262c4be8511035a26042cb803b187a1a143118017003e24d43cd897904fa03e44bd41ad822206b215fc1950699059e1e182150436268c64b801f1319027608580c70139036630380d881f3085410d80c301f1017600b8942807700ec15f88a702ce258c1c18867128601ac5a28c2500ba30ac07d89ab138a264c67989a290cf324c23a88f682cf229c01d801f1326086c66b403b857e00ec011816706a2219a0b3c2150362065423a816691ef086410a81bd02c9225619988949163085410d8ce6912b123c261403b80760afc44a84750432085444a8165037a0074011892e912b00a400e89389127085410d8ce880bb043402e47c7803a009c49b476789960dfc520403b857e00ec3b3802912f900ee06482bf101e00ec3e3802310cf00a44ae47c7842a1f1a01dc2bf00761d9e10c821508ea30b2336c349080500ee4078245048608540e081d90ece013443388b10642224c4d489b91322326433688950eda00ea449c321112522c6122824303b2070410a89bf135e272445889948ecf091412181d9101e070447d897311260c840e78217042a23dc47c87671a5a219c4e448fb8382085c10a89b9133e326413e88fc9127073c44987690ece00ec47d4973804e263a458c1cf043a23da15fc8b112a60afc4078972857f229c01189da835b085c10a82ef035a0afa0d9c217042a06cc694471d821e0e0438e40e3842e086c07d80e29163229c00e89da914f091412387ad1162266445389531a5631f41be8c0d0069229e3d688b1114e2662458c7ad048a091c45889530e4200d463e8d2a91631eb4407801f12e50f0e07f83c281fb085c10d80fc914f030c62548a1803e01444c780ed1831208e45388a1051a22c21bdc37b104534b610e827d131934ae00b8972904711cc4114d2985de0afa07ec0fd01c533ce10b821519e519de33b862e9a4f14643f94d2584860762691c37b08e613a23e3c1bb08ea1f1a690c3211a39347e1a486c488bf073c22f4d1d8a2a346e0e78c789a330e2c3438c7a9987300c0d34c7d80960bd437f43d587aa330a0d7c1af18f9345e3e08982869b086410a834c9a13201c4a1832513a5201e19388069897085410d8c4a99e7087444fc27d113d219e10c821b05ee219a652c105078503261e880c919e500ee01d86fe97a71a8c61e48a39152228c14688b4878710545e9430986f20f345e683c306110f8e2af853a81070f8c0414c7d832a3422636c31f16d5020e0418c7c89af0de41eb8ca508b211bc26b863918d911ee23d85768ec70dfc3b143c388b20f0a68ac4590aed305e1c18c169a271db40a887809a23008400f8b2c880b15c420247638b4a1d8a5b4c59d16d1343e1e5807f012d042608485a519ed31f61e383bc97eb0e1c63e48f5984e2fd2147c40f051d0e561a1839518e503e607c809482470d2409148f38b4a0dfc27848f191e623d42e188f09a1b0b542844d0783aa341a679c21b19e5342e2b7856b0985) (q (ReplayFast.packedGroup 6 0x15543fb42cb8b36168435041218b0e1cba06dc2cb0d3e048406d8640866f00bc19b804684ff160c13f434d823e123420688aa8673321424640d981b217ca18cc03306310c2628d8508860f056425d42bf899614740da421b85aa18120d7c1611789061620c8442816f028405b40b1807202c2086c55513b902b62aa826f045d029e05680a681c7152c0a88cb90309017602e8077042a086c03b805d01c6007c4b1810d035e01bc15f821d13550afe03b805d0786268c10b8215113d086e04e8992835f06bc07140778436008c03b801d125d086e03b88930f8d01de40980e280bb1f0402e80e302b601da02ec0e3057e038c054805d04350afe4a680170151086e00b8021127101de03b8339076502a602c80a90e42259a054c30d048a091c0548c7d006a068410d40a9861a091412380a9102600d2054c2bf12ba02a400d892e81c70d3449e80e3003a26ea071c0e3048a091c1a68035127a31f418440e3869a24f41e089c101c60c9c18340e381c60d3449e8309802e2582071c3c1138200ec4bc83c1138225fc1c5834d074e195c1848c0b13861234031899f0236038a1a6c3df1352066c1a689bb0192009c4c843df87be00844b043df901e006c49e43c1872e0db60ad83c4868f05b430b432d89c616cc3fd426585ca079a10dc06b10ad06e622c8171981e1ac4339410d821a27120adc50f0a42146428f817104ca24740ad81b90612086c17e83471a3600a429c853512fa0e040878a590b4e1c6210dc50f0a42146428f891d02e209940ad81b9065a086c1a3c7971a11086e122824704350cb62908309048a091c196821b13050cb62878d1a86130914123893d003a26ec10dcc7d0f2e00d20dcc1b904360d1c1c4832d089a0c22196c98b065a255a1a3c98712a20e2c196c68717510c26196832709920c22196c98d12690c2601483ab0cb21a8c26d8597131a25f452c89808437085c10d831112fe24f44e1838b064e13242268af118c619741a3899e837330240dc43058716079210cc389089a0ea431b843e837326ec4c189df10fe27620adc1710a3e25344f385211382143c28c8265043208544c2815b060a01940f285f702fa060431489b103ce0b940dc815e860b147c4c2838f072227843cb89e284cb2474132896b002e2532132c26512ea25844ac892f071633646058657075211344b78c7b0f2e259a132c30504c90c1e39089ba860b005c49a829f871609b60e78cc30ce5099600b893c82e3146428f891d0a42143c0b8872703361a4c22c834d0346099413681cf12b2008c4c1426d84da25ac01189d684db09b44b3802313a509b61c3826d00462f44343895884db260c42086b1181d09964b08023137505c64078170834f2f4c32c41718346146428f891d0a42143c0b889c113c205e44c2417184ca24740b885ef0f7a13ec2ee8659034e008c68b41a78716322c1d4831f034e0c4422680230992270c18489ba834f073c0d34265923a25844b3895902f3073c661868a82e3085410d80211141056e0e789848297110417080ab0b6214dc1f640a3865a266c1ac84d1060a0c1c1dc8826810b052c042877f05560ab414f82af0516109c4e583f3027e04d461c8427078e056c2af821502e211b429d858110f6225c43880d304fe18fc3a380a311a2234c44782650a7e087a051c2cb0146223446388c904ca17242bc417786aa10a20bac5910d4105c62b684f082ab099410f414b8efe0ab415783fd084d028e05184370242183c30686630c7a0f7c297827e81231a5434786710cbe119429883c0810b1dfc156829f055e09b410a8427139602441e383fd07f60fcc09f813505d230e4042814b02aa05dc0ba825106da05c422b8c1282970a7c61c82e9055a0abc0a5817582f233b422384c482970aac308814b0dbe05d426044f199ba13162b58571098a269c4f484f10e221c4c06988750b9221e2389c8af0b9222a2388c8810b92221a278c877115a034c442435b86aa0d9c278417186b60d540b8436d86da0d9c0b8427f859609fa2bac5750e9a114200ac7110e260052465c35d19991dfe3bf80c70fbd22260208a4f064a2f0a43fc44d1319131626288cb111210d443f499980d2059c2268040919710dc21c88ca8eff04ec3bf48c580462a123f3c35506ca10923bfcbff084d13e60b5877e898b2354462843d11010c6e23a84c482f315b416a8cec82eb0b442b7817919d905c60ba8170819f033c3f38ba30e2a13e43f3831b174508ce207833304651f9e4cc87e690af033442b49af819a30fa4ccc7c11746203c0118aac87cb012c225436b819a00bc19a842c819f0f945d1836b155a2dac1b58aad0702033c1b5806b15591fae207810f0eb50f961b587eb15590dae1f287c106d50f961f287e706e22e8a1f2c04f00f10dae0118ba286371f043798379019d08ce1f2823306360daa27ccaad003e2cda1bac3750a4613e218dc12b063526560c68c74931b0e2c3438c8086370c6c5b980c119d50e966208cad086e0e924bdc15704d505c60b8801492f31444188493786a223f2495c35915d120c65be827d16b508ee124823b03490c464188311177e24dc55f8b3e9063263455c45f9988217e45fa428f87a20a3a1eac10b13290c4649b8b3f06222eec1ea810b106226540d1807890630c441978bba87ab0c445dd8937167e0f54407897a87ab) (ReplayFast.packedGroup 6 0x3ac0f784e304e22e8c5828b67039e1e5439580d30e16014c35b427186ba00441b280eb06ce0e1413884a30a0d09c617a82e516c209f43e885d50f9907be17a87690ee2105c5d181b7839e2c120ccc1c10bca1dd43c585d70ef9038601e804503de0a0c1848475033203840cd827906ce0d5413881b709d109c610b836706aa0bec006835d0c86093458440e186ce0d5400981bd00be0cec0b280e1054d07be0cc8475007a011413c801303de09c40de81650ab6032c116427183de066c23a836706aa1464276897b04e20d9c1aa819b06ba141c2528c45198d0d6e17289bb058726f4584427185ea01e436086dd0d6e1af435c81e1051a2e8a0f7c19b08ea0d9c1aa833b09d2148c0dbc4b500f207ba01ec04504f20d9c1b2835505ea0be417b852f04e200f41ad82c305e6093412182d5059e164418b84e90a4612dc25a81b7085a066c19d815700f2222437286bd052a1ae2216c355000e070411d8b45027610b22a1c36706aa0d7428c8507093213a2161c52f007a01141b3835506ba0ba428c84e909320b0c28344ab8ade15b41ed435b86ce0d5427784ab06b500f62978271008a09e42d182f3056a0abc15985190bca134c1b3835505ea0d742768475096212642a182cb048a326c4c985b1034a00f427a45438ada150a2f2c36706aa12d425784ec8b470d7416882d50a32315a297c52f0af2168c3b282790eb217043aa45b18076275a2d1c5a30a5e011416a82f305661d222d1c52f04f209d43ae85790eb2174c3aa457989c61d22297c2790a321d843ac85cd0ea914a62e585d1107d08f611e8c2287bf15b41cbc5850d4107be37286e10b961b020dbc80d102216cc40a40e381c61e620afc4af02bd06863ee880d0b962042022c3670a4a06d4292836706ba321c17a81db0a520174292836706aa0bec006835d0342011456481b7072d01160d0852506ce0d54562827905ea168c0db8abb0af213a402281ef03fa1b720f7c8610a621fcc5e283de808b0bd417b8ac706ce001c1ae852f0a6212b424b84af0a0e07bc02289f7064a1b12297c36706ba07b40fe8507092e14ba2d1c1db00ba0d9c1aa852509de0be427683170b0a0d741ed84970b3516860108b7c8343076c02e852506ce0d5456280210a7e13bc27482f5002e068451b453f86ce0d5429f459b86ce0d5417c84ed0a86161418b458d86ca0d542cd41a184f20d941aa80070342163429884ad008e166e1fe84228b1b068400381fd0d9514c6298886110ba172c3f945878b0e20fc42185c71075161e2c388610ba621a22c3c5cd0b9221722c1c80310221734404457986ba0d540ed805d05f60d9c0068b088ae714dc43285bf10b9157e3d885c50f7d150e3c987870b761e2a29fc2fb001a0d7458445378a6e170c2ea886c8a6f1ffc2dd87f68a6b00e438045318a621fec2e387f68a6317542e788688a5f1b842e386e48a53149427844fb86ca05da278c35d07890ec62ad8162872f0ec42764385870a1f0c3878397052625ec3d544c397de1f8220bc775051a1db2200c35500b60ac461443b198ee11c43db4279880213ec17b83b1098613c420b827900d6146e00e8a1689f70bdc1d88401098613c420b82791509105e681806b15ba0c8456b427989e2130c28d841709e2146c13c897712ea13ec18885291a3a2b82294c00d06ba273228dc4c3080201ac28d8529003a20e451f4529880201ac27d8279062214a468e8a768a530074261451b8052130a27dc4f1098610041d88add00d600745384279880201bc27884c300e609e227ac6ed0e1202243b644f18046130e1d882f509ea2b3c27884c30802001c03c801f19f22d4227ac4f109860c441d882f517ca0bdc5f0840100d62c5c53183251a3a20e45f544f185ea10045c784f1159e01ac00d8a6289e30bd4272c021171d130e17a840100e6298c0378017159d105e0148aaa84f3007450040c1818209e2200c3b1082e100430d8adc8803105c261861b1402100468f44c3803a105c17a861b159d10061d882f505ee10046818be1064a298a20bc417002e0bd40118a62882f347c200c0070ae50ec61aa8788872f1c3c3e182970ff50c26265839706110e8e211809308510d5e1c483a2849f0b2420b4235846a093c48585bb121109de2b58400849f17042e98912846b243448885bd120d00f61d8803d0985088e2c287ca81c71e942e587a2816309642a581510446038c31882350bca02c210dc2590112151c14e824e838b0ae44bd40f781ee32fa02ac27700aa086c15882b306ae1c6202ac20704ee0ac4159817700aa071467f8078838b01ac13b8207027e0b5415982ed0ada056c40582b105b610a427281c480ab012c02a84f4868f054401c834681ef190430580f687c3096466f427787c216142c68207027a09dc21444678d2e087a05ac2850c0602d21f0c519040e0b542d881370e72071a13bc05509ca071a05dc543011209dc142408581760212163c2c702d609742f443db8996146428143cb8812100c2bd83e086970f2c1ed834a86e70dcc332446388c614a423344eb8ae23192262c1bb09d5115e1e68cee888f146463b44419826168c1e38b68887f18e460e44138ae215bc18a43fb8eb610442098221904e15da046c08d0441044e089886287e709a4138816287bf0a6c3da43c18f1a12121d9c36706ca16443ff86a10b66))) (q (ReplayFast.packedGroup 6 0x16c2b5823d093609d4135c6bf04cf2c84465423d82b60d5417d86b3027a110202dc15b047a016c13c82fb05f21e2c3be85bd0b921e4c3c7856d16d1016e11e805b040e1aca02dc23d00b600f413c878b0a3e1acc09b813f00f21ca4376877d006e099c04f85bd0b92119c3c9878f0a7a201202dc35500b508f60ff803d038a09ac09b813f00aa1a640e181ff05f20bdc11e824b05a20fb4465849d080d08f611e836700260d7417981d9092a0fca135c1ff007a071430d81c6838b0ac41b282b302ed06de6898748807b146401e40f981f206dc42385b3108506de2de85c910dd03e6434886d0b6e20fa070c2f505ee2e1c5c48325146d01162bd86a0807b134c1b3835505ea0d7401e84e9036e12b40228c730b6101161b38355007a13a423881b701c215ac277804505f61a8407c82b1182503e613a836706ca1afc07c82f2836f00f40aec58704f100f60ae803d0341016e02f813d00b506863c38279032f1e2c2e9877c807b0d9c1aa815d09da00f40be81c501c20684022800704ea12b43c381df0ed21acc590813f008e06da0aec04501c20acc01e817d09ce2c341b3835505f600341ae819718ae05745904197807a05f42738b0d01c20acc022836706aa0bec006835d05aa0bcc0aec239161103860d080e1007a05f413c826b02ba065c28c87f30a62077c2738ce50f3105760ae826b03760a2c070803d09a609e417b856b0596056c27184e10a4612cc24d87fb0fda1f743f7816d08a60c242a284610f5619bc15282b7076617ec30a87c30e1e332413f830f0e62052c3f2430985ea0bdc12b854702a22e1c5c483250c2d0b2e2b5815d0342038401e80450fe6077c3cc83090596090c12281d886130384153426b81c21dd20aec0e102ba1dd20e2c01315e50576022826b038203840e287fb04f2057416fc7f7058717243f4415d86ce07141aa82c302ba13a424d80e1058605743f6803d029e134c231866f0bf6191c3f7415582aa1fda0e2c2c30342038401e84d304f2139c27187ed0fe6077c0e28799029e118c33785fb0c8e1fbc28087ff0b821fa2161c03d02fa06641358045038109ae0d080e1007a06f428c87f303be1e643608053038a1eac153836505ea0044273850508fa1fb43e181511061071613c836705f600341ae8215178a14c429b84e70ada2c620d0c36706aa068436182f5008a26f44dd853e83430bd402289bd137600f40be82790342137c273859b095a09ac3bb41a1838a0682153c7fb04f207be3f985cd0fd10716022803d02fa09aa0d0c1a1038a13843bb41c584f2160c0d0c279095a12a42c340e1807a05f4022827905c603840e281ef04d6068413885310b9e12b4408426b85ea0d7418f826b18e62eb2135c2f505ee2eac192826a84e3068429884ad1011068625484a7034109ae0f08a4283df03840f7423b8a6a20420f7c36706aa1b0a0f1c1e310de171442141e38ba216e442341c5807a078c07082790a3221842e8883a81f714a4075c8690bae210a070c04504f20bd407080eb042a156c0e281ef0d42161417180fa83df26f417289c6838b08541ae84ab059503ae01e817d008a066407581b702fa07820dbc2f5038a0b2c4de8945030226b2075c03d02fa0664022827905ea07bc07581b703c3001c36340eb808a09e41b3835505f60bd4006835d05ca0b0a070c56b06ce0d5417d800d06ba038410a8b0881c3153c2b5803d02fa0114269827905ea0044070819901d60ffc1a48343013216c416586a1036e1614172855f167208745bb41c59376250c0c089aa836f2e8c527818116f90666009847502c503ae26982f506ba0662070c4d305ea0d740f0403d808a09e407080eb038a06dc01e41e187f2066663985b1033106de2b5854f05ea0d740db84a303c207bc350858507b507be4dd82e5138907860b98d25059506de3aa85d90b8a1d6427e8764807b07140708279007a13f4071c0e30bae175441d40e390ba176441f403d836e071401e82790a6e14641b3835509da038c42e41b7838a03ac01e827909be15cc07580e109a60bd417c856d05be161463a81b7062d071601e8775007a1d3c075827906ba138c3f981c50a6e128c1ed41c5807a03ac3a781c50f56139c3f6854b01c2134c17a856d0a020b7c2c287ef18ea114c23086670d1e0a143fb854f0d4206de1ca85b081d700f413c81b701d6146429841b7807a09e40db874e81c300f413c80e10e9e07840dbc7610b9e06da0f0c279008a00f4070874f03de15ac3a582f50a9e08ec3ac85c303c21d944dd8396847703842bc41ef8e9e1d742ea81b78a321d620ccc56b0a7d065e3fb85370ffe0cb43f940e38b9616fc43784e310c9038601e827901c2065c3cc819901d6038a0ccc27903321e9c2b6836706ba0b2c0ad87a10a0e175425187a28333170c2df87a1096a1e8a0cbc0e1007a09e41b3835d0a8606dc0cb8198836f011417a856d059626ec0e78982833314dc69380fb8a6e03ec2df885d09c61e2a07dc86509c61e4a070c0e10a8503ae1b38355096a12bc27440e184f2011401e80e103320d540758643050e03ec11d40eb81c209e4022803d03320d5407581b700b604bc02f41b7808a09e41b3835505f60bd4006835d09c606dc1ad8384836f0bd45d181ef036e1e620f7c2f503de06dc3d041ef84f217640f0879c81d709ac1b282f50022) (q (ReplayFast.packedGroup 6 0x1614350853d093e20dc0b7849f106e09541e042118422211c2df883e8423175c2e2886c82c31d542eb875c8173014c01e8279017205840c1822303de12d43aa85c50ec907be01e81830446014c13c836706ba07cc0f741f590ca171441d41ef8eb217643aa4183822202120b0c0b90a9e021402d845900a600f413c82f502c214e44d585a7057a344a0b0c54f0ad60bec17a82f916d21a84111858b0abe05445be828d0f9217143ec40b980b6014c13c80b90f7609542a581610ec205440e2849b10aa05b422984650cea179c30c821105ca060a0b0c16100a502e602982790172056413c803d05ea01d42cb805b010a07bc3b6826b0d7107be17a815102222df20acc5d10b9e20ea05cc05304f217442e7883b00a609e42e884b50ea9016e029803d04f202e417d82f500b633c405ac8330bae213202dc2fb05f215ac05a88330bb21714425805b10a102e602982790172213c2e8883281730214021803d04f202d429880b902ab1e2c13586e0817309e401e8053016a02142e582730f1d014e01e836506aa0bec17a80b900a612042ab855d0845014e05c804304f20bec17c87ed02aa056c0f787fb0fd2014c3a7849f096a1fbc3fb85bd0ffe15b427e8b690f3207d40b787ab050a1bec346405380861fb40f787fb05ea05540ad80b9010a0bec17c8053057a095c5b48d131359014e021808503de1fec21087e10a921fa405c81f50f56054402981590fed014e17a80b9008607bc3fd80850fd207d43d5815116fa00f42a785a70b161f0c20b82f5039220c40298c2083eb010c01e82790ab62f142d387f70b0a16f43ff41ef808609e416f8043007a0bd40aa807504f2165c05c808503de12d43a741ef82220bd45be8bc502a21eaa0aac0b9010a010c01e827905ea1fcc0aa87fb0a6213545c681ef0e9e05443d581f50ee907be02181ef04f105563f485c10ba61ffc3fb8223057a1dd205cc0850026055405c82a105620aec15e8164854302140aa80b90516010c3f682570f56152c15082a50fed095e15b87748173010c13c80b90ff6095c16f42a18fda053c00987ab02c6294c24f862f0fde19c4229846484af02e4158815506ca0d5400984230aa6249415040b982aa0214021803d04f210843f487e101721fcc2e085d30ffe088c3fb415981220a1205cc0430fda15240a7803d04f202e43fb85bd0ffe02442c282850b4e156c3d540b98fda15240a78013096a126c0b187ef021a114c04384650cc202e20aac043007a09e40aa81590aae169c3f485850ffe17042de87f3094e1fda0acc043054e010c3fd8279094e0b7a0aac14f010a010c14582af057a0adc0ac87fb0f561d3c2a38257042218d434782b1054a0552158c043054d0abe021877483df12d40f742a58026129c25a867e854312d40b1427384f2010c298803d0dca09ae02987d283eb0adc5e240b585f60bd405a408f84f2023c25381c590c21764421408f8026023c0b18161908609e42ec84b510c1023e0a78279056e055c086808f0ec2021c380825d1086176443084b3093608ec42a80b30bfe162205ac55109010216021870f04f2021438f85d70e2d0216021870f09f600f413c82fb05f215ac38b85d90b8a1c6c391805b82b62da41114043808609e404280b502c2071402d883b10ca10842db886080b70214098836506ba02d40b084490276016c02182f5021604340e2883b0e7e1be440d87b510ca022c21c8b4c838b02d40b081c4816b010c042813d027604c413c8587021610843ef81f504d620fc3d886f50e7602d440c426b8ba61b820fac73f0df2217440d87b5016b027c12d808b0169058602d86bf03b6017401e822304ea0b541aa8085027604c41b280db01c30fc421140db8ada0d94009800706ba004422280af0eae094c0c786de810b010c1b3836506aa0d7400880db190e09ac10a808516561a84070858508510386021835d01c2016c135826905e6004406d8085163a06541b380130a0614240fa849703da0582135c03d0086036c02d8011012a026c135827307fa15642d3858503e908d62de885c83eb016c021827901c20a8417940db80b6010c01e827906ce0d941aa82f506ba004427d87df084a15642d385810b0a162c1e280e9046a04dc09f874101b614240e681f518be14442898bac81b720ec38d87b510ca1f3439f86f90526034c04f843901b508d61b284fb00b600f41aa84250ab2169c2c5804305ea16143ef861b046a1c6c3da87cd05262d0400f8aba846b016c021803d04f2071415081c704690a861ae83670a1207b411a41c580b60d7402183670a12038413c827505e607b43be85c10f25016e0e2805b027a1aca02dc05b00221ad402d82a104f20d941aa82fb05ea0be41528425032e0ff42b584f513262da2152c2a50541016e02182af055a085413c835505f6016c2b58c12854b09e43c785cd0ef90a8602181c50f0d09ae13c8011012a026c1fe8586847b004c2ab83b0835f0d5461481fd00bd03861b3835d05a2343202dc78f0f16171c3c3404585f60be45b4404380b609d424d804303fe0384022840104d5011602d804303fe126c13a856b02b60d9c1b2835d00aa143459082a10566164402240e1808600f402d81ff038e004c25384b50da5010e02d84b5094e12cc2b5815b002613cc11e81af054a149c17580430e921ddc68980e0854b) (ReplayFast.packedGroup 6 0x11e2057c23f07d5027e04986e481371b5436282ff0d91023e047881881270d941aa84290086026c04f82790fd217343f984a70fda00f4057809301b502be021809b015e1eaa06dc7e105fe12cc3ee40b1807202c2057c0430136027c13c87e90b9a1fcc25387ed0a8a014c3ff849b0fde0d941aa8423022203fc1fe83f90f5e1bc425a87dd0f8609643a78295068d026e04f805306ca0be41ae82f7015e092c12182d505a60b3c04d82e9108e1f643a284490aaa0fb43df882f052a067a057c0af013e09d4179836506aa18ea057c0af021e06ba057c0af013e0d9c1aa835d01b607b4283849709d2027c057836706ba036c0f68507092e004c0fc82ef04ea0d941aa81c902c615541d1822c81b700f40ed807705d6027c13a80530f2613ec09d813101c20fc406d40e186ca0d5421140af807a076c03b82eb013e09d42b5836506aa004c003801103ee081408b84fb0262126c0bd825301c202ba04fc279013e172402187e904f2027c2e48013000e004407c8587068a01543be409f80a6010c3fb886d05aa027c13480eb05e60ab427d40eb80861fdc13c80eb0b0d027e3dc80430fee027c14e814a813f010c3fb87b9013e04d437e83e10112052e38f813d0dc104d602187f7022f0d941aa87a8813f010c3fb805310da0b541b280110c56185404f86fd026a04ec3a180e50e3e09fc14487d0813f014c43682f7022e027c0508743029620a208bc0430fee1ee4370813d04361c7a029c2790b52014c07c40eb840e1b8204dc36706ca0934167817480a709e4029809b0b6a16dc41d409b90c2170442140538966129c029884f0b5200f41b2800706ba0bdc40882ff103e126c25a83fd07e2210c42a8761008e08ec4158443086a0c3c5334053894e09e42db8833096609e42db85a90aca0d94003835d05ee014c401881907fa0fc437a84b5104a110c24d8755008e028441b803904c60c3c0b68cc9128e299c33e85ab046d014e13c85b7007a0bfc401404384f20b8c02985a90085014e13c80fb04f2014c25380ea80a709e4075805310de126c42a884f007a0bec17c84b509661d8440882ff103e154c62887d502da159c162821307fa1c0412f803907e220ac05085e3016d024e2a9809280a709e402981e309fa03aa049c26f012608b4152822e80a7014c04d811682a3205442882ff1041026e13c85d105ee078c075879d0296209425a827901d61d5412e816b03ba126c25384b3106e20cc401809b061e0ff424386f50cfa18640c3411780a609e42e880eb0f3a1cec25a875503ba09e407581e305f60be424d84b3106e200c2b3809b07fa154c37a8c51013e00e43e48213058d03a63c082ff0ef102e639e82ff0e69026e01e827901d62064253808f85fe20ca02dc84b05fe206a029c0fb04f100f602980ed007a13ea021c1e30ffe1fec2db87e8807b026c0a8811700b615ac02980ed008600f413c836506aa0bec17a801305f200442a7808f01721a845b4858b01d203cc02f8c2902aa12d425382011969055605687ff0b821fca05cc15b015a02e2079c0f3003e2aec0788a9681e72d0459480f31515023e04d8151022e016c2b5805301da010c13c836506aa0bec17a82f9084a1fa43d883fd015a0a6437a815b0112023a04dc15100b6014c0768011013505460a8805b0aaa08542b5805301da0d941aa82fb05f22da449284248137338404d411782a2016c02980ed007a09e41b2835505ea153c1ef821502b6276c64d805d1326109428983fd022d054602980ed09f5045e3da80890df103ae0ac81c4810b08443a9405b808609e402d80850fee0b0c3fd408584f203ec02dc05b010902462b6858502b61a8202dc09104f200f402180530172016c3ff85bd0fd102e617a815b13b61fcc289805c80b716142b680ed06ca0d5402d409184f20bec2eb85d50122084441d856d0b0a056c164409180a603b43f3408580a6010c13c80850fed023e5b48b40810b03b41b28355042220fc2b6858502a2056c02dc6a10ab21092029c03d04f20d9417d801305f20214029805b011e02e407d8421042215b42c28091107e05440ad8b690d4218b411e8165032a03aa048c279010a014c02d808f01f608442c2856d0842053c17d82f904c2175c2ea883b1032056c2a08b690c5a02d4048821e81d731ac0e340b9807a09e4047808500a6055407d408f8026016c05c808f0306021425380eb02c5023e0c18053007a09e40478223015b07d42ec85c3108d023e05c805b029e014c042804304f2004c08b80ad02c6023c24b85cf0b1a214c3da86f90eb209c40b682550536151c01c8616822f060c1b283550746043205cc183010a02e4075c10b021902e613c84b500a605f40f7805b010a02b40ac808e815b004c0af816480b7021402d80b9178a045c05640b980b6014c042803d04f202e42e580eb02ab09e415d81608173016c0298085007a09e40aa80b902c3156c402821082ab0adc3c540b984f200f4021853102aa021202dc0b900b609e407d805280b702e4029827900b6038a0a8c5d90bae217202dc27900a602e404282110ada108402d803d05f60be40ad8b6904ae175c3dc826b02a205843c581fb021e072a135c21106aa0bd45be828d0fa231a43d7425782b609e4108856d0b0a1a8429e84fd0f6220fc3ce82570eaa05440ee84f884af13f43ce815b0ada))))) (q (q (q (ReplayFast.packedGroup 6 0xe40ed8077161100e6003808d06ce0d5401c803f096212dc27680550ada14fa02ac4d30472091401d894d034a06f400b896a8073015426981610ada161405d8199005200e202ac00700aa0ffc28c808d04f204fc04f405589a615b42c280bb0022026402a80fd09ce00ec4cb87790eda022c37640558ada134c1b3835505f600341ae805500762c2202ac56d0b0a02ec02a81b709c6004404c836705f600341ae8b190b4a08e41218077132e09e402082f3043a0b943d540558ada161405d819909a60d9c1aa82fb001a0d7401c8b08808f0d240034039807626c2003c13100a6153c2b580930d42162c17b8015000e016c681808d008e045c01c80ad026e02d41f887e68073005417b81171a06016c029808d096a129c24d8039026e02d41f880b902a210e404740398072050c1fb80b48073023409980ab00aa1bd441287c9106e1d54423803904c615a405080b704260b340b685e280ab0bdc2268095026a1714382882f10b200e40ac404780a60054046836506ba061422483f1026e02b42538054800f014c00380cd008e12d41b3835d03e5024e029801505ee024c066815b06ce001c1ae81f3008d04c602980430a9e00541b3835d05ee0f7c121824502b601dc04981db03c2128c2ef405b80a6010c2a78015011a001c17b813d027209e402d84af094e011c056809307bd016e13c808d025e04e409e80530086153c00a8365000e0d7417b805b008e024c1ef8449022e02d41f88055811e0154261405b84f2014c2a7801506ca0d7425a80ad07be090c63a844507e2016a021c04306ca023409e817680b7023c26185d900b5045e08b8321064e299a08bc15f17d901562e2815080a70154071808d027e13ac203805300aa09e407d809b82f621b404d886481f702341b282fb05f20d7417b815b040e2da409b844907da08fc12582f281c7021413c40b5816a211c08b8744816b02d439d84350e6d02d621c843d1049014e02a80528127201c680405580aa057407d80b5012502ee17d82f902a9024e049805506ce0d541ae885d02ca1fdc0b082d5047201dc13c81db0a260bcc1d682b309da247205ac09300aa005405a816100b609e42e9808e816b01dc0ed82430472024c02a836706aa0d7413c809f05e60acc27683ad123a144c3c3409380aa15b404680930b0a03f40988239048601dc0ed80e3016a1ed412d80fb0fe60bcc09f82b505161be405d871a81f7015417180e9813e09e205ac09301fa015405a40e3812603f402a885d016b09e403b851306aa0d741d6891d09ce065a049c15d00ab02d4071815b01fa023402a80930f1d038e05a8093011a01543c7808d016a01540ad801502c203a205ac15b016a03f402140b5816a00540ad87ed05fe038c3f040b582b6005413c80fb07be05842ab80b505fe20642eb881c81fb155c1ef40e382c2010a069c15b02950056069815b002a03f4071814b82ea010a071c0150fba200c071880c81fb1f7440188150b8a09e2069c0150fba200c0a58808802b200c04683550026001c1ae8011030605bc0b582d5027e09e40cf83ad1012061c10b823900ee1f141798517026e04f407e89a50e66034c00a419f82b60f7c2ac854f081105ae0b78183100620540b582790b7a203413a849b04ce0acc3bb416b902a200c0b5880882df05bc046418787be09e42a785d31019060e049881082df07f43bb4165903a203417f884c82b30c3c5324155842a156c29d414d8ad610120a5c5d904f1038e2eb827881231fb42e28850811b09e404680910d82052c368409f81c61fa43fb85d30fe5024604f854f01221b42056c155015a1fa2048c08d0d82027c2ec85c50dba0244374414b8bae1b8209ac7e5086a1ffa04ac14d0ec9023609a809f02b202541aa8c2906ce0bec009800d000e0d740088345011a09341218b09038e1aca046c135013e02343648559012a09e4179823904ea0f7c37085bd0dd104d60a5809e812b076c04f803d00ee05942ac83df0dd21b441ae816f040a07fc0ed803d00ee027c0b2855907be09e40ac82fb00260be400885bd0dc215ac25383fd07e213cc29d818513a206dc04a86a5026a1ae43538089166105ee0bd85c10b7620fa0bdc235107505be0bd827902de1b420bdc1db007a01dc04f81650ab20f7c37441758a9e0f7a0b7c5c10db905ae2e0827882cb023436441618ab20f7a0afc32314d9056604f808d08421b2204dc5bb0ba6211a046c08d013e0bec00982f9000e004413c809b0ada161416a834502be1b740ac85d30a76153c370415f813e16142b682fb05f2056c27b853b0db2155c2a7855b0daa1b8435c864711fe0a120acc03d013e08e403b81db05e6052e15986b281370efc37486d1007a09e42de85c10dc21b7425384b3013504d60a58134811b1abc04f815902b6127c25a86e102be02341ef415f83e2232a0acc6af077e0d9c1ae803d03e2141c24c84a50135023604f855b0aae127c32284fd05160ad415987830eda1da4384878104b605bc0468677090905360a684390e490536217843501561d4209dc3230275052e217843501561b3209dc321148d04d621c86aa82630bec17c821507c502ae17c82f701560fb2021c04301261fea029c09300a621ba08bc437105d02be12380ae811b153404640f98ac22492075c46d029903861cd83188127164c04940db9a16) (ReplayFast.packedGroup 6 0x1646388165022a05740b68b4c82bb043c1c0804b02b905b60148b30822b134c1c3801d081a123408a85f282cb28740148a1881f3019c01e80f9101e019c01e801d1435057638e839d014f029c38c41459812019c0a2815d019e203c0338867149600745d8415d994224da0a2c15d02ca03c4145810f02d601bc13e814482d7019c00c880f14110596078828b021e203c033804b04fa0594037814590e60a040a28c3082cb059400c8a4a82cb03c419c8019013629220aec15d007a019c572835115d9057601e806702ba187c2ee864d0bee32b4620848d07ba046c3fc816282bb09f41c0804b02ba06ac263809302c72cec1a88b5682bb09f41a64113807a044a033cc09007a05740338019003a2ca2033c15d00ce203c68e8a0482bb019c28a803d02ba006400e807115cd05761c38067021e203c1c0803d0a2a0e9c32c86a30cae132461e86510b261c64511802714bd032e0138025146d019e604810f0702012c0ae8a59168623f40658b150d16300c03340cb804e032a0aec15d0196203c0b0c027092629820aec0cb101e012c0ae802502bf281c00e8af482bb026c012868b004e302c5c5865702aa2e3a065c10f101e00f40658b43144a044e00e8b4e8197203c01e8113101e00f406580e3944a006c59940cb901e00f4025809b0d16302c32b80e301962fd4226801d144d053e00d8a0c822b217c5a7411395c6006c50140e3965a006c50e40cb9446006c598403d861a00f418f811507020a3c1e880c70cd900f6080803c80a71324578403d80a617c401e80e3070202dc0898061819e132403040b781960e0404e83af0572056201ec0e300a600f404385f1003a02da07ec9a1133a0212071c053101e17c450480e300a600f4525893f12760e040148a35022601f604280ce80a7040407e80530a2a31ec32c86a302b9014e01d805301fa01f401e8b1513121a740a740539a3a01f401e83810096057c08988fd0d1617cc30e8067018e014a033c1cf16de09f4033858f17ce131c049415f81fa01f401e801b0d162e3460584910cae2e740aa8ba082bb0e1c264885f08160f4429940fd870e00f403e80fd101e281450a8a0d0a2a12441d380fb142503f668e807d039e00f4065880f14c228cc2488a7300ce23f404e82b9075d01f600e880f005200f408a838102ba044c07e841500fa17ac42d40fd8702045401e838701fa285428a8bcb0cb21a8c42f8c67187903f601e8381005205740898d1d039e00ec47e8a3300ce03f4539415d947a3474503403d822a2d0c433803d07020566147841d0dc631720aac51706ad05461138c4e829f006c57d413b873a04ea0a5c321064a283209ac135159901860308310827f145c5f5413b88321344048413986f2300209ac511159d04860908aa882672a5442d8a888263087448b41218f5a2a82081c179148503f61ce840f0e0e0e04025809309a204541a5892a81f7103460a40f998122ce2074c24104a2069458640e39812290a06ec59f12e5034e0bc8aae8177144450040b98a22298a05bcb3d188e2ec205ac39d06be1c1a058c48b099902b628b8a008157145c5314007800e10fa053c0070241029600380a48143001c053409f800e21aa04dc0070ecd02660038b1a812b001c37f4093800e2902048c00706dd023e0038bfc811b06ec265847511e5022e0e78066810b25e419084c9070e2f2c63c86590cae0744351885f0c92136426d8313195a116c22e84850b2a0eda033c27d081a047c455806680ef06a41a780dc80e30e1c66a868a80d726541ed40618a22165c2f6866a80bf15bc67e405b81e20ce202ac2d518e9014e06583d9022a3164422404786fa00645d28b3a808704ec5da8327148900fe15c8c9e807b040c20a807d08fa2f5a01cc4151091005624d850c80270c9461d4011870e14ac648400d8ae209da003c03d0086001c006834300a500360068007011a0d9417d801305f20d742b5854f002a09d401c803f02b6081c25a84a716d203ec09e82f30022110c1b982d300e204fc0e38163016a13d40238b30807f13c4003403986ba0db41ef4015800e0d7400a80d30789005613c80ad002a15ac01f4015801a09e41118007015a0d0c253801500720c0404840118022011666b810c8073001c006822304f20d0c00a80ad094e12d43aa808f10660ff407c84210dea1ec438b808901610036003835d06e9001e003800d008a00e413c4045808a04f40464047829e01544e881b6808b001c046804700d60d5402f806f001a0c7c1b3836506ba1f9c1fc83ef088609e4022809b0422021405a850f093a138c159850d039a016c00e8a6c80b70bdc0308c791601011e3f38047001a001c04683f900b609e404d820700f1016e00680e2808b09e40468137007302b42598084801b00e4003808d001a01142a783df00ee32740ed834900f1011613c8039008a016a006c039008a003411181a080b7065c3c3405585f60bd46784045807215b42c280bb000e02341b2835502b612dc2548161170206dc0228283084a04f402a84170ee10156011810f153d00e6006856d0b0a02ec003808d002600e425b84a90402058c0e180458ada00fe0ad804480730034003803904460af41fc87e68073001c1a4800d00721614046807901d204dc41e82b30e7100e613c808d03fa027a006c56d06ce0d5417d800d06ba)) (q (ReplayFast.packedGroup 6 0x44c09089fd13d60e7420780bb0021004e18f87cf0326004a084c1091952195c6058649188210ec6564113826604c4089812101fa00f41c389f710be042465485f90cae10ec47c4109886610c40844133902601c2090c121003a01c401e8133102627fa090c03d00b204cc090407d81e201f2099c07101e7083c02c4071807a044c0568071155e0c840798133156a0e742078979002104ce01e807101e6044c55780ad12f200f45e5865718163104246811b004e04ca079c071007a2adc0898aaf01ae00744f940d7808a0162038c0ad00e2348403880ad1a32044c01e80ad00e2258c4b2805913ee03340a2831f0a1619e40cd82db0fea316c0168cd7159e052c565839d081e16bc3428c83152e15fc20483cf078e0b2419e85ad02761d0420f811b026e164462080c104f617cc112860701e6035a0a5c03d070e1134640865718163104246811b05e22a5a0a2c0ad1a3a01c6089803d00e22b340a2801d13fd051601e807102262b3402c80cd0692066c62d8cd7004e2a42038c071003a01c4192837f099602b40898059007a1a2c605865708ea146456784e9196e07ac226809b159501c60a2832100b202b401e804500e105160898059007a01144fb40ad815a04c6089803d14fe04c44f540ad822600f40a24045819a0dfc23a819b041a14641a4831b0376316c02281ac80e302b40384145803a29fa09cc3cd09ad04c602c819b007a03341a48c5b19ae009c53c4013873e0c34009412188f62b32089c47b00b104262fa8c4081fb0e1c2f9864b0cb20e9206ccb611672205c521407d81b2310202cc0fd003a04e401e810900b2044c07e832500fa14840988aab0cae0484288866a8273042402c803d14f5044e089803d02120164553803d00b2042403e81db00ba29ec550895f0aee2e1423b846b00ce2a4a098c39d072503e629281db00ba132c069837f01fe105407c8c688227007407e4109803603f602c807d007a03f440989f081fb00a402c807d007a03f419f881313ed03f603e8059007a204c4fb86f3004a27b202cc0230272008403e801700b101f603e810901fa00f40148a9c821301f401e80fd0212044c098801d13e104c601e809f004e2a1a089c10901fa01f401e8a7b064200f468e8aa8821300a403e40fd804601f204fc81706fe04240ac407d8272027c03e802115e9027e03e803d027229fa03ec07d0f82027c07e803b0262044c4de8baf1762026c188822b0b5e20040c84113826200ec1a487c1007a0334275811309961464069802117162e3c04d851703821e12098c1310f82032a098c03b06921f0401e80cd09d6044c265851901a6139428b844d0382241a089c0211719040e16483ca81fb027c03e87c1008e032e0108b76813f01f43e0803d12c62abc4b280cd013e2b342658519159e145c0698abb05ca032c2268acb013616bc3fa86db04061fc2065c8e1119e032c48d40d386fe1694088846909d1032e1bf896512c604dc09e841d08d223b454584e901121f7c48b409f807a1f04069407d80fa008409c8017146d01f601e81391542006c4fb40678c721d6c076833880cb072c44c4047870e09b201ec5f1008e0c8401e8065064a203c521406598da011a01ec80f007901863588c3c807b011c1908325070200f4025839f061a31b44a28d09143a0184265809b0a3220e452f8a630f3e043c28b844d08d2083427481bf0b3e2224118813080c3011c636814b008e0c841928c6d02062982023c07d00c2011c01e8ae5004e2bf2023c80f00ca01f40308047020a2d0c1c08415070e10a42c98067162a007450a40678a2a069c1d34065901e01f4030806702bd0186023810500c2105403e8381013e032c269803d070e019407e814502c503f60828415062232941c0844d17ea26f4212876301f310a42348559078e03e2073c44d175d019632b8c0b0c92018c03283130236073424180e70c0214641b040f98b3211f429d80e3801e02c2065c061101e01f407c8517007a011c0828b4301c6006406540f9808e04145a1880f0702027c07c868b1816195c5e580fc81f3011c0828b43101e1a2c605865717960eac22680f881fb297c00d8b8a81f3298c00d8b8e81c72cd400d8a26810b1dec2fb4061901e01f40308085029e01f40718061010a03f452c815d003a1a2c5f38c0b0cae05545f54085807a044c512406181c6296403e8d1d019e018449f893b010a290a071c07d007a03e40b080e2829f009c5d840fd804e298207cc0fd12f203e20a2c027175d03f628a80f9808e041420a8387074e195c6058063023602fc073838108520aa40e1407d808e041423f40678052053a02cc813146d011e033804700b217c457740598be2019c07c807d00b2018652c806081f317c402380671456011c033807d00b22964067834101fa2d8202cc0f900b20514023801b003a2d6a0a2c0f9008e203c02c8a29005228b207cc04700ce2d640338047005230245b0407d8be2011c033807d16c6043c5a1801b16b101f60338047101e043c51587e31465011e2f880f902d60514033807d02ca05b43f5804682db1234605865712f219aa0b2c07d00ce01740a2880f1282012c2648af10896292208ac4cf088101f607c8019101e019c0a28a43127624fc0148a3514b201f207cc0f900ce00f42f88ae481f3043c407814509a60e0401e80f91942) (q (ReplayFast.packedGroup 6 0x23400040f7841e0002079c0cd05921022074c60105ae0d8201dc03b13c1039e3088c488187043413780c31905038e5da844d176d03761dd80a081af2b4c2268ad0814302841f6406b81ae1e5c28c839b0996123c03540d78a32132c000847503620e6c2478047031612fa01ec59f0b3200f206ac8b511a2175446740d3805e0cd462440c18bb2174c45c40bb916a233c2e188d48173174c2e088dc813f027c05c85d50b86237205cc8d90b7e236a058c8eb11d216cc47340af8282263c0a440ab81ce0c4204fc8b7117216ec45d408b85c20b74284406d8c4624a449385bf1235000604f8001007201b4532801b17210006000804b0072132c04d809f0a3203540558b9315ee2dfc1a88b79015e022c5ae40af815600e404f800100da28e41a880af003a2e1a055c4cb0002146406a809f0096026c0368039003629445338a0f06a22914055808b145d02ae036809f0072000400d8351148a132c28c80d50096026c082841514a2040450f80ab182229ac10e8517122d02be26580010a320354269803b00da11cc69180e90099027e000804b01360e0c41a839b099614642478376813317441488068810b0b9402c403385c231d2000c039000200cc56880230f5a2f6a019c5190736132c247818d0fb600cc042800112d614641cd84cb091e06346438030810b00040368084806707640198c1a810b0dec011801714b9000603680390002027c55180171471000603680390036000401089f88003006c269803b00da00e4265839b1136008449889ef0fb61464247818d0a0627ac04c863300020c7433d808513e601e402386d70d521aec0b4817309120474356867d02fe332a042c39b0996123c28c8503031a0264000831d0cf6002c319889b13de0afc04289f513fa047c396409f891e0e6c1ed85190996063404c8001183502161cd84cb0a3a321c3ed848f03ae0f6c057831d0b5a063c68383e9062e12f4058857c8063306c0188b73031e15fc44a406d901e01b203ecb0f17562f0c5b6808b17b901b60d1806d00722b4404f801f16a501b601c8813186601b4011806d00422e1a036c4d3007614641bf84cb12d22a045518ab100da034c0ac8a9915ae2af45468517043a03c403e8ad30136037411887b280fb0e2c2268c07191d013628c84cb01fe105402680e308f901361bf80ff082a02142744039809a0d4401c404d809a083c01c404d8072132c28e81b5009a01f4008896d01f200e203ec04d170a008c008807b80422e2203bc021003e2cba026c37f02b21eb4008891f154a0094547403980fa20e403b8039009a026a03bc01100f600e454d807706fe0a3a03bc07b00222acc03e8a8f06fe2a0c34581cf0be6181c30e80770176010203bc0f104fa01da01cc07b002201f456c803912d625b408583d10a5a20b44e6403980f600444b58ab312da01f42658a8f06fe2a0c05c8a9b082a03fc01c84290ab20f1c2cc8c5481730e34008840d023e123419c85f301e2181c02080df0b4a06ec13d83b50582143c171805881570dfc11885610b3e10aa03ec07d00222be403e80ab0022006c50840ab80fa01ec4078011150501f6008807d00f62acc5bd880f0036291a03ec07d017202ac6528105082a0dfc0088c6b0ec610a42cc847d001e1bdc27380b1059226cc00d894e815701f403d8011015502e603e807b0022203c055c96d12d601b628c837f099603fc069846900d901f603d80ab00fa1eb428c84cb002202e4536801b173102e605c80c101ab06fc1da40c1802201040608a5d00362e22060c08b002200a45af40b980222a9400d89fa81571eb41bf80110996024c0258aa500522b2203ec4cb00f614641a48011019a203c04f84eb15b225ac54d8a8f01a6103408f807d008102162cf85991a0a11f203dc07b008a01ec3e0809f123d01fe086861280f7008c00880170f5a297202cc0850ce5011e47d85068023016423d8047002e0042023c071008e03cc53080b9008e01c402c80d7002203cc53080ab149e132406a81d3022625144a18387061a322418f80c10be6310408d807b003e287203dccd707a2031c03f807b0806040c1f640c18f7a030402840ab80e2011c0798a610156035c02c84c901aa07340ca8521041103ce07980ab808e01c452180f70156293a089c0d700e2011c00886590cae1ef4605801f0ebe310450e8c35145902ae02380710156035c0238071039e21042fb862903ce0b9453140f7808e01c452180d700b20e1c046826d14c1035e02380711419011e409804681ab2bac42040c1803e187435180d5187a1e6c14b80f6808f01640cd80470216048a023c7c1002201c406b8113008e0302089c0710022007c5734109819a03f405641038cf21a642d6810281fb0444174814281af007c59c40c18f8201c406b801100b2066c1a480cd18b6335c00f8b4e817716940dd8446815b066c1a480cd05b6320c01682ed044a0302038c023002100f6127853a802716942624011802204842698059007a004c335847b003a04d2009c121099202b40098011064a01c40ed805d00b200f432c86570d46302c3248c41195a046c1ee87f912e22b7c288801d02722b2a009c011064a04841c3801300220c94090807103b6017402c803d12b62a14264851106ae007432c8a7f0d4604e2009c0fd0212217a008c071102600f402c80710026) (ReplayFast.packedGroup 6 0xb61a480b88017002423a819b0a1e0d2407381bb00b20b94020400980021f044078009001600b40088bb8805b002c016800900d6144457e8aaf006e0e2c0088bab184e2ebc05583a90cae302c00f848d01b100b6004800b0057008c00881a31561002e005800900d6145c015801117be309c0698be702fa0e242268b150752196c3148cd28057002c00480110046336a005c009001600ac0d18011161d00ae0d1838b0022026a005c1a306920334011800b001201ac28b803305b6066c016802b1a1600444b380bb015a042409582dd05c2035c48a804d11e100ce011800900d6145c0088a8108be2a8a005c0090092002c0088046801700240088049019a002c5e1802f05b61682005c0cd00120044024800b05b602540018cd7003e2d22005c06b0b2e0b9400480110092145c0e580650016241409e8033102e011447240498012008c024806b14fa165c172851700222a0401e803300150126066806b0a2e00440248abd005e309c16d89990396241a024c06b05ca0e2c28b80588017072c032890f120a2744151813d001500264078009175a00fe0118ab28013203c004803f150500ce19a80cd09d60f0c019403f8012008c588400983460022019c335019a03fc01980af0e060122019c41501fe020419a809f024a04dc482807d039500260608009007e02f40198ad100d601842c98ac912da25ac043812b015a00a45524087869233bc1e781110e320d4c20780cd01fa0f9c222810903220fc422a406182222a3c28980cd0112050c08d8061188100fe004801f01b500ce019806a801301ac28980bd085e033401b8087001200fc46f8907089e02ca004c06b0a26010417280c9051e0ebc04e83530e1a156c2d38585030a1d040958773001224143b583f5018500ce02085970065022606e82b30fbe237c472808912010376471890f11de02241558918817b02f406e801f004e2b2206eca8f01b7008c5a540d582f22f6a019c513006502f606680bc81832b6c0118be280d7000403540bf961e0e2c04d406b80d60c4205dc2ed05d2094a035c0bb002201ac47a80bb00d60044613829f163d02ee000806b184e0c445fc8bf102f22c9205cc0cd0836049c0728cbd05ce1dbc62d406b800200ee188803980d600e401d8bea808b2f0c07a8b488077011401c806b00760e241368b16813709b4587404783462b1a01cc039008e328a026c1dd1235011e0228011195600e605c80390a35010e0758638807302e404d8045021e011c05f80bb06660e6c0218039009a266a05dcd031a39011e04d8045021e004403580bb07360ccc01c8047099e26d449540bb80522e5a05cc80f0137026c46240a180222a0204dc0450136008c2b18a008137026c02280cd0046004404a8ad6813f033407f82f118720b9c4538c5a807f0ebc1e8803e813700a40118aaa808b01145fc409583360cda01ac247048a00d404a4045808a00ea047c98d161d0236204840707720282045c011158d01f60c480d28073123c01c406b981201aa036c10f063e0c0c1d38681139e1ff4213406b8f8201ac03680110e422b5a036c06b00221c8400b8a6a80d7302423d8add00422e6a02ac50701161bba022cb25072209b201dc31117f62fdc02a803b101e0112023c39b091e03844cd84bb008e01361f8892a80772fdc0088055007601e40268ad300462f7201dc1a3007501565fd8c0917ee145400882fd0f8201e423d8577079a0cfc46788c3117e1144046866911b2193c2578329173e06044484045964e011468e404d8a2a0ccc45f804597d20c9c53a4043891e0ccc1838894807b066c069403b80222fca01cc0e1008d00ce61e81cf0c41004e0088baa80172394480829312050026311806d0012175c2e2892c801301b431189230b7a2482000c03300121464000847509960dfc0098ac5007216bc04d82f300160fca01cc06b0072132c28c800108ea0dfc2748ac5001220e402a803b033607c403c808f06c2128c04f403b8002011401c8519000211d4265837f158a00f403584d3007613a40098009009a20e403e80550b3e166433c853b00f2023c021809f813e02e446c85bd11b5027e46a88d10b76233a021c05504ea0f1c1798b2105a60d842508043117a22fc2e088c08087045c021809f05fe227446181df1115027e44188cd0872235a046c5410ae901a619980da807b09440344009801200ce1e480008013002402280008013000433c84750a32134c01c806b0076132c019839d190e0dfc04d84e9001200f2019c08d000220e407b8079007201ac23a851900660dfc106808f013e02ec0ab809f0c02040406a80c1114902ee0008475099614641bf84e909a600e4035803b161a12f40f584ff1399023e56b802317c101a612681d900bd00ce0468001107203dc01c806b08ea146426580f901c6062c25184b9008e0d4c1b184e901de01e40ab806902a602ec63a8033049600d404780dd0202229441188a30bb20e8443e88b3086e2fb2080cabd00462f0a034c06917c2340c41140ef81d2190a071c0f7011a0404000867909a600e4035803b0ad615ec2cc853b059218e441c807908ea14640268c37050e043465783bd07ee051c01980bb16aa2b5c58f8bf301de2dd205dc0bb1332038c45282e50b8222ea080c00108ea1464265837f09d10296052812c81f3000423a83d2811b)))) (q (q (ReplayFast.packedGroup 6 0x96390801f002a004c0058515002227e44a4894b07ca2f645b5806d1461007e0088017004a00ac00f87211502259c022402b804a004c0058011002a30240158bdd17c21134047402b98120094016848f0736306c009800b002a1454015838b14b200bc1c58013001600541cf898d0d3611344cc827d05b22dc2017cbe9010a059a015c0150026002c28a8b13162e0e242268c810cb2196c35186290ca600ac026402d98120094016802f002a004c005851507161894009800b002a21fc5c7402f8716004c00580150a2a18945c5402d8026006c57a40258f2e005c009800b0022005428a8025003e2a041c58d1502e10096207839d0026002c00880150a2a012c1c0813b0122133c0128b0f13aa274c047838b0ce6016434d85f305921a8c08c809918790096025840f073a00d438383e4803f004c0058011002a02fc009800b002a005c53f8797159621fc56740158026004400a802f17be302400f802f0026004400a847b17bd007e0178011002a2b540108b94802b00bc00a80130e42298200ac7210026002c0ed839f003e00b441c8075162a073c1c586730bee18a400a80250072296413288fc802b004c00a402d802600bc668401f8026002c0178b8d162a073c0c0813f0609004e0168013002200740198037003e30444c6401f8666266c24780310702004c0198515005a0e2c08784c9039e05c434181e508b20fc400f40378062004c0198515005a004400e802f0f2e117c51c8a5902b900c60168013006200cc66c802d00260e2c00e8c0b0cae008c6408a01089a27f2018c011003a1e5c0184033806e00b41c58013005e00cc012801d14e629dc22683a90cae302c64a4037805a073c0094033805e00740088a6912aa254c119402d805e004c00e80370066284c0168a150022283c01e831f033a285c16c844d140a03ec640403d806e00bc009801d006600b450a851500520e9c503865914b21a8c5058c3d0b2e285a01bc01d004627aa019c01d00221e5c507400f821630dc1e880c70a5a025c0a086e7001e0b4c052402b8b2e0b9426d81e70bb6131c01b402583b60e7c28785170071007e0be84c08027007c0128ca10056004c00580110063008c4fc402d871600b2015c01f004a3284015402d8712284a015c02500ba00ac009800b073e0174000802d004600c44f789eb13fe014c021402d873e002c0098001004627bc4f5838b0f2e010c2068c8d0059007e012801300160174019803d0be20bf41cf801f004600ac61d401f805e010c637802313fe132400f8a008087008c4fe403d804a17c4009800b18de00cc009800b073e008c4f789fd04fa0e2420689eb023e00044ff84c90caa182406f4033807a134c0ae800b0046004c02e8033004624cc119403185fa0e7c18f8031187500f601285f10026002c017802313fd00b665889fe804b004c012802d145610541c0804b128201740088a4501061bac653402d805a002c009802514b200a451a402d804a043c06780d10702004c4a0805d00222824522802d063e00c4524803d00b6286a01ec3af013a0f440ac855b1256010c212402d802628241c5802f149600b4524803d081a3312016c013004a0044522802f005900960058013004627ca00fc51106ae165c2f64013803a002e009800b148600443908a448027007c005802500262bf41c5839f00022ec44de805d0466306c01e80ab0752195c16c8c0b11ee018a016c38100960e6c08780a70e390096005801f002e2aba00fcc0900161c8400880171561002e2f88025003e002c0088a5a8017007c01289f700ba1484010800b146d007e6048025005a00444fc8c2f003e287a012c5f10049013652c8b04809301bc02b404786f2082a012c017004a29fc02e8011158e0e6c1cf8001159a00ac247879706662a5c18a8acb159e10341ee811f0a220862012c05d005a00940508045970a00444b48ad315320ce407683fa807f1044110402589220044546847b004a2a8a018c031046500f61cf850f0a2200ea01bc1cd0d9d00ce00889f8806315bc1cc402f873e0002016c05d07360cac2098521091e028c0c6803080571e5c1cd802b0666104a015c521091e0e6c60d80310006075c074818d06c20da4660401580220e7c000879717bd002e0ca806880131f04002c0050012002c5d5836b001200140058bab155e00bc06682db0195002e004800500222eb2004c80f001200140154009807e001600280330012002c008803d0089002e0028b11001200040d180d500e9001601180330016066c06980050012203c038801515ad001601e80090cf2066c407815b00e225a455e8ad705ca03341a487f5135e0b6c62d800519ae2a3401b8409011a03cc0168103027616b454c8137025e107c023400b8066066c069880f0046002c0198009002a2b72005c023101e2a0c019803d15a20e3c024800b15b901264078023150600cc01e8ad1071e2b6c0e3819b0012143c1a481b901cd011e07880b0806f129c03f4015822219e40cd815b019a0d24115803705b613ac12485af01fa001422085fd05c202341a98359002900de066834909d602b2016c0ff005900ce0d1880f006e00cc01b800900f60044022cb0f071609b40008074806f008c40780090a1e00dc000801115022a8c22f8ad4806f008c40780090a1e2a0c552845f00022b6a019c08b1591) (q (ReplayFast.packedGroup 4 0x14402c840d0722000402f85f3091900c667d8018804f2afc00cc0191976000200cc019006232ec02140198032009a018c01d004f01b40138cbb0099009e013806d1976014a013c02700da32ec0114027997601b4030806900d6009c1c0810f02ba045403140278be201b4019803b004e00dc019838f08be00c452c8035010a0102036c331007b204c0044027865e068c01e80270099018e0258381012500ee28785130075017e42f806280ab017c02a402380460132002c00500ed01ae002894c80d300144a74041800a0102032c00512d5018e0028ada80c300144fd4059800a2a6a02bc00515b9014e0028a6e80a3001456c404d800a2972022c0051621010e0028b4a807b00145104039800a2a3a01bc00514c900d60028a70806700145234031800a28ea017c005154900b60028ac8805700144b64025800a2be2010c0051421007e0028a82802b00145914013800a2c92008c00515fd002e0028be50e2a2b72002c00b00220e7c0028073001600441cf87d7000900463e0800b8026007c008801500160a7c5064011803e0044010838b0e42283a010c0250022007c39080211822013c2488791143d008600f8013001600940088721079a0de44a58949002a14540108c811472196418583d70f7a1a8c22c846f0c72014426e80ed0bc1) (ReplayFast.packedGroup 3 0x12342f9860700ca00ac02d8691008203b422b859d007e1d6a006c0030152003429080b507ca015c00cc379079a2f3402381eb02750036001800701520cfc1e68b6b0aee003402c805108ee11ac0334007970a000e65d8003009e0064003800900f20f52003c0031026005c01140039976001c0138003001200b400e806080070064003839d018e076c02e8003020e01bc0248c610d1203140a483590e1a04a468381ff00a9000e001802f005200b2001c019000e00ac063810b0b5e0f4466b8151000607540d94007803200c41e8838118d2031c4588107009602741e88381016e343c114882d029a19e400340318062))) (q (ReplayFast.packedGroup 2 0x2e65d800a802300f4006400380060112007c0030049003600180208017000c00f400980060052003c00300250016008800380060dc40018379000e2e9423d8004800f003c003800300ca0034004807900560bf400c800a800f001c007cc090005001e0068009000e000c02c805100f2008c00780388047) (q (ReplayFast.packedGroup 1 0x440098181001e11ec001801d0021004e006800b0be2001400380010012004c52c80410b2e0b940f48bd30c4d004e007801b0021003601e80170019) (ReplayFast.packedGroup 0 0x197600340058007000200242f880050a26003400585f1000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20319 : (runProg 6 (evenMask 217) (s20319,get4 s20319 0) p20319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h2 h8 h21 h22 h38 h46 h52 h71 h80 h85 h108 h110 h116 h119 h128
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u110 (R u108 (R u80 Z2474 80) 108) 110)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s20319 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4562 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1243,(R Z6730 u128 128),Z1243,Z1243⟩,(R (R u108 Z2270 108) u112 112),Z3437⟩,⟨⟨(R u65 Z443 65),(R (R Z4777 u8 8) u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1494 u85 85),(R Z6892 u71 71),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2592,Z3811⟩,⟨⟨Z702,(R Z5439 u22 22),Z702,Z702⟩,⟨(R u2 Z1728 2),(R Z7113 u71 71),(R u2 Z1728 2),(R u2 Z1728 2)⟩,(R u119 Z2850 119),Z4116⟩,⟨⟨Z1001,(R Z6126 u71 71),Z1001,Z1001⟩,⟨(R u110 (R u101 Z1940 101) 110),Z7514,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,Z3105,(R Z4348 u22 22)⟩⟩,⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4620,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1330,Z6756,Z1330,Z1330⟩,(R u110 Z2374 110),Z3524⟩,⟨⟨(R u27 Z522 27),(R Z4828 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1528,Z6949,Z1528,Z1528⟩,(R u116 Z2681 116),Z3891⟩,⟨⟨(R Z747 u16 16),Z5747,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1819,(R Z7147 u71 71),Z1819,Z1819⟩,(R u119 (R u116 Z2892 116) 119),Z4186⟩,⟨⟨(R u116 Z1034 116),Z6247,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z2028,(R Z7565 u128 128),Z2028,Z2028⟩,Z3202,Z4408⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4666 u112 112),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u91 Z1382 91),Z6818,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2427,Z3595⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R Z4867 u8 8),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1550,Z6987,Z1550,Z1550⟩,(R u116 Z2697 116),(R Z4008 u8 8)⟩,⟨⟨(R (R u80 Z825 80) u112 112),Z5984,(R (R u80 Z825 80) u112 112),(R (R u80 Z825 80) u112 112)⟩,⟨(R u116 Z1860 116),Z7238,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 Z2949 57),Z4242⟩,⟨⟨(R Z1142 u85 85),Z6462,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2138 u44 44) u46 46),(R Z7686 u128 128),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,Z3272,Z4470⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u8 8),Z4716,(R (R (R Z321 u3 3) u5 5) u8 8),(R (R (R Z321 u3 3) u5 5) u8 8)⟩,⟨(R u27 Z1401 27),Z6845,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2562 u52 52),Z3712⟩,⟨⟨Z647,(R Z5038 u112 112),Z647,Z647⟩,⟨(R u91 Z1598 91),(R Z7035 u128 128),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2792,(R Z4040 u8 8)⟩,⟨⟨(R Z932 u66 66),Z6054,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u101 Z1896 101),Z7333,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2982 121),Z4308⟩,⟨⟨Z1210,Z6570,Z1210,Z1210⟩,⟨(R u108 Z2197 108),(R Z7740 u128 128),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3333,Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4576,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1249,(R Z6736 u71 71),Z1249,Z1249⟩,(R (R u108 Z2275 108) u112 112),Z3449⟩,⟨⟨Z471,(R Z4783 u8 8),Z471,Z471⟩,⟨(R Z1499 u85 85),Z6905,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R (R Z2619 u52 52) u55 55),Z3835⟩,⟨⟨(R u80 Z709 80),(R (R Z5491 u22 22) u112 112),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R Z1762 u66 66),(R Z7120 u71 71),(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R u119 Z2856 119),(R Z4132 u22 22)⟩,⟨⟨Z1018,(R Z6160 u71 71),Z1018,Z1018⟩,⟨(R u37 Z1960 37),Z7523,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z3137 121),(R Z4358 u22 22)⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4640,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1353,Z6765,Z1353,Z1353⟩,(R (R u110 Z2379 110) u112 112),Z3550⟩,⟨⟨(R u91 Z555 91),(R (R Z4842 u8 8) u112 112),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1535,Z6956,Z1535,Z1535⟩,(R u116 Z2685 116),(R Z3982 u8 8)⟩,⟨⟨(R u80 Z757 80),(R Z5849 u112 112),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R Z1842 u44 44) u52 52),Z7178,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u57 Z2916 57),(R Z4196 u22 22)⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z6354,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z7642 u128 128),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z3211,Z4426⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4678,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u91 Z1387 91),Z6824,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2432 u112 112),Z3642⟩,⟨⟨(R u108 Z606 108),(R Z4881 u8 8),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1559 27),Z6993,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u37 (R u21 Z2710 21) 37),(R Z4016 u8 8)⟩,⟨⟨(R (R u80 Z829 80) u112 112),Z5994,(R (R u80 Z829 80) u112 112),(R (R u80 Z829 80) u112 112)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7248,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u57 Z2954 57),(R Z4256 u22 22)⟩,⟨⟨(R Z1146 u85 85),Z6498,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u108 Z2145 108),Z7694,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3276,(R Z4488 u112 112)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4724,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u91 Z1421 91),Z6853,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u116 Z2568 116),Z3760⟩,⟨⟨Z669,Z5146,Z669,Z669⟩,⟨(R u80 Z1635 80),(R Z7044 u71 71),(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z2800,(R Z4048 u8 8)⟩,⟨⟨Z936,Z6068,Z936,Z936⟩,⟨(R u101 Z1901 101),Z7348,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4316 u22 22)⟩,⟨⟨(R (R Z1227 u8 8) u22 22),(R Z6688 u128 128),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2207,(R Z7762 u128 128),Z2207,Z2207⟩,Z3341,(R Z4528 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4584,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6740 u71 71),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u110 (R u101 Z2307 101) 110),Z3465⟩,⟨⟨Z501,(R Z4795 u8 8),Z501,Z501⟩,⟨Z1504,Z6914,Z1504,Z1504⟩,(R u119 (R u116 Z2627 116) 119),Z3860⟩,⟨⟨(R u110 (R u80 Z713 80) 110),(R Z5505 u22 22),(R u110 (R u80 Z713 80) 110),(R u110 (R u80 Z713 80) 110)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7129 u71 71),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2873,Z4150⟩,⟨⟨(R u116 Z1025 116),Z6186,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u37 Z1973 37),Z7531,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3155,(R Z4366 u22 22)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4650 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1358,Z6771,Z1358,Z1358⟩,Z2383,Z3569⟩,⟨⟨(R Z586 u16 16),(R Z4849 u8 8),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1540,Z6973,Z1540,Z1540⟩,(R u116 Z2689 116),(R (R Z3990 u8 8) u22 22)⟩,⟨⟨(R u80 Z806 80),Z5955,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1851,Z7210,Z1851,Z1851⟩,(R u57 Z2926 57),Z4212⟩,⟨⟨Z1134,Z6370,Z1134,Z1134⟩,⟨Z2060,Z7649,Z2060,Z2060⟩,(R Z3260 u128 128),(R Z4444 u112 112)⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4692,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1391 91),Z6830,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R (R (R Z2458 u16 16) u44 44) u46 46),Z3661⟩,⟨⟨Z618,(R (R Z4886 u8 8) u112 112),Z618,Z618⟩,⟨(R u91 Z1584 91),Z7001,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u119 (R u101 Z2740 101) 119),(R (R Z4024 u8 8) u112 112)⟩,⟨⟨Z898,Z6010,Z898,Z898⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R Z7256 u128 128),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R u121 Z2974 121),Z4284⟩,⟨⟨(R u21 Z1160 21),(R Z6532 u128 128),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u110 (R u108 Z2156 108) 110),(R Z7704 u128 128),(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,Z3280,Z4504⟩⟩,⟨⟨⟨(R u80 Z394 80),(R (R Z4753 u8 8) u22 22),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u91 Z1425 91),(R Z6862 u128 128),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u116 Z2578 116),Z3776⟩,⟨⟨Z677,(R Z5366 u112 112),Z677,Z677⟩,⟨(R u80 Z1649 80),(R Z7059 u71 71),(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2804,Z4080⟩,⟨⟨(R u91 Z964 91),Z6084,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1932 101),(R Z7361 u128 128),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4324 u22 22)⟩,⟨⟨Z1232,Z6717,Z1232,Z1232⟩,⟨(R u108 Z2252 108),(R Z7775 u128 128),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3382,Z4538⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),(R Z4596 u112 112),(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6750,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u101 Z2316 101),Z3515⟩,⟨⟨(R Z509 u66 66),(R (R Z4809 u8 8) u22 22),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1512,Z6923,Z1512,Z1512⟩,(R u116 Z2677 116),Z3866⟩,⟨⟨(R u110 Z717 110),Z5648,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1814,(R Z7137 u71 71),Z1814,Z1814⟩,(R u119 (R u116 Z2886 116) 119),Z4174⟩,⟨⟨(R u116 Z1030 116),Z6222,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1995 101),Z7541,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u110 Z3192 110),Z4380⟩⟩,⟨⟨⟨Z161,(R Z4658 u112 112),Z161,Z161⟩,⟨(R u91 Z1378 91),Z6797,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2392,Z3579⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4856 u8 8),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1544,(R Z6981 u128 128),Z1544,Z1544⟩,(R u116 Z2693 116),(R Z4000 u8 8)⟩,⟨⟨(R u80 Z814 80),Z5974,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R u108 Z1855 108),Z7228,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u121 Z2941 121),(R Z4226 u112 112)⟩,⟨⟨Z1138,Z6450,Z1138,Z1138⟩,⟨(R u121 Z2093 121),Z7657,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3268,Z4460⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4708,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u27 Z1397 27),(R Z6838 u128 128),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2541,Z3690⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z4898 u8 8),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u91 Z1591 91),Z7011,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2776 u22 22) u38 38),(R Z4032 u8 8)⟩,⟨⟨Z922,(R Z6030 u71 71),Z922,Z922⟩,⟨(R u101 Z1892 101),Z7308,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2978 121),Z4300⟩,⟨⟨(R (R Z1195 u71 71) u85 85),Z6550,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u110 Z2161 110),(R Z7731 u128 128),(R u110 Z2161 110),(R u110 Z2161 110)⟩,Z3284,Z4512⟩⟩,⟨⟨⟨(R Z402 u71 71),(R Z4766 u8 8),(R Z402 u71 71),(R Z402 u71 71)⟩,⟨Z1446,(R Z6884 u71 71),Z1446,Z1446⟩,(R u116 Z2582 116),Z3786⟩,⟨⟨(R u80 Z698 80),(R Z5419 u22 22),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7087 u71 71),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u119 Z2839 119),Z4108⟩,⟨⟨(R u91 Z980 91),(R Z6102 u71 71),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u110 (R u101 Z1936 101) 110),Z7503,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,(R (R Z3077 u44 44) u52 52),(R Z4336 u22 22)⟩,⟨⟨Z1238,Z6722,Z1238,Z1238⟩,⟨(R u108 Z2263 108),(R Z7816 u128 128),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3390,Z4546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4564 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1244,(R Z6731 u71 71),Z1244,Z1244⟩,(R (R u108 Z2271 108) u112 112),Z3439⟩,⟨⟨(R u65 Z450 65),(R Z4778 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1495 u85 85),(R Z6893 u71 71),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2594,Z3816⟩,⟨⟨(R u110 Z704 110),(R Z5450 u22 22),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1752,(R (R Z7117 u71 71) u128 128),Z1752,Z1752⟩,(R u119 Z2853 119),Z4118⟩,⟨⟨(R Z1011 u52 52),(R Z6130 u71 71),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1941 101),Z7517,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z3112 57),(R Z4352 u22 22)⟩⟩,⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R Z4622 u112 112),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1331,Z6759,Z1331,Z1331⟩,(R (R u110 Z2376 110) u112 112),Z3525⟩,⟨⟨(R u27 Z531 27),(R (R Z4831 u8 8) u112 112),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1530,Z6950,Z1530,Z1530⟩,(R u116 Z2682 116),(R Z3974 u8 8)⟩,⟨⟨(R u80 Z751 80),Z5749,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1822,(R Z7149 u71 71),Z1822,Z1822⟩,(R u116 Z2897 116),Z4188⟩,⟨⟨(R u116 Z1035 116),Z6254,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z2032 u38 38),Z7633,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u110 Z3203 110),Z4412⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4668 u112 112),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u91 Z1383 91),Z6819,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2429 u112 112),Z3613⟩,⟨⟨(R u80 Z602 80),(R Z4872 u8 8),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1553,Z6989,Z1553,Z1553⟩,(R u116 Z2698 116),(R Z4010 u8 8)⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z5990,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z7239,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u57 Z2950 57),Z4244⟩,⟨⟨(R Z1143 u85 85),Z6474,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z2139 u44 44) u46 46),Z7688,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,Z3273,Z4472⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),Z4718,(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨(R u27 Z1402 27),(R Z6847 u128 128),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2564 u52 52),Z3719⟩,⟨⟨Z665,Z5052,Z665,Z665⟩,⟨Z1606,(R Z7039 u71 71),Z1606,Z1606⟩,Z2794,(R Z4042 u8 8)⟩,⟨⟨(R Z933 u66 66),Z6062,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u101 Z1897 101),Z7340,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u57 (R u27 Z3003 27) 57),Z4310⟩,⟨⟨Z1219,Z6610,Z1219,Z1219⟩,⟨(R u108 Z2198 108),Z7745,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3335,Z4522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4578,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1250,(R Z6737 u71 71),Z1250,Z1250⟩,Z2276,Z3456⟩,⟨⟨Z475,(R Z4790 u8 8),Z475,Z475⟩,⟨Z1500,Z6907,Z1500,Z1500⟩,(R u119 (R u116 Z2621 116) 119),Z3854⟩,⟨⟨(R u110 (R u80 Z710 80) 110),(R (R Z5493 u22 22) u112 112),(R u110 (R u80 Z710 80) 110),(R u110 (R u80 Z710 80) 110)⟩,⟨(R Z1763 u66 66),(R Z7123 u71 71),(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R u119 Z2857 119),Z4136⟩,⟨⟨(R u116 Z1019 116),(R (R Z6166 u71 71) u128 128),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 Z1962 37),Z7526,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z3138 121),(R Z4360 u22 22)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4644,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1355,Z6767,Z1355,Z1355⟩,(R u110 Z2380 110),Z3563⟩,⟨⟨(R u91 Z557 91),(R Z4845 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1537,(R Z6958 u128 128),Z1537,Z1537⟩,(R u116 Z2686 116),(R Z3984 u8 8)⟩,⟨⟨(R u80 Z760 80),(R Z5851 u112 112),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u108 Z1846 108),Z7204,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z2917 57),Z4200⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),Z6362,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨(R (R Z2037 u8 8) u38 38),Z7643,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,Z3221,Z4428⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4680,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1388 91),Z6826,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2433 u112 112),Z3644⟩,⟨⟨(R u80 Z608 80),(R Z4882 u8 8),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u27 Z1565 27),Z6996,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u119 (R u101 Z2729 101) 119),(R Z4018 u8 8)⟩,⟨⟨(R u65 Z859 65),Z5996,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1879 37),Z7249,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2955 57),Z4260⟩,⟨⟨Z1147,Z6502,Z1147,Z1147⟩,⟨(R u110 Z2150 110),(R Z7696 u128 128),(R u110 Z2150 110),(R u110 Z2150 110)⟩,Z3277,Z4498⟩⟩,⟨⟨⟨(R u80 Z390 80),Z4726,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u91 Z1422 91),(R Z6855 u128 128),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u116 Z2570 116),Z3763⟩,⟨⟨Z670,Z5147,Z670,Z670⟩,⟨(R u80 Z1640 80),(R Z7045 u71 71),(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2801,(R Z4062 u22 22)⟩,⟨⟨(R u27 Z941 27),Z6070,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1902 101),(R Z7352 u128 128),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4318 u22 22)⟩,⟨⟨Z1228,(R Z6713 u71 71),Z1228,Z1228⟩,⟨Z2214,(R Z7767 u128 128),Z2214,Z2214⟩,Z3372,Z4530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4586,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6743 u71 71),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u110 (R u101 Z2310 101) 110),Z3508⟩,⟨⟨Z504,(R (R Z4799 u8 8) u22 22),Z504,Z504⟩,⟨Z1506,Z6918,Z1506,Z1506⟩,(R u116 Z2630 116),Z3861⟩,⟨⟨Z714,(R Z5507 u22 22),Z714,Z714⟩,⟨(R (R Z1788 u3 3) u33 33),(R Z7132 u71 71),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,Z2874,Z4152⟩,⟨⟨Z1027,Z6194,Z1027,Z1027⟩,⟨(R u101 Z1985 101),Z7534,(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z3158,(R Z4368 u22 22)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4652 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1365 27),Z6776,(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2386,Z3570⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4851 u8 8),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1541,Z6974,Z1541,Z1541⟩,(R u116 Z2690 116),(R (R Z3992 u8 8) u22 22)⟩,⟨⟨(R u80 Z808 80),Z5956,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z7212,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u57 Z2929 57),Z4216⟩,⟨⟨Z1135,Z6372,Z1135,Z1135⟩,⟨(R Z2062 u112 112),(R Z7651 u128 128),(R Z2062 u112 112),(R Z2062 u112 112)⟩,Z3265,Z4454⟩⟩,⟨⟨⟨Z287,Z4696,Z287,Z287⟩,⟨(R u91 Z1393 91),Z6831,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u57 Z2490 57),Z3663⟩,⟨⟨Z621,(R (R Z4887 u8 8) u112 112),Z621,Z621⟩,⟨(R u91 Z1585 91),Z7004,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2753,(R Z4026 u8 8)⟩,⟨⟨Z910,Z6018,Z910,Z910⟩,⟨(R u101 Z1889 101),Z7257,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2975 121),(R Z4286 u112 112)⟩,⟨⟨(R u21 Z1162 21),Z6534,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u108 Z2157 108),(R Z7711 u128 128),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3281,Z4506⟩⟩,⟨⟨⟨(R u80 Z396 80),(R Z4756 u8 8),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u91 Z1426 91),Z6875,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u116 Z2579 116),Z3780⟩,⟨⟨Z679,(R Z5399 u112 112),Z679,Z679⟩,⟨(R Z1654 u128 128),(R Z7060 u71 71),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2805,(R Z4094 u112 112)⟩,⟨⟨(R u91 Z967 91),Z6090,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u110 (R u101 Z1933 101) 110),Z7362,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,Z3052,(R Z4326 u22 22)⟩,⟨⟨Z1233,Z6719,Z1233,Z1233⟩,⟨(R u108 Z2253 108),(R Z7790 u128 128),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3384,Z4540⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4608,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6752,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u101 Z2317 101),Z3517⟩,⟨⟨(R Z510 u66 66),(R Z4816 u8 8),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1513,Z6924,Z1513,Z1513⟩,(R u116 Z2678 116),Z3868⟩,⟨⟨Z724,(R Z5734 u112 112),Z724,Z724⟩,⟨Z1815,(R Z7140 u71 71),Z1815,Z1815⟩,(R u119 Z2888 119),Z4176⟩,⟨⟨(R u116 Z1031 116),Z6238,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u119 (R u101 Z1996 101) 119),(R Z7545 u128 128),(R u119 (R u101 Z1996 101) 119),(R u119 (R u101 Z1996 101) 119)⟩,Z3193,(R Z4394 u112 112)⟩⟩,⟨⟨⟨Z174,(R Z4660 u112 112),Z174,Z174⟩,⟨(R u91 Z1379 91),Z6798,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2395,Z3589⟩,⟨⟨(R u80 Z592 80),(R Z4858 u8 8),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1545,Z6982,Z1545,Z1545⟩,(R u116 Z2694 116),(R Z4002 u8 8)⟩,⟨⟨(R u80 Z815 80),Z5981,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u116 Z1856 116),Z7233,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u121 Z2945 121),(R Z4228 u112 112)⟩,⟨⟨Z1139,Z6454,Z1139,Z1139⟩,⟨(R u121 Z2106 121),(R Z7659 u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3269,Z4464⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4710,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u27 Z1398 27),Z6839,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2547,Z3694⟩,⟨⟨(R Z642 u5 5),(R Z4900 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1592 91),Z7013,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R Z2777 u22 22) u38 38),(R Z4034 u8 8)⟩,⟨⟨Z924,(R Z6032 u71 71),Z924,Z924⟩,⟨(R u101 Z1893 101),Z7310,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2979 121),Z4302⟩,⟨⟨Z1201,Z6558,Z1201,Z1201⟩,⟨(R u110 Z2162 110),Z7733,(R u110 Z2162 110),(R u110 Z2162 110)⟩,Z3288,Z4514⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z4769 u8 8) u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1447,(R Z6887 u71 71),Z1447,Z1447⟩,(R u116 Z2583 116),Z3789⟩,⟨⟨(R u80 Z699 80),(R Z5421 u22 22),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7092 u71 71),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u119 Z2840 119),Z4110⟩,⟨⟨Z985,(R Z6106 u71 71),Z985,Z985⟩,⟨(R u101 Z1937 101),Z7504,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u116 (R u108 Z3092 108) 116),(R (R Z4342 u22 22) u112 112)⟩,⟨⟨Z1240,Z6723,Z1240,Z1240⟩,⟨(R u108 Z2264 108),(R Z7847 u128 128),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3432,Z4548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4566,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1245,(R Z6732 u71 71),Z1245,Z1245⟩,(R (R u108 Z2272 108) u112 112),Z3441⟩,⟨⟨Z455,(R Z4781 u8 8),Z455,Z455⟩,⟨Z1496,(R (R Z6900 u71 71) u128 128),Z1496,Z1496⟩,(R (R Z2616 u52 52) u55 55),Z3817⟩,⟨⟨(R u110 Z706 110),(R Z5460 u22 22),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1760 u66 66),(R Z7118 u71 71),(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u119 Z2854 119),Z4120⟩,⟨⟨(R Z1013 u52 52),(R Z6138 u71 71),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1958,(R Z7521 u128 128),Z1958,Z1958⟩,(R u121 Z3132 121),(R Z4354 u22 22)⟩⟩,⟨⟨⟨(R u2 (R u1 Z43 1) 2),(R Z4624 u112 112),(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1344,Z6761,Z1344,Z1344⟩,(R (R u110 Z2377 110) u112 112),Z3545⟩,⟨⟨(R u91 Z550 91),(R Z4834 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1531,Z6951,Z1531,Z1531⟩,(R u116 Z2683 116),(R Z3976 u8 8)⟩,⟨⟨(R u80 Z753 80),Z5751,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1825,(R (R Z7151 u71 71) u128 128),Z1825,Z1825⟩,(R u116 Z2898 116),Z4192⟩,⟨⟨Z1036,Z6262,Z1036,Z1036⟩,⟨(R (R Z2033 u8 8) u38 38),Z7635,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u110 Z3204 110),Z4416⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4670 u112 112),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u91 Z1384 91),Z6820,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2430 u112 112),Z3616⟩,⟨⟨(R u80 Z603 80),(R (R Z4876 u8 8) u112 112),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u27 Z1554 27),(R Z6991 u128 128),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u116 Z2699 116),(R Z4012 u8 8)⟩,⟨⟨(R (R u80 Z827 80) u112 112),Z5992,(R (R u80 Z827 80) u112 112),(R (R u80 Z827 80) u112 112)⟩,⟨(R u108 Z1862 108),Z7240,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u57 Z2951 57),Z4252⟩,⟨⟨(R Z1144 u85 85),Z6494,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2143 u44 44) u46 46),Z7689,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,Z3274,Z4476⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),Z4720,(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨(R u27 Z1403 27),Z6848,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2565 u52 52),Z3750⟩,⟨⟨Z666,(R Z5098 u22 22),Z666,Z666⟩,⟨Z1621,(R Z7041 u71 71),Z1621,Z1621⟩,Z2795,(R Z4044 u8 8)⟩,⟨⟨(R Z934 u66 66),Z6064,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u101 Z1898 101),(R Z7342 u128 128),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 (R u27 Z3012 27) 57),Z4312⟩,⟨⟨(R (R Z1224 u8 8) u22 22),Z6618,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u108 Z2201 108),(R Z7747 u128 128),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3337,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4580,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1252,(R Z6738 u71 71),Z1252,Z1252⟩,(R u37 Z2291 37),Z3462⟩,⟨⟨Z478,(R Z4791 u8 8),Z478,Z478⟩,⟨Z1501,Z6908,Z1501,Z1501⟩,(R u116 Z2623 116),Z3858⟩,⟨⟨(R u80 Z711 80),(R Z5503 u22 22),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1765,(R (R Z7127 u71 71) u128 128),Z1765,Z1765⟩,(R u119 Z2858 119),Z4146⟩,⟨⟨Z1021,Z6170,Z1021,Z1021⟩,⟨(R u37 Z1969 37),Z7528,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z3143 121),(R Z4362 u22 22)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4646,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1356,Z6769,Z1356,Z1356⟩,(R (R u110 Z2381 110) u112 112),Z3564⟩,⟨⟨(R u91 Z558 91),(R Z4846 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1538,Z6971,Z1538,Z1538⟩,(R u116 Z2687 116),(R Z3986 u8 8)⟩,⟨⟨(R Z776 u71 71),Z5870,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u116 Z1847 116),Z7205,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z2918 57),Z4206⟩,⟨⟨Z1132,Z6364,Z1132,Z1132⟩,⟨(R Z2058 u112 112),Z7644,(R Z2058 u112 112),(R Z2058 u112 112)⟩,(R u119 Z3251 119),Z4430⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4684,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1389 91),(R Z6828 u128 128),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2443,Z3645⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R (R Z4883 u8 8) u112 112),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u27 Z1566 27),Z6998,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u101 Z2732 101),(R Z4020 u8 8)⟩,⟨⟨(R u65 Z866 65),Z5998,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1880 37),Z7252,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z2956 57),Z4270⟩,⟨⟨Z1148,Z6504,Z1148,Z1148⟩,⟨(R u110 (R u108 Z2154 108) 110),Z7697,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,Z3278,Z4500⟩⟩,⟨⟨⟨Z392,Z4728,Z392,Z392⟩,⟨(R u91 Z1423 91),Z6858,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u116 Z2571 116),Z3764⟩,⟨⟨Z671,(R Z5174 u112 112),Z671,Z671⟩,⟨(R u80 Z1644 80),(R Z7050 u71 71),(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2802,(R Z4064 u22 22)⟩,⟨⟨(R u27 Z945 27),Z6072,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1903 101),Z7353,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4320 u22 22)⟩,⟨⟨Z1229,Z6714,Z1229,Z1229⟩,⟨Z2222,Z7771,Z2222,Z2222⟩,Z3373,Z4532⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4588,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6745 u71 71),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u110 (R u101 Z2311 101) 110),Z3510⟩,⟨⟨(R Z506 u66 66),(R (R Z4800 u8 8) u22 22),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1507,Z6920,Z1507,Z1507⟩,(R u116 Z2674 116),Z3862⟩,⟨⟨(R u110 Z715 110),(R Z5568 u112 112),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1812,(R Z7134 u71 71),Z1812,Z1812⟩,Z2875,(R Z4162 u112 112)⟩,⟨⟨(R u116 Z1028 116),Z6198,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1986 101),Z7536,(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z3167,Z4376⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4654 u112 112),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u27 Z1374 27),Z6794,(R u27 Z1374 27),(R u27 Z1374 27)⟩,Z2388,Z3572⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4852 u8 8) u112 112),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1542,Z6977,Z1542,Z1542⟩,(R u116 Z2691 116),(R Z3994 u8 8)⟩,⟨⟨(R u80 Z809 80),(R Z5958 u71 71),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u108 Z1853 108),(R Z7214 u128 128),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2934 121),Z4220⟩,⟨⟨Z1136,Z6390,Z1136,Z1136⟩,⟨(R Z2063 u112 112),Z7652,(R Z2063 u112 112),(R Z2063 u112 112)⟩,Z3266,Z4456⟩⟩,⟨⟨⟨Z289,Z4704,Z289,Z289⟩,⟨(R u27 Z1395 27),Z6834,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u121 Z2516 121),Z3670⟩,⟨⟨Z628,(R (R Z4888 u8 8) u112 112),Z628,Z628⟩,⟨(R u91 Z1586 91),Z7006,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2764,(R Z4028 u8 8)⟩,⟨⟨Z911,Z6020,Z911,Z911⟩,⟨(R u101 Z1890 101),(R Z7264 u128 128),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2976 121),(R Z4288 u112 112)⟩,⟨⟨(R u119 Z1181 119),Z6536,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u108 Z2158 108),Z7724,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3282,Z4508⟩⟩,⟨⟨⟨(R u80 Z397 80),(R (R Z4761 u8 8) u112 112),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u91 Z1427 91),(R Z6877 u128 128),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u116 Z2580 116),Z3783⟩,⟨⟨Z688,(R Z5402 u112 112),Z688,Z688⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z7085 u71 71),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u119 Z2834 119),(R Z4096 u112 112)⟩,⟨⟨(R u91 Z970 91),(R Z6098 u128 128),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1934 101),(R Z7369 u128 128),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R (R Z3073 u44 44) u52 52),(R Z4328 u22 22)⟩,⟨⟨Z1235,Z6720,Z1235,Z1235⟩,⟨(R u108 Z2257 108),(R Z7795 u128 128),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3385,Z4542⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4612,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1324,Z6754,Z1324,Z1324⟩,(R u101 Z2320 101),Z3519⟩,⟨⟨(R Z511 u66 66),(R Z4817 u8 8),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1519,Z6947,Z1519,Z1519⟩,(R u116 Z2679 116),Z3875⟩,⟨⟨Z735,(R Z5735 u112 112),Z735,Z735⟩,⟨Z1817,(R Z7142 u71 71),Z1817,Z1817⟩,(R u119 Z2889 119),Z4178⟩,⟨⟨Z1032,Z6245,Z1032,Z1032⟩,⟨(R u119 (R u101 Z1998 101) 119),Z7558,(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,(R u110 Z3194 110),(R Z4396 u112 112)⟩⟩,⟨⟨⟨Z184,(R Z4662 u112 112),Z184,Z184⟩,⟨(R u91 Z1380 91),Z6803,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2401,Z3591⟩,⟨⟨Z593,(R (R Z4861 u8 8) u112 112),Z593,Z593⟩,⟨Z1546,Z6983,Z1546,Z1546⟩,(R u116 Z2695 116),(R Z4004 u8 8)⟩,⟨⟨(R u80 Z817 80),Z5982,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1857,Z7235,Z1857,Z1857⟩,Z2946,Z4232⟩,⟨⟨Z1140,Z6456,Z1140,Z1140⟩,⟨Z2112,(R Z7666 u128 128),Z2112,Z2112⟩,Z3270,Z4466⟩⟩,⟨⟨⟨Z297,Z4712,Z297,Z297⟩,⟨(R u27 Z1399 27),Z6840,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2558,Z3696⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z4902 u8 8),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u91 Z1596 91),(R Z7015 u128 128),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R Z2779 u22 22) u38 38),(R Z4036 u8 8)⟩,⟨⟨Z927,Z6046,Z927,Z927⟩,⟨(R u101 Z1894 101),Z7311,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2980 121),Z4304⟩,⟨⟨Z1206,Z6560,Z1206,Z1206⟩,⟨Z2170,Z7736,Z2170,Z2170⟩,Z3326,Z4516⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z4773 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u21 Z1455 21),(R Z6890 u71 71),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2586,Z3792⟩,⟨⟨(R u80 Z700 80),(R Z5431 u22 22),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1712,(R Z7108 u71 71),Z1712,Z1712⟩,(R u119 Z2841 119),Z4112⟩,⟨⟨Z989,(R Z6114 u71 71),Z989,Z989⟩,⟨(R u101 Z1938 101),Z7512,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u116 Z3093 116),(R (R Z4344 u22 22) u112 112)⟩,⟨⟨Z1241,Z6726,Z1241,Z1241⟩,(R u108 Z2265 108),Z3433,Z4550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4574,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1247,(R Z6734 u71 71),Z1247,Z1247⟩,(R (R u108 Z2274 108) u112 112),Z3443⟩,⟨⟨Z459,(R Z4782 u8 8),Z459,Z459⟩,⟨(R Z1498 u85 85),Z6903,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R Z2618 u52 52),Z3830⟩,⟨⟨(R u80 Z708 80),(R (R Z5490 u22 22) u112 112),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1761 u66 66),(R Z7119 u71 71),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u119 Z2855 119),(R Z4130 u22 22)⟩,⟨⟨(R Z1014 u52 52),(R Z6150 u71 71),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1959 37),Z7522,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z3136 121),(R Z4356 u22 22)⟩⟩,⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4634,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1347,(R Z6763 u128 128),Z1347,Z1347⟩,(R (R u110 Z2378 110) u112 112),Z3546⟩,⟨⟨(R u91 Z554 91),(R Z4839 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1533,Z6954,Z1533,Z1533⟩,(R u116 Z2684 116),(R Z3980 u8 8)⟩,⟨⟨(R u80 Z754 80),(R Z5847 u112 112),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1831,(R (R Z7166 u71 71) u128 128),Z1831,Z1831⟩,(R u116 Z2904 116),(R Z4194 u22 22)⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),Z6276,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R (R Z2034 u8 8) u38 38),Z7638,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R Z3206 u128 128),Z4420⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4672 u112 112),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u91 Z1385 91),Z6821,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2431 u112 112),Z3620⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R Z4880 u8 8),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u27 Z1558 27),Z6992,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2700,(R Z4014 u8 8)⟩,⟨⟨(R (R u80 Z828 80) u112 112),Z5993,(R (R u80 Z828 80) u112 112),(R (R u80 Z828 80) u112 112)⟩,⟨(R u116 Z1863 116),Z7243,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u57 Z2953 57),(R Z4254 u22 22)⟩,⟨⟨(R Z1145 u85 85),Z6496,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z7692,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,Z3275,(R Z4486 u112 112)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z4722,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1404 27),Z6851,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2567 u52 52),Z3756⟩,⟨⟨Z668,Z5145,Z668,Z668⟩,⟨(R Z1627 u16 16),(R Z7043 u71 71),(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2797,(R Z4046 u8 8)⟩,⟨⟨(R Z935 u66 66),Z6066,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u101 Z1899 101),Z7343,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4314 u22 22)⟩,⟨⟨(R (R Z1225 u8 8) u22 22),(R Z6626 u128 128),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u108 Z2203 108),Z7760,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3339,(R Z4526 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4582,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1253,(R Z6739 u71 71),Z1253,Z1253⟩,(R u110 (R u101 Z2304 101) 110),Z3463⟩,⟨⟨Z497,(R (R Z4792 u8 8) u112 112),Z497,Z497⟩,⟨Z1503,Z6909,Z1503,Z1503⟩,(R u119 (R u116 Z2626 116) 119),Z3859⟩,⟨⟨(R u110 (R u80 Z712 80) 110),(R Z5504 u22 22),(R u110 (R u80 Z712 80) 110),(R u110 (R u80 Z712 80) 110)⟩,⟨Z1773,(R Z7128 u71 71),Z1773,Z1773⟩,Z2859,Z4148⟩,⟨⟨(R u116 Z1022 116),Z6178,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u37 Z1971 37),(R Z7530 u128 128),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z3144 121),(R Z4364 u22 22)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4648,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1357,Z6770,Z1357,Z1357⟩,Z2382,Z3568⟩,⟨⟨Z560,(R Z4847 u8 8),Z560,Z560⟩,⟨Z1539,Z6972,Z1539,Z1539⟩,(R u116 Z2688 116),(R Z3988 u8 8)⟩,⟨⟨(R u80 Z805 80),Z5954,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u116 Z1850 116),Z7207,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u57 Z2924 57),Z4210⟩,⟨⟨Z1133,Z6366,Z1133,Z1133⟩,⟨(R Z2059 u112 112),Z7647,(R Z2059 u112 112),(R Z2059 u112 112)⟩,(R u119 Z3257 119),(R Z4442 u112 112)⟩⟩,⟨⟨⟨Z247,Z4688,Z247,Z247⟩,⟨(R u91 Z1390 91),Z6829,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R (R Z2457 u16 16) u44 44) u46 46),Z3654⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R (R Z4885 u8 8) u112 112),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u91 Z1580 91),(R Z7000 u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u119 (R u101 Z2738 101) 119),(R (R Z4022 u8 8) u112 112)⟩,⟨⟨Z883,Z6000,Z883,Z883⟩,⟨(R u37 Z1885 37),Z7254,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2973 121),Z4272⟩,⟨⟨(R u21 Z1151 21),(R Z6530 u128 128),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z7700,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,Z3279,Z4502⟩⟩,⟨⟨⟨(R u80 Z393 80),Z4732,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u91 Z1424 91),Z6860,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2577,Z3775⟩,⟨⟨Z676,Z5188,Z676,Z676⟩,⟨(R u80 Z1646 80),(R Z7056 u71 71),(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2803,Z4078⟩,⟨⟨(R u27 Z954 27),Z6082,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1904 101),Z7359,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4322 u22 22)⟩,⟨⟨Z1230,Z6715,Z1230,Z1230⟩,⟨(R u108 Z2251 108),Z7773,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3378,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R Z4594 u112 112),(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6747 u71 71) u128 128),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u101 Z2313 101),Z3512⟩,⟨⟨(R Z507 u66 66),(R (R Z4801 u8 8) u22 22),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1510,Z6922,Z1510,Z1510⟩,(R u116 Z2675 116),Z3863⟩,⟨⟨(R u110 Z716 110),(R Z5634 u112 112),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1813,(R (R Z7136 u71 71) u128 128),Z1813,Z1813⟩,Z2879,(R Z4164 u112 112)⟩,⟨⟨Z1029,Z6202,Z1029,Z1029⟩,⟨(R u119 (R u101 Z1987 101) 119),(R Z7538 u128 128),(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,Z3173,Z4378⟩⟩,⟨⟨⟨Z141,(R Z4656 u112 112),Z141,Z141⟩,⟨(R u27 Z1377 27),Z6796,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2389,Z3575⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4855 u8 8),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1543,Z6979,Z1543,Z1543⟩,(R u116 Z2692 116),(R Z3996 u8 8)⟩,⟨⟨(R u80 Z811 80),Z5962,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u116 Z1854 116),Z7227,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z2940 121),Z4224⟩,⟨⟨Z1137,(R Z6398 u128 128),Z1137,Z1137⟩,⟨(R u57 Z2076 57),Z7655,(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3267,Z4458⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4706,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u27 Z1396 27),Z6836,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2537,Z3689⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z4893 u8 8),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u91 Z1590 91),(R Z7008 u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2774 u38 38),(R Z4030 u8 8)⟩,⟨⟨Z920,(R Z6026 u128 128),Z920,Z920⟩,⟨(R u101 Z1891 101),Z7284,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2977 121),Z4298⟩,⟨⟨(R u119 Z1183 119),Z6538,(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R u110 Z2160 110),(R Z7726 u128 128),(R u110 Z2160 110),(R u110 Z2160 110)⟩,Z3283,Z4510⟩⟩,⟨⟨⟨(R u80 Z399 80),(R Z4765 u8 8),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u91 Z1429 91),(R Z6882 u128 128),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u116 Z2581 116),Z3784⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z5418 u22 22),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z7086 u71 71),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u119 Z2837 119),Z4106⟩,⟨⟨(R u91 Z971 91),(R Z6100 u128 128),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1935 101),Z7502,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R (R Z3076 u44 44) u52 52),(R Z4332 u22 22)⟩,⟨⟨Z1236,Z6721,Z1236,Z1236⟩,⟨(R u108 Z2259 108),(R Z7811 u128 128),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3388,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4616,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1329,Z6755,Z1329,Z1329⟩,(R u110 Z2372 110),Z3521⟩,⟨⟨(R u27 Z518 27),(R Z4826 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1527,Z6948,Z1527,Z1527⟩,(R u116 Z2680 116),Z3881⟩,⟨⟨Z739,(R Z5737 u112 112),Z739,Z739⟩,⟨Z1818,(R (R Z7144 u71 71) u128 128),Z1818,Z1818⟩,(R u119 (R u116 Z2891 116) 119),Z4180⟩,⟨⟨(R u116 Z1033 116),Z6246,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z2011,(R Z7560 u128 128),Z2011,Z2011⟩,(R u110 Z3201 110),Z4406⟩⟩,⟨⟨⟨Z186,(R Z4664 u112 112),Z186,Z186⟩,⟨(R u91 Z1381 91),(R Z6805 u128 128),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2404,Z3593⟩,⟨⟨(R u80 Z596 80),(R Z4864 u8 8),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1547,Z6984,Z1547,Z1547⟩,(R u116 Z2696 116),(R Z4006 u8 8)⟩,⟨⟨(R u80 Z820 80),Z5983,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z7237 u128 128),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u57 Z2947 57),Z4240⟩,⟨⟨Z1141,Z6458,Z1141,Z1141⟩,⟨Z2117,(R Z7681 u128 128),Z2117,Z2117⟩,Z3271,Z4468⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4714,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u27 Z1400 27),Z6843,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2560,Z3708⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z4962 u22 22),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u91 Z1597 91),(R Z7030 u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2790,(R Z4038 u8 8)⟩,⟨⟨(R Z930 u66 66),Z6048,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u101 Z1895 101),Z7312,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2981 121),Z4306⟩,⟨⟨Z1208,(R Z6566 u128 128),Z1208,Z1208⟩,⟨(R Z2193 u44 44),Z7738,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3331,Z4518⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z4776 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1470,(R Z6891 u71 71),Z1470,Z1470⟩,Z2587,Z3810⟩,⟨⟨(R u110 (R u80 Z701 80) 110),(R Z5433 u22 22),(R u110 (R u80 Z701 80) 110),(R u110 (R u80 Z701 80) 110)⟩,⟨Z1726,(R Z7110 u71 71),Z1726,Z1726⟩,(R u119 Z2849 119),Z4114⟩,⟨⟨Z1000,(R Z6122 u71 71),Z1000,Z1000⟩,⟨(R u110 (R u101 Z1939 101) 110),Z7513,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,(R u116 (R u108 Z3098 108) 116),(R Z4346 u22 22)⟩,⟨⟨Z1242,Z6728,Z1242,Z1242⟩,(R u108 Z2269 108),Z3436,Z4552⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20319 ok20319)
