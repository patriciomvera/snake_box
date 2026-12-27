import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s19917 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 130851011411976) (lf 155655) (lf 155655)) (lf 130304812884109) (lf 1761367) (lf 17114816735)) (node (node (lf 927837190347636870) (lf 8781650055176219508748) (lf 927837190347636870) (lf 927837190347636870)) (lf 1515671) (lf 6510338129) (lf 3309873)) (node (node (lf 52229017165847) (lf 107763951239216) (lf 52229017165847) (lf 52229017165847)) (lf 4362592303) (lf 15906726115) (lf 3309935)) (node (node (lf 29140078370853) (lf 130855843250256) (lf 29140078370853) (lf 29140078370853)) (lf 1712329) (lf 16175194289) (lf 107214464286772))) (node (node (node (lf 13221568645) (lf 129751499767816) (lf 13221568645) (lf 13221568645)) (lf 131404458762415) (lf 117661972889752) (lf 16980385985)) (node (node (lf 14429708439) (lf 90169483231246) (lf 14429708439) (lf 14429708439)) (lf 12953526441) (lf 15369789603) (lf 3227973)) (node (node (lf 122606352326799) (lf 7231862351899992031258) (lf 122606352326799) (lf 122606352326799)) (lf 17114325167) (lf 13429788191944845590572) (lf 3187075)) (node (node (lf 6912598055) (lf 8781650085962545086532) (lf 6912598055) (lf 6912598055)) (lf 1794243) (lf 2007157) (lf 138549740404776))) (node (node (node (lf 40134926082057) (lf 8190993956846249820172) (lf 40134926082057) (lf 40134926082057)) (lf 35737416605737) (lf 6107602973) (lf 3260681)) (node (node (lf 12416393353) (lf 8707655914397899292686) (lf 12416393353) (lf 12416393353)) (lf 68723570860061) (lf 130307497435301) (lf 3359063)) (node (node (lf 53328528793625) (lf 103365099356196) (lf 53328528793625) (lf 53328528793625)) (lf 12953559201) (lf 69826572574823) (lf 13087752250)) (node (lf 10920724719606218129416) (lf 647183) (lf 206716307144760) (lf 16107110512))) (node (node (node (lf 1269899) (lf 7231862344203410636812) (lf 1269899) (lf 1269899)) (lf 1080969475564880040) (lf 69825364418591) (lf 3408153)) (node (node (lf 4093878299) (lf 114359947362336) (lf 4093878299) (lf 4093878299)) (lf 139100906021037) (lf 15369576617) (lf 3391845)) (node (node (lf 123708011454617) (lf 8781713118765142343716) (lf 123708011454617) (lf 123708011454617)) (lf 8412670170696942895236) (lf 9372026984762097385646) (lf 878300894658461736)) (node (lf 33538393350157) (lf 1080978823360118984) (lf 8389500989) (lf 78074452492296)))) (node (node (node (node (lf 1204357) (lf 6493992579054663139336) (lf 1204357) (lf 1204357)) (lf 1062952877965025420) (lf 14967038163) (lf 140204578824415)) (node (node (lf 1234031379621265427) (lf 90169483231246) (lf 1234031379621265427) (lf 1234031379621265427)) (lf 104465954029718) (lf 1843423) (lf 3473719)) (node (node (lf 17044242358287) (lf 130853695766576) (lf 17044242358287) (lf 17044242358287)) (lf 8523341883) (lf 1941613) (lf 3539313)) (node (node (lf 99517413531813) (lf 8707709976285125509168) (lf 99517413531813) (lf 99517413531813)) (lf 876623) (lf 132507057660081) (lf 1135030264486920288))) (node (node (node (lf 1105927) (lf 8707655911099364409352) (lf 1105927) (lf 1105927)) (lf 855780697969049742) (lf 778331) (lf 139654889996480)) (node (node (lf 18143619768329) (lf 8191093037137563779086) (lf 18143619768329) (lf 18143619768329)) (lf 1414197357364871227) (lf 55531981545509) (lf 3227975)) (node (node (lf 105014032031887) (lf 122056126218266) (lf 105014032031887) (lf 105014032031887)) (lf 11806208975238779568176) (lf 139104127590605) (lf 3359103)) (node (lf 15503581351) (lf 8634058124478226382986) (lf 8121131061) (lf 138550143057966))) (node (node (node (lf 92919001325701) (lf 87970325725196) (lf 92919001325701) (lf 92919001325701)) (lf 11215908654132681343016) (lf 8389304349) (lf 3244301)) (node (node (lf 85232590831888008332066826) (lf 8707863079980758712334) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 68723839311917) (lf 7449927719) (lf 3490135)) (node (node (lf 53330676293661) (lf 129753378816036) (lf 53330676293661) (lf 53330676293661)) (lf 12953460897) (lf 61030076833839) (lf 14362894422)) (node (lf 101716705222821) (lf 16040730831) (lf 8389615723) (lf 8265042159511796252716))) (node (node (node (lf 1206988891270258698) (lf 107761535320076) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 103916265447589) (lf 140202833862871) (lf 3195163)) (node (node (lf 4093878285) (lf 107763145932836) (lf 4093878285) (lf 4093878285)) (lf 139101174472885) (lf 1080990369708572840) (lf 3408231)) (node (node (lf 1008911880453079196) (lf 122057602613296) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1468220762757857286) (lf 62129856946225) (lf 878304193461829676)) (node (lf 59927477723173) (lf 5839167571) (lf 16980549869) (lf 8190993954647226564616)))) (node (node (node (node (lf 1335431) (lf 8191093033839028895752) (lf 1335431) (lf 1335431)) (lf 26941189316623) (lf 15101255833) (lf 17114833137)) (node (node (lf 1677910035) (lf 107761669537806) (lf 1677910035) (lf 1677910035)) (lf 4362543129) (lf 15101206689) (lf 3522875)) (node (node (lf 52231030431759) (lf 129755526299716) (lf 52231030431759) (lf 52231030431759)) (lf 12953575611) (lf 59930565189677) (lf 3252619)) (node (node (lf 6641602578041397330052) (lf 8781532981377116962864) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1679555) (lf 1007733) (lf 1135033563021803622))) (node (node (node (lf 122887) (lf 8707863076682223829000) (lf 122887) (lf 122887)) (lf 8781505959783715618958) (lf 6376087579) (lf 3195139)) (node (node (lf 10330428900450345598984) (lf 103363622961166) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 137451705696443) (lf 15906676963) (lf 3293515)) (node (node (lf 7010483411371519295630) (lf 8781532969282489057306) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 11806208974138999439392) (lf 8855504637150434525356) (lf 1597451)) (node (lf 26940786663433) (lf 15906480269) (lf 7852564565) (lf 125357748158536))) (node (node (node (lf 7379454317793297612932) (lf 103363488743436) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 97318524526761) (lf 1567320846086340636) (lf 3162383)) (node (node (lf 8043492070650799079562) (lf 1261594) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 68723570745373) (lf 130857387704486) (lf 3342685)) (node (node (lf 10625756967207516225564) (lf 8191147092427720228900) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1859779) (lf 140203907735727) (lf 15436636262)) (node (lf 12416589993) (lf 16040714383) (lf 16980599019) (lf 5239505895649074839560))) (node (node (node (lf 918828892453707914) (lf 130851279847436) (lf 918828892453707914) (lf 918828892453707914)) (lf 134152768102564) (lf 140202699579551) (lf 3359011)) (node (node (lf 103914654638221) (lf 130852890460196) (lf 103914654638221) (lf 103914654638221)) (lf 103915996946589) (lf 1925227) (lf 3539303)) (node (node (lf 2617548835) (lf 122058407919676) (lf 2617548835) (lf 2617548835)) (lf 1646665) (lf 1657386792662171696) (lf 1026927928967725100)) (node (lf 97318390243469) (lf 8043744303020015894674) (lf 1139548161054703804) (lf 87970057289736)))) (node (node (node (node (lf 1597603) (lf 103363220307976) (lf 1597603) (lf 1597603)) (lf 61027123585039) (lf 14295834777) (lf 17114734785)) (node (node (lf 10671562903) (lf 130851414065166) (lf 10671562903) (lf 10671562903)) (lf 8120639513) (lf 7181475939) (lf 3522881)) (node (node (lf 105014166282395) (lf 130856782774366) (lf 105014166282395) (lf 105014166282395)) (lf 12819325103) (lf 68726792429613) (lf 3449251)) (node (node (lf 8412526040113556504708) (lf 8781532987974186729532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1695939) (lf 1666398940121808978) (lf 94568469331996))) (node (node (node (lf 11208302727) (lf 6051171644292049518604) (lf 11208302727) (lf 11208302727)) (lf 62125695688749) (lf 16846119067) (lf 3383707)) (node (node (lf 10268893321) (lf 129751902421006) (lf 10268893321) (lf 10268893321)) (lf 35738222026797) (lf 15906676933) (lf 3260753)) (node (node (lf 8191210140627843072142) (lf 107762877497376) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115557171377) (lf 1957999) (lf 13087604776)) (node (lf 31339370061833) (lf 7449747535) (lf 16443547861) (lf 138551887888456))) (node (node (node (lf 122891) (lf 130851279847436) (lf 122891) (lf 122891)) (lf 864788446912544936) (lf 69825498701911) (lf 3293455)) (node (node (lf 1286173) (lf 129752707727386) (lf 1286173) (lf 1286173)) (lf 139101174472891) (lf 16175128745) (lf 3342687)) (node (node (lf 106113677910173) (lf 8191237164420267802660) (lf 106113677910173) (lf 106113677910173)) (lf 178127595176005) (lf 9372026984762366017742) (lf 17047249022)) (node (lf 1417261) (lf 1513262256791076936) (lf 9372081034554964132026) (lf 6493884492663606050824))) (node (node (node (lf 9961593105863866925062) (lf 8191237151226128269324) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 516135) (lf 9371954918371161129118) (lf 3457321)) (node (node (lf 1302559) (lf 1704016) (lf 1302559) (lf 1302559)) (lf 9298023808194401697964) (lf 7449960547) (lf 3195245)) (node (node (lf 15235063971) (lf 129755526299716) (lf 15235063971) (lf 15235063971)) (lf 44535120437257) (lf 16175194349) (lf 1144021519279570988)) (node (lf 130304007577741) (lf 1531287650685304900) (lf 1720444884832075838) (lf 103363220307976))))) (node (node (node (node (node (lf 1161947396767301638) (lf 84671522357256) (lf 1161947396767301638) (lf 1161947396767301638)) (lf 846773498580074636) (lf 6376054867) (lf 17114718431)) (node (node (lf 927837191354310794) (lf 8781713105571002810380) (lf 927837191354310794) (lf 927837191354310794)) (lf 1564839) (lf 6510338081) (lf 3391797)) (node (node (lf 34636831121423) (lf 114361021104176) (lf 34636831121423) (lf 34636831121423)) (lf 4362592287) (lf 16846266603) (lf 3441009)) (node (node (lf 55528357437477) (lf 129757271130206) (lf 55528357437477) (lf 55528357437477)) (lf 14027399305) (lf 16175194289) (lf 1135014320964337722))) (node (node (node (lf 11074117765) (lf 130851011411976) (lf 11074117765) (lf 11074117765)) (lf 131403519221903) (lf 123159665246360) (lf 16175079617)) (node (node (lf 14429642887) (lf 6493992582353198022670) (lf 14429642887) (lf 14429642887)) (lf 12953526425) (lf 8634112179769926238370) (lf 3342661)) (node (node (lf 122608365609119) (lf 96767358402586) (lf 122608365609119) (lf 122608365609119)) (lf 17114325151) (lf 139104127639781) (lf 3219847)) (node (node (lf 11745435815) (lf 8781713136357328388164) (lf 11745435815) (lf 11745435815)) (lf 1925315) (lf 8389599349) (lf 109962706092076))) (node (node (node (lf 1188989885655097350) (lf 8707502790911056789516) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 62125695672361) (lf 8389402709) (lf 3326217)) (node (node (lf 828750302635278472) (lf 8191237152325639897102) (lf 828750302635278472) (lf 828750302635278472)) (lf 35738221977645) (lf 9003074083391570215076) (lf 3408215)) (node (node (lf 53330676293663) (lf 107763145932836) (lf 53330676293663) (lf 53330676293663)) (lf 106115288670369) (lf 62129856897071) (lf 13087801408)) (node (lf 92919941079177) (lf 7449862223) (lf 25233924152) (lf 16912449656))) (node (node (node (lf 1155085) (lf 8191093036038052151308) (lf 1155085) (lf 1155085)) (lf 1080969475564863656) (lf 105785658228184424664186958) (lf 3490073)) (node (node (lf 33537319477261) (lf 129753110380576) (lf 33537319477261) (lf 33537319477261)) (lf 139100906021021) (lf 16174882985) (lf 3457381)) (node (node (lf 864779649745649816) (lf 103365904662576) (lf 864779649745649816) (lf 864779649745649816)) (lf 8412670172895966150788) (lf 9372022478413690945710) (lf 1026927928699289640)) (node (lf 59927477755949) (lf 1080987069898670284) (lf 14020088513050675347516) (lf 6051171642093026263048)))) (node (node (node (node (lf 1335429) (lf 6936714436824497684488) (lf 1335429) (lf 1335429)) (lf 1062952877763625100) (lf 14967038103) (lf 140204578824383)) (node (node (lf 10403111059) (lf 1163278) (lf 10403111059) (lf 10403111059)) (lf 4362543157) (lf 15101321377) (lf 3506487)) (node (node (lf 34636696870927) (lf 107764756545596) (lf 34636696870927) (lf 34636696870927)) (lf 4228243487) (lf 62129722712165) (lf 3359091)) (node (node (lf 125905692598437) (lf 7674728336952530599984) (lf 125905692598437) (lf 125905692598437)) (lf 876635) (lf 1974481) (lf 1080989267981631588))) (node (node (node (lf 1006706695) (lf 8191237149027105013768) (lf 1006706695) (lf 1006706695)) (lf 1071961176731410598) (lf 745555) (lf 139654084690112)) (node (node (lf 31338296188937) (lf 8707601871202370748430) (lf 31338296188937) (lf 31338296188937)) (lf 105016045559963) (lf 64328745918533) (lf 3342663)) (node (node (lf 122606218076303) (lf 8707655920994969059354) (lf 122606218076303) (lf 122606218076303)) (lf 11806208975238779568160) (lf 139104127590573) (lf 3383707)) (node (lf 8486285992611741450374) (lf 15906513101) (lf 8389566565) (lf 109963242962996))) (node (node (node (lf 756688309476966532) (lf 90169349013516) (lf 756688309476966532) (lf 756688309476966532)) (lf 11216124826914795126824) (lf 1567320846489043028) (lf 3260685)) (node (node (lf 85232590957989897477251082) (lf 8781713106670514438158) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 68723839311901) (lf 1612349146651181094) (lf 3539287)) (node (node (lf 53330676293657) (lf 130852890460196) (lf 53330676293657) (lf 53330676293657)) (lf 7121298999747529801888) (lf 69826438291503) (lf 15033524320)) (node (lf 97318121808009) (lf 14027448463) (lf 8389615675) (lf 8855446056262632734764))) (node (node (node (lf 774704907278172292) (lf 114358605185036) (lf 774704907278172292) (lf 774704907278172292)) (lf 103366442524836) (lf 140202833862815) (lf 3440927)) (node (node (lf 88521223397517) (lf 114360215797796) (lf 88521223397517) (lf 88521223397517)) (lf 106115557073053) (lf 126459139653800) (lf 3424615)) (node (node (lf 1008911880453079192) (lf 129754184122416) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1468229558850879494) (lf 62129856716849) (lf 878307491996762156)) (node (lf 59926403915789) (lf 6107619411) (lf 16980549821) (lf 8707502788712033533960)))) (node (node (node (node (lf 1597575) (lf 8707601867903835865096) (lf 1597575) (lf 1597575)) (lf 61027123601455) (lf 14430052505) (lf 17114833121)) (node (node (lf 2080579607) (lf 114358739402766) (lf 2080579607) (lf 2080579607)) (lf 8120705081) (lf 1843361) (lf 3350935)) (node (node (lf 86441664369572614550798358) (lf 130855037943876) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12953575599) (lf 68727060930661) (lf 3375481)) (node (node (lf 8412526040113757855906) (lf 8707800048277673082928) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1794253) (lf 1007715) (lf 1135039060579942512))) (node (node (node (lf 319495) (lf 8781650052977196253192) (lf 319495) (lf 319495)) (lf 1071961176664227982) (lf 14967070931) (lf 3252619)) (node (node (lf 1261038684137005064) (lf 107761669537806) (lf 1261038684137005064) (lf 1261038684137005064)) (lf 1126004373065261210) (lf 15369789637) (lf 3178833)) (node (node (lf 8191075032088930599054) (lf 90170691190816) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115691421873) (lf 9298240007368015970476) (lf 13087473688)) (node (lf 31339370061861) (lf 1695823) (lf 16980549861) (lf 126457259802696))) (node (node (node (lf 900812294652502150) (lf 107761535320076) (lf 900812294652502150) (lf 900812294652502150)) (lf 106114751783085) (lf 1567320846488993820) (lf 3211535)) (node (node (lf 8043618172539944263818) (lf 96767358402586) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 106115557187765) (lf 16175128805) (lf 3162463)) (node (node (lf 10625756967207516225560) (lf 8707655926492527198244) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 1613893) (lf 140203773485231) (lf 16107724912)) (node (lf 11879653513) (lf 1712209) (lf 16980599003) (lf 76974940848136))) (node (node (node (lf 7527046286980775231620) (lf 7231916387398939181068) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 516153) (lf 9371954918371161194702) (lf 3375401)) (node (node (lf 87971467575436) (lf 1441840) (lf 87971467575436) (lf 87971467575436)) (lf 139100905971885) (lf 7449976939) (lf 3391851)) (node (node (lf 6644080675) (lf 129754989428796) (lf 6644080675) (lf 6644080675)) (lf 5436416069) (lf 1657386792661942320) (lf 1080971124496269356)) (node (lf 130304007577765) (lf 1744981) (lf 2089087) (lf 90169080578056)))) (node (node (node (node (lf 7158066364012550996100) (lf 107761266884616) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11142328850567662002214) (lf 15101141145) (lf 17114603713)) (node (node (lf 10268893319) (lf 6936669404126758780942) (lf 10268893319) (lf 10268893319)) (lf 12953526453) (lf 7181492323) (lf 3547567)) (node (node (lf 122606352326811) (lf 130857722298476) (lf 122606352326811) (lf 122606352326811)) (lf 12819325087) (lf 13429788193594314408036) (lf 3473785)) (node (node (lf 8412526040113757855876) (lf 8707800059272789360708) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1794255) (lf 2056437) (lf 109961632350236))) (node (node (node (lf 10134610055) (lf 78074720927756) (lf 10134610055) (lf 10134610055)) (lf 35737416622121) (lf 6510305365) (lf 3178761)) (node (node (lf 101715631349897) (lf 130851414065166) (lf 101715631349897) (lf 101715631349897)) (lf 68723839311931) (lf 15906676901) (lf 3293521)) (node (node (lf 1318945) (lf 130852622024736) (lf 1318945) (lf 1318945)) (lf 106115557171361) (lf 62129856929895) (lf 13087637548)) (node (lf 10920724719606218145828) (lf 5436465167) (lf 16443547829) (lf 139651399532616))) (node (node (node (lf 221195) (lf 90169349013516) (lf 221195) (lf 221195)) (lf 8855301943827497320616) (lf 53332690001951) (lf 3326223)) (node (node (lf 18143888236557) (lf 130852219371546) (lf 18143888236557) (lf 18143888236557)) (lf 103916399665325) (lf 15503794345) (lf 3514795)) (node (node (lf 106113677910169) (lf 8707745998485074772004) (lf 106113677910169) (lf 106113677910169)) (lf 8412670172896167502018) (lf 9372026984762366017710) (lf 878296495940796446)) (node (lf 33538393350181) (lf 1513271052884099144) (lf 2072701) (lf 7231754255613330292744))) (node (node (node (lf 9961593105864873598986) (lf 8781532961585907662860) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 1396149973103722518) (lf 9371954918370892693662) (lf 3440943)) (node (node (lf 18144022454287) (lf 1818718) (lf 18144022454287) (lf 18144022454287)) (lf 9298023808194401697948) (lf 8255299691) (lf 3244397)) (node (node (lf 124255955353763) (lf 130855037943876) (lf 124255955353763) (lf 124255955353763)) (lf 1646789) (lf 132507192107217) (lf 1135014320159031342)) (node (lf 103915460010125) (lf 14295916741) (lf 1720444884831944766) (lf 107761266884616))))) (node (node (node (node (node (lf 1106053) (lf 7231817306008113594376) (lf 1106053) (lf 1106053)) (lf 1062952877965025444) (lf 6376054807) (lf 17114718399)) (node (node (lf 7600842271574514024582) (lf 84671925010446) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1564823) (lf 53332689952801) (lf 3359031)) (node (node (lf 52229017165839) (lf 122057602613296) (lf 52229017165839) (lf 52229017165839)) (lf 8523358271) (lf 16040943843) (lf 3457393)) (node (node (lf 55528894308389) (lf 130856782774366) (lf 55528894308389) (lf 55528894308389)) (lf 1646729) (lf 1974509) (lf 1144021520219095098))) (node (node (node (lf 13221601413) (lf 7231916385199915925512) (lf 13221601413) (lf 13221601413)) (lf 131403384938639) (lf 123159531028632) (lf 139654890127584)) (node (node (lf 7895918115861830975622) (lf 7231862345302922264590) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416524441) (lf 1876069) (lf 3162439)) (node (node (lf 87421577519247) (lf 107762474844186) (lf 87421577519247) (lf 87421577519247)) (lf 1581121) (lf 139104396091621) (lf 3391869)) (node (node (lf 15503532199) (lf 8781713142954398154832) (lf 15503532199) (lf 15503532199)) (lf 1925339) (lf 8121131109) (lf 123156845821996))) (node (node (node (lf 1188989886728839174) (lf 8781289767206029213708) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 62126769446957) (lf 6510256157) (lf 3178765)) (node (node (lf 1269787) (lf 8707745986390446866446) (lf 1269787) (lf 1269787)) (lf 35738221977629) (lf 1892455) (lf 3424599)) (node (node (lf 35736342732825) (lf 114360215797796) (lf 35736342732825) (lf 35736342732825)) (lf 12953526449) (lf 69826572574767) (lf 13423370312)) (node (lf 11879653543) (lf 6375989263) (lf 2056315) (lf 900803496411463704))) (node (node (node (lf 147336437276682) (lf 8707601870102859120652) (lf 147336437276682) (lf 147336437276682)) (lf 11363716799950966136868) (lf 105784551419033653416149022) (lf 3522841)) (node (node (lf 2214830093) (lf 1343524) (lf 2214830093) (lf 2214830093)) (lf 106115557138605) (lf 131956832239816) (lf 3539301)) (node (node (lf 1008894837821505688) (lf 107763951239216) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 6912925769) (lf 1974385) (lf 878297596391964716)) (node (lf 59926672416781) (lf 1080987069898670280) (lf 16980599021) (lf 78074452492296)))) (node (node (node (node (lf 1597573) (lf 7231862342004387381256) (lf 1597573) (lf 1597573)) (lf 8707709976289488437388) (lf 122060220809366) (lf 140203773386943)) (node (node (lf 14161240211) (lf 96766553096206) (lf 14161240211) (lf 14161240211)) (lf 8120639541) (lf 15101321377) (lf 3522871)) (node (node (lf 52228882915343) (lf 130854501072956) (lf 52228882915343) (lf 52228882915343)) (lf 8523341871) (lf 68727060930667) (lf 3391859)) (node (node (lf 125906229469349) (lf 8191237171017337569328) (lf 125906229469349) (lf 125906229469349)) (lf 1486246157188972554) (lf 1974449) (lf 125357412778084))) (node (node (node (lf 73735) (lf 8707745983091911983112) (lf 73735) (lf 73735)) (lf 1071953480082833550) (lf 1007707) (lf 138554573062336)) (node (node (lf 1261025489527685128) (lf 8781388847497343172622) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 138001394393243) (lf 59930162274341) (lf 3162443)) (node (node (lf 122606218043535) (lf 8191237158922709663770) (lf 122606218043535) (lf 122606218043535)) (lf 11806208975238779502624) (lf 9298240007368016167116) (lf 3441023)) (node (lf 1384489) (lf 15906480325) (lf 8389566549) (lf 131954281152576))) (node (node (node (lf 900803497552822404) (lf 1146892) (lf 900803497552822404) (lf 900803497552822404)) (lf 11216124835161333678124) (lf 1567305452923551772) (lf 3293453)) (node (node (lf 102815008792731) (lf 87971265249306) (lf 102815008792731) (lf 102815008792731)) (lf 68723570810925) (lf 16040911075) (lf 3195229)) (node (node (lf 10625756950164884652056) (lf 6936768495413189017636) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1614019) (lf 110621361578709332567638062) (lf 15033983072)) (node (lf 11879653541) (lf 16040845519) (lf 8523833403) (lf 900825486644019264))) (node (node (node (lf 918820095354028164) (lf 122055186694156) (lf 918820095354028164) (lf 918820095354028164)) (lf 1098981675520925860) (lf 140202699612375) (lf 3277089)) (node (node (lf 103914654638235) (lf 122056797306916) (lf 103914654638235) (lf 103914654638235)) (lf 139101174472877) (lf 131956832010408) (lf 3457383)) (node (node (lf 1008911880453062808) (lf 107764756545596) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1468229559387750406) (lf 62129722499121) (lf 954870334929666092)) (node (lf 59927477723149) (lf 5839151123) (lf 16980484285) (lf 8781289765007005958152)))) (node (node (node (node (lf 1335443) (lf 8781388844198808289288) (lf 1335443) (lf 1335443)) (lf 61026184060943) (lf 15101239497) (lf 17114833089)) (node (node (lf 5838675991) (lf 122055320911886) (lf 5838675991) (lf 5838675991)) (lf 3825541145) (lf 15101206689) (lf 3375425)) (node (node (lf 88521357615255) (lf 129756331606096) (lf 88521357615255) (lf 88521357615255)) (lf 12953575583) (lf 62129722662957) (lf 3408249)) (node (node (lf 8412490009117514285188) (lf 8707863098672456384560) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1925325) (lf 1007699) (lf 138551552344184))) (node (node (node (lf 9597689991) (lf 8781713103371979554824) (lf 9597689991) (lf 9597689991)) (lf 1450033) (lf 16846151899) (lf 3514795)) (node (node (lf 88520954929289) (lf 114358739402766) (lf 88520954929289) (lf 88520954929289)) (lf 1548349) (lf 15369789605) (lf 3211601)) (node (node (lf 8191210140627843104918) (lf 96767761055776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12953575601) (lf 9298226494919463764140) (lf 13087506460)) (node (lf 26940786647049) (lf 663631) (lf 16980549845) (lf 131954818023496))) (node (node (node (lf 900812294652502148) (lf 122055186694156) (lf 900812294652502148) (lf 900812294652502148)) (lf 106114751783081) (lf 1826911) (lf 3244303)) (node (node (lf 8043618171440365453450) (lf 103364428267546) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 106115557187757) (lf 15504023753) (lf 3211615)) (node (node (lf 10625756967207516209176) (lf 8781442902787499622436) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 55531042054213) (lf 140203773452463) (lf 1597560)) (node (lf 12416524425) (lf 62128917192777) (lf 16980598971) (lf 6051162634893771505672))) (node (node (node (lf 1171471) (lf 8191147079233580695564) (lf 1171471) (lf 1171471)) (lf 466983) (lf 8265145767599913156766) (lf 3408169)) (node (node (lf 103364630364300) (lf 1540156) (lf 103364630364300) (lf 103364630364300)) (lf 139100905971869) (lf 7315742819) (lf 3441003)) (node (node (lf 1306097770557636643) (lf 114362363281476) (lf 1306097770557636643) (lf 1306097770557636643)) (lf 4899512329) (lf 1657386792527724592) (lf 107213927415852)) (node (lf 103915728511117) (lf 5704933445) (lf 69827243663455) (lf 1114120)))) (node (node (node (node (lf 9463472261) (lf 114358336749576) (lf 9463472261) (lf 9463472261)) (lf 97318524477583) (lf 123159665344712) (lf 16980517089)) (node (node (lf 14429659287) (lf 8191048001141289992206) (lf 14429659287) (lf 14429659287)) (lf 12416622761) (lf 13060772241828668530722) (lf 3178821)) (node (node (lf 88521357582479) (lf 90170288537626) (lf 88521357582479) (lf 88521357582479)) (lf 17114325179) (lf 13429734148749317144620) (lf 3506553)) (node (node (lf 3154452519) (lf 8781587035567761784900) (lf 3154452519) (lf 3154452519)) (lf 1925327) (lf 2056419) (lf 123155772080156))) (node (node (node (lf 11208351879) (lf 6493893502061884063756) (lf 11208351879) (lf 11208351879)) (lf 62125695688745) (lf 8389402715) (lf 3211529)) (node (node (lf 10805780617) (lf 7231916388498450808846) (lf 10805780617) (lf 10805780617)) (lf 68723570860085) (lf 16443547845) (lf 3342673)) (node (node (lf 18144022470681) (lf 8707655924293503942688) (lf 18144022470681) (lf 18144022470681)) (lf 106115557105825) (lf 69826572574827) (lf 13087653934)) (node (lf 10920688686960707141640) (lf 778319) (lf 16443416757) (lf 123159664394326))) (node (node (node (lf 1155211) (lf 6493992581253686394892) (lf 1155211) (lf 1155211)) (lf 1080961229026328744) (lf 69825498701855) (lf 3391763)) (node (node (lf 2214830107) (lf 1310752) (lf 2214830107) (lf 2214830107)) (lf 103916399665309) (lf 16175112393) (lf 3342691)) (node (node (lf 106113677893785) (lf 8781532974780047196196) (lf 106113677893785) (lf 106113677893785)) (lf 7822338331541218279556) (lf 8855513644349823500462) (lf 1135014319085289502)) (node (lf 26941055082509) (lf 1513271053890756686) (lf 8389615725) (lf 8707493781512778776584))) (node (node (node (lf 783713206178758790) (lf 8707800028486463782924) (lf 783713206178758790) (lf 783713206178758790)) (lf 1564857) (lf 9371950412022486253726) (lf 3522863)) (node (node (lf 52229017165851) (lf 1933420) (lf 52229017165851) (lf 52229017165851)) (lf 9298023808193998979228) (lf 13355992209000642732130) (lf 3309933)) (node (node (lf 1351717) (lf 122059750096976) (lf 1351717) (lf 1351717)) (lf 13490495625) (lf 132507192107185) (lf 1026927929504596020)) (node (lf 130304812884133) (lf 16443416773) (lf 1720444884026638398) (lf 122054918258696))))) (node (node (node (node (node (lf 1138821) (lf 90169080578056) (lf 1138821) (lf 1138821)) (lf 1062946280693858444) (lf 1540282755446358038) (lf 17114587327)) (node (node (lf 5570256915) (lf 87970459942926) (lf 5570256915) (lf 5570256915)) (lf 1368215) (lf 6510223393) (lf 3424567)) (node (node (lf 52231030448159) (lf 129754184122416) (lf 52231030448159) (lf 52231030448159)) (lf 4228341807) (lf 16846282987) (lf 3482023)) (node (node (lf 55528894341157) (lf 130857722298476) (lf 55528894341157) (lf 55528894341157)) (lf 745551) (lf 16175177905) (lf 1135024766928781398))) (node (node (node (lf 13221798021) (lf 8191147077034557440008) (lf 13221798021) (lf 13221798021)) (lf 131404458745999) (lf 1794139) (lf 139654890127552)) (node (node (lf 1253401) (lf 7674584203072756809742) (lf 1253401) (lf 1253401)) (lf 864792845361676440) (lf 59930162520133) (lf 3211591)) (node (node (lf 122606218076311) (lf 114359544709146) (lf 122606218076311) (lf 122606218076311)) (lf 35738221944865) (lf 139104396091565) (lf 3416479)) (node (lf 11745419399) (lf 1794187) (lf 8121131093) (lf 131952938975276))) (node (node (node (lf 1188989886728962057) (lf 84671790792716) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 62126769446953) (lf 8389402653) (lf 3195149)) (node (node (lf 50029859659795) (lf 8781532962685419290638) (lf 50029859659795) (lf 50029859659795)) (lf 68723839311925) (lf 7449927779) (lf 3473751)) (node (node (lf 53328528777241) (lf 122056797306916) (lf 53328528777241) (lf 53328528777241)) (lf 12953526433) (lf 69826438324327) (lf 14228676692)) (node (lf 11342766217) (lf 7449731087) (lf 8523849851) (lf 8264916049926136627228))) (node (node (node (lf 147337511018506) (lf 96766418878476) (lf 147337511018506) (lf 147337511018506)) (lf 1387172460931514421) (lf 105785658228184424664121374) (lf 3162395)) (node (node (lf 4093911069) (lf 96768029491236) (lf 4093911069) (lf 4093911069)) (lf 106115557138589) (lf 131956832239784) (lf 3359079)) (node (node (lf 8265006124671624773784) (lf 114361021104176) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1468229559387799624) (lf 62129856946257) (lf 878300894926897196)) (node (lf 33538124849165) (lf 1080987069898653896) (lf 16980598973) (lf 7231763262812585050120)))) (node (node (node (node (lf 1204359) (lf 7674584199774221926408) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 14430150809) (lf 1148555359906676926)) (node (node (lf 1237015) (lf 103363622961166) (lf 1237015) (lf 1237015)) (lf 4362543145) (lf 1843409) (lf 3359035)) (node (node (lf 52228882882575) (lf 122058944790596) (lf 52228882882575) (lf 52228882882575)) (lf 8523341855) (lf 62129722712109) (lf 3473779)) (node (node (lf 125906229502117) (lf 8707746005082144538672) (lf 125906229502117) (lf 125906229502117)) (lf 1695949) (lf 16174948529) (lf 1135032463510175844))) (node (node (node (lf 1543626759) (lf 8781532959386884407304) (lf 1543626759) (lf 1543626759)) (lf 1071961176731410574) (lf 745499) (lf 3162371)) (node (node (lf 1261038684137005078) (lf 96766553096206) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 104466222637210) (lf 13134604257418382426148) (lf 3195211)) (node (node (lf 122608365592719) (lf 8707745992987516633114) (lf 122608365592719) (lf 122608365592719)) (lf 11806208975238511067168) (lf 9298240007368016167084) (lf 3539327)) (node (lf 22542605918217) (lf 13758931085) (lf 8389566517) (lf 123158724870216))) (node (node (node (lf 900812293645844612) (lf 96766418878476) (lf 900812293645844612) (lf 900812293645844612)) (lf 11216124835161333661736) (lf 1567320846489042972) (lf 3326221)) (node (node (lf 6862900449933387776138) (lf 90170288537626) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 68723570810909) (lf 16040911015) (lf 3277149)) (node (node (lf 87046201075363972919820312) (lf 7231916400593078714404) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 1728707) (lf 132507192058031) (lf 15302418532)) (node (lf 11342749833) (lf 14966972559) (lf 17114833147) (lf 8855446071655795523656))) (node (node (node (lf 918828891447050372) (lf 129751768203276) (lf 918828891447050372) (lf 918828891447050372)) (lf 134153036562613) (lf 140202699579599) (lf 3326241)) (node (node (lf 103914386186381) (lf 129753378816036) (lf 103914386186381) (lf 103914386186381)) (lf 139101174472861) (lf 131956697792680) (lf 3506535)) (node (node (lf 1335331) (lf 114361826410556) (lf 1335331) (lf 1335331)) (lf 1468229559387799558) (lf 1657386792662171728) (lf 1008913530458210348)) (node (lf 103915728511141) (lf 14430150867) (lf 139104664527037) (lf 84671522357256)))) (node (node (node (node (lf 1597587) (lf 96766150443016) (lf 1597587) (lf 1597587)) (lf 61026049777679) (lf 15101239449) (lf 17114734817)) (node (node (lf 5838725143) (lf 129751902421006) (lf 5838725143) (lf 5838725143)) (lf 8120639529) (lf 6913040483) (lf 3440961)) (node (node (lf 88521357615247) (lf 129757271130206) (lf 88521357615247) (lf 88521357615247)) (lf 17114341567) (lf 68727060930605) (lf 3424633)) (node (node (lf 8412526037914533249156) (lf 8781650074967428808752) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1679499) (lf 811091) (lf 131951596797976))) (node (node (node (lf 10134560903) (lf 78074720927756) (lf 10134560903) (lf 10134560903)) (lf 26941189365801) (lf 14967070875) (lf 3547567)) (node (node (lf 10805780631) (lf 122055320911886) (lf 10805780631) (lf 10805780631)) (lf 35738222026805) (lf 16443613413) (lf 3244369)) (node (node (lf 8191210140627843104910) (lf 103364830920736) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 12953575585) (lf 9298240007367613317292) (lf 13087522846)) (node (lf 31338833158153) (lf 6376005711) (lf 16980549813) (lf 13422755912))) (node (node (node (lf 106507) (lf 129751768203276) (lf 106507) (lf 106507)) (lf 106114751766697) (lf 53332690034775) (lf 3260687)) (node (node (lf 8043618172539877081226) (lf 107762474844186) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 106115557187741) (lf 15504023721) (lf 3318163)) (node (node (lf 88521357631641) (lf 8707709969688055742500) (lf 88521357631641) (lf 88521357631641)) (lf 178126521434181) (lf 140203773255855) (lf 16913031292)) (node (lf 6789194545579406164104) (lf 12396716473473078771784) (lf 17114816699) (lf 76974940848136))) (node (node (node (lf 9961593097067773902854) (lf 8707655913298387664908) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 466967) (lf 9371954918371161194654) (lf 3424553)) (node (node (lf 103364831715468) (lf 1605700) (lf 103364831715468) (lf 103364831715468)) (lf 139100905906333) (lf 8255283307) (lf 3178861)) (node (node (lf 11208532131) (lf 122058944790596) (lf 11208532131) (lf 11208532131)) (lf 5436416009) (lf 16175194349) (lf 1135014320024813612)) (node (lf 130304812916909) (lf 7852433477) (lf 69827243532351) (lf 96766150443016)))) (node (node (node (node (lf 11074084997) (lf 122054918258696) (lf 11074084997) (lf 11074084997)) (lf 105015240155279) (lf 123159665344664) (lf 16980517057)) (node (node (lf 14429642899) (lf 87970459942926) (lf 14429642899) (lf 14429642899)) (lf 12416622745) (lf 15504023779) (lf 3195205)) (node (node (lf 105014166282383) (lf 6493992588950267789338) (lf 105014166282383) (lf 105014166282383)) (lf 12819226783) (lf 13429788193594314407980) (lf 3539321)) (node (node (lf 6912548903) (lf 8707863109667572662340) (lf 6912548903) (lf 6912548903)) (lf 1695883) (lf 137455329886418) (lf 109962437656616))) (node (node (node (lf 1122313) (lf 7231763265011608305676) (lf 1122313) (lf 1122313)) (lf 62126769446959) (lf 6510305309) (lf 3227913)) (node (node (lf 12416458905) (lf 8191147080333092323342) (lf 12416458905) (lf 12416458905)) (lf 68723570860077) (lf 15369543845) (lf 3391829)) (node (node (lf 53328528793629) (lf 96768029491236) (lf 53328528793629) (lf 53328528793629)) (lf 12953559217) (lf 62129856929839) (lf 13087703092)) (node (lf 10920724719606218145800) (lf 909391) (lf 25233924212) (lf 126458870415456))) (node (node (node (lf 1171595) (lf 6936714439023520940044) (lf 1171595) (lf 1171595)) (lf 1080969475564880044) (lf 52232909938719) (lf 3375385)) (node (node (lf 1946378253) (lf 103364830920736) (lf 1946378253) (lf 1946378253)) (lf 103916399599773) (lf 16175112361) (lf 3375461)) (node (node (lf 123708011454621) (lf 8707863092075386617892) (lf 123708011454621) (lf 123708011454621)) (lf 8412634141899923931268) (lf 9372026984762365821102) (lf 878296496611885096)) (node (lf 59926672416805) (lf 1513271053890756680) (lf 8389566573) (lf 8781280757807751200776))) (node (node (node (lf 927828394254614662) (lf 8707863078881247084556) (lf 927828394254614662) (lf 927828394254614662)) (lf 1515687) (lf 1843297) (lf 3178801)) (node (node (lf 18144022421519) (lf 1949806) (lf 18144022421519) (lf 18144022421519)) (lf 4362592315) (lf 16040960235) (lf 3285391)) (node (node (lf 55528088969251) (lf 129756331606096) (lf 55528088969251) (lf 55528088969251)) (lf 13490495625) (lf 1974511) (lf 1080971125033140276)) (node (lf 130303739076749) (lf 134154714497220) (lf 17114816751) (lf 129751499767816))))))
set_option maxRecDepth 524288 in
private def p19917 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29ea370c3d114d912361e6848c8dbb0f4452d40c980b6032236dc05d13d5032e02d80ca80f7016403d407780b201da34dc2ff1351019602b806480d3015c0344693879e29ba348c69b0d2119f634d867c8ccb1a6c33246878e321a1a32dc6930cb50e36391838c80071c8c00146c98db61b22369c7070dc51ac6393870c8d131c9c34440898e4e0222357c7270e491ab639386e082eb1cac0ba46a98e221aa232ec7210cb918be390862e8d171c8436945998e1e166227ec6f509f91a2637984fc893b1b7424e438d8d5e0e32338c6b107191976356838c84f71a2c13d46318d1209ea0bac67102e9022632e8088800718c4001462f8c5e000a548c0eb00da0e4c06849c3878201644e14a8f80420d7a519c34d146511ee02e847a94630c3451840d380c2034a067c061019d035603080d481af018406b407d80be01f2042c05f0109034603080d087e30d3c1f8407180ba01c2039c05d00e501ae02e806a86bb0d341ae44a386a2128a1adc34d06b50d8e1a6836286c30d341b0435f869a0d7a03fc05f00fd0f2e02f83ca80df0174037406d80ba01b2040c3d1010126e61a689b8951b1a7c31e4a8b8b1a18aa380c21d05111b5e36b870094770f3c51d44bd896612f42cf4055870a015203cc03100b218f432986a70086011403b807906d2025418589c9833a2722544c1eb095a2792543c0590c7a194c0218077014e03e40b24a83806e2a0a542c4c509d129fe02b8a7e950700e41444a8189e615324e4c04500860a544e449f993f206ea37dc6fb0a3929f61b98a7d07b5190e349864294ff29ec53ec6b50c8e019253dc37707b5015605e81d300a7014c002805494f31784227433788160cda0cdc4890c55064e0cd800b0325020602f803d044a020253bc5b30be10496092828894eb0ed447c46cf83aa0a22346c27b0d361a32334c7230cd1190632086ce94e713bc276849f09a129be02f8437025629ba538c63d0c8f1c8c3234027869a009c1af4a6f81a2003c03f4a6d8c0a089c2af4a6b86360aca3b5c75f0ed608ec3b246eb8e321baa526c603149929a61f7859e8e1b1c342cc46ff80220652320c6ff0c811be637c87230d69299e1c083e48d8b1c643624a65834608aa531c603091229862bf862494bf00d44f44a498c06292252ec035003a013a337c6930cdd296e090848c8107017c0414a59864e054251ec34d00420df41af448d891a28f252bc6030abd29562ea82b094a70d442cf42a385460d2a528c33702d528fe0f28a3e8c9f1a4c3274a4f814e010a336c6ff0cd91b3639186cc8d0f1a1c13d4a4d8afe18aa525c6eb0e321cb2524c48908f1290602e8a40948f039c2274a45869a0ebc01284bf06bd290e02f8a41806a01fa51fc389068d160e2c1855e947b180c23c43e78bce17ac2cf434787ce019a0f7c1ef04b10cde19b834705110f9e1f3851e8aa318b42a886288d031b5c3404a3b824211d251cc11d023e0a2251bc19f134d28d624383de8dfb1b5c37e447b875e01ca23bc47b073611da519c02106fa0d82518c5c70a8a17e2517c29f04dd28b6249862c8ca31944390863a9457133c0d54a298d3e1ad2513c06707b2289632786930d79284618d82ae8e53019c32480450c7f1c4431f43a794221ca21cfc7230df104de1d38061073e017c23c8473081604da511c72b0e510326218810d0191287650e80669443194c34fc7230d3d287e0328357143b193c34986a294371aa438886548d1f1cac3474a1981be235a50bc4b10b3d235646a8266942b02f40264a058b520a345024a1386421572360c5a7137a170450886c0939306ec13d89c90ce509c62db82708d7f1c9c35f42e985d20a6c2db826e94231cac38941bf852e06fa33cc7070cf11c7634b87178e321c5a058c0b10c6a1c720dfc1bf141f1704506c6790e0e1c6a505c29b04dd28262938208940f0a5c2d48181140b170413288d58d061c5209bc315026104ce0998285026d1a6606f88d48c6f18dc34c470b8d8e1bb638386ec8c7318e438585988d071c9c34146858c721a1413d46778e3219da373c72b0dcd280e05788cd84f6272432f47058e0e1c12331c0e5119918d631a86629403175c2cf49ff927e25ac0f58866860f0c1c2e582a893fb0e1402749fb830606ea4fcc6e70e5619ca4fbc673045f1cac360422d845a0a0c11749f582ee06aa4f9c5b50be11a56197827b13921a524f8c345066a0a224f7c05d03fe0ec4011806e8df71bec350c7110d4126e601289b893db017401283af00dd27ae0f8806e93d3017c04049e780be01fc040804f009a028418f82a51375279603386338c9218cc350835893c7192c4f0c6ff0d9d277e256835893bb13fc1d449db8866167a4ecc215139d275e21b83a880cf015c03349d5836a274e1ba89d1805a01124e7c05900f127360e9804e8d87101c2cc86c30e4e1c32352c7210d49272e2b4851c93931cac3424233862608ca4e3c20f0aca09724e2c1cb009d270e01880788af7073c02743c9875615ec1e483e0938319144dfc7210ca102d605a82888ccf1c8433343e78dfa1b5c32643cb879602021f2c3e5071e0f9a4dec3e9080d26ee0d28288810b0f4404249b9875e0d7a4dbc30302860cba4dac555136706a426849b18a86068410d49af881a027421249ad892e12ba4d5c1d1038a0a224d4c28b056e0ca24d3c4970995) (ReplayFast.packedGroup 6 0x29c20f4bd1852a280a1b1c02506c502fe05f8042979f00b41ba8042979b0efc1b44a0f941e06ea570c64715c12f2e356871497930de41ec4bc7800a2c0a5e2c58f09dd2f0e1dc856b07b52f061e08b8e977f0eec1ec4bbd83ce01a25ddc5a70b811e963d283d50f452ee60158a9f00892ede4ab8876976b2a6c5d9467d8cfa1bc25d9c37900852ec61dd89ce8ccf15fc27740018cce26fc1e280009313191c35a83da8af315e45b7409f813e006a4a6c1ed03d625324abc9571312079c4a9495783c207744ab41db83b621925d7c3bb07b52eb651483da90bf07940ef81e310bd1efe2d487be97571c5c3814423870a108a50eca1d06ad2ea61da83da974f00ac0224ba5937e270a5d1ca8300a12e8627983b90cb92e7e2b683dc8b07180c2c14b9d85b6035223ac0f908e92e6e00e804c889b278c2264b9988520edc1c64b9780620daa5cac9c900cd2e4e026804f03462c4a5c8c01d16352e3e0188368971b28941ee49c980561c4403b804500860c2c049823713912e2e1b98b3e971300b41b44b8794520d5a5c2c0df00c92a6600e8a9914bd2c6e1d88b1a8a6f16942df452f8a5e0e5429b4041808206fa2e9c43701a517462e885d307512e0e18685f89703089c08f808296ff0dcc1ec4b7d86f227922d6c5c70bf1099e2d68291058e099a195c30506552dee17a8a2e94d703345354b79852617045bbc71d06552dd6249841e87130e2435b83da96e715b43714b7187760f6c5a289ce96df13fc2994b078c92191c35089df160e0d625b6c1eb00cd2dae59c86e296d30c8c3074b6789e2176c29946db80461b6a5b2c5710e062d8e37586c516c3132c2cb840682df05bc0ca4b07805a18f43538043008a0dac14a8b06964f00b42148b268ceb06ec33a84ae96bf04840b54adf8b022b7a5aec3a50a6119d6356867496b7170438e832896b32d5c5128b3e96af039403240bf967a0f6205bc0bf016e0a22239c3cd08e52a7e54f863a82df05bc0014b55839a07cc1314b5389722ad25a8c3cf024201fa5a7c12102d12d361a4811b02d12d2e1a4816c96930d241314b47890e03ec1dd8b4107b12d1632d86bc968719743594b418d6626fc3924b3f890e0f6259ec6430d792cee301847696731aa435b4b37879e11d259aca2500cd2cce217838c8cff26fc33f4b31801e014209cc43702712cbe27f855e944328841ac4b218972081258ac5bb16410ace2ea82b28ce3077c279867116292cb60d6825c96571c04096c12d00fd19c637e8670886b10d41d44b2980620f0403b4b27885a10ac1ba8369008602541ab835906d20dac1fb84970d852c960d68b23870a014a590c18f04d92a3e1bf8a8e9483290418f8a5e825f0f3c0978a4095f7035457d80d093b30f1c4ec47bf851a1702143c28704551ef63d787bd06ca1efa58fc3cf0256290258ec6af0bc52c6e0fc806e829b0414241814c963302ec57f8b178cb61b4258ac4ad139713cc4e546cf838e1b3a589c0c101720a221e1c3c30cb91c0603f870113d12c4620083668e030c7c38049c5803e00d44e240bb890602ea587c64f00cd2c361ae835f161712cc5584b09844e020a55bc3d100fd04a61d68ab6824b04a40924b07833e27e451b4b058d1a1b2c20389bd08561132581c011032d134e2af84d30ac52c06055868d0d95053657f814d0caf19b432b4aff878a041403b44098b0e14c21f8c40907e12bf601883c101f6036c4e0c077138201924ebc06113ad2bee18d8a54956f130455b4af98056010a319c63300c92bde00e806c95eb0ec40ff802300e501c61d881f900e12bce0ee8066951f0eb45474ad595aa270a551c01f15452bc609083cf14852bbe1e880811472290a576c47f02c91c9e1e8872695ab2b543294aeb8a0614042cf4ae986d6083c262855c95cf176c2254ae5869a0eb41d44027875a13040134ad783ba06d456b89d095c70dac50d89c295c307640334adf8e42088c040811f023a28e44d5834304c12b7624b819f099616c437486ad095d2b6e18c8a5495b329c40324ab789fe07cc55b4ad794e2019a56ac64700cd2b4e34f863f15572aac0334ad19382270a567c03506fe2852566c5e90b3d2a3e25c8a8e959712e4564c37b13712b1e0fc89ec958b124c561c62d0c562b062e7860e957f174c2cf4a17863a175c30746d3896e285a2ccc4af0da6166255ec38f073a14c2318c6ed0c612aee03f803b05112ae627f8ab78afa14c255ac4ff0aee14c2546ca8d06ad2a9e5538ab38a061404558c3fb07fa167a05dc429089902d605d80b4955f193c0324aad86ae1a9434e4aab86ea27440c1835895531a9c3238064954f0eb42c384b90a612a9601181f100d52a8e0e7804a952b15fc2468603152911ce30184729543124c2124a9f937e01da4ebc3cd13ad2a7610789ce95372a341ac4a99871e01b254bc3af004a01b254ac3a50ab112d60bc84b49527124c2114a7f870a109253dc6b10dd129be0e9826094db158c23b8a5b898a10041b746918d221cba50fc51f07170e2c22749eb886e12324f3c4c509c926a6343872c8e57007c0e5804a8e4f088c4f44725805601da391c1e500cd12d625a84cd09451c86111871987a2020a388c02b139d1c3e2eb831d0561032610a89c280030434064800100ed1c360158645137e273a383c03513cd1bd602b8a1e8de70ed453f46e3876a)) (q (ReplayFast.packedGroup 6 0x15ac1dc8c3b17b62e2426384c9095e02ac05483e90dbe1b943468599045e18e4109854d0bea101a218c5b1064726b44d386e70dbd04be1918967064619c409784310f6223ac4c0856909e61bec4a24431864621aa097c32310fa007447587b1134a0efc1c28a5d14be2904097838f08611ec61e88c7c864719c442683230f61247e2178ba0850f13cc37d4285850a0a1a191c32311b923ae1c281cf14b91ede1638a04825f0f3c097812d0d9d1bee25681df0df50c8e00e8035070a297402681cf01720c8c3678a7b148204bc1d9838f07a201bc0ec89f50f6e1eee2b389088f6f1edc4ef84ad0d421bec35b84f311d6265a3dbc95112aa247c47584f316110c8e52e801d006a15b452f83b3071e01bc36781d906451ec63d889068f670e1452e47b18ce2213400e8035070a29740268a5f038e0ecc1c783d1162601bc0ec83230ad6246a191c1ad07b61ed435d84df09b21a043d887b70f66092c29b8497041e0684389807d0dce0c8c265854b0f7531f61c28a5e98f715ac3a9419b8c06066a63cc18714091e8e1c287a2962310842628b1098ef13142754c658d9226f261ac4f318c925f604c8288924f0e1461a438993be12b40ef86a107121bea475c3b7090a0f5a238c4710c5119c61b9867111d5240e23e841108f123ae1ba881c8ce30dcc1b88c77003a29745208a5f039e0ecc1c783cf07a210c603789f5122a23ac481897d124e260402d84310ce131de1b9886a98eb071c26784ec98e7016c2178bfb17421aca638c3f3014e1082584cc650d6527d60778204824b00d400f8051039e00d40928225099e27d2092c0c1162604945844c6580b6319252fc035003a297a071c0e311c131be10f8083062a097a331c0df0cc531b60c982e904c5023606a808d15d504b601d812c98d710bc06f844e83a307cc2c384bb03a1237e07488de97e7087c08f807c83a32af45f9821d043e2aec1a181d104c52fce4f4808304ba00ec5f94c69966a0f6a05dc0e50175319e1df8b8898cb10c432e4047814e06b40234c638b0e2f5a595c3cf006a2caa065c43101fa032a1aac44f08a60e1c1aa83d898c30dcc1ed4c5f86e62ea25f3c48517cd28a61ab8a2907bd2e365c6806498bb0f3c09080828a6b0e3c1ce853498b716ec1364abb94722aea62cc0a10511315e30a825a98ab0dcc6258ba898a72fd43594c5196ae28945fd4b0d86f62c32609c24718252e2e1da8b8a976b0de45da4a95879a2a524e6c383139915861e085608b4b16942e0494d83ca25325aac58716a930de1d88c36981b0a346064bd5860a30125cbc3c1172d2ba61848ae897030f445c043f188660fc24f5c11b13d51bee37d83588e970b9c3a54b7b804a2f521b1c3af06c514162db8b7a896b141425a4c4f98960f6a626c33d04c5312e51483589893074c2c38c47897631161c284ee98870c4c1184c41839e014a232c42908c930fe2a284669427284c2ac4c07803e301a61ec3af0db511ee012847a987700b45d94c39876a0ddc5ed411981da0aac08c80ce986f08040374589875616241f0479981ee1e6261acb1300a12ffe5fd8a2517fd285601a8a14953300841bf89cc948300d400e806d15320e3c5204c33840a27b2618c37313bd30be068839b00fd0aa61548466985b083c3884a8780562a1a615c3b709020f62348c3b70d2130a6214844e94a70d3c5294c2786f629125efcbdf0dc530960da8bee98470ee42b383da965b083c5964bf588520ef432e4b8f89720d6a5a0c3bb16822cfa56dc69d0d461a844df86430d6e273c022823d07b51a4624283d88ac30dd45c743c5820a0f14241842917e912461dd8b3e87cb12441f243c388520f0a2adc0350e4d0b861708ada85530c242e682a90d2217e22abc561073a156a2a9c5530aae0ea260cc5ab1831308622d80b2945f16f45174c1f8342150c4d34c1d8b4a306e14b85c0983314642e582bf0bc5305e14c8bba982b0a4c2e14a0b8612282a609c28f182316a45ad4c0f8b461702606c5a904c9302e2db826c981307ac4a24c0783960652602c5c70bf52fde1e38bf696f3168c5bc4ae98b9a17ea56cc02b15b20112505c5cd08ba17ea33dc3c115d1086e343867b04351d2e2de8a0a80371d343a5801a9807045c0758a9100da003c1c7807e97eb2fd423246d98cb61b62600c2a505112ffe072806897fb0134271804a8cff19fc1254073804601ca5fdc48707b901ce0fd807297f30a7c1354bf797ee273a5e8c711033a00ac03b804301260c2c5e84b4396860f5a017c02f01fe01da54fca9f0085054607c832502a11bfe00286fe97ef196436b854c97eb1b6432d807697e7047c4d54bf1877600ac1ed8b3d00892fbe1bb86e3167a27421e5c03507950456045811501a12fb614e826a97d7072c1314be989022f9e1db83dc96bb0e4c5ae436180420d825f2c1030e492f8e1dc856707b911d61e084748b3313cc27d859897c312ec1d881ff15692ba601889bf0d4a2ba44e74a7981ce120c2148a7897bf1be428e4b9386f20d5a53dc03514bf297c520ca41172513de24b84f714f6269a23ac6a5137e00c45c78077080211d25eec02b1392060c0224bdb805a0daa5ecc48f07c92f5e25d852e955f113c55786d082db029c0b6444d8bda14ba0e4c3390392098a13bc44d00d102ce04b89bc815b02cc13b80ac97ab0ebc1ae4bd38802) (ReplayFast.packedGroup 6 0x11041ab4945928a294601581d9149e083c12d81ad17e2011428a8a9a949f00ac1dd8b7114431c4428a8a20893f13bc276849f0985059e07c816686db06b4053802b0c8a1a945ba84e7080213141b64a3f8b1a125624a8a6687c70e641c883e293ef162c5ec49958b1613ba023c58b091e011a49fc56707722eb23d8c5670f6124d6544880e9253120c614492382422a523ddc4930c550b6616c8a548b3315fc53d457b8912102c211400591f20dcc00243df874e17e21ebc4010841066e1f7840c809315fc0cd4005800a01241ef896b0af60f5c40b4047884a011c27743d79512015c1da83d70a2a143c1ac869d0d461a84352865d0c861adc61c89d118762e245e4819f052a025422b83eb037627dc20343d7943a019c3228b7d0a16015c1eb451180ae0ed40168c55175216642888c528f630ee463447a3966a2ea231cc067143a191432483f30c711c1e35a86b715a61ec22bdc00507be25ac02b83b507b631a435a86470d3e01941ab83590a2211041c644eb876a2c1a1ebca27049710ec32e4165876a2d62092caf31291047614d82888093092c0928049017a001403183b509d60e1402981c703aa15ec08e849314721e940b2816b05d6083208ec0bd070a014c1eb811f023a1b3a1ebc8e713be1a8c350864f0d6e01a41eb80d915d917de05e838500a60754577457b83d624fa125c96b024b012405e8035000a04942b681e50e46193432386810d6a0f6c1d989e9041e2c941254125800a049402444eb946a0122092c063146a0edc10387a2809300141ef8049024a1eec544893f18aa12941c2801f039e13ac2bd817702f21342092ca890bee24fc1c283d1039e049449145f78bee24d2358c4a513c917de06d85f68093015c49e83b501ca019437a863314fa191c1f984a50aca1ad41ec869108fe26541c283cf09de1394212841d00921c1a2fbc0650c8e1ad45c543df800a23f42b681e50e46287432386b507b60f7c2218a3e8af731545d484a50d6a2b840ca44a7803e15ea1dbc1dd12910a1e2428a26825f007c50a412d985e300a002c8f906e604bc1438c3511e6293c1c4856d025a001422a83b707b61acc2538023185e17da253c56d076e0f6c35a869f06b2129c359813b18062e0426488d0800b293c1c486b1000a008c5a889468d63293c60186b114a22f0c35984c912511ac6527848b16760ee43588bc2985f0014004811701d630ba63fc1b50ad62fba527ca4f076e2b762498adc949f04b44c1848b16a23174527803d0456159419083130c55293e090848b16a231741da8029007a08ac1ed83130d6e05ac31f8a4e825b23cc096856d0a7204ec63f8c2b0d6a1a7c1ac84a7170330ac35986a5076e2e045c44c7f8a7229425c0cc2b0d6e18fc35986a517de30e461d8405037206c42fa84ca94a300b45284b3b88aa2d440148a518ada0ed42ccc6e30d6a1acc35b869f0d4a18fc5c9859906b104b6096896a8a9b124c528412d81022e041e88539025a245c2408c2b0d6a1acc2a6869f0d1601fc5c980f907e6124c05b841f076e1004232412d81020f44090848b16a204b40148c7f076a2cea63fc63b0086029c5284b3b82421a945c484011675153601486b50d661adc34f86a50c7e2e4c1ac804507ee06d42a6404b816a1b3c0254c35825e0a1c5d0cba10fe92f4e0408b8107a2207c090848b025a02dc5284ba1803a0e1450a428786e60a1a584c6cf016a014a56ec6b1185529ee24981210c062a5423b862b099e0cda143c867076a0a1c097886f0ada0f6c35a869f17260fcc35b863f0d661a945c48c3b0802029c5ba4a758d96290633280ae90bf00b42cc47c9898a2a522ccc599008918e631f86388d631ad434f8b9307e61adc31f86b30c731a94358459997120dac61d80950c7113e627c8598850f1f5c520812f017a215c2b68af114ea083442f838500a607545778287092612043e44a75948204bc05e88570ada2bc41c2805303aa071c5778a39050e0edc1a0816b02c611fc07683d70d66211c2648858850f218c1438880948304bc51ac035143f02f4551412f825e23e24fcc6a5164e19724fac4f3077e19724d2c4f3077e0e32364c6c9016519c61fb83f50d85084e3648406825f04bc33882131099265e5d689de8427084c47949678d6e2f2248fc6b50d3e0d6435b863f0d661a940168bdb1876011443eca37033e02ac4fc486b841e155a3d8c02d076a1ad435986b70d3e1a9431f8b9306b22f6c56e80448427084c46e4635946e17d63778635015d084e3fa85f504260e2447246fb8afe139a31cc9bd0e1628da109cb8b0d6e18fc4ea82128bef251c4a5891d076e30d2109c6b50d3e0d645c985b10d6e18fc35986a5042615322fac5f50ada17dc51a86b50d9a0e7c47f856d0df615b431c88f48df7008c0fd83b918e62344077806a8d632e245e98c3a8bef17d43fa856d146a14e435a86b30d6e1a7c352868b0c7e17da31cc48703c517de1ac84a7172616c42b68a75090e0fd45f78b8917b630ec59381b90362269c05486e90dde1bc435886c90d1a101c2fb810708cd17d63fa85f5130e05f410945f58fea2e2c35a869f17260d642d886b70c7e1acc352853902fa15361da802d17b601140d883228993016c48f41e383c617841f4c0e7143d0e262b6838884272f0c35a869f06b20d5c2d886b70c7e1acc35286bb0dae))) (q (q (ReplayFast.packedGroup 6 0x1a9443545ef8e4a23721e3c0670c921a843dc8358875707cc388427b811a15842c380551126221c13d848703b20ed45134355876a2dfa13dc893110e121c0728b5706aa18ca0b3c055011b222c04687f500ce192431f86450d4a26fc13d8a1c811b1fd40ec888b0ac2059c2c3808d094a0d6431986a30c862e9c0d683ab147e039446f43ab989a051e07288dc811b15842c383ab03b214c455c852f16ba23fc1e3814701b203a407280df11ea237446885ef189a045404682ab135509ee13d84948c7323d40f388e482cf23e40b383e502ce019c32386b50fc230ac44a84890c711c462c381cd097631b46314167911615840b388f90b0e1c443f883bb0e4a237c0a347118e221fc639287f08e2307641dd89951441059e47c87f5077607642c38711177e059c1a488b482cf0364222834902cd22d61dd8ad900ca06b4322825b137e30b20b3c16706ad1c4645a86b48e0f0ed45e486c9876a015c35a86b30d6e191c34f863f15561c1c1ac835713f216c41fa84f88ac3011c47e416780561a7435186a1137e190c35b816684f72e9c14a802b078215845ed8b29138602540cf830b0e2209ec57f86c88e230a54015871100ee06744c0444d8b0e113231cc3b50c7128861ac84a50899217e5d483b51872217c29d89f8889b07dc2264a03894a2a121f2c0670c921a841ac86470d6a191435289bf143a0f9440e8bbe93ef26fc352881c9303024c1858a02903b064c0e441478c66019456c86470306207209fc13f028e26021aac4a50c96191c29789e10d6a176c1aa49cd8bca167a4cac69d0d4626fc3218994938f2ebc2b2899482cf2be41dd8bbf00ee029c23f8166932b2e9c5968710927700ac5d383bb175e273c0d689c6926f278463549338b0e2af248fc63b13a122b60828b288d6307643588bc490d72e5c26287c3870a13a23dcc4a518891ea6262886a83932e5c5e08b29138606844d3870b1841011e02381c903da23d23d0c1a1134e1b24377436d862e157a105c20b04b9038e071896e808f2794252836d008d072602381c913ca12941b6c1d30b1a31120e4c36d008e072424fc38513890db60f588e483930764023836d093e072c00f858f139a098c0e48039006e0ccc144449f808e0db428483530b1e0e0c0e9849f0f6a145c3dc436d86da222c47c80e50f410db61b688dc8f43019431986470a2a1ad45d74725892206fe5128b568327270c2a18b96808f06fc0238193039a2794252838113291c364d5825c808f011c45644eb870227da023c193037e019c324863f070228741f989e5094a011a0dfc193037e163c07286330a2a0e043da41bf83da07641b681bf0b1e0734131833f126d050603386470d6a19144df83bb092a1c940a08bbe8327064c47c43438d4a1912174c58d09cd064e3fa819300ce08d43d884ea849716342774193832608d41a182e9039a07b40ec836d0e1a295449b893b0b02092a386c36d00ae088c1da893b0a2313cc61186b50d661adc34f863f13f10d0e11a81bf05d3096454483b5005a247c27585111792019428a8147176909661dc8b5884970cfc12d41bf95120db4499419391f20d0c02b870d14420eec0c9824b13c9064e544823503b2201c0e6825d04b215945d786b50d3e0d6425284ab0a32064c17487a90f4206740df87c294431c343f248b1881611ca386c0570e1a0eec4588b7d0497019c50e83e50496289a458c1d90e1a0eec54483431162073412e8565175e24d635986b7137e24d2458c1ed0e1a2a242c68a51067e2502453c3bb0d6a1acc35b8647137e18fc0328725027a2be2386c343046a1c340ec88a7039a122e2c6825c868723e4107848b0fca0d0c56a448b846a122c386c7b109d6019a245c20f091607640f6870d114d0d0e544880703b207b41a1833f10311c361a1833f1161122e1dd8a4f0e1a019a1b6c36d0916142403183490b1a124c13081cd15be0d24315862d0b9e097c62e8b6902d20bdc105448b86da087c111848a82c7163453740ed81da058a245c3490b1a00f45624343839a1634131403d98ba087c2458b51007a0f3c1a14a0f852e283a1a1c0b715760d0c5af41ef867a07ba4e4c055102926060158a9e926b18fc4e448b58d3e1acc35b8359137e18fc5ee481d8c7a194c4e4480f98ca1bba24ac06714e22be21f2c3bb18d10db602a849506da22d42c6880f06e20f9440e480f8b1a203c1f28934901f2a241c0880e916b0dcc45a494589e6159c28f451d89e6159c28e48b5892a0db4456ca89100d125602a849506da0dc42c683e506e62072454cb8707b512561b6858d069212540ec8beb0fe91256454836d0b1a125402a881d00ae0eec0338a2718d2279450e824b8c8a142c12548a986da1bee02a87e486db0dd41b6449f893e16cc277436d947e16341a4836d0df62a244a2802b00ce287432286490d4a18fc02180a707e62dd42008bc08df70db437d88a783d6228237dc36d147e0d245448067114e191c3d886b5115a30ac2498a4d11510db651f858d06920db444586fb14a223e237dc1cd00ce279432284a50d4a1bec2628b9686db073451f858d069222d41b681d914a2096c10784930c5617cc4c0802b09e60f1c5108bf686db22d4015858d00ce279450e8649094a0fcc31f804306da011245aca3f116a22ec52ac057184613cc1dc86b50d661974323869f00ca) (ReplayFast.packedGroup 6 0x2061e880350102013402789f90136300258ec34900910cde2bf8049152631d419b4b0787761a7435089bf0d4a1adc5948bc108b60f62581c18914992bfe15a85e295df151418685c1074e17f2576c585188912862c284a08463068c11849dd80be0f444ee4ae79562133427249cd8c0e0c7c23c45a98b521efc58e87148943128457585e9096e14ba250c5310a6612dc25889cc82f712840bd459d8b3616742614ae38a7226ca141c28304fa075a56ac3b500ae2e144fbc6f50c6629f432389f715a92b865948b4506a92b5635a835495532aa45cb4ad389fe0f345724acf822e290a564c025044e0ebc1e68434878f0f1c5f14ac1805a02fa55ec47515770e9433d49f793ee1912386c053009e00e45894435869a10d45864227872a1c32042c22701092ae60c287b693f7067411b89fa949b0a74605469583462932198c28f033e1a52196c321158109ce1988273065923562d488d50f7d1a463488b4515fd2ab657f8b4517cd2aae0da89d08a030ec42804a6d852e303a03cc3c100f113de1e68a6c895712ac27b4aa78c8e2bca37ec3b50dfa032254fc4370256271a0e4c9bf0d4a072254cc40107e62ab45e046c38062180c1e6855f0ab2083c2628ae28b070f342c143b38cba0ecc21586c287cb0dcc1f247a386e61e8a542c0bd070a310253fc37f148929ee4f7891494eb06d40224a738cd6044a537c1b5174d299e1ed8b3d15f1295e2628a55835a1c9e1bd84ec8e1b141c586403b8e4e00ec111858118de1c32528c6b5087a2f8a1f0c045098a06b41f047a7836a1e9a05fc3b506ee02fa1dbc1e5076d28e614e8a3892af03a45de494d929a255a527c9f90455293618f8c58949307ac0f2894e8cff19fc4e74a3f876223821b1c4a506c528861f98ae68dfb15ac4df86b317f515e632986a70d6a064c5d74521874e1efa0f1c4870ada2fec35a86cd073e078a280c2010bda15e21dcc56b07720f72039c0ef00e50e2e034864d0c961bf44f0838b0a41026e04c809b00fd128e28084a293f327a418f807e93c7007c5818050827f0ddc09f81d9028105961bb8164938f0f3452449c596d630e24d5c3f31541038e071808c932b0f3452b4981898a248a4bfc0bd152525d605e8a7e927f0fcc49cc0bd12670e14550491580fa0012471c3af11c303ac57b48a7914e1eca46fc37b004d22d61d68b52914f17b41014893835a221e25c83e08fe326d427647b986e618ca3d9c3ad097214b23d8c37307111e9e2b68bee8e230dcc046413f87760ddc453871107b204fc03247258ca626fc35986cd0776016424380dd085e2fec227850d07191c461dd86450c92191c4df863f0d6a271a229c22307a213fc2be855c843b039c10e43eb93c6114a1dfc05706ee00b41df872900ce31a432286490c8e1a9431f86b51872319c02183d90a76025414a83eb0cb91c0626486b28df30dcc023469983d61ec212cc8dd04b21a6437c88fd158e23da37cc07d0fea23e40168373077e2cfc35a86b30d6e1a7c352863f06b230e402284a5098a06b4174469980fa096447c86990fea1be42b384f311ee27b40ec8bdf094a2b2237cc37307062392358c37306ee206a34cc07d0fea09644f788fd11f20ddc0e68259187a308c35a86b30d4a30e426288f70d3e0ddc1ac84a505d1096612c88f88c7310dc0958b3684970dec125425984b221322f7c6b70dc5096646e82590b1f01f43fa45898b1a12fc1bd84ee8ac30e0c42b455b805a0dcc35a86b30d6e1a7c352863f06b230e402284a50a3b13140d684e689d3053c46e449f954e0f221f5c3eb08ae127653a840687c30dec274425986ee09621e4c3ad06f62e3a1d9c17309390e0603e881a850f0e042c783e084f70a5c0dd421d8bc2114a03ec49f00f9082e0108ace82a70e6c06b40c1928607ac43440b98ece06143b8407d8766015401a81d3070a014c027800902a6163401a80c101721c041cd8b2b050e2c4c10e807d04ba098409a82eb05aa03520a9c1530b1a074c1c280530a120a1c589821d0415054e02a815283ef25b40f3894282a700d454c80e312f2074c2c38287006a2a6413d80e3070a014c0538b13043a01f412e826101f207dc192897510d224e41e4864b0cda121c0a943c98c72019a1e3c6f90a39038e07183b383a61eca1c1c93f13bd038e071884c850f00d410f807d062a0982071c0e304f70e0c1e440ed822e03b20dfc0e90d31053e0df8b8a81c70e1402a81d3029e074c071827b0b0e09740ec83c684f7038c02381d3138a0a1c0ec827b04ba15943cf8c55030623ba143c0e3008e00d44f483cf076624544718287122d038e1b883c901c50f2e58981ad00a50f261e5821d0ab6074c2c78a7282c71e943d340e386e2074c02980e3043a087c58940e381c60cfc0b1427b981225fa105c1d30415038e0718371138a09ec2c681d300c6082a13dc37103a6053e2ad821d0b1a29ca071c1d306e2161c2ad80e303b2097410e8a7281c70dc4031805501ee161c01a81d3009e002402980a7018202e413d89e900fa0974130839b079e03e418a8325026a311406a852b0e1e189423f837301c601a4325866d029e238213dc21d043e0a220b3c0d701e904e609c80d4811b158404681d302ce0e0c2c483c90d62161c12e8933096226cc2764167811a158413d816703a6161c2f788e101ca2d5c3198645094a)) (q (ReplayFast.packedGroup 6 0xd4413c819d033e1d8439e87510eb226cc29c85ac824f1d5c39c823506a216343a9875514da1c4c38d8a230e0a049c09986270eb228c439e82530e76145c2b8853913661502099c7390b1a1d4c3aa8a6d0e3e18dc38a868306a20d3c30d874304c20c6c4da874109da139c500841b082a16ec399874704ce1cfa093c7570e7216343aa85a3046a00640068013002e006c3168625067e0d14143873308321d143b08a0f02fa049c26a874f030a1cfc13685bd13f9049e3ab858d0c5a18943aa85a3046a1ce43b08a0f0f1a1cf41cc801313d205f41438733066a0d241a2875314da1c6c3828713052e0d341d180190ea2139c2ae81ab0a8627c42b88b2b0a121cdc2ce8133024e183a3c6c17d0b1a1ce41d1839106a20d3412989b50e7614cc273818117be130a3b0c351033a067c39e89b50ea110663aa8739046a0dc40208761033a1cf2143c7570b1a18b419f8019002e0034009801b0e721d4c3aa839107320a1c20c874507aa29b438d8705046a1e3220cc41913fb110c3a3478d92de17842ba476386a20d342d085ab0b46130c3c641338c4a0d441a78c590266107c531860109a2167c2dc84e68e0f003400989fc86370a3c17f82bb06351b2617f82bb0651123e24783e28d0b015c3b14503862e1a12183c50314490afe15f8306870f0e1c593437586ea1b22361c3730e0d0f061e086c28fe3159c63944ab89e612aa3b1c3b514f9198e06a86628ec30d443f840b981721d8c3b081870ebd21260d0873c82bf21240af8734909300640068013002e006a342c3a307420c44424446785221a14233819d0ea2136439c4c0385be1c3a600c5bb09850306060897886db0e8c1cc831306d9214e28987708f2701b4104413190d204c44b6478b8f1614643c9454f9432214a0e0c3510a9e26ca0dec1c104ea06f205cc0b90302060c3be4bf9853216924ffc8b313fe2592529c4d70a59059e2e78a5282af0e8400b815702cd2fde2868bf497e316e43a3490387420e644814bed8ad631a20c9c9bf0d4a064a5f5c1a509a115063a885410eb12f7e2dd873e97bb0ae415b876697b32fe439f4bd18722003403782eb00d92f2639f82b70e812e6e33d86b297031d0c3ab82c70e7d2cb62b58c6096072cac33981ba94ef0dcc1e08357143a22a434e8239174927de1b983c100ae27dc03242a7816e0a9a52cc0bd070a2e6a32bc5ff0bb10ef61de8031020a01dc32b8a588b072d9c35a431f8442160a152c2a5063d056618a815906950cbe12381bb04f20cba23ec5d50be1026604e809908f91a1604983030d0926260d08b2c8a5709545c0431b848e0ca2159c52b14ed0336066831b056522c61798b0281470b7c05142a383122fb20aec15d05451c9618083288e3b0a6c172834a8db30a4c197871d0b4914f64c4806888cf068459540b1816217020d4c5590352157a03dc429077601642438725173214fc29e807b0db2119a144c5810c06012424485830aae0cd41a283a5099e22c41444bc589fe15dc2ac4a258b0a179429649ff842a25ea0e1c9ff038621ba4ffc1c313fd0c7e0d1831e91ab1c8c5128b9e8a5f0d042f68a2c8a5317b429745238a4614a41d4428d851a23525dfc5e50bd2294a584c1b516112ef61da8377167d2ed607781f508f509ee0ce823d04f52eb60d0854b134d2ea604e840c89230eec03b8b45092124ee35086b70d46190c34e89bf12752d9e366838d16ce113a5c7c48108522d0a56dc43701a12aee4f086b9185511d61e6869d157611d256bc1df12c50de61bb8ad6805700ac1dd837915b5217e1bc8c2b0d4a217a5c3c6b318552e0615081a303ad11d61b9869d0d4211d435b847f06a92a6e54d8ba696ff0f3c52f4b7797860c8c61c4b698ad62da2584c02b174e19444ec403b87a200ea508c295043505160a28b7892fb0a4c0a48b7717750c7e18f897c85c70b945fc40a3819a284204fc0a3013d0ace17182b286c717844a240b587e60d8a027c04f007200dc584404f809a013c0e380b496fb045c3904b75885212045574b6b86f61ed2241c43d13e91196241846494e3019c53889d296d300c41e082150cfd2d7e0788a9693f70de401583bb0a2a0f6c5b88a6717e21acc0ce8295137e27ec03b867316570c2c0498684828300ac1dd806702822cac3944b5d869a0d441d184c30b0a211a5a9c34f069a0ffa424c5d914a5211e1a683910a66130a331c663108d05de00f8176908f212406e884693ff27fc0ef885a96a300740354a678776299a1dbc005131d070e1db89fe82ef070c0bb4b3b8dfe129a59bc7530e7a08f439c430f88ba0c3c6024ab78976139a2a2c545170514be2c2852e91370e9c29b48518b7e0e9e1d38ae88d830ec4296422b804601aa0d3c229156e08aa08ec313034e04720bbc177032906fe06e889a81c306fc070885088c3067450741ed833a2cda09cc09708c21b02098c1ed12f1033e067813081c306fc0708846819f04e40674a0d84f6168c5064b378b4e283a506ca0d0b7d262e59b89910ace262a59bc56d0ad22672596c54306452cae324863f0c8a26fc5e84ad581be2b52591c0bd16452c9602e8ac88e4b041421483bb090e194c35a86d500f630fc5fd449d814e2a4a07dc53b17b502fe1da8375005a0d5405f86b50d661adc34f86a50c7e0d5c5c4804507ea025414a849c81370eec07d872500ed) (q (ReplayFast.packedGroup 6 0x75c5c082bd02ba0c443a042478eaa0a3439f404181e21ce43ab8a6d0e26288c099871b0e0a1cec39f80410e8a1354146873f0eae049c1a8834f056a0af43a082050a1212dc2b88a010a8108a607887390eae1d5439f87bf0e26288c0998a0c83af1d5c39f82cf0e69065e0788019001a065c1d183910a5a049c0eb81a312a5075e07881858e721cfc0c2874e83470c243ab418988ba1cda09ac7390ea6091c3a140f184da1d5c09a80f1031204d43ab826d0389062e3b38a050ee906260c5830882c3004c1cc828681e303c409a85090eae09b40938161041a07120b0c0f1026a14240938391001a081403740f181e20584295812706260034009818909c20a9402641898eae09b4184813481e3075c140825703120be40b0826d0c4e0c8431681350a12068c0938013073208a403f846b01e1095e1368757026a142409382df038b07143a941d782c2068c09382e303ad071628b873a831309b409a81c505460bc42848189024e0e4400682d684070d441a68c00838b0e8c1a88257031a16ec423413582c209b410183a3072204d429686270642049c53285ff069e1b4a09ac203038a05840d1826d024e0e44006801304ea0d94140827d053a189c31681a708d603c4037833f05f903c609382df040e0bec07780f102690cfe06c826d0eae080c1b2829d067e049c3a1834d0ea61cec1a2873f048a061c4c788770f72264a1b2c1610346049c0e281d704060b8e13681610346049c0068627064208a4532838501010b7e1c8800d05be0b5e036820684eb071409382050722003403781db0e75080e0b08127038a14ac3ab826d07460e44006801304ea14b429984e10eaa0134171873f04060ad416a85a90b961d02101c313001a004c02682d7040509d6150852b0626004c13a8bd114b20d2a13ac2070515076e4b9894d03b62eda0e2c75702fa09d40c5818d0eaa1cec0e2873e868b1d0c3aa87b70e7d09d63ab816104da0d441a2827506ca26d4313436582fa1ccc3a1874f0ea20a442d589ad0d5a1c542d2875484eb0e8c13683910a5a0cfc0b081a3024e0d3413a8c43000a263c4d18c7b133509d60b0831305420d140be875704da049c1a887330e9e16ac13a89b50c4a1d543ac85c717f2124c38a834b0d5e2bfa1a2c161024e0d1418982a484eb16ac29c8751135a1d5419186ad04ea1c542e142a58346004c152434584da05840d181270026189c19082a4867f09b424742a5854a069a184c74f0a261d4a15fc30904cf1734129c3df0f7d058613683990746094c2af8301024e1d5c3ac873d0ea61d44518872d0dd61c5c60f874f0c4e18943aa85a30b821efc14c873f0e6606342dd816116ba140c38e425384da099c18b86070eae094c3a1426784da1d5c133861b0026006400680170e7a1d4c00d87550b460cfc18082bf0ea218042df87130dce307c3a78351069e167c2218bf0867f168c3a983a3073214e42ae84db09ae16fc3a2874f0e360f5428987050add0afe2d18351069a183c50b859b0e820c043a885430b7e1c4c38d86e70d1e1c1460f874f057e1cec0c584c309c214243a283d50add0c061a88bea84cf1d5c1368743067e094e39e8753047e0c041d183990eaa168c14982670aba069426d84d70b822eac12942678526168c50b82670e810cfe244826d0c5902861a780a10819046e1d08399023611e219ac5af0b461e0216bc391001a01b45e8815c858f0b5c39a414b8032003400980170e86006c0a5873284db09b416386190eb10b1e13687570afe0cd418884df09b2049c2e382c704621d443a7873d175a152c5258b82858f049c163433584da0a8426f84d90c4618643ac83350f221e543c787830f1214dc38986e714462eb45748a0b0ef611643ae86950f0d0cd626f826d0542188c30c87590b8e136400c800d0026005c3a887550e9e1d0400d83090a6e1c4c3738a23175a17ec187873d08b21cdc34a8748858f004c1cc89e913f215fc532428b83861cea143ca4f045909b62bf812700260e6413689e913f22992136c74304da15fc2c284df09c613640938019001a004c00b82870eae1d443a287550e9e1d8c14985c10e261b9c116873d03420c045d689a70eb208541b286170e92006c145873702862de444f82b5058e2f640b5428789c61d143a184d90ea2049c136857f0b0a137c1b287570eaa1d3c3a4876305260a1c14585c105061cdc389871f04621b9c31b873d175a26dc3ac86170e990a2e1a780a1081a12242384287801a0d3c0098bfd038e2ea458984110c0e18a2136c26d03121d0c3ab873f02fa1edc3aa426d82fa137c26c87570ea21d543a787430e76168c1498519092e17045e584ae84cf0aec5ad425784ae1ddc429877284af1e2c28b85150f1d07161668a04833b0d245164127824e08d41a8834d0eae16343a981cd038a1d542d185bf0e361c7c3828637033a094c13385090a2e130c39d85bb04ae094439f87430e7a0a2c163872484cf049c11a87570b1a07143aa85a30b7e1c6c382819d04a6135c3a88745039a1d4c1d183510aea15c41ea85390a82150c3a6873d09120944190860f0b36211a129c75306a21d3c272851309a214e42b8419d824e1d5c3aa85a30b7e1c54357871b0e0a1c4c373858d0ea608d427084db0e9e1d442898c1f0ae21cf429c854104a2095439d862d1832122450b87408267) (ReplayFast.packedGroup 6 0xa4419740b9814201041a8834f024e0f9c5df80b90b6e11f407b40b9814203c409d80cf024e0d3c03f804106a20f9c4b18bdd177e0064006862b02ce16cc0cc80b902361dc406183030db1046e16181db0efe14543be40c38ed203343ad40b98f020b0c3ba40a181e2033c020861101aa028405c807f00820e841a78399014603340b5847901862ea43aa87590e6e1d1c09c8748814700640068013002e028c00d40b980fe010417a8505149a05ac0c680cd0171035e18282ff0f0902e600c800d0026005c00d87550eb21d0404c889b0e9d02860a180d5008203c40678019001a02842db850516a602e40ca84dd154102e602085b70c220d441a7814b177e167c0e185c50eea1d7c3bc876f0ee204cc60e40a1828601041a8834d003200340c880a1017216cc0a240a1819e03c40a18159003200340c880410c2201fc0ab80f501ae046c2cd85e902b6028209cc2930271056e15881c306321dd43af876d0ed607b43b24157803200340c882b50bda070c0c540d7819e03c40ac80410c2203d408d80a10b0a11f2050c0cf01ea03c41d0801702ae035c050841e82b3030c020414b86a20d340a2c5250985050e02080cf05ee2822099c3050e26288c04c85fa81e303c43aa41278e7609143a940f792c61cec15c874081e3237402080cf00fe052c06185050e9a1d0c020829302861d1c39f8bbb0e6e1c5406686830e820adc606817d01ee0bdc2f6828a81c301042db873e81ab01fc3a140cf819e006400b800d0026006c06a807f0e861cd415a804102ce1d643aa830512fa2d4c3a340d58bd60102067c0410742005c57d80e10e69028e3ac873f01321d041d380a280ff010403f8747018716d45a940a38f7e1d5204ec22f137901fe03f80410032003400980170c3e185431087530eb2006c3aa82970b4e026457788510e7a1d0418982d8813306040c4407f87e6010400c800d0026005c39c82a10132185418080a30ea6150431083e300361d542d385bf0e261c6c3738a230e0a01fc3a785b309c2010400c8017001a004c310801b0c2a15041a8834d069e1d141ea8573133a107421283e7177e167c11a8ba91206027400285d5062a056c0ac80ce80ff0c043a880410c2a1d640098399175a269c39e827904aa0c4c11885fd030201fa051c61f00810266020861f0e720a841f9804107460e841a7839906da028c2ac84db0c4226ec20e8425013226ba051c615008303c438380410eae04cc00c800d0026005c3aa818f0e86028c39a80c3088e006a061c2cb0c2e1d641828449028a1d1c20b8732814703c439c80d5026601043ab81970e7a063c3a182410e761d542d182970b821c4c511812700260e64061874d0c2e1d642e383050bf214e40ae82bb0e82028c03f822c82bb1d3430b8759032e1cf40e087510b460a5c2e087131446171c18285f90a8e2f54120873b0e3e18dc38a86af0e62159419585e307861bdc35989cb17ce2ae439f82f102b9030e078873901aa04cc0208757032e1cf40c7874304821cec093847f0aa218a40d18c0308fe1d0c3aa874105fe2de40b082850276052c13f80c283470ad415d870f0e81063e3aa87570b4603c439c82970b821c4c5118041024e00640068013002e1864311875900360c3c39b818115d21d040c7873b03460b4415a82cd0e6a056414d873e8347281c22184470e7e1d1c3a58734831f0e44006818e832f00640068013002e08ec3a186190c461d6400d8755061a0a5c2d185c10e26288c1878c0503021cda0c7c2d501461e4a0afc43d071905762c5896e8267161402040d58eae03c439c80410032003400980170b0a1d5414b85c30e261c7c51186370266283406a801b02ba18643ac830f0e6e057c3a08ae90303115422c80a10e91057e3ab812702be258c22382c682bf05f4078834d056a057c0c281d70b3a29aa0afc29b04d5057600c8017001a004c00d817d01e21ce43aa82970eae049c3a18629136e1cdc364874102be2e04164815d0e75057e0be896304e6052439a82df05ba1cec0c0873e82bb0e4400685d705b629ac036820c81ab05f43ab8041024e188c30b87430eb20c1419482b50592081439d404181e20d441a7804102ba035439c87570ea61d0c14786270c5a1d5424485c30e361c7c382863706361d045008a170b7614e40d1857081b7063c10140d587220e8c020815f05ca14cc169801707420b9c06a8bd102ba049c1a08757038a1cd449e887701b624aa0afc041032e0a6c0ae826b04de057c0be85a10e7a11843aa419780820a6c09383130696057402080f106a21ce43ab84930c4a1d543b089b5141a139c0be8c5a82bf03c439c415d81e21ce43ab804101e204d414d812707460e443a98b3704860c4c39d871d05ca2c54296830902ba25cc3a082c10e6a057c3a589fc82bb0e4400682af041203ac0364041808203c409a83a1002e1ce43a982430e7605745e8834105d60b54331873482bb03c439c8755052e01043ab83350e7e306c38a868302ba09940be875304861cec09a8127032e1d042e585a90ad215b415f896f0eb2186c1f141978e1e1d6410285c70a1216a20aec04101e21ce43a982430e7604d459b83130e7e1d5c09383a300260e6415a81d7057a1d0438780a300fe069c0d4822c808303c40938197045205f439c87570ea61d5439f8335030201043998247056a))))) (q (q (q (ReplayFast.packedGroup 6 0x6c3ec423397161adc31f89d50fad08c610a87d4840723741b98577040608c4243801b0fed08c62bb83b109fe14e41b9848717161ad435b86cd0d3e18fc1ac835713aa12940b787e1156a1b040d482010bb6109c52387f8845b0f3406a8198842f15ac116406d842e0dcc46e8b8b0d6a1a7c1ac835700da23cc1b9856b070a08b2036c859094a2e2c35a86cd06e60ec400e890902de0e1444c822d14be2dfc2b2806d073a246429680d90bb624a20b7cb8b0d661a944df837300621a4424889c3172e05bc5e0422d8b0a1ed2114c373005a2b0461c80450156125c0cf83230ad619d210bc7f511ba08565c585850ab5080e24382030fe5082602d8b3284070dcc2c2801a801b15dc1c28c751626298c06a857b001a00620f6c3cd076a019c513864508fe2af20edc05716ea2fd42868be883af1604277414589e6159c0188059076a308c0c58b71171e1ad43598219134a26fc352842b165205141b441c58c0613da0e0c2ed041900360068522813f003404f41a9801a27720d3c00d0ba1068e00689d6833300341d4419789e6159c02b81eb16da0d1c322864714a227d20cac4f30ada015c1da88d50e460d1c241864481730dfc25f84b5039e06546208a3d06c22cec5e38393072a28bc05c829f05e62a0c558860b0bb106561bf84a6804f0df4013418f8ada31a20c6c1cb00fa07cc2c384bb16aa09740bb8232831315ac0c4418b8e02308a0b3c3bb02cd062610a8b70830b0dcc1da8c31095a11d42b28c4e8303089c58682ad0bce195a0b7c0b304221c2c4d3416b8afe0f02000c0010d65043627f8577078101be086806e82cf03245a28b2c82c307ac0518a570e51057622d8b8882af01641da83770d6a1acc4df86a50326270c5948c3917122fbc10b85490432025c0db838d0786055a0adc059076a1ad435986b70d3e26fc352863f138630e41c385490cb9056602c802d076a0ddc35a86b30d6e26fc352863f13862ca461c8b89008a06841858097036e1a1c346866b0de2132c24d838d173210bc089414b801a00b41bb86b30d6e19ec0a5863f0736154c02281ad18ad055e343842f14e5052e01689bf0d4a2ec43d48c38829327140d0837717de299c14a8b02828b025c089866b0d8a101a0a1cc2b0902160a09cc02d076a0ddc3718bef189e1ad40d684a502dd04d66278431115104ce3948c69014606b42b284c50e4d049e1da83770a21046e31a8c4e820b06c45bb40f7836e17d2078c35903261a72070c9d5036a00ac31d863f15360d5c0e4896681b70ed41bb8c5f17de313c45489c50d661adc2d884970d4a18fc2578b89179e1b9404a8295148102761da837718be313c45489c50d661adc2d88497033e1a9431f84af0646319c5e786df012a027206bcb3d18550356219860301aa13345e240d594c6179456640cf8b7229a2066c98d000a22fa061c377155502e616d8a2e814730e41a18066814307a456b409993fe270a03fc6fd116501ee556810500f501be2408ae080830ed41aa8b3906d5006e1da855b07b1006636784ee802f06ac58940138ab62e2a006c00d00820d441a7861d0c26035400984c50eaa0a4c00c85b7002e1d4c3ac8541060a006c1948bbf0b3e17142ea85f90e821cb415c87170e761694067401b8d2e1c5c06a8c150ea9005e00c80d50082003430e807f002d006600680410c261d643aa8013098a035400680410c2618741828019024e030c2e687530e7e150412940198eaa006439f852101aa0c143aa82930026131400680410c2618743a985410e8217e43df8c110b261c4c16186e70e76132c17088488033035418287550e7e0a4c15b8c1080271d540098041001a18743a940138ea2004c00c80d5001a01043098351069e1d6439f8739060a1efc609871b05862f2433c873b0baa0b842cf873d0b66061413d40198026006406a800d0082184c30e83a306a20d3c1cc830109ae157c1f3801b0e7e1d3c39d82c318f1006e06a804105c209445e489628033035400680410c26187403f8135024e0c0406187590e7e14e417f8266802f04d4458812680270034020861301aa16dc1a8834f0b3e175406b85c500261c4c51187590a8a17e4571873c8027305406a400d808200341c8809900de01b417b807f074200641a780130732005c3a1801b0142149c3aa861101721cfc05187bf0baa0334170871313e61cdc23c873d045e1d1c61084670e921ccc20989ae81730264050804107220034036806f0c221d6403f874305ee1d542938019002e004c00d85b70a0a2d4c2f887330e8e17140998c168143006400b800d0026006c03f804107c6028439f85b702ce18aa050c07f0e861d4c0508041001a0e44037806d05ee030c15b80e112dd026605c8098819f036c3a740b98032005c0068013003601fc11a804101421cfc2db81671515028603f87430eaa0a4c02087bf0e3e18dc4db869b0e6e1d04066873502920b14139409980fe1d0c05083e3019e010405c82f70132258c4b7875301c315b45df89728133033c05c80a101e204ec04c80c300820bdc3a085d5019a0acc39b874f06061b643aa40c380821d043a982e1047e1cf204cc041056e03845df80a10082033c05c82f70be2173c3a98041019e02e417b820d02fa0adc078813b00320034009801700361d6404c873f15d21414458872d0e5e1ccc39c86770c6e) (ReplayFast.packedGroup 6 0x3640ec8b19078e23fc59288fa809b02ac04c88dd090e013444540ab91fa237404c80ab01fa02cc07f80dd037a25b409e83b503d207d42b3801d12ca074c4bb897b070a0a24110870c83eb17842438bfb0d6a1b341cf83e8837b05bc4b240dd91ba037405540b3928600c404d8487007e0dcc5c58ae10d221ad435986cd0d4a2f0446788e703a605bc4a0821d01661b1c1c28679037a1e7a07ec03111ba121c00e83b50dfa15b40f18b9f155a1acc4df8b29138603e410788e501fe03f44bb896d01de174c56d897b0556003c00a808b0d9e28ac49340fd91ba0376018809b124902ae06e80fd015607d405588b283eb01f44b240ab895a02aa07ec3d301fa245444440fd914a01f44a740dd81ba1ec447b40dd87a6228448a894281970ed42438b9f0d6a10a4359868b0cd2078c06e84c901fa0aa4065414b9592245a07fc0ff029505be0fa80ef16a103fe018848706e602ac5c58ae100821a4435a86b301fe1a7c4df86a506ae270c5e0880f183d052e1da8bfb0d6626fc01789c30d4a00c45568059090e0dcc055804114522f0425481a1137a19c4363842d0dda052c5a1404d86fe2dec1d78a3d003a00d452e804d09ae05ba0dfc8cb122a268a073c8ab122a256a05ac3b506e6265a054c3c1074a11cc11689c6813323740548487013202d44038821103608cc11f80e717c61ad41cf81511031039e11f88dd1032039c018882300ba0dec5648b7b037e207a11fc0ef152d08ce018809b100504f64568b1714f102d62438377177a2d1c35a86cd073e04f447788e904661bf42b384f3123a239c5da89410bc2087405a851a846704f401883770d2201744788ac911d904f65de86b3137e270c3528c3903420ddc1da8b890d6e18fc35a86cd168203fc08180310d22121c5d38af9036e04f4582409991ba02a404c87f482a307a41b14099890e0f4c1bb802d177a1ad435986b70d7a1b34352863f0cde30e4262823311ca01140d688f70132054412c818b110a0dec5da8b7b047e223a0a8c15111321604393415182a223fa04cc09911e508fe1f9821c846700b41bb8bbd0d6e18fc35e866f090e0f4c4778099008a06b44838979112e096448d8151952e1604111872101b20544130422d880203e45c48a1b165102a61da88dd06e6121c5c586b50d661a7c4df86a5015200c43488491138600bc5cb8bc10206068410b87f318621ffa054c8dd17161ad434f80a9045a30c411988210b02004c46e423b84b220d2119cb8b0d6a1a7c61883d3117209644c3422d97161adc31f86b30d4a1ad434f8487046a08b429c880704630dcc0168ac11872011443e8358845b0f4c44482591295080e0188c230ace1acc5b889bf02922ca2054c373076a121c5c586b50d661a7c4df86a50152080c01886910922270c0178b971782040c0d087f3042f2b045c98b010165080e1e98005111102a65c586b30d4a26fc35a869f07a600141b983b5015630c42548357015201640188691138600bc5cb8bc1137a068433886c7085a1bb41c6814b89f6132a054c7eb01322302040cb9306b2030c0e4863a80db01b404088dd0152052a0d1c0091661052e5478b9110d102a65c58373076a161c0e9807d17220e140d18031106d0206036808111ba02a43e9858706ee00b45de86b30d6e1a9431f8c39098a01140d6888710d102a646e806d0102121c3e983730b0e006a040c8dd010202a2055c37318962e2a040c1f90afa020456582170ff60ec42be81f916de020427f805d177a052c44840a983f223742c38acb0406085c40d83b1090e0ed41bb802d177a1ad435986b7137e1a9431f8b8911d22b0402280ab015206bc459805909221a445f2813d0d1a2d9c365842b080d085e1d883b506e62e2c35a86b30d3e26fc35282150fe60d641ab84a5095214c427887e100b200c4348802f17820e34216867084070f4c12c88fe83471ad4359869f0d4a0d64501836a83330f340d38198810307e401d407f899a128a036c06d00fe23740d18081151e21a2040ca8f010224020a6c3c5029a085c58c40818a0202020ccc3cd13b60662040ca8f070a0204243890b01ce22cc1de820312ed085e2008c7084070ec402e84ff045906fe1f98b188347068c4278577037e0dec100c3ad09720f241838ae6837f1f6c04c886083472b2c4b28acb12862b2c04c881a82df105c20787bc81332ef459e80c280ff01b40b78a8f10d22a3c46e807f12ca121c54783b912f501fe54786b30d7a19bc4b28487137e0e1454781a300fe02620d1c01d076200d457b8c37009a03640538155064e25b204cc099118d05be03683b511ba05bc0d18bfb177a1f7c2b587d88347213c0d183770fa5068e35b863f1096030c3ed87df06f6085a0b7c8dd1596121c0b78bbd104a0ee4417416f959625944a186b70c7e030c40d406d91ba01b410184ff0a720dcc2bb81a317161ad4359869f0d4a0d641ab81bf02de20f401886910cf60f3443a416f82de20da0dfc3f3094a15dc27f83b5070a1b8463a84e516262c420d1c3850aee13fc29c8373076202042438b8b0d6a1acc366869f137e1a941ac8357094a1b0455a8201034600c4348849113862e5c3d08bc08347176c02e81bf0346225444780e7125106fe0df844f084e10bc0cc83cd125222720dfc0e7037d020600e8080840701b446e820306e615dc11884870466)) (q (ReplayFast.packedGroup 6 0x23940a1c05b076a30c405a869d137e1a9432e8b2913862e5c27a810b034204ae4d8867d0995013e095804f119e1ec4469412b8a120f4c002888d0f622222027c18b00de00ac3d888e48057239c484818512090026095804f0056234447e813b07622c6c0fc8071001203640de814303c600f447d414383f20ec41da85870285078e217802d076a161c0a1889509422d240ce83f1035a176c1f980450c8211420a1c42f00b6050a0dec06f127602fc5c98359094a0ed40c8820909e210220c8c6530d4e1ad440e8c5e8057013c015803f06a6072446c402b82760f4c0c88907000a225c47781bd00de00ac05f4191807e0d4c0e4404f809e048e02a87f4809f2e840f1888b0276064405e801d14b20e1401b8039009e048c2a641e383c622543f080bd18561ad434f835707e624ca0f1c8fb00de23420e4c063002203bc0e4881b005a078c4b28bc30d6e18fc53a894283c7250c4b280c30c7618fc35286b7187230ac262897b07a22f1430189768393018c008850902761fd40e481bd11e50726031801111e607244ea88e4839318ec31f86a50d6e30e461584c511fe248c47d40ef81de222a0dec56b17de06d406d40ef827606444a1881b12ca2c244bd857701dd06463fa88f311ca059c0ac808186aa00ae015808082f329641c28029009e01042628a1282ef1ad435981590d3e26fc35280db17260d644e18b9707ee2622077c4ff0a72052461580ee829305644a1413d82b2252208ec8c10fd6005c2b2855a823723043f580c31155040e23f805917260d64543843b0a160e32077c3c112ed03461a08048815727ac3f4409d876a0f6c35986a51712271435b863f18762fbc04a81b90235026e6298c2a81330154410408b80aa20ba03dc1ad16d101ce0168377076a0f6c5b88c4f1152052435981c915c100ee1bb856b17861acc35b89bf0c7e032406180db1189005e4e28bef036a0902009c577039e311a008c04d00f621341da88dd002e004461380170b0208d446e80ab007600c404d817d011601cc009813d11ee121c29c837317161fd447d86b30d6e11d4112407380e62342045c38f072a022c40d837717362ef2045c395071e0dcc5cd8b8a8027160446e8819002625b200bc8dd015600ec04c88f3039e29fc018809b090e008c1da856d03c62e7c55686b3137e1a944e18b29041e03e400b8373124a25dc4b6843701de034c06882ab001e0054515808a802f00c45568b97098a073c47a88d111f601cc07783cd072a174c56d8563070a0c740078015002e068a04ccc270132121c1da8bbd17162e7c4124099890e14e40be83b50d6a1acc34f89bf0d4a22b44e1802f1652040c0bb82110fea0ddc5c4821711ed00ee1da88dd02f200ec008caa501b2072c0f884870046160404e8263064a004439584a7014e0dc404c81548023004401b811d032100ee613803b02fa14e411a848711661f941168b8a82f3309c055850907a623dc002888a82ef1adc31f86b30d4a1ad434f881704622592055cbe111f902760e781f10b02097201dc1f1007501ee02680ab00f6213446e8c27111623fc47b848717c61acc4df89c3041e1bf407887f5039e23cc0f8848a80f70134095821d009a04ac437804d015604ac46e84bb106e01ec0e78871013a07cc2c38176813b1bf4433407b8062121c0be81790dfa01ec1d587d9013a21ca0bcc03110f61f7c1b98691013905de603817702f213443e1412b93de23f2065c88302561f7a055c04d040602ac42640b383fa14a2055c8dd0156309c28483d3037a032c05988eb1035032e1e981ff046614241da83d3000a264411480cb03f624c4077822a83ff268453d8832837b14241e981bd016623da0decbbd0d6e18fc35986a50d6a1a7c284848702fa25ec1e981bd000902ae61388dd042a07fc1e989ef015623ac41641ff87a607fc059897883ff23745de86b50d9a121c0be81ff15ea036412289290bb616145eb4245813a243a10ac3d3042a27bc05589a2842b121c0be8bbd0d6a1acc35b869f0d4a18fc10a8235046227bc4d1421587a6085411f424186ee0ed45f7819f0269085610a8912847f00144d1422d8d6a1acc35b869f044b1a9431f8230843b237c42b4203809a213446e8203044a0ebc10e822d04770f4c12c823380fa208a116c3b50a120f4c00283cf045a1fc41198b1f103508ce63e8804845b0f3c63e882e843b089410188dd075e05f410e8bbd0d6e18fc35986a50d6a1a7c24383d3046a09641188912843b0ddc1da8bbd0d661a945c48401075e14241e9800512261fc410e88d6844b080c46e8c270db60f4c2848225076a244c48087f103c6235c039890a845326440f18998844b1b6c00242038406088661388f6843b122431c420391ba121c1e98a7b08aa05f446e87f5013b0d5435b863f0d661a9435a869f06e602745c9835907ee08a20fac5f30aad07a610387ca837b08d4118412b951e21ea07ec3811165027604e8bee81e3059c1b98383040503761b980f118a902ce12c80048157245411d8004814308340508798814b2ac451983cd0aba134c267860d162610842348424810b1224531804905de1e72036c0350256021438c404d80da01344264085810a0894045c92716261b3c205808b0149026633686b9167d013646e809911fa02ac02683af147a0dfc5bd83f3094a00c42438a9713da) (q (ReplayFast.packedGroup 6 0x43440840878d6a191c579880680d7018c00e80010fba00043ed84ff0aee01aa031c0310a720ed41bb8063010e03640328ad915521bcc4e086450c92067c4df86a50c7e273c5c48043061608f404b8a10810f018c29c8086813b08f4568408786ee00c41da816511ba021c04e8c2b07b211fc5438647170a019409e80e90c76258c021834102d902760b28377076a1ad435986b702b2191c4df863f1729021e0b288dd06ee00c41da8071010e022c1ec847f150e191c5c28067027a090c48f408b8d6a1adc323863f00ce090c0224087985612043598a27137e08e44e7407186ee0ed45f786e318d21acc11b8ba480c70ddc00e85390002013409d806310ee21740ac8c2b021a21d2031c01d000214e4026813b00ee2184031856500e101de1bb8031076a29bc0da81590c7a18ec5dc8c2b137e1a9409e89cf17b62e2408482090422126c03984cb0b2a084c37740718002219427f806b914e22d2031c04d02760ddc29c80010dc6056443288610aee2daa02ec9c7074a265200ec01d0fe9012e2b68bfe807700043eb401d86ee0ed400e802511ce07ac0a0402583ca063a00ec001109e1e9c42540158fc21e9c4444011905629d44ac400180c6004400a8a85004a007400a806300222a9407586b1000100960318011004a007400a803b06ee0dcc4f7882c8077012c09d8025003a00541e98001025a03ac57a88c500121fac01d811d119630ac4f588c8809700743588015000203ac57a8025003a24443ff890702ce04ac48d402580c60044012801d0d61009600e8001025a222c018813b11e6062447b809d0fe9007600a8a4506e2009200ac063002a00441bb8123002a0dcc00e88f6805700c41da86530d4e01dc4e780f9041e071200ec01506e226e4031801116be2c844f6401580560074012801500c6004402a800101d601c40968897000203ac096804b18620e0c35186a10c861adc1aa8c2b08fe2d2c0538bcf01561fb2025c001025a22ca00ec025002a00040318011025a00ac0258a3f112e0004031801111c20e541c7801d025a017445e80b50706159445d8179090227ac45f405d8002018c008812d0f6222ca025c02b0002018c008812d004a005402581c9112d012e44685090f62021a015c00100c6004409680151111009600080630096004200ac06300220054012802b000203ac54b80710132017448d83b502b60f64615847f169a245a02ec13b076a256c4d1815707b230ac23f8b4d133d00ae012800101d600540388a97013214e409d810b0a7204ec4ad8159185627ac4cf4025804a000400a813b018a0174035808b070600aa045c00101d62a5c0458c230d6a0e7c0a8881b02de25b2045c00101d62a5c045406b802a009402e813b028a272202ec00101d62a5c09d80c500ba01ac078802a80d700040758a970276051409d83b502b20f64615847f169a268202ec05d01e223c202ec14512b9009600080eb002a2a5c47280250a7204ec00080c5005600040758a9700b7015440d402b98621a74583813c804b14e409d83b502b21b8c1ec8c2b08fe2a1c34f810313d625da00ac05b0276005402e8025005601aa012c539004a239a069c6530d4e044a035c14512a90176000804b81d62a5a00ac01500b604ec01887a70312012c4a58b730ada271426286b70c7e15fc52a8ba6809700c40c48b73013a052200ac01511e500ae4808909095a0372012c90100562c1c6184015800200c40c48025002a238c4114025802a016c00080eb08f600941d78509040a2c3421c8180802b016c1da856d07b61acc3528b97098a26fc59480f900622dc4107800111ca142407587b110360074470806b07262a44102811501a6003c00a82ab0d9e06ac025405b80ba016c077814b159625aa0a5c13b0002031456580310312258406181590c7630ac09ec9bf0d4a044a02ec0ef00b62b2c29c813b027a30ac02e814a81df03bc02d413982b230aa095c5390276042e0bb807481df23f401f81c880b7000402d88e31596208202dc05b076223f203acc2b13d6245a02dc0750002238407787fe8047008c05a4009876e2302000c0630022002402d810b11a223f40c58a9701b2017447f8adf1116000456488fa8217016c5638009801223da05fc48711b9021e3f387a7118901ce4df86a513862e5c108849b09961bac27e405b80b60024110405b80c6016c008406f9112030c3f0405b801201bc039805b11ed01ce54788f680df0024037890116be27b4565820480df01bc3fa87a711c901be004806f15960722037c91100b72d7c6194001800230aa027ca8f1201002603180090021008e018805b18621a744df86a50c5e2ca44e18b9702e605c4085812a80132344004804f004605f409d83b500b6061403781f1039a01cc62f89c517de04e462786b5033e021c255820880e715945a4406f876a062c04e850907a60014484888d00e601bc2b280bf120a05ac23a84f117260d641048190830b00240278a850fe9013e027813b030a233c3d883831862234c46d869d0d422b7c4df86a50d6e22146158112830b0ed4016813b0316061431e86a70d6a2ecc0228b89187230ac14a819f012a02bc32f86e7045e2d820c2c69f1862239204ec56d0139044e59489c3172e2f0418581a1012e044c5b1866a809f013c0c280550fdd06160c2858f0df506160c5842f046a) (ReplayFast.packedGroup 6 0x2ffc5f488dd01e2230a02fc965128601261bc881a802b0f4400a403595262a8420083f308c6112c2f985db14c1005606a86dc801700ac0088015006a040c1bd804900be13fc2bb83c9075a12e43d983fd06be001c005807f033222fc1e881a71561017e00083b510520ddc01681c3026501261bd84810852241c27f8577116a025c0ec8b0f0da100d6008802b0092005402e805f000200d446e80e5090e07740108a8f00c201ac5478916806b0ed400a805d03ba2bcc02f88dd17fe159432589e10c8a015c05d8bf509e20dec01083f306ba0e5c1b08c7500c200d43708b13124e05ec210809f0d9d018654788b880bf2a3c105889680bb2a3c4774049802200ac00a837b00020ed402e805f06f22bcc0ee864b13c2018446e848717fe15940628049106101861bd80ab0fd61664418405f80be23740b2806080bf0dec2bf805f06ee00b403184b9116a199c0ec81ad0e51018e455859912bd0176008802b002a1204214805d11ba0594072806103ba09dc1f983c9104101861bd88130aee021a02ec37b00ae1204214805d06f22bcc322864b0c8e2fd44f086b509e22fa42b280970ffd0176240837b0afe124c02e805f06ee00b40458c2a80bf021c409405d8f9e0ddc3f94015802a017402f806111ba00842848001090e039447381eb00c625a4035c06d091203cc10387c680c7142445f8085014101861bd820b01e222fa02fc05d111a082c46e848500ae0ed4072842911ce2db40358b8c80bb0dec02e88dd00be142400083b502ca121c0728809104e07ac5c680498aca012453184890382058a02fc48500ae0ed40b280e510122db45ba80631719017602e837b00be2db432286490d4a18fc40b83b506ee00b45c480430802127202fc50900022024451895103862604051405d876a120447381eb144e0ddc3fb4015876a07942b68015009e0ed446a848106f603c410588b6809f2ffc46e4015876a235405f83b511aa00ec00a848117a500ee1da8377004900ae026801100020ed4015883f10c221cc2fb87db06ee030c31d863f0d4a1adc5ed8c2b098a248c43c402b81de0dec02680010056018401d804f00be13fc2bb83c9075a12e43d983fd07f60d7c003800b00fe066402e884080bf00041da87dd108621fc1bb80c3024218ec35287c917b5013e432883910c613fc2bb83c9075a12e43d9805f07a20ff421a8199001601fa01dc37b009e00ea030ca8f0416210a027c37b0156013a02ecabf0351013e00087dd06ee035c061403b8002219427f8a8f0aee10a424087d5012e0ddc55d402b809a000400e87a70076082c41d401d8002216a008c0610056004400e8073129e263402e804f131d00361c283cd01aa1224024860301e204dc006405d80620ed45b68645137e273c594820f01f215fc02e407380e6040a052c55f0aba182426680a480e7239c5b68645137e0ed401889cf041e191c35a86a506fe2a3c03988dd17f607ac00082070f4a12244b4407386fe02f4039401d80c200ac0088965003a040e547896a803b0dfc240842900620ed44738b6d0c8a26fc4e7820f003901ae557806397ee191200ec57f00620ed44df86a50d1622b400e88dd080225fa030c0110056018c035806115e619144df8b2901f20ed401889cf041e15fc02e897680c30044015806300d6040c4ac895b0212237457e892100c210dc006c57709fe0f342448995139a0032084c38501e1040e1da81e50ada2ffc46e803112862bcc32289bf0d4a2ca407c80bd070a2a4c200836f098a2a544bb406b80d62a3c081820f1386194c323812482070084547857f1306089c4ca406b876a07942b68bff11ba00c4081820f138619fc32c81ad0d020934192806a82070dfc1da81e50ada2ffc46e80bd0062239457986450d4a01ce2bf8a93154210041f7836f098a155c27285ff0979018e0158011006214e4039810900c60dc408581030c8a2bcc47441038852120405e8031076a26fc352868b139e083c081407380620dfc039810b91ba03940a64073951e0dfc08480bd090210a401883b50afe2a4c20088ef15e619143238072821312041da88d4820715fc5498401003900ae01580ee81e302f419b40ef8002219a075cc7706dd00ae008802b000221a405aca8f10dd01ce4df8a9d0d4e1b5400e4063890210a40188059076a0f6404d86b50d661b344df86a5139e2e5c5e0821100e6126c20185910b92132c22586e90d7e0fe2015c04d002200ac2b6803100020ed403183950a0e21a40108b0c80c7216c0ef8063041e273c33f8659035a1a04126832500d6012443c406b8afe1c9c2aa87ba80c715fc4ca886c805715b4000885b03be00aa00ec36f003a118a015c57f09021424000849303d1007626281f4802300740318011104a20a41bd80aa802301ac031801d00220dc401583d5104213fc2b28031076a021c57986450c9626fc4f089cf041e02d406289951055031627f83ad0972025c1af8427000e2b4c3fe40b58852206c04bc3ad09721ecc510835a810f0804406402b803a018c0358011010e0ed45fd8be907ba237423f83710002025c27f80ab10562034553802a815715dc1004097902620c40ee80d10afe08340b14011810e00c429c8001076a2ebc6158b3f0aca025c57981dd0c8a19240f6813d0c7e20c400880c501be13fc3d985ed06f603d43cd40979026)))) (q (q (ReplayFast.packedGroup 6 0x31a4513805712f6002c22b8977007a22ca006c00101820154006837700ce191c35a8015118a00f4615899e802b1a644bd8adf116500363f3882d032e0032008c031076a019c63484950e5219140c981b7035e26fc4e18b290616024c10d400d95be20ba003c00d01de0034473801109d2001a008c007001a004400a801b03ce258c00b85650a5d006e00b8373076a15943fb80670c921a841ac84a50c8a1a94538851d17b5005e3d18c5503062fbc40b4015800e005400b80ff11b9005e00a8063000d005600384e9002200340038373002a0dcc3d18c5503b212940c38061115d00562b2852f1272258c1f981e7143900460038373151200341a9800107a600240e183e4801b0034015801c801b001c015805d002e15940068033009a000400887d306e60ed407040118022000400d804f002a20da027c00110a9006e1b980010902006c3e9403386e60e2400083d30fba00cc2ad8080801b005c2b2805d000e0dcc1c4802b009a013c006806386e602f424989391532108a006c373000201ac00686b50d3e018a006c373000217dc615800d108101ae4228af1110212041c284930f5d013e026800706e600041e988830066013c031c93f06ad013e1b98001160e11d443f40178056013c000800700ba0dcc1c480170fad013e003802b009e0132030c38516461eac0ea81c704e214d451c8a4280bb0004015856b184a1f5c003802b009a15ac027c3b506e624fc4544049800220ea019c005108500ae003802b009200cc03083e48067001c015803300920f4c1da8373004a013c02e81e103b2053c46e80630aca14bc4a04063876a0dcc0128c55002e1294294880a80bb0dcc03386470d6a017440a87e3185620445c5801511b9017603386470d6a192431f86450d4a0dcc50e89e50b620ed4012810513a5012600384e9000e0ed41b9802503ba0f940198af30c9218fc02486470d6a0de40158c2b10022bcc324863f06f201bc00a881e809f001445540338056001c02e804f00c200cc2744061876a0dcc0128a7713ee014c11c89c3137e1acc02fc44506a900ce003802b00ba0ed41b9802500be15941b980bd070a00cc1aa86b50d3e26ac1ab4033870a02f41e9835301ce26ac05e838508fe015c1b983b50dea0d5c21f869d0cba1a944ba842308020da41b38033098a126c26584e50dd212c406785c50d11017e1da800706e6009402e80570d0a315445485b1027600fc22284411686126425786e50d5a199438a80ad0a6e02f41c287c4809f001c1da8373009e289a02ec3b506e6077457986470d6a289c23f8a1d07e60172027c0bf06e628741da8a2707e6013a02ecb8b12ea2372029c373076a317c35989bf0d4a270c5cb82110269013e23f897480570ed4003837300ae15ac5f6868518aa22a40ee85b106e60ed41fa8445088200aa024c3d3000a046a015c4f91685001e00388f28017197435280fa800f012401580530016001c57986470d6a0ee40ee83b517da0dc432289bf019215ac1bc8197009e120402f801988fe02f402e8aa1084615ec1f783ff0b0a17a425b8a2d0c4a0c5c00c405d817a04ec23f805c80bf2314578899e80bb161455084230f821e5c1f7840d05320ffc04785a1016101260158053000e0122005c007001625ea003c02b00a6002c02e8af303ba0ed45f683710ad619144df80c9000e065c5ff88dd151e008450a88b8800f065c0ee83b50ad60de402781dd17da0dc457986470d6a0ee42b5847f15e6193434081dd10420eb425c858507920d7c27784e507fa0fec00381ad05060694575824f016e0c945498ac30f7611bc2368ae480bb002c47f4053928600ac005894b00a615ac1da805d18a2237202ec05d04161fcc09d856b076a0ddc01683db0de62fbc4e286b50d661adc0d881b9098e1a9431f8bcd0086025402b80af0cbe19840ba800307da037c044405d8ad6017c02e87f280bf01c4444405383ca0652025c1e5076a03243298b350c8e0e7c5cf8069088e2512015c02b006b0004434402b80560074026800b00960004029856b184a00d2029c001076a032c4418377036a030c25c837b0c762fbc352856513ce2f6a025c7a7009a000401ac20b0fad00ae00e800b00560074026813b0016000405a8001006a211463f87d0806b0dec0008031006a06241bb87dd07920eb425c83fb094216140ec807b09dd00d60008077019500ae000883b076a077c2b680590062004427989d90ca626fc1cf86b30a3e057c1dc4011800221c2005c00b12ca0044015800b00be0ed402980350bee2374025800d12ed012e025848712b6267c5798a63153e192c2ed8937125d00d61da8001006a23740728429090a0f441c280570a7215fc63a806109fe1b84589894315e60774557864d0c8a09dc2ed86810d4a1a2c5fa83f30b92018c2108627178a157c2008325098a083c232846306de092408081070bf200cc0d989a880c30ed4000803511ba25e4025ca49009500d61e88acf0a9e0194322864b0d162784240803480a70e144528af303ba1934322864b0c8e1a04345866d13c21ad42bf8c7500c215b446284ff001a230c2408429006a237407280bb16ea0fcc2ed80630c4e0c940aa806b014e2cbc2ab8053071e294a035c325041e0c4c1e5824880c70e142bf8c750be618142318b1307ad00d62148385017a124c01a4061870a) (ReplayFast.packedGroup 6 0xed4008800703ca01a432386b5017e2e7a011c8f7076a0dcc0038011004a23ca010c50900220ed41e98373003b0014012888c803315b40f2853c800f001c47e400f81d2258a003c003004e003c00184bb0022039446e88f70006073c008800711160f940ec86ff143d003e00785390032063400140198006009c008801d11ba008403286470d6a2594007803f0ad62f0c1dc8371003100860088373127e1bd200fc4bb0a51007647b814f0021003e007801d1236007c0078003039612fc1bf81d6803f003c008807d003a1c444bc401d9892000a007c00f003a261c00780b90005007601380028027073c00f8385017a2a8c5d18039067609a4153400f801e25e4007801312f5006e074890a801f006c483801106e6000c0be800f07ca014c11c89c30ca61a7c1ac84a50039003e1e9801b0022000c0df814f001e237200ec01107ca0dcc00181cf02fa014c2b2823913861954354886a8037000c25d81cf15d9004e0098002802f12ec0594015960e0d62008c0011099003e00f81cf017a0e140288037070a02f449c80f103362a4a006c37f025d001e51a80038002000c006885a80070044006804d000e003c00d8015000600841bb8001021a2162001c13b002e00b406e8377004601140bf81af036e12941bb802d004601140d68c3b00b20ed417484c517b61a9c35580030cb602444e180af0432233200ac13b046a000400e8021002a2c7444140218002008200ec00106ee158200dc01b001e0034026800700022c74438401b803a003c0088007001a013401a802d06ee008c2c683490f76180400d402386ee18ec31f81930bdd008601e8b1d108900760078007001a013400bc001007a20da00ac01506ee277c34e89bf0d4a2ca40898143018e008a00ac059005a0ddc1da8b0706b200544df86a5002e270c5948bdb17120d54088810f0342117c35a86b7071a18fc2a48045134e06dc318401586ee2e1a007c00f001a000400a885480370dec021801d00890056008800d009a04ec00a801a803b029c0d68aa11616092a00dc377027100561bb801503262e1a00bc9bf0d4a0574594401580b20ddc1da89c50dc61acc4df86a513862ca45c4854908b6117c5a1400f802200b41bb800d009a04ec0038001076a003c00b8015003630ac24086b50d661adc0208ac10d3e1a9431f83591712011451b840501ed005600a8377070600041da8add10fd005e01683770002210461584810d6a1adc020869f0c7e13144ef8359008a210c25281ad0b0e139a007c00d009a001c000801700922b7c00740158a720004007c5870692124c0ce87bb002a14bc50b832d17e6047c00781690106054c07a4017801a0004437801106ee001c006804d0002005c024801b0002124c56f887b06f612043d7401b95be220200bc011005a0ddc006804d0276001c11a83b50ace308c4e28bef0d761acc35b81ad0dae1a9431f8b89008602542c6834904c21eb41078331060a2a02008c007001a013400080550fad00360038235001a1be400d8017003a2d5c00d800d000e1be400b8373011a00441ba8c2a8023004446e401d86e60ed432286490d4a18fc3508bdb13a630ec1ab8359033e0a5424b85b10ce9006e006814f001a237400b801b12ae001c0068373011a1be401e801d0b0e14bc4b884810d85007637c88fc80370dcc02b86450c92191c31f86a10d6a0d5c42f8358802f001c006837301c61fd2006c00d11c9004601e8946801b001c11a88f7001a0ed41bd801706ee04fc46e801103d6079c00d83db18560f640158571069200cc3818709036e1c5c31b85c304e61f3200bc8f706f6001c00683b5002e07640f581e7003a2374072848716ae2e34322864b0aca26fc33689c3041e008424f882080432a3c0e9802112e6096c1928333067205540538ba2803b127c04c401791ee003400b801d151e1fd200ec0670c8a26fc45689c3041e001c00e805b009e208200ec3b517fe15940338645137e00bc45689c3041e00c402e801d13060ed45ff81d3090e03942b2805700ce1914352864f188a1c9c25284c507160dbc28685dd0bbe0eca02ec1d3076a2ffc2b280670c8a26fc4568b2901f21a94018805d130a065c4c1405d8e4e296c1bd8c45091212cc23b841d0c022ac200bc017000d016e144881e809f065c411403395b2274406f813d0c7500ae1bb8057076a15e43238065087e0e3429f853b1386286c5ed401b82ae0562006c007001a0ed400d8377111600ac2c3803300ce076424f402b82ca237456f804f0aca059446e803d0056016c4ab806712e6076419e825f043e005202dc02d06ee0ed432286490d4a18fc5ed8a570089013e1bb83b518d207ac47e4033805a191432486a50c7e2f6c02284c5112500ae016837702c1006e0068007002e006c0158007002e03945ab86470d6a191409d823b04460a2403e882103b6207a00dc007001a005c00d802b8b0e12e41e483ad07e62acc29680e516ae121c2ed83ea8037001c006801b002d00761e68021044e0dec052401b80361f940728b570c8e1ad4322837b03a6008445c88bb03b6089c45b831f0e19006e0cb88b8802f048c46e401586922b12006c007001a059407e400d800e237400680150b0e14bc0fb401591ba016c1da837700ce19143528bdb098a005422988b2802b237402d8377076a019c32286a51712)) (q (ReplayFast.packedGroup 5 0x8e40064007800e1fd2002c3730d3a1acc02f8356800300244488011000a08d400c800b001e0ddc1da8b5911ba00b4004800100361adc00e863f077e010c0538131067a03b450c401b81be03641ec8c2b08fe006c19e8b4f02d2045c496401d800a00641bb83b500222d6446e800f005a002400180010d6a1adc323863f00ce01140d6801d044607bc098400b802200b41bb8057000605f41da80650de6191432486470d4a18fc35a8b8917b601140218c2b033e0a5404a81bb0ce61b9c11784070b2e10ac00584ca801f00244488011000a00640018377076a2d64007401d8012244a00cc009003d003e0e888dc80130dcc0028011008e08d40048017001b00441da800d000605f40a780db06e6015c21f844509020d5c34e86a30d4a002c3218b8917b6274c61d8095033e2d92004c01106e600140238007001e00243ff400f800e1f82004c011000a053c46e81d1000500160048011000a006c0048011076a0f4c007837700ca1bcc32286470d4a1ad45ed84c5003a142400c898b03b6033445e8b591246237200ec011001e0ddc1da80650c8e1ad41ec847f005a192431f8045035a19143528bdb098a1bcc2b2800900ae2d6461588dd00420074462899f1246268a010c377076a1a945c484010ad6002c45e898d084e28ea00ecab70005003e00f8009800a00441da837300120074012800e803b0074004800506e60044001817d076a053c074801301b6005c4b18243088a2a344e9401d80120014008800701d22062004c01106e60ed41e980090a120072004c01100ca191c35a868506e6001c0a7800d185623743ff87f70fc21ff42b58121079e200406a848c800b00240028011003e00ec480401f800e1fea004c021000b23dc00483d3003e001444b401f800600441b983b50026076400f40178d860042009ca1d088a289a004c0130022008c46e801706ee019437986470aca1ad4615852f07a600244cf88c50ad6034411f4017800e005c0014023800e00440018165002f005c4164013800e000c006801303fa1ffa009c01106e618cc2528007001a14a43ff400d86e6004403286450c8e1ad432486a10c7e18cc37a805710bd001e001800d000e072c2c44007801a004400386f911ed0036001802306fe0034013801101be03a407288d312c623740e780bd0026068c08c400d804600340018011000e012c25f81cf06fe199c47f400d8006008c0138011097e28f41c981cf06fe03640a3800d017a2a8c0d189e301be03a437f8885173a223a013c8f30046009c1da8011000e00640f280690c8a191c35a8003097e0dc40e78b9f08fe1a9405e8aa30052108c20080ea804f) (q (ReplayFast.packedGroup 4 0xc1da8b59002a002c006800900ce00145c280e907b60f64615802b001e10fc009850f0031004e48d890900262432005c011000e0ddc00b803b0016037c06c801500ae222c46888ff0d2613cc04d88fa802f000c00088df11f900560038377076a00445ac80570a72005401d800b01be005c0068067000a0f6c1ec8c2b0a1e10fc00cc38d01a5005e1da8011000e0ddc00a803b0016037c5ac88dd11e6222c5be88d0802b00440038377076a0054006800518562e145ac88dd0002000c00b812900ea236200bc011000e0ddc1da800d000a0f6423f806707b6003c2b280a9120900560018001002a12fc0088007005a0ddc1da80170aca006403286450c921a9431f83e117b500660018001000e0ddc1da801116b2237401680df11be241c46c808b00e9005e0008011000e0ddc1da8c6903b222d447e4015800e0ddc1da801116b223740008003046a04a4005889701be1c8408b88d880271304226400f848608e44e88651138500360168377000605f41da86450c92191c4df863f0d6a270c02283db047a01e2002c01100ce0ddc001817d076a24d2000c001000e001447b400986ee004403286f30016027456c400586ee0ed40088b5900ae27dc56a8013000a26fc4e18009024e27ec00a813c80130ddc1da801116b2000c0be801701b6) (ReplayFast.packedGroup 0 0x27588f90022001c1bb800100ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19917 : (runProg 6 (evenMask 217) (s19917,get4 s19917 0) p19917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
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
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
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
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h2 h8 h10 h21 h38 h46 h52 h72 h74 h85 h99 h108 h116 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6181 u10 10) u21 21) u74 74) u85 85)
  have u89 := (R (R (R (R Z6182 u10 10) u21 21) u74 74) u85 85)
  have u59 := (R (R (R (R Z6183 u10 10) u21 21) u74 74) u85 85)
  have u123 := (R (R (R (R Z6184 u10 10) u21 21) u74 74) u85 85)
  have u35 := (R (R (R (R (R Z7218 u10 10) u21 21) u74 74) u85 85) u99 99)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s19917 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6762 u10 10) u74 74),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1141,Z2170,(R u128 Z3240 128)⟩,⟨⟨(R Z349 u72 72),Z7029,(R Z349 u72 72),(R Z349 u72 72)⟩,(R u91 Z1381 91),(R u46 Z2437 46),Z3550⟩,⟨⟨Z731,(R (R Z7228 u10 10) u74 74),Z731,Z731⟩,(R u27 Z1558 27),(R u101 Z2732 101),Z3824⟩,⟨⟨Z894,(R (R Z7610 u21 21) u85 85),Z894,Z894⟩,(R u116 (R u108 Z1861 108) 116),(R u116 Z2892 116),(R Z4460 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6815 u21 21) u85 85),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1183,(R (R u108 Z2273 108) u124 124),(R u128 Z3306 128)⟩,⟨⟨(R u91 Z557 91),(R (R Z7082 u21 21) u85 85),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1425 91),(R u121 Z2523 121),Z3635⟩,⟨⟨Z759,Z7310,Z759,Z759⟩,(R u91 Z1597 91),(R Z2778 u38 38),Z3866⟩,⟨⟨(R u27 Z954 27),Z7761,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z1898 101),Z2946,(R (R Z4797 u8 8) u72 72)⟩⟩,⟨⟨⟨Z161,Z6896,Z161,Z161⟩,Z1212,(R u46 Z2336 46),Z3355⟩,⟨⟨(R u108 Z611 108),Z7115,(R u108 Z611 108),(R u108 Z611 108)⟩,Z1510,Z2586,Z3716⟩,⟨⟨Z784,(R (R Z7490 u21 21) u85 85),Z784,Z784⟩,(R u128 Z1648 128),Z2811,(R (R Z4004 u8 8) u72 72)⟩,⟨(R Z1015 u52 52),(R u37 (R u35 Z1971 35) 37),(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z4898 u8 8) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z6949,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R Z1252 u72 72),Z2401,Z3433⟩,⟨⟨(R u46 Z681 46),(R (R Z7194 u10 10) u74 74),(R u46 Z681 46),(R u46 Z681 46)⟩,Z1535,(R u116 Z2689 116),Z3776⟩,⟨⟨Z822,Z7564,Z822,Z822⟩,Z1762,Z2857,Z4264⟩,⟨Z1109,(R Z2060 u72 72),(R u46 Z3178 46),(R (R Z6731 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6794,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1145 u85 85),(R u108 Z2197 108),Z3251⟩,⟨⟨(R (R Z429 u10 10) u25 25),(R (R Z7039 u10 10) u74 74),(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u128 (R u108 Z2467 108) 128),Z3577⟩,⟨⟨Z735,(R (R Z7236 u10 10) u74 74),Z735,Z735⟩,(R u27 Z1566 27),Z2753,Z3832⟩,⟨⟨Z920,Z7640,Z920,Z920⟩,(R u37 Z1880 37),Z2901,Z4668⟩⟩,⟨⟨⟨Z88,Z6826,Z88,Z88⟩,(R Z1195 u85 85),(R u46 (R u37 Z2278 37) 46),(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z570,Z7090,Z570,Z570⟩,(R (R Z1469 u21 21) u25 25),Z2551,Z3645⟩,⟨⟨Z764,(R (R Z7327 u21 21) u85 85),Z764,Z764⟩,(R Z1628 u64 64),Z2796,Z3880⟩,⟨(R u91 Z980 91),(R u101 Z1904 101),(R u57 Z2950 57),(R (R Z4824 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,(R (R Z6902 u10 10) u74 74),Z181,Z181⟩,(R Z1222 u8 8),(R u46 Z2348 46),Z3375⟩,⟨⟨Z640,Z7164,Z640,Z640⟩,Z1515,(R u35 Z2613 35),Z3722⟩,⟨⟨Z793,(R (R Z7498 u21 21) u85 85),Z793,Z793⟩,(R u128 Z1652 128),Z2819,(R (R Z4020 u8 8) u72 72)⟩,⟨Z1026,(R u101 Z1987 101),(R u57 Z3110 57),Z5466⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),(R (R Z6961 u21 21) u85 85),(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,Z1344,Z2414,Z3443⟩,⟨⟨(R u46 Z691 46),(R (R Z7205 u10 10) u74 74),(R u46 Z691 46),(R u46 Z691 46)⟩,Z1539,(R u116 Z2696 116),Z3786⟩,⟨⟨(R Z827 u72 72),(R (R Z7573 u21 21) u85 85),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u35 (R Z1787 u33 33) 35),Z2863,Z4324⟩,⟨Z1113,(R u57 Z2067 57),(R u128 Z3195 128),Z6743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6801,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1154,(R u108 Z2256 108),(R u128 Z3292 128)⟩,⟨⟨(R u27 Z515 27),(R (R Z7043 u10 10) u74 74),(R u27 Z515 27),(R u27 Z515 27)⟩,(R u27 Z1400 27),(R u108 Z2479 108),Z3596⟩,⟨⟨Z744,(R (R Z7254 u10 10) u74 74),Z744,Z744⟩,(R u91 Z1580 91),Z2760,Z3854⟩,⟨⟨Z930,Z7650,Z930,Z930⟩,(R u101 Z1890 101),(R u57 Z2915 57),Z4704⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z6875,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,Z1199,(R u37 Z2291 37),Z3319⟩,⟨⟨(R Z590 u44 44),(R (R Z7096 u21 21) u85 85),(R Z590 u44 44),(R Z590 u44 44)⟩,(R (R Z1495 u85 85) u89 89),(R u116 Z2568 116),Z3668⟩,⟨⟨Z771,Z7360,Z771,Z771⟩,(R Z1632 u64 64),Z2802,(R (R Z3894 u8 8) u72 72)⟩,⟨Z995,(R u101 Z1941 101),(R u57 Z2954 57),(R (R Z4862 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,(R (R Z6906 u10 10) u74 74),Z191,Z191⟩,Z1228,(R u46 (R Z2354 u38 38) 46),Z3382⟩,⟨⟨Z666,(R (R (R (R Z7175 u10 10) u21 21) u74 74) u85 85),Z666,Z666⟩,Z1520,(R (R Z2646 u99 99) u123 123),Z3749⟩,⟨⟨(R Z801 u8 8),Z7507,(R Z801 u8 8),(R Z801 u8 8)⟩,(R u101 (R u65 Z1704 65) 101),Z2841,(R (R Z4032 u8 8) u72 72)⟩,⟨(R u116 Z1033 116),(R u101 Z2000 101),(R u121 Z3136 121),Z6713⟩⟩,⟨⟨⟨(R Z297 u72 72),(R (R Z6969 u21 21) u85 85),(R Z297 u72 72),(R Z297 u72 72)⟩,(R (R Z1357 u74 74) u89 89),Z2427,Z3477⟩,⟨⟨Z711,(R (R Z7213 u10 10) u74 74),Z711,Z711⟩,Z1543,Z2700,Z3792⟩,⟨⟨(R u1 Z833 1),(R (R Z7583 u21 21) u85 85),(R u1 Z833 1),(R u1 Z833 1)⟩,Z1818,(R (R Z2881 u52 52) u64 64),Z4348⟩,⟨Z1133,Z2112,(R Z3209 u110 110),(R (R Z6749 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z6807 u21 21) u85 85),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1168,(R u108 Z2264 108),(R u128 Z3299 128)⟩,⟨⟨(R u91 Z544 91),(R (R Z7051 u10 10) u74 74),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u27 Z1404 27),(R u57 Z2493 57),Z3619⟩,⟨⟨Z753,(R (R Z7285 u10 10) u74 74),Z753,Z753⟩,(R u91 Z1590 91),Z2771,Z3861⟩,⟨⟨Z934,Z7695,Z934,Z934⟩,(R u101 Z1894 101),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6887,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1205,(R u101 Z2322 101),Z3341⟩,⟨⟨(R u108 Z600 108),(R (R Z7104 u21 21) u85 85),(R u108 Z600 108),(R u108 Z600 108)⟩,Z1502,(R u116 Z2579 116),Z3692⟩,⟨⟨Z775,(R (R Z7413 u21 21) u85 85),Z775,Z775⟩,Z1643,Z2806,(R (R Z3988 u8 8) u72 72)⟩,⟨Z1006,(R u37 Z1961 37),(R u121 Z2980 121),(R (R Z4866 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z6915 u10 10) u74 74),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R Z1248 u72 72),Z2388,Z3388⟩,⟨⟨Z671,(R (R Z7185 u10 10) u74 74),Z671,Z671⟩,Z1530,(R u116 Z2680 116),Z3757⟩,⟨⟨Z806,Z7526,Z806,Z806⟩,(R (R (R Z1735 u2 2) u33 33) u38 38),Z2853,(R (R Z4048 u8 8) u72 72)⟩,⟨Z1095,(R (R Z2033 u8 8) u38 38),Z3155,Z6719⟩⟩,⟨⟨⟨(R Z323 u8 8),Z6996,(R Z323 u8 8),(R Z323 u8 8)⟩,(R u27 Z1371 27),Z2432,Z3512⟩,⟨⟨Z724,(R (R (R (R Z7219 u10 10) u21 21) u74 74) u85 85),Z724,Z724⟩,Z1548,(R u37 Z2712 37),Z3811⟩,⟨⟨(R u65 Z866 65),(R (R Z7594 u21 21) u85 85),(R u65 Z866 65),(R u65 Z866 65)⟩,Z1831,(R u128 Z2887 128),Z4368⟩,⟨Z1137,(R (R Z2141 u10 10) u44 44),(R (R Z3233 u59 59) u64 64),(R (R Z6753 u10 10) u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u33 33),(R (R Z6766 u21 21) u85 85),(R (R (R u1 Z18 1) u2 2) u33 33),(R (R (R u1 Z18 1) u2 2) u33 33)⟩,(R Z1142 u85 85),(R u35 Z2181 35),(R u128 Z3245 128)⟩,⟨⟨(R Z350 u72 72),Z7034,(R Z350 u72 72),(R Z350 u72 72)⟩,(R u91 Z1387 91),(R u46 Z2439 46),Z3564⟩,⟨⟨Z732,(R (R Z7230 u10 10) u74 74),Z732,Z732⟩,(R u27 Z1559 27),(R u101 Z2734 101),Z3828⟩,⟨⟨Z896,(R (R Z7624 u21 21) u85 85),Z896,Z896⟩,(R u116 Z1863 116),(R u128 Z2894 128),Z4508⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6816 u21 21) u85 85),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1184,(R (R u108 Z2274 108) u124 124),(R u128 Z3310 128)⟩,⟨⟨(R u91 Z558 91),Z7083,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1426 91),Z2537,Z3641⟩,⟨⟨Z760,(R (R Z7320 u21 21) u85 85),Z760,Z760⟩,(R u91 Z1598 91),Z2784,Z3868⟩,⟨⟨(R u91 Z967 91),Z7766,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1899 101),(R u57 Z2947 57),(R (R Z4803 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z6898,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,Z1214,(R u46 Z2341 46),Z3359⟩,⟨⟨(R Z612 u74 74),Z7132,(R Z612 u74 74),(R Z612 u74 74)⟩,Z1511,Z2592,Z3718⟩,⟨⟨Z787,(R (R Z7491 u21 21) u85 85),Z787,Z787⟩,Z1649,Z2813,(R (R Z4008 u8 8) u72 72)⟩,⟨Z1018,(R u37 Z1972 37),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),(R (R (R Z4901 u8 8) u72 72) u124 124)⟩⟩,⟨⟨⟨Z247,Z6954,Z247,Z247⟩,(R Z1253 u72 72),Z2403,Z3437⟩,⟨⟨Z685,(R (R Z7199 u10 10) u74 74),Z685,Z685⟩,Z1536,(R u116 Z2692 116),Z3780⟩,⟨⟨(R Z824 u72 72),(R (R Z7567 u21 21) u85 85),(R Z824 u72 72),(R Z824 u72 72)⟩,Z1763,Z2858,Z4292⟩,⟨Z1110,(R Z2061 u72 72),(R Z3180 u64 64),Z6734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6795,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1146 u85 85),(R u108 Z2203 108),Z3252⟩,⟨⟨(R u65 Z443 65),(R (R (R (R Z7040 u10 10) u21 21) u74 74) u85 85),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u27 Z1395 27),(R u108 Z2468 108),Z3578⟩,⟨⟨Z738,(R (R Z7238 u10 10) u74 74),Z738,Z738⟩,(R u27 Z1570 27),Z2754,Z3833⟩,⟨⟨Z922,Z7644,Z922,Z922⟩,(R u37 Z1885 37),(R u128 (R u116 Z2902 116) 128),Z4680⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6843,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1196 u85 85),(R u46 (R u37 Z2281 37) 46),(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z582,Z7092,Z582,Z582⟩,Z1476,Z2558,Z3651⟩,⟨⟨Z765,Z7340,Z765,Z765⟩,(R Z1629 u64 64),Z2797,Z3881⟩,⟨Z985,(R u101 Z1934 101),(R u57 Z2951 57),(R (R Z4828 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z6903 u10 10) u74 74),(R Z188 u72 72),(R Z188 u72 72)⟩,(R Z1224 u8 8),(R u46 (R Z2350 u38 38) 46),Z3376⟩,⟨⟨Z642,Z7170,Z642,Z642⟩,Z1516,(R (R Z2616 u52 52) u59 59),Z3724⟩,⟨⟨Z796,(R (R Z7499 u21 21) u85 85),Z796,Z796⟩,Z1653,Z2824,(R (R Z4022 u8 8) u72 72)⟩,⟨Z1027,(R u101 Z1988 101),(R u57 Z3112 57),Z5490⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z6963 u21 21) u85 85),(R Z294 u72 72),(R Z294 u72 72)⟩,(R (R Z1354 u74 74) u89 89),Z2418,Z3463⟩,⟨⟨Z699,(R (R Z7207 u10 10) u74 74),Z699,Z699⟩,Z1540,(R (R u116 Z2697 116) u124 124),Z3787⟩,⟨⟨(R Z828 u72 72),(R (R Z7575 u21 21) u85 85),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u35 (R Z1788 u33 33) 35),Z2869,Z4328⟩,⟨Z1114,(R u57 Z2076 57),(R u128 Z3197 128),Z6745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6803,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1157,(R u108 Z2258 108),(R u128 Z3293 128)⟩,⟨⟨(R u27 Z518 27),(R (R Z7045 u10 10) u74 74),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u27 Z1401 27),(R u128 (R u108 Z2480 108) 128),Z3613⟩,⟨⟨Z747,(R (R Z7255 u10 10) u74 74),Z747,Z747⟩,(R u91 Z1584 91),Z2764,Z3858⟩,⟨⟨Z931,Z7664,Z931,Z931⟩,(R u101 Z1891 101),(R u57 Z2923 57),Z4716⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z6876,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,(R Z1200 u85 85),(R u101 Z2313 101),Z3322⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R (R Z7097 u21 21) u85 85),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,(R Z1496 u89 89),(R u116 Z2570 116),Z3689⟩,⟨⟨Z772,(R (R Z7398 u21 21) u85 85),Z772,Z772⟩,Z1634,Z2803,(R (R Z3976 u8 8) u72 72)⟩,⟨Z1000,Z1958,(R u121 Z2977 121),(R (R Z4863 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z6907 u10 10) u74 74),(R Z192 u72 72),(R Z192 u72 72)⟩,Z1229,(R u46 (R Z2355 u38 38) 46),Z3384⟩,⟨⟨Z668,(R (R Z7176 u10 10) u74 74),Z668,Z668⟩,Z1527,(R u116 Z2674 116),Z3750⟩,⟨⟨(R Z802 u8 8),Z7509,(R Z802 u8 8),(R Z802 u8 8)⟩,Z1712,Z2847,(R (R Z4036 u8 8) u72 72)⟩,⟨(R u116 Z1034 116),Z2011,(R u121 Z3137 121),(R (R Z6714 u10 10) u74 74)⟩⟩,⟨⟨⟨Z298,Z6972,Z298,Z298⟩,(R u27 Z1363 27),Z2429,Z3508⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R (R (R (R Z7215 u10 10) u21 21) u74 74) u85 85),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,Z1544,(R u37 Z2703 37),Z3803⟩,⟨⟨(R u1 Z840 1),(R (R Z7585 u21 21) u85 85),(R u1 Z840 1),(R u1 Z840 1)⟩,(R u35 Z1819 35),(R (R Z2884 u52 52) u64 64),Z4356⟩,⟨Z1134,Z2117,Z3211,(R (R Z6750 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z6808 u21 21) u85 85),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1170 u21 21),(R u108 Z2267 108),(R u128 Z3300 128)⟩,⟨⟨(R u91 Z546 91),Z7057,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1421 91),(R u57 Z2499 57),Z3620⟩,⟨⟨Z754,(R (R Z7290 u10 10) u74 74),Z754,Z754⟩,(R u91 Z1591 91),(R Z2774 u38 38),Z3862⟩,⟨⟨Z935,Z7745,Z935,Z935⟩,(R u101 Z1895 101),(R u121 Z2931 121),(R (R Z4758 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6888 u21 21) u85 85),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1206,(R u46 Z2330 46),Z3351⟩,⟨⟨Z608,(R (R Z7105 u21 21) u85 85),Z608,Z608⟩,Z1504,(R u116 Z2580 116),Z3694⟩,⟨⟨Z777,(R (R Z7421 u21 21) u85 85),Z777,Z777⟩,Z1644,Z2807,(R (R Z3992 u8 8) u72 72)⟩,⟨(R Z1011 u52 52),(R u37 Z1962 37),(R u121 Z2981 121),(R (R Z4867 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z6946 u21 21) u85 85),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1249,Z2389,Z3390⟩,⟨⟨Z673,(R (R Z7186 u10 10) u74 74),Z673,Z673⟩,Z1531,(R u116 Z2683 116),Z3763⟩,⟨⟨Z809,Z7528,Z809,Z809⟩,Z1759,Z2854,Z4196⟩,⟨Z1106,(R (R Z2034 u8 8) u38 38),Z3158,Z6721⟩⟩,⟨⟨⟨(R Z324 u8 8),Z6999,(R Z324 u8 8),(R Z324 u8 8)⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),Z2433,Z3539⟩,⟨⟨Z726,(R (R (R (R Z7222 u10 10) u21 21) u74 74) u85 85),Z726,Z726⟩,Z1549,(R u37 Z2714 37),Z3813⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z7595 u21 21) u85 85),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,(R u116 (R u108 Z1858 108) 116),Z2888,Z4416⟩,⟨Z1138,(R u108 Z2145 108),(R (R Z3234 u59 59) u64 64),(R (R Z6754 u10 10) u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6769,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1143 u85 85),(R u35 Z2188 35),(R u128 Z3246 128)⟩,⟨⟨Z352,(R (R Z7037 u10 10) u74 74),Z352,Z352⟩,(R u91 Z1388 91),Z2444,Z3572⟩,⟨⟨Z733,(R (R Z7233 u10 10) u74 74),Z733,Z733⟩,(R u27 Z1560 27),(R u101 Z2738 101),Z3829⟩,⟨⟨Z898,(R (R Z7625 u21 21) u85 85),Z898,Z898⟩,(R u116 (R u108 Z1864 108) 116),(R u128 (R u116 Z2896 116) 128),Z4512⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6819,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1193,(R (R u108 Z2275 108) u124 124),(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z560,Z7085,Z560,Z560⟩,(R u91 Z1428 91),Z2541,Z3642⟩,⟨⟨Z761,(R (R Z7322 u21 21) u85 85),Z761,Z761⟩,Z1606,Z2790,Z3874⟩,⟨⟨(R u91 Z971 91),Z7815,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1901 101),(R u57 Z2948 57),(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z6899,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,Z1216,(R u46 Z2342 46),Z3372⟩,⟨⟨Z618,Z7134,Z618,Z618⟩,Z1512,Z2594,Z3719⟩,⟨⟨Z789,(R (R Z7493 u21 21) u85 85),Z789,Z789⟩,(R u128 Z1650 128),Z2815,(R (R Z4012 u8 8) u72 72)⟩,⟨(R u116 Z1022 116),(R u37 Z1973 37),Z3105,(R Z5018 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z6956,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,(R Z1329 u25 25),Z2404,Z3439⟩,⟨⟨(R u46 Z686 46),(R (R (R (R Z7202 u10 10) u21 21) u74 74) u85 85),(R u46 Z686 46),(R u46 Z686 46)⟩,Z1537,(R (R u116 Z2694 116) u124 124),Z3783⟩,⟨⟨(R Z825 u72 72),(R (R Z7568 u21 21) u85 85),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u35 Z1773 35),Z2859,Z4316⟩,⟨Z1111,(R Z2062 u72 72),(R u128 Z3186 128),(R (R Z6735 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6796,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1147,(R (R Z2222 u99 99) u123 123),Z3257⟩,⟨⟨(R u65 Z450 65),(R (R Z7041 u10 10) u74 74),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u27 Z1398 27),(R u128 Z2471 128),Z3579⟩,⟨⟨Z739,(R (R Z7246 u10 10) u74 74),Z739,Z739⟩,(R u27 Z1571 27),Z2755,Z3835⟩,⟨⟨Z924,Z7647,Z924,Z924⟩,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R u128 (R u116 Z2903 116) 128),(R Z4684 u124 124)⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z6845,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,(R Z1197 u85 85),(R u46 (R u37 Z2284 37) 46),(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z7093,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,Z1483,Z2560,Z3661⟩,⟨⟨Z768,Z7357,Z768,Z768⟩,(R Z1630 u64 64),Z2800,Z3883⟩,⟨Z989,(R u101 Z1937 101),(R u57 Z2952 57),(R (R Z4855 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R (R Z6904 u10 10) u21 21) u74 74) u85 85),(R Z189 u72 72),(R Z189 u72 72)⟩,(R Z1225 u8 8),(R u46 (R Z2351 u38 38) 46),Z3378⟩,⟨⟨Z647,(R (R Z7173 u10 10) u74 74),Z647,Z647⟩,Z1518,(R u116 Z2621 116),Z3743⟩,⟨⟨(R Z799 u8 8),Z7501,(R Z799 u8 8),(R Z799 u8 8)⟩,(R u101 (R u65 Z1692 65) 101),Z2830,(R (R Z4024 u8 8) u72 72)⟩,⟨(R u116 Z1028 116),(R u101 Z1998 101),(R u57 Z3118 57),(R Z5714 u124 124)⟩⟩,⟨⟨⟨(R Z295 u72 72),(R (R Z6966 u21 21) u85 85),(R Z295 u72 72),(R Z295 u72 72)⟩,(R Z1355 u89 89),Z2420,Z3472⟩,⟨⟨Z700,(R (R Z7210 u10 10) u74 74),Z700,Z700⟩,Z1541,(R (R u116 Z2698 116) u124 124),Z3789⟩,⟨⟨(R Z829 u72 72),(R (R Z7578 u21 21) u85 85),(R Z829 u72 72),(R Z829 u72 72)⟩,(R u35 (R Z1789 u33 33) 35),Z2875,Z4336⟩,⟨Z1115,(R u57 Z2080 57),(R u128 Z3199 128),Z6746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6804,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1158,(R u108 Z2260 108),(R u128 Z3294 128)⟩,⟨⟨(R u27 Z522 27),(R (R Z7048 u10 10) u74 74),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u27 Z1402 27),(R u128 Z2481 128),Z3614⟩,⟨⟨Z751,(R (R Z7269 u10 10) u74 74),Z751,Z751⟩,(R u91 Z1585 91),Z2766,Z3859⟩,⟨⟨Z932,Z7679,Z932,Z932⟩,(R u101 Z1892 101),(R u57 Z2924 57),(R Z4724 u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6881,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1201,(R u101 Z2316 101),Z3337⟩,⟨⟨Z596,(R (R Z7099 u21 21) u85 85),Z596,Z596⟩,Z1500,(R u116 Z2571 116),Z3690⟩,⟨⟨Z773,(R (R Z7411 u21 21) u85 85),Z773,Z773⟩,(R u128 Z1641 128),Z2804,(R (R Z3980 u8 8) u72 72)⟩,⟨Z1001,(R u37 (R u35 Z1959 35) 37),(R u121 Z2978 121),(R (R Z4864 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z6912 u10 10) u74 74),(R Z193 u72 72),(R Z193 u72 72)⟩,Z1232,Z2382,Z3385⟩,⟨⟨Z669,(R (R Z7177 u10 10) u74 74),Z669,Z669⟩,Z1528,(R u116 Z2676 116),Z3752⟩,⟨⟨(R Z803 u8 8),Z7510,(R Z803 u8 8),(R Z803 u8 8)⟩,Z1726,Z2850,(R (R (R Z4040 u8 8) u72 72) u124 124)⟩,⟨(R u116 Z1035 116),Z2028,(R u121 Z3138 121),Z6717⟩⟩,⟨⟨⟨Z300,Z6977,Z300,Z300⟩,(R u27 Z1364 27),Z2430,Z3509⟩,⟨⟨(R (R Z722 u74 74) u110 110),(R (R (R (R Z7216 u10 10) u21 21) u74 74) u85 85),(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,Z1545,(R u37 Z2706 37),Z3805⟩,⟨⟨(R (R Z852 u21 21) u25 25),(R (R Z7589 u21 21) u85 85),(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,(R u35 Z1822 35),(R (R Z2885 u52 52) u64 64),(R Z4360 u124 124)⟩,⟨Z1135,(R u46 Z2122 46),Z3225,(R (R (R (R Z6751 u10 10) u21 21) u74 74) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z6810 u21 21) u85 85),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1180,(R (R u108 Z2270 108) u124 124),(R u128 Z3304 128)⟩,⟨⟨(R u91 Z548 91),Z7063,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1422 91),(R Z2511 u33 33),Z3632⟩,⟨⟨Z755,(R (R Z7307 u21 21) u85 85),Z755,Z755⟩,(R u91 Z1592 91),(R Z2776 u38 38),Z3863⟩,⟨⟨(R u27 Z941 27),Z7746,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z1896 101),(R u121 Z2939 121),(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6889,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1208,(R u46 Z2332 46),Z3352⟩,⟨⟨(R u108 Z609 108),Z7108,(R u108 Z609 108),(R u108 Z609 108)⟩,Z1507,(R u116 Z2581 116),Z3696⟩,⟨⟨Z778,Z7431,Z778,Z778⟩,Z1646,Z2808,(R (R Z3996 u8 8) u72 72)⟩,⟨(R Z1012 u52 52),(R u37 (R u35 Z1969 35) 37),(R u121 Z2982 121),(R (R Z4876 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z6947,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R Z1250 u72 72),Z2392,Z3403⟩,⟨⟨(R u46 Z675 46),(R (R (R (R Z7189 u10 10) u21 21) u74 74) u85 85),(R u46 Z675 46),(R u46 Z675 46)⟩,Z1532,(R u116 Z2685 116),Z3774⟩,⟨⟨Z815,Z7529,Z815,Z815⟩,Z1760,Z2855,Z4248⟩,⟨Z1107,(R (R Z2035 u8 8) u38 38),(R u46 Z3166 46),Z6728⟩⟩,⟨⟨⟨(R Z347 u72 72),Z7013,(R Z347 u72 72),(R Z347 u72 72)⟩,(R u91 Z1379 91),Z2434,Z3543⟩,⟨⟨Z728,(R (R (R (R Z7224 u10 10) u21 21) u74 74) u85 85),Z728,Z728⟩,Z1552,(R Z2722 u21 21),Z3816⟩,⟨⟨Z883,(R (R Z7607 u21 21) u85 85),Z883,Z883⟩,(R u108 Z1859 108),Z2889,Z4448⟩,⟨Z1139,(R u108 Z2157 108),(R (R Z3236 u59 59) u64 64),(R (R Z6759 u10 10) u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6793 u21 21) u85 85),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1144 u85 85),(R (R Z2193 u44 44) u59 59),(R u128 Z3247 128)⟩,⟨⟨(R u1 Z424 1),(R (R Z7038 u10 10) u74 74),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u91 Z1390 91),(R u46 Z2450 46),Z3575⟩,⟨⟨Z734,(R (R Z7235 u10 10) u74 74),Z734,Z734⟩,(R u27 Z1564 27),(R u101 Z2740 101),Z3830⟩,⟨⟨Z901,(R (R Z7630 u21 21) u85 85),Z901,Z901⟩,(R u37 Z1879 37),(R u116 Z2898 116),Z4644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6824,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1194,Z2276,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z565,Z7087,Z565,Z565⟩,(R Z1446 u124 124),Z2547,Z3644⟩,⟨⟨Z763,(R (R Z7324 u21 21) u85 85),Z763,Z763⟩,Z1620,Z2794,Z3875⟩,⟨(R u91 Z979 91),(R u101 Z1902 101),(R u57 Z2949 57),(R (R Z4809 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),(R (R Z6901 u10 10) u74 74),(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,Z1219,(R u46 Z2345 46),Z3373⟩,⟨⟨Z631,Z7135,Z631,Z631⟩,Z1513,(R u35 Z2606 35),Z3721⟩,⟨⟨Z790,(R (R Z7496 u21 21) u85 85),Z790,Z790⟩,(R u128 Z1651 128),Z2817,(R (R Z4016 u8 8) u72 72)⟩,⟨(R u116 Z1025 116),(R u37 Z1974 37),(R u57 Z3106 57),Z5095⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),(R (R Z6959 u21 21) u85 85),(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,(R (R Z1330 u10 10) u25 25),Z2406,Z3441⟩,⟨⟨(R u46 Z687 46),(R (R Z7203 u10 10) u74 74),(R u46 Z687 46),(R u46 Z687 46)⟩,Z1538,(R (R u116 Z2695 116) u124 124),Z3784⟩,⟨⟨Z826,(R (R Z7570 u21 21) u85 85),Z826,Z826⟩,(R u35 (R Z1786 u33 33) 35),Z2862,Z4320⟩,⟨Z1112,(R Z2063 u72 72),(R u128 Z3188 128),Z6738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6798,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1148,(R u108 Z2253 108),(R Z3263 u123 123)⟩,⟨⟨Z512,(R (R Z7042 u10 10) u74 74),Z512,Z512⟩,(R u27 Z1399 27),(R u128 (R u108 Z2478 108) 128),Z3589⟩,⟨⟨Z742,(R (R Z7252 u10 10) u74 74),Z742,Z742⟩,(R u27 Z1572 27),Z2757,Z3839⟩,⟨⟨Z927,Z7649,Z927,Z927⟩,(R u101 Z1889 101),(R u116 Z2904 116),Z4688⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6846,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1198 u85 85),(R u46 (R u37 Z2285 37) 46),Z3317⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R (R Z7095 u21 21) u85 85),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,(R (R Z1494 u85 85) u89 89),(R Z2563 u52 52),Z3663⟩,⟨⟨Z770,Z7359,Z770,Z770⟩,(R Z1631 u64 64),Z2801,Z3886⟩,⟨Z992,(R u101 Z1938 101),(R u57 Z2953 57),(R (R Z4861 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z6905 u10 10) u74 74),(R Z190 u72 72),(R Z190 u72 72)⟩,(R Z1227 u8 8),(R u46 (R Z2353 u38 38) 46),Z3380⟩,⟨⟨Z665,(R (R Z7174 u10 10) u74 74),Z665,Z665⟩,Z1519,(R u116 Z2627 116),Z3746⟩,⟨⟨Z800,Z7502,Z800,Z800⟩,(R u101 (R u65 Z1703 65) 101),Z2839,(R (R Z4028 u8 8) u72 72)⟩,⟨(R u116 Z1031 116),(R u101 Z1999 101),(R u121 Z3132 121),Z5770⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R Z6968 u21 21) u85 85),(R Z296 u72 72),(R Z296 u72 72)⟩,(R (R Z1356 u74 74) u89 89),Z2425,Z3475⟩,⟨⟨Z705,(R (R Z7212 u10 10) u74 74),Z705,Z705⟩,Z1542,(R (R u116 Z2699 116) u124 124),Z3791⟩,⟨⟨Z830,(R (R Z7580 u21 21) u85 85),Z830,Z830⟩,(R u35 (R Z1791 u33 33) 35),(R (R Z2880 u52 52) u64 64),Z4344⟩,⟨Z1132,(R u121 Z2093 121),Z3202,(R (R Z6748 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6806 u21 21) u85 85),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1167,(R u108 Z2262 108),(R u128 Z3298 128)⟩,⟨⟨(R u27 Z531 27),(R (R Z7050 u10 10) u74 74),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u27 Z1403 27),(R u57 Z2490 57),Z3616⟩,⟨⟨Z752,(R (R Z7284 u10 10) u74 74),Z752,Z752⟩,(R u91 Z1586 91),Z2768,Z3860⟩,⟨⟨Z933,Z7680,Z933,Z933⟩,(R u101 Z1893 101),(R u57 Z2926 57),(R (R Z4747 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6884 u10 10) u74 74),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1202,(R u101 Z2317 101),Z3339⟩,⟨⟨(R u108 Z598 108),(R (R Z7102 u21 21) u85 85),(R u108 Z598 108),(R u108 Z598 108)⟩,Z1501,(R u116 Z2578 116),Z3691⟩,⟨⟨Z774,(R (R Z7412 u21 21) u85 85),Z774,Z774⟩,(R u128 Z1642 128),Z2805,(R (R Z3984 u8 8) u72 72)⟩,⟨Z1003,(R u37 Z1960 37),(R u121 Z2979 121),(R (R (R Z4865 u8 8) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z6914 u10 10) u74 74),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1238,Z2383,Z3386⟩,⟨⟨Z670,(R (R Z7178 u10 10) u74 74),Z670,Z670⟩,Z1529,(R u116 Z2677 116),Z3756⟩,⟨⟨Z804,Z7519,Z804,Z804⟩,(R (R (R Z1734 u2 2) u33 33) u38 38),Z2852,(R (R Z4044 u8 8) u72 72)⟩,⟨Z1036,(R Z2032 u38 38),(R u121 Z3144 121),(R (R Z6718 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z322 u8 8),Z6979,(R Z322 u8 8),(R Z322 u8 8)⟩,(R u27 Z1365 27),Z2431,Z3510⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R (R (R (R Z7217 u10 10) u21 21) u74 74) u85 85),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,Z1546,(R u37 Z2708 37),Z3810⟩,⟨⟨(R u65 Z859 65),(R (R Z7592 u21 21) u85 85),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u35 Z1825 35),(R u116 Z2886 116),Z4364⟩,⟨Z1136,(R u46 Z2134 46),Z3227,(R (R Z6752 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z6813 u21 21) u85 85),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1182,(R (R u108 Z2272 108) u124 124),(R u128 Z3305 128)⟩,⟨⟨(R u91 Z554 91),(R (R Z7069 u21 21) u85 85),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1423 91),(R u121 Z2516 121),Z3633⟩,⟨⟨Z758,Z7308,Z758,Z758⟩,(R u91 Z1596 91),(R Z2777 u38 38),Z3864⟩,⟨⟨(R u27 Z945 27),Z7760,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z1897 101),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4789 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z6891,Z141,Z141⟩,Z1210,(R u46 Z2333 46),Z3353⟩,⟨⟨(R u108 Z610 108),Z7113,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1509,(R u116 Z2583 116),Z3708⟩,⟨⟨Z781,(R (R Z7489 u21 21) u85 85),Z781,Z781⟩,(R u128 Z1647 128),Z2810,(R (R Z4000 u8 8) u72 72)⟩,⟨(R Z1014 u52 52),(R u37 (R u35 Z1970 35) 37),(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64),(R (R Z4884 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z6948,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R Z1251 u72 72),Z2395,Z3432⟩,⟨⟨(R u46 Z680 46),(R (R Z7191 u10 10) u74 74),(R u46 Z680 46),(R u46 Z680 46)⟩,Z1534,(R u116 Z2686 116),Z3775⟩,⟨⟨Z819,Z7558,Z819,Z819⟩,Z1761,Z2856,Z4256⟩,⟨Z1108,(R (R Z2037 u8 8) u38 38),(R u46 Z3175 46),Z6729⟩⟩,⟨⟨⟨(R Z348 u72 72),Z7028,(R Z348 u72 72),(R Z348 u72 72)⟩,(R u91 Z1380 91),Z2435,Z3545⟩,⟨⟨Z729,(R (R (R (R Z7225 u10 10) u21 21) u74 74) u85 85),Z729,Z729⟩,(R u27 Z1554 27),(R u101 Z2729 101),Z3823⟩,⟨⟨Z887,(R (R Z7609 u21 21) u85 85),Z887,Z887⟩,(R u116 Z1860 116),(R u128 (R u116 Z2890 116) 128),Z4456⟩,⟨Z1140,(R (R Z2168 u74 74) u110 110),(R u128 Z3239 128),(R (R Z6761 u10 10) u74 74)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19917 ok19917)
