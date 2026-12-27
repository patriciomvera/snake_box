import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s33791 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539301) (lf 57349) (lf 57349)) (node (lf 6912598055) (lf 9150611967044938924060) (lf 6912598055) (lf 6912598055)) (node (lf 565315) (lf 1153051258992459884) (lf 565315) (lf 565315)) (node (lf 2007267) (lf 8781587015776552484896) (lf 2007267) (lf 2007267))) (node (node (lf 900812294652502150) (lf 92369177608216) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7449468943) (lf 9298194936729743179822) (lf 7449468943) (lf 7449468943)) (node (lf 1728595) (lf 114358336749576) (lf 1728595) (lf 1728595)) (node (lf 141304224768237) (lf 9445669823322025230406) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10330428900450345598984) (lf 105565599039546) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564857) (lf 806222408020246540) (lf 1564857) (lf 1564857)) (node (lf 1576329145255452702) (lf 114358605185036) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 9482770506747171700960)) (node (node (lf 122606352326807) (lf 7822176177757792567324) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472891) (lf 846775148047990832) (lf 139101174472891) (lf 139101174472891)) (node (lf 13429788193594314407980) (lf 8781713106670514438158) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3375413))) (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (node (lf 11879653543) (lf 9298023791147809767454) (lf 11879653543) (lf 11879653543)) (node (lf 1630279) (lf 6936615357632695353352) (lf 1630279) (lf 1630279)) (node (lf 8389566565) (lf 7674737344151785357360) (lf 8389566565) (lf 8389566565))) (node (node (lf 148437156880390) (lf 126454307012636) (lf 148437156880390) (lf 148437156880390)) (node (lf 35737416622121) (lf 8486367067296275890234) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295802005) (lf 78074720927756) (lf 14295802005) (lf 14295802005)) (node (lf 141304358985967) (lf 140751448047696) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 2080612371) (lf 136352864600136) (lf 2080612371) (lf 2080612371)) (node (lf 4362543145) (lf 16577036300) (lf 4362543145) (lf 4362543145)) (node (lf 15101321425) (lf 7231790287708884205582) (lf 15101321425) (lf 15101321425)) (lf 3293449)) (node (node (lf 53330676293661) (lf 8855211860285916020764) (lf 53330676293661) (lf 53330676293661)) (node (lf 1564735) (lf 12617932860) (lf 1564735) (lf 1564735)) (node (lf 69826572574823) (lf 8707709960891962720276) (lf 69826572574823) (lf 69826572574823)) (lf 3547567))) (node (node (node (lf 1220741) (lf 3473785) (lf 1220741) (lf 1220741)) (node (lf 1342130966965354530) (lf 9371729710346070769708) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 114912455614661) (lf 7305631303900850290696) (lf 114912455614661) (lf 114912455614661)) (node (lf 1040503) (lf 107764756545596) (lf 1040503) (lf 1040503))) (node (node (lf 83418980732527781374738436) (lf 94569274638376) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751766697) (lf 9372081002112122585152) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711868569) (lf 7305631306099873546252) (lf 16711868569) (lf 16711868569)) (lf 70927023808625)) (node (node (lf 237581) (lf 131956831289446) (lf 237581) (lf 237581)) (node (lf 499771) (lf 936826795805245454) (lf 499771) (lf 499771)) (node (lf 1603345245797105732) (lf 7231916388498450808846) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3227925)) (node (node (lf 8265006124671624773784) (lf 7084387479601361141788) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325167) (lf 936857586157355078) (lf 17114325167) (lf 17114325167)) (node (lf 70926084202605) (lf 8781587009179482718228) (lf 70926084202605) (lf 70926084202605)) (lf 3293515))) (node (node (node (lf 13356032135) (lf 3277185) (lf 13356032135) (lf 13356032135)) (node (lf 103915728511117) (lf 9371909854331165917228) (lf 103915728511117) (lf 103915728511117)) (node (lf 1827015) (lf 103363220307976) (lf 1827015) (lf 1827015)) (node (lf 8523849851) (lf 8191291225207982391364) (lf 8523849851) (lf 8523849851))) (node (node (lf 2080579607) (lf 138550008840236) (lf 2080579607) (lf 2080579607)) (node (lf 1466531) (lf 806232303356608520) (lf 1466531) (lf 1466531)) (node (lf 8389402709) (lf 103363488743436) (lf 8389402709) (lf 8389402709)) (lf 116061638510497148122693696)) (node (node (lf 103364831715476) (lf 9150593950447406153752) (lf 103364831715476) (lf 103364831715476)) (node (lf 68723570860077) (lf 9933086740) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315742819) (lf 8781532962685419290638) (lf 7315742819) (lf 7315742819)) (lf 3178785)) (node (node (lf 11611218053) (lf 8412670146501176623132) (lf 11611218053) (lf 11611218053)) (node (lf 141300197744801) (lf 1112519963803762768) (lf 141300197744801) (lf 141300197744801)) (node (lf 132507191877809) (lf 7231970441589584003104) (lf 132507191877809) (lf 132507191877809)) (lf 3178845)))) (node (node (node (node (lf 155655) (lf 3457383) (lf 155655) (lf 155655)) (node (lf 15503515811) (lf 9150620974244193681436) (lf 15503515811) (lf 15503515811)) (node (lf 1613893) (lf 5903588682303826657288) (lf 1613893) (lf 1613893)) (node (lf 2023603) (lf 9445732852826087604256) (lf 2023603) (lf 2023603))) (node (node (lf 147336437276676) (lf 86871887822876) (lf 147336437276676) (lf 147336437276676)) (node (lf 105015240155279) (lf 7379535397975390371892) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295916691) (lf 8707863076682223829000) (lf 14295916691) (lf 14295916691)) (node (lf 139104664527037) (lf 9445732873716808532038) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88520954929289) (lf 136351925076026) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564851) (lf 1112477078286237708) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 122055186694156) (lf 1843297) (lf 1843297)) (lf 9482761497348356702400)) (node (node (lf 855771900802154638) (lf 9150341751067296202780) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 139101174472885) (lf 999895882286219312) (lf 139101174472885) (lf 139101174472885)) (node (lf 132507057823917) (lf 87970862596116) (lf 132507057823917) (lf 132507057823917)) (lf 3359031))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 11879653513) (lf 9150368779262130241576) (lf 11879653513) (lf 11879653513)) (node (lf 12027736542807803314182) (lf 78074452492296) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852433461) (lf 8781541988576371720240) (lf 7852433461) (lf 7852433461))) (node (node (lf 95668115988614) (lf 139648446742556) (lf 95668115988614) (lf 95668115988614)) (node (lf 62125695672361) (lf 9298059835337991585850) (lf 62125695672361) (lf 62125695672361)) (node (lf 12618104419007622332438) (lf 6493920523659648335884) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141304358756543) (lf 129757271130206) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 155035032076316) (lf 131955623329876) (lf 155035032076316) (lf 155035032076316)) (node (lf 8120639513) (lf 1071955127001006092) (lf 8120639513) (lf 8120639513)) (node (lf 17248821457) (lf 8707529813608332689422) (lf 17248821457) (lf 17248821457)) (lf 3244301)) (node (node (lf 10625756967207516225564) (lf 6862972507520915324956) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341883) (lf 1071960077420576828) (lf 8523341883) (lf 8523341883)) (node (lf 61030076833839) (lf 107762072190996) (lf 61030076833839) (lf 61030076833839)) (lf 3260741))) (node (node (node (lf 1006706695) (lf 3375485) (lf 1006706695) (lf 1006706695)) (node (lf 3288702989) (lf 9297969755648862617644) (lf 3288702989) (lf 3288702989)) (node (lf 13490512009) (lf 8707583853505326350344) (lf 13490512009) (lf 13490512009)) (node (lf 2089207) (lf 8781541995173441486908) (lf 2089207) (lf 2089207))) (node (node (lf 99516071190675) (lf 123156577386536) (lf 99516071190675) (lf 99516071190675)) (node (lf 864788446912544936) (lf 8855464092651374805076) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16711852233) (lf 8707583855704349605900) (lf 16711852233) (lf 16711852233)) (lf 70927023743041)) (node (node (lf 2214830093) (lf 139654083887216) (lf 2214830093) (lf 2214830093)) (node (lf 1126004373065261234) (lf 1062947927880466446) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 134706081079493) (lf 96766553096206) (lf 134706081079493) (lf 134706081079493)) (lf 3408153)) (node (node (lf 1335331) (lf 8412553052910864777244) (lf 1335331) (lf 1335331)) (node (lf 35738222010401) (lf 13289021510) (lf 35738222010401) (lf 35738222010401)) (node (lf 70926084202545) (lf 129752305074196) (lf 70926084202545) (lf 70926084202545)) (lf 3244369))) (node (node (node (lf 9740061028098481635332) (lf 11543273516) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15906349229) (lf 6862999539014284247086) (lf 15906349229) (lf 15906349229)) (node (lf 1826959) (lf 7674728314962298044424) (lf 1826959) (lf 1826959)) (node (lf 16980598971) (lf 9445669822222513602628) (lf 16980598971) (lf 16980598971))) (node (node (lf 10671546515) (lf 105564793733166) (lf 10671546515) (lf 10671546515)) (node (lf 93091568025198314593337364) (lf 882780301741817864) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 191323345518676) (lf 8191237151226128269324) (lf 191323345518676) (lf 191323345518676)) (lf 141304358969537)) (node (node (lf 1302559) (lf 6862900449926877265948) (lf 1302559) (lf 1302559)) (node (lf 35738221912093) (lf 891811143248035872) (lf 35738221912093) (lf 35738221912093)) (node (lf 8255299691) (lf 8707754993589701623822) (lf 8255299691) (lf 8255299691)) (lf 3375401)) (node (node (lf 12148121733) (lf 9371900838335818137628) (lf 12148121733) (lf 12148121733)) (node (lf 141300197728433) (lf 1071978769118249054) (lf 141300197728433) (lf 141300197728433)) (node (lf 141303419117745) (lf 7674728328156437577760) (lf 141303419117745) (lf 141303419117745)) (lf 3293533)))) (node (node (node (node (lf 548883) (lf 3244397) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 9372026939125384740892) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940559313576148996) (lf 7305541231908302716936) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859795) (lf 103365904662576) (lf 1859795) (lf 1859795))) (node (node (lf 94568470126724) (lf 98966515908636) (lf 94568470126724) (lf 94568470126724)) (node (lf 1071953480082833550) (lf 9371783757939645825076) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5704933397) (lf 140746616209416) (lf 5704933397) (lf 5704933397)) (node (lf 1153060609606910140) (lf 8781713137456840015942) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 101715631349909) (lf 131954281152576) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564823) (lf 891811141905858572) (lf 1564823) (lf 1564823)) (node (lf 70925010329681) (lf 130851279847436) (lf 70925010329681) (lf 70925010329681)) (lf 3318163)) (node (node (lf 999903581552427150) (lf 6641602571436743295004) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139100905971869) (lf 16577331248) (lf 139100905971869) (lf 139100905971869)) (node (lf 1135039063399366828) (lf 7231916391796985692180) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3522871))) (node (node (node (lf 4630683653) (lf 3473779) (lf 4630683653) (lf 4630683653)) (node (lf 3959808045) (lf 9298167911833444024360) (lf 3959808045) (lf 3959808045)) (node (lf 1646665) (lf 6936642379230459625480) (lf 1646665) (lf 1646665)) (node (lf 16712114357) (lf 8781587024572645507120) (lf 16712114357) (lf 16712114357))) (node (node (lf 10134659219) (lf 102265185058846) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126824) (lf 8855337980866691924032) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14967038103) (lf 8191020978444014092300) (lf 14967038103) (lf 14967038103)) (node (lf 9445881521099733975230) (lf 9445804944504986124382) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 2214830101) (lf 139652339056726) (lf 2214830101) (lf 2214830101)) (node (lf 12953526441) (lf 806241099852414990) (lf 12953526441) (lf 12953526441)) (node (lf 1153045214564843680) (lf 7231844330904412749838) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3162383)) (node (node (lf 106113677910169) (lf 8486285986010308657180) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575611) (lf 1112497972765573188) (lf 12953575611) (lf 12953575611)) (node (lf 13503521126143666995246) (lf 8191246162823429537812) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3227975))) (node (node (node (lf 4764852231) (lf 3473789) (lf 4764852231) (lf 4764852231)) (node (lf 7315234829) (lf 7379562415175108132908) (lf 7315234829) (lf 7315234829)) (node (lf 14027399305) (lf 7305703361494888349704) (lf 14027399305) (lf 14027399305)) (node (lf 1693423836756623476) (lf 130854501072956) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 117110136316053) (lf 102266124582956) (lf 117110136316053) (lf 117110136316053)) (node (lf 1080969475564880040) (lf 9298240000213807661152) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 15101141145) (lf 7231916387398939181068) (lf 15101141145) (lf 15101141145)) (lf 70926889590849)) (node (node (lf 4093878293) (lf 6346382606463792283672) (lf 4093878293) (lf 4093878293)) (node (lf 35738222026805) (lf 1112477078823108628) (lf 35738222026805) (lf 35738222026805)) (node (lf 1099008066820260036) (lf 7305757407988951777294) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3522841)) (node (node (lf 1859747) (lf 9371783744745506291740) (lf 1859747) (lf 1859747)) (node (lf 35737953509409) (lf 1112519963132674118) (lf 35737953509409) (lf 35737953509409)) (node (lf 62129722499121) (lf 9445795896623801139220) (lf 62129722499121) (lf 62129722499121)) (lf 3162451))) (node (node (node (lf 9740205152083657170948) (lf 1080947480969371672) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1433647) (lf 7084387489496965791790) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 9445615746041636225032) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389615725) (lf 129755526299716) (lf 8389615725) (lf 8389615725))) (node (node (lf 1253401) (lf 136351119769646) (lf 1253401) (lf 1253401)) (node (lf 12685058197) (lf 1112503466297262088) (lf 12685058197) (lf 12685058197)) (node (lf 1567320846488993820) (lf 9445615748240659480588) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 141304224751809)) (node (node (lf 18144022421519) (lf 8412426952121298173980) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570810909) (lf 10737836064) (lf 68723570810909) (lf 68723570810909)) (node (lf 62129722712165) (lf 114358739402766) (lf 62129722712165) (lf 62129722712165)) (lf 3162411)) (node (node (lf 1026919682631073954) (lf 9298122869240100470812) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 141300197695649) (lf 15838666860) (lf 141300197695649) (lf 141300197695649)) (node (lf 9445818464107209818288) (lf 7674737335355692335136) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3277151)))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218145800) (lf 7822194193255813709854) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 116561655931012) (lf 8781280757807751200776) (lf 116561655931012) (lf 116561655931012)) (node (lf 8389599349) (lf 8191237171017337569328) (lf 8389599349) (lf 8389599349))) (node (node (lf 94568470126724) (lf 116558702215196) (lf 94568470126724) (lf 94568470126724)) (node (lf 1450033) (lf 9371810779537410097204) (lf 1450033) (lf 1450033)) (node (lf 14295916741) (lf 6493893502061884063756) (lf 14295916741) (lf 14295916741)) (node (lf 70927023726687) (lf 8707863116264642429008) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10805780617) (lf 123158724870216) (lf 10805780617) (lf 10805780617)) (node (lf 9076653869361316282518) (lf 1112511163147206668) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510223393) (lf 9445804899425009385484) (lf 6510223393) (lf 6510223393)) (lf 3383707)) (node (node (lf 35736342749209) (lf 7822194192156302082076) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808194401697948) (lf 1071953476324278320) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1957999) (lf 96766955749396) (lf 1957999) (lf 1957999)) (lf 3309885))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 7181131811) (lf 7822203208151649861676) (lf 7181131811) (lf 7181131811)) (node (lf 44535120437257) (lf 81372987424776) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547861) (lf 129754184122416) (lf 16443547861) (lf 16443547861))) (node (node (lf 1220629) (lf 131951999451166) (lf 1220629) (lf 1220629)) (node (lf 132503030849709) (lf 9371954901322555981888) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430150809) (lf 9445399575458545303564) (lf 14430150809) (lf 14430150809)) (lf 70927023841401)) (node (node (lf 1946329101) (lf 138553498501216) (lf 1946329101) (lf 1946329101)) (node (lf 16711622825) (lf 882783600276701198) (lf 16711622825) (lf 16711622825)) (node (lf 15504007331) (lf 87970459942926) (lf 15504007331) (lf 15504007331)) (lf 3293455)) (node (node (lf 123708011454621) (lf 9371729701549977747484) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325103) (lf 13154803780) (lf 12819325103) (lf 12819325103)) (node (lf 140203907735727) (lf 9445624759837960749076) (lf 140203907735727) (lf 140203907735727)) (lf 3162443))) (node (node (node (lf 13355786375) (lf 3408255) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723149) (lf 8265096202707324796972) (lf 59927477723149) (lf 59927477723149)) (node (lf 1712327) (lf 8707655911099364409352) (lf 1712327) (lf 1712327)) (node (lf 17249018101) (lf 108864805060676) (lf 17249018101) (lf 17249018101))) (node (node (lf 7822230218758660702340) (lf 123156845821996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 417827) (lf 9372063014101892137072) (lf 417827) (lf 417827)) (node (lf 1008923978503880856) (lf 96766418878476) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 70926621089889)) (node (node (lf 103914654638221) (lf 8855220865286147522584) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064504365) (lf 936847138716516372) (lf 33539064504365) (lf 33539064504365)) (node (lf 1108016365720846502) (lf 7674728318260832927758) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3277083)) (node (node (lf 12148121763) (lf 8855337961075482624028) (lf 12148121763) (lf 12148121763)) (node (lf 106115691421857) (lf 13959618640) (lf 106115691421857) (lf 106115691421857)) (node (lf 132507192107217) (lf 8191147090228696973344) (lf 132507192107217) (lf 132507192107217)) (lf 3424599))) (node (node (node (lf 756688309476966532) (lf 1008911876090257472) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3154436111) (lf 8855301942174068244526) (lf 3154436111) (lf 3154436111)) (node (lf 184725470445649) (lf 8707754990291166740488) (lf 184725470445649) (lf 184725470445649)) (node (lf 8389566573) (lf 8191291226307494019142) (lf 8389566573) (lf 8389566573))) (node (node (lf 31338296188937) (lf 109963242962996) (lf 31338296188937) (lf 31338296188937)) (node (lf 516119) (lf 1062947927477813256) (lf 516119) (lf 516119)) (node (lf 69825498701855) (lf 8707754992490189996044) (lf 69825498701855) (lf 69825498701855)) (lf 141303956250849)) (node (node (lf 4228112399) (lf 9371657643955939688476) (lf 4228112399) (lf 4228112399)) (node (lf 95509714816837451367415836) (lf 1062947929088426016) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 68727060930605) (lf 122055320911886) (lf 68727060930605) (lf 68727060930605)) (lf 3178801)) (node (node (lf 1026919682631073924) (lf 9150593952646429409308) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 9445602264933595545760) (lf 16577839214) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 811091) (lf 9445624766435030515744) (lf 811091) (lf 811091)) (lf 3539297))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 155653) (lf 155653)) (node (lf 11745435815) (lf 9298185919634883772444) (lf 11745435815) (lf 11745435815)) (node (lf 581699) (lf 1153052355081461870) (lf 581699) (lf 581699)) (node (lf 2007251) (lf 122056528871456) (lf 2007251) (lf 2007251))) (node (node (lf 900812294652502148) (lf 105563317338136) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 61026049777679) (lf 9372026949020989390894) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 8707800026287440527368) (lf 5839167571) (lf 5839167571)) (node (lf 141304224768189) (lf 122059079008326) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10330428900450345582600) (lf 109963645616186) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1515687) (lf 806225706555179020) (lf 1515687) (lf 1515687)) (node (lf 17114603743) (lf 8707800028486463782924) (lf 17114603743) (lf 17114603743)) (lf 9482770506747171700928)) (node (node (lf 105014166282383) (lf 8264898035527627112476) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021045) (lf 936847140595564592) (lf 139100906021045) (lf 139100906021045)) (node (lf 13429788191944845590572) (lf 9445804900524521013262) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3391797))) (node (node (node (lf 89070240841860) (lf 3342703) (lf 89070240841860) (lf 89070240841860)) (node (lf 11342766217) (lf 8855337962174994251806) (lf 11342766217) (lf 11342766217)) (node (lf 56630687899719) (lf 7231763262812585050120) (lf 56630687899719) (lf 56630687899719)) (node (lf 8389566549) (lf 8191246178216592326704) (lf 8389566549) (lf 8389566549))) (node (node (lf 148437157003279) (lf 131951865233436) (lf 148437157003279) (lf 148437157003279)) (node (lf 62125695688745) (lf 8855301948771138011194) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098995421161226388) (lf 8707502790911056789516) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304358985951) (lf 8781713142954398154832) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 3959676957) (lf 138551887888456) (lf 3959676957) (lf 3959676957)) (node (lf 4362543129) (lf 1062926485121556492) (lf 4362543129) (lf 4362543129)) (node (lf 17248821471) (lf 7305577264003856629774) (lf 17248821471) (lf 17248821471)) (lf 3326217)) (node (node (lf 53330676293657) (lf 9150359765465805717532) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592287) (lf 12617441340) (lf 4362592287) (lf 4362592287)) (node (lf 62129856897071) (lf 7305793440084505690132) (lf 62129856897071) (lf 62129856897071)) (lf 3178821))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (node (lf 1342130966965370914) (lf 6862999537914772619308) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 13490512069) (lf 7674566185375712411656) (lf 13490512069) (lf 13490512069)) (node (lf 974951) (lf 8707746011679214305340) (lf 974951) (lf 974951))) (node (node (lf 83418980840616371454885892) (lf 95668786282536) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 132503030833321) (lf 9150666034429723279432) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101239497) (lf 7674566187574735667212) (lf 15101239497) (lf 15101239497)) (lf 70927023808609)) (node (node (lf 499741) (lf 138553901154406) (lf 499741) (lf 499741)) (node (lf 516155) (lf 12013649934) (lf 516155) (lf 516155)) (node (lf 130307497681093) (lf 7305703364793423233038) (lf 130307497681093) (lf 130307497681093)) (lf 3277077)) (node (node (lf 1008911880453079196) (lf 7379535384781250838556) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17114325151) (lf 1112503470458011718) (lf 17114325151) (lf 17114325151)) (node (lf 62129856946257) (lf 9445669795834234535956) (lf 62129856946257) (lf 62129856946257)) (lf 3342667))) (node (node (node (lf 7305658333200028598407) (lf 3309953) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812916909) (lf 8855446056262632734764) (lf 130304812916909) (lf 130304812916909)) (node (lf 1958087) (lf 8707709954294892953608) (lf 1958087) (lf 1958087)) (node (lf 8389615675) (lf 114362363281476) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838675991) (lf 139649520484396) (lf 5838675991) (lf 5838675991)) (node (lf 1466515) (lf 846775145363636232) (lf 1466515) (lf 1466515)) (node (lf 6510256157) (lf 8781496932788888633356) (lf 6510256157) (lf 6510256157)) (lf 141304359002361)) (node (node (lf 103364831715468) (lf 9371954879332323426328) (lf 103364831715468) (lf 103364831715468)) (node (lf 35738221977645) (lf 1062947928283119636) (lf 35738221977645) (lf 35738221977645)) (node (lf 8255283307) (lf 9445615749340171108366) (lf 8255283307) (lf 8255283307)) (lf 3211553)) (node (node (lf 15369347241) (lf 8855392004271011168284) (lf 15369347241) (lf 15369347241)) (node (lf 106115557171377) (lf 14898937907) (lf 106115557171377) (lf 106115557171377)) (node (lf 141303419347153) (lf 103364830920736) (lf 141303419347153) (lf 141303419347153)) (lf 3195229)))) (node (node (node (node (lf 286727) (lf 3506535) (lf 286727) (lf 286727)) (node (lf 11745419399) (lf 9298194926834138529820) (lf 11745419399) (lf 11745419399)) (node (lf 55531042054213) (lf 6493884492663606050824) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056419) (lf 129753110380576) (lf 2056419) (lf 2056419))) (node (node (lf 147337511018500) (lf 92369446043676) (lf 147337511018500) (lf 147337511018500)) (node (lf 131404458762415) (lf 7896044232040197341236) (lf 131404458762415) (lf 131404458762415)) (node (lf 117661972979858) (lf 8781650052977196253192) (lf 117661972979858) (lf 117661972979858)) (node (lf 1153060609606975724) (lf 129755660517446) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10805780631) (lf 138550948364346) (lf 10805780631) (lf 10805780631)) (node (lf 1466535) (lf 846775145632071692) (lf 1466535) (lf 1466535)) (node (lf 6510338129) (lf 8707863078881247084556) (lf 6510338129) (lf 6510338129)) (lf 3162371)) (node (node (lf 999887088878010510) (lf 9297915703657241051164) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 106115557073053) (lf 11811577904) (lf 106115557073053) (lf 106115557073053)) (node (lf 139104396091565) (lf 8707583860102396117012) (lf 139104396091565) (lf 139104396091565)) (lf 3408183))) (node (node (node (lf 4630585349) (lf 3359091) (lf 4630585349) (lf 4630585349)) (node (lf 12416524425) (lf 9297942731852075089960) (lf 12416524425) (lf 12416524425)) (node (lf 12027736550504384708614) (lf 8707502788712033533960) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980582645) (lf 8191291214212866113584) (lf 16980582645) (lf 16980582645))) (node (node (lf 1204243) (lf 92369580261406) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 9298122885732774887482) (lf 62126769446957) (lf 62126769446957)) (node (lf 12618104422856248573974) (lf 7231790286609372577804) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140203773386943) (lf 130856782774366) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 155035032059922) (lf 138552693194836) (lf 155035032059922) (lf 155035032059922)) (node (lf 12953526453) (lf 1153019920293822476) (lf 12953526453) (lf 12953526453)) (node (lf 15101206689) (lf 8781316789903305113614) (lf 15101206689) (lf 15101206689)) (lf 3260685)) (node (node (lf 10625756967207516209176) (lf 7822203199355556839452) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4228243487) (lf 891820483057057843) (lf 4228243487) (lf 4228243487)) (node (lf 69826438324271) (lf 8707745989688981749780) (lf 69826438324271) (lf 69826438324271)) (lf 3342661))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 7315267629) (lf 7084387488397454164012) (lf 7315267629) (lf 7315267629)) (node (lf 14027399365) (lf 8781370829800298774536) (lf 14027399365) (lf 14027399365)) (node (lf 2023655) (lf 114361826410556) (lf 2023655) (lf 2023655))) (node (node (lf 86321931657349) (lf 131952670539816) (lf 86321931657349) (lf 86321931657349)) (node (lf 8855301943827497320616) (lf 9372026969911710318676) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14295834777) (lf 8781370831999322030092) (lf 14295834777) (lf 14295834777)) (lf 70927023611969)) (node (node (lf 4093911069) (lf 138555109113976) (lf 4093911069) (lf 4093911069)) (node (lf 137451571470514) (lf 1071955127135223822) (lf 137451571470514) (lf 137451571470514)) (node (lf 16443613413) (lf 8707655914397899292686) (lf 16443613413) (lf 16443613413)) (lf 3424537)) (node (node (lf 319523) (lf 8855274910680699322396) (lf 319523) (lf 319523)) (node (lf 35738221944865) (lf 13288529990) (lf 35738221944865) (lf 35738221944865)) (node (lf 62129856716849) (lf 130851816718356) (lf 62129856716849) (lf 62129856716849)) (lf 3260753))) (node (node (node (lf 9740205143286557491204) (lf 11677491246) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15906218125) (lf 7084360467899201519662) (lf 15906218125) (lf 15906218125)) (node (lf 1958031) (lf 107761266884616) (lf 1958031) (lf 1958031)) (node (lf 17114816699) (lf 122058944790596) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671546503) (lf 109962840309806) (lf 10671546503) (lf 10671546503)) (node (lf 11363716797751741530132) (lf 1112496869227397128) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 191321466372124) (lf 107761535320076) (lf 191321466372124) (lf 191321466372124)) (lf 141304358904033)) (node (node (lf 2214846487) (lf 7822131141761518780444) (lf 2214846487) (lf 2214846487)) (node (lf 68723839311917) (lf 1112497970349654048) (lf 68723839311917) (lf 68723839311917)) (node (lf 909419) (lf 8781541969884674048014) (lf 909419) (lf 909419)) (lf 3408169)) (node (node (lf 15369412781) (lf 8265105201110486532124) (lf 15369412781) (lf 15369412781)) (node (lf 141300197728417) (lf 1153057309192093790) (lf 141300197728417) (lf 141300197728417)) (node (lf 1153054011731837136) (lf 107762877497376) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3342685)))) (node (node (node (node (lf 548899) (lf 3260781) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 9298275991627431346204) (lf 1384489) (lf 1384489)) (node (lf 11953940565910645915652) (lf 8190984947447971807240) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1859763) (lf 8707709976285125509168) (lf 1859763) (lf 1859763))) (node (node (lf 10470137988) (lf 102265050841116) (lf 10470137988) (lf 10470137988)) (node (lf 1071961176731410574) (lf 8265006135112823734324) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7852433477) (lf 8781713103371979554824) (lf 7852433477) (lf 7852433477)) (node (lf 1139548161054703804) (lf 9445795924111591833670) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10805780629) (lf 136352327729216) (lf 10805780629) (lf 10805780629)) (node (lf 2023615) (lf 1112497969007476748) (lf 2023615) (lf 2023615)) (node (lf 53332689952801) (lf 140746884644876) (lf 53332689952801) (lf 53332689952801)) (lf 3326211)) (node (node (lf 1318945) (lf 6862963500321660567580) (lf 1318945) (lf 1318945)) (node (lf 139100905906333) (lf 1062946276330856496) (lf 139100905906333) (lf 139100905906333)) (node (lf 131957302001836) (lf 7305703368091958116372) (lf 131957302001836) (lf 131957302001836)) (lf 3178813))) (node (node (node (lf 9463472261) (lf 3506547) (lf 9463472261) (lf 9463472261)) (node (lf 7181017123) (lf 9371954888128416448552) (lf 7181017123) (lf 7181017123)) (node (lf 44535120453701) (lf 7231790284410349322248) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980549861) (lf 122057602613296) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161191059) (lf 105563719991326) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333678124) (lf 8855446067257749012544) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 122609976631495) (lf 81373255860236) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445881518900173848766) (lf 130857722298476) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 2214830093) (lf 126458870415456) (lf 2214830093) (lf 2214830093)) (node (lf 12953526425) (lf 846775145766289422) (lf 12953526425) (lf 12953526425)) (node (lf 6913040483) (lf 7305631307199385174030) (lf 6913040483) (lf 6913040483)) (lf 3211535)) (node (node (lf 123708011454623) (lf 8855220867485170778140) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575599) (lf 936856486645727300) (lf 12953575599) (lf 12953575599)) (node (lf 13503584177088541573166) (lf 108861583835156) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3375433))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350157) (lf 8265006130714777223212) (lf 33538393350157) (lf 33538393350157)) (node (lf 936859236700815496) (lf 7674638242969750470664) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13872528070710259515448) (lf 140750105870396) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6641530511650192507012) (lf 105564659515436) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1080969475564863656) (lf 9372026976508780085344) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16711950489) (lf 7305703363693911605260) (lf 16711950489) (lf 16711950489)) (lf 70926889525345)) (node (node (lf 4093878285) (lf 6346436649659320827928) (lf 4093878285) (lf 4093878285)) (node (lf 35738222026797) (lf 882803943187972116) (lf 35738222026797) (lf 35738222026797)) (node (lf 13208400242012121219110) (lf 103363622961166) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3162395)) (node (node (lf 11611218083) (lf 8265006121918684200988) (lf 11611218083) (lf 11611218083)) (node (lf 70922862469153) (lf 999913478498795600) (lf 70922862469153) (lf 70922862469153)) (node (lf 70926083956785) (lf 7231916398394055458848) (lf 70926083956785) (lf 70926083956785)) (lf 3391829))) (node (node (node (lf 92919001325703) (lf 1080949679992627228) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288719375) (lf 9150422825756193669166) (lf 3288719375) (lf 3288719375)) (node (lf 1513271053890756680) (lf 7674737322161552801800) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 8658067565) (lf 130855037943876) (lf 8658067565) (lf 8658067565))) (node (node (lf 13745439023113) (lf 138550143057966) (lf 13745439023113) (lf 13745439023113)) (node (lf 16443154581) (lf 1112511162878771208) (lf 16443154581) (lf 16443154581)) (node (lf 1826911) (lf 7674737324360576057356) (lf 1826911) (lf 1826911)) (lf 141304224686305)) (node (node (lf 52229017165839) (lf 8855148809891132719132) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570745373) (lf 12013797408) (lf 68723570745373) (lf 68723570745373)) (node (lf 68727060930667) (lf 8707800029585975410702) (lf 68727060930667) (lf 68727060930667)) (lf 3195179)) (node (node (lf 1026915284316078212) (lf 9371909845535072895004) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 141300197630113) (lf 16577822828) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153054011731607728) (lf 8191246169420499304480) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3211631) (lf 1335429) (lf 1335429)) (node (lf 1333096279248805926) (lf 7895981169550786134046) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 125357748953220) (lf 9445363544462503018504) (lf 125357748953220) (lf 125357748953220)) (node (lf 8121131109) (lf 107763951239216) (lf 8121131109) (lf 8121131109))) (node (node (lf 1171471) (lf 117658213859356) (lf 1171471) (lf 1171471)) (node (lf 26941189365801) (lf 9298167918430513791028) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916693) (lf 7231763265011608305676) (lf 14295916693) (lf 14295916693)) (node (lf 115457138711704186634747966) (lf 8781650092559614853200) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 12416458905) (lf 125357748158536) (lf 12416458905) (lf 12416458905)) (node (lf 4362543157) (lf 9395658764) (lf 4362543157) (lf 4362543157)) (node (lf 8657838113) (lf 5903624714399380570126) (lf 8657838113) (lf 8657838113)) (lf 3178761)) (node (node (lf 53328528793625) (lf 8264916049926136627228) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401632412) (lf 882808893070671932) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 62129856929895) (lf 8707655917696434176020) (lf 62129856929895) (lf 62129856929895)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 1342104577880981538) (lf 8412499018511429255212) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 12101424440460528091144) (lf 8707529810309797806088) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16443547829) (lf 130853695766576) (lf 16443547829) (lf 16443547829))) (node (node (lf 29139004497941) (lf 136350046027806) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783081) (lf 9298194946625347829824) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101255881) (lf 6493974566855176880140) (lf 15101255881) (lf 15101255881)) (lf 70927023841393)) (node (node (lf 4093878293) (lf 139653010145376) (lf 4093878293) (lf 4093878293)) (node (lf 16711622809) (lf 891811142040076302) (lf 16711622809) (lf 16711622809)) (node (lf 126459139874978) (lf 8707583856803861233678) (lf 126459139874978) (lf 126459139874978)) (lf 3326223)) (node (node (lf 123708011454617) (lf 6862999529118679597084) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819325087) (lf 13154312260) (lf 12819325087) (lf 12819325087)) (node (lf 16175194287) (lf 8191291198819703324692) (lf 16175194287) (lf 16175194287)) (lf 3195211))) (node (node (node (lf 10134610055) (lf 3441023) (lf 10134610055) (lf 10134610055)) (node (lf 12685025453) (lf 9150539918246993887276) (lf 12685025453) (lf 12685025453)) (node (lf 1827025) (lf 8781442887394336833544) (lf 1827025) (lf 1827025)) (node (lf 17249018041) (lf 8707755023276515573828) (lf 17249018041) (lf 17249018041))) (node (node (lf 7822230220957683957892) (lf 126455380754476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 417811) (lf 806221308240166920) (lf 417811) (lf 417811)) (node (lf 1117015867253227672) (lf 8707655913298387664908) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70926621089857)) (node (node (lf 103914386137229) (lf 6862999526919656341528) (lf 103914386137229) (lf 103914386137229)) (node (lf 33539064504349) (lf 1112503467102568468) (lf 33539064504349) (lf 33539064504349)) (node (lf 1108012517094375590) (lf 8191237152325639897102) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3293467)) (node (node (lf 15369347235) (lf 9150485866255372320796) (lf 15369347235) (lf 15369347235)) (node (lf 141300197744829) (lf 16577593424) (lf 141300197744829) (lf 141300197744829)) (node (lf 132507192107185) (lf 96767761055776) (lf 132507192107185) (lf 132507192107185)) (lf 3473751))) (node (node (node (lf 900803497552822404) (lf 1080969471201927232) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449468967) (lf 9298023799943902789678) (lf 7449468967) (lf 7449468967)) (node (lf 1513271053890756680) (lf 8781541966586139164680) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 8389566525) (lf 114362497499206) (lf 8389566525) (lf 8389566525))) (node (node (lf 10330320810210796666888) (lf 123157382692916) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 974871) (lf 1071931485487259656) (lf 974871) (lf 974871)) (node (lf 69825364418591) (lf 8781541968785162420236) (lf 69825364418591) (lf 69825364418591)) (lf 141303956250817)) (node (node (lf 6375596047) (lf 6346436651858344083484) (lf 6375596047) (lf 6375596047)) (node (lf 95509714830349899516968988) (lf 1071955128343183392) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 68726792429613) (lf 129751902421006) (lf 68726792429613) (lf 68726792429613)) (lf 3211569)) (node (node (lf 1368103) (lf 9298167905236374257692) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595480224) (lf 17181335680) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 111830139851395718072385586) (lf 8191291205416773091360) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3375461))))) (node (node (node (node (node (lf 286725) (lf 3408231) (lf 286725) (lf 286725)) (node (lf 15503532199) (lf 9371972895929856196636) (lf 15503532199) (lf 15503532199)) (node (lf 680003) (lf 5239505895649074839560) (lf 680003) (lf 680003)) (node (lf 2007219) (lf 8707863089876363362336) (lf 2007219) (lf 2007219))) (node (node (lf 1155085) (lf 109961363914776) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 9298276001523035996206) (lf 97318524477583) (lf 97318524477583)) (node (lf 12470386349580669698066) (lf 8781587002582412951560) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 139105067180221) (lf 8707863110767084290118) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88520954929301) (lf 123157785346106) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515671) (lf 1112470481216372748) (lf 1515671) (lf 1515671)) (node (lf 140202833862815) (lf 8781587004781436207116) (lf 140202833862815) (lf 140202833862815)) (lf 9482770506746634698944)) (node (node (lf 122606352326799) (lf 8486258964412544385052) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557138605) (lf 1112503468981616688) (lf 106115557138605) (lf 106115557138605)) (node (lf 13429788193594314358828) (lf 6493974571253223391252) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3473717))) (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (node (lf 97318121824393) (lf 6641611585233067819048) (lf 97318121824393) (lf 97318121824393)) (node (lf 12027736550504451858498) (lf 7305550239107557474312) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 8389566517) (lf 108863462883376) (lf 8389566517) (lf 8389566517))) (node (node (lf 1215997190170861574) (lf 136349911810076) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 62126769446959) (lf 9371810782835944980538) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 8781289767206029213708) (lf 1761367) (lf 1761367)) (node (lf 141304358887647) (lf 9445795929609149972560) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1270046982769180690) (lf 139651399532616) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 3825541145) (lf 1062947927746248716) (lf 3825541145) (lf 3825541145)) (node (lf 15101321377) (lf 7674512145478718750734) (lf 15101321377) (lf 15101321377)) (lf 3178765)) (node (node (lf 10625612834976808796184) (lf 9297933718055750565916) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523358271) (lf 16577429564) (lf 8523358271) (lf 8523358271)) (node (lf 69826572574767) (lf 7674728321559367811092) (lf 69826572574767) (lf 69826572574767)) (lf 3195205))) (node (node (node (lf 1613957) (lf 3187075) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 7084360466799689891884) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 8191075019440519381000) (lf 110514274869385) (lf 110514274869385)) (node (lf 974935) (lf 8781532987974186729532) (lf 974935) (lf 974935))) (node (node (lf 83418980840616371656237060) (lf 105564391079976) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 132504104607917) (lf 9298239987019668127816) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711950549) (lf 8191075021639542636556) (lf 16711950549) (lf 16711950549)) (lf 70927023808577)) (node (node (lf 18143888187405) (lf 136355548954736) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466222637234) (lf 9530433550) (lf 104466222637234) (lf 104466222637234)) (node (lf 15906676963) (lf 7674638246268285353998) (lf 15906676963) (lf 15906676963)) (lf 3326229)) (node (node (lf 1008911880453079192) (lf 7822257242551085383708) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1581121) (lf 999907980940656710) (lf 1581121) (lf 1581121)) (node (lf 62129856946225) (lf 122055723565076) (lf 62129856946225) (lf 62129856946225)) (lf 3178833))) (node (node (node (lf 1122313) (lf 10469531676) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 9298167914032467279916) (lf 130304007577741) (lf 130304007577741)) (node (lf 1630351) (lf 8781496930589865377800) (lf 1630351) (lf 1630351)) (node (lf 8523833403) (lf 8707800059272789360708) (lf 8523833403) (lf 8523833403))) (node (node (lf 5838725143) (lf 98967723868206) (lf 5838725143) (lf 5838725143)) (node (lf 1482805) (lf 882780298319126536) (lf 1482805) (lf 1482805)) (node (lf 8389402653) (lf 7305793435686459179020) (lf 8389402653) (lf 8389402653)) (lf 141304359002305)) (node (node (lf 103364630315148) (lf 9372026936926361485336) (lf 103364630315148) (lf 103364630315148)) (node (lf 35738221977629) (lf 1112519959777230868) (lf 35738221977629) (lf 35738221977629)) (node (lf 893035) (lf 7674737325460087685134) (lf 893035) (lf 893035)) (lf 3277089)) (node (node (lf 15369412777) (lf 9150539909450900865052) (lf 15369412777) (lf 15369412777)) (node (lf 106115557171361) (lf 14899634270) (lf 106115557171361) (lf 106115557171361)) (node (lf 141303419347121) (lf 8781496943784004911136) (lf 141303419347121) (lf 141303419347121)) (lf 3244381)))) (node (node (node (node (lf 548871) (lf 3178861) (lf 548871) (lf 548871)) (node (lf 15503581351) (lf 9150666010240467468316) (lf 15503581351) (lf 15503581351)) (node (lf 11953940565910847266882) (lf 6936606350433440595976) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 2056403) (lf 130852622024736) (lf 2056403) (lf 2056403))) (node (node (lf 147337511141389) (lf 94568469331996) (lf 147337511141389) (lf 147337511141389)) (node (lf 855780697969049742) (lf 8264979113515059462196) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1744981) (lf 129751499767816) (lf 1744981) (lf 1744981)) (node (lf 9445872513900345131196) (lf 130855172161606) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10268893321) (lf 109964048269376) (lf 10268893321) (lf 10268893321)) (node (lf 1466519) (lf 882803942651101196) (lf 1466519) (lf 1466519)) (node (lf 8657838175) (lf 8781650055176219508748) (lf 8657838175) (lf 8657838175)) (lf 3195139)) (node (node (lf 999903581619609750) (lf 9371702679952213475356) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 139101174472861) (lf 12013928496) (lf 139101174472861) (lf 139101174472861)) (node (lf 139104127590573) (lf 8781370836397368541204) (lf 139104127590573) (lf 139104127590573)) (lf 3424567))) (node (node (node (lf 1409392645) (lf 3391859) (lf 1409392645) (lf 1409392645)) (node (lf 101716705222793) (lf 8265006128515753967656) (lf 101716705222793) (lf 101716705222793)) (node (lf 127008023044231) (lf 8781289765007005958152) (lf 127008023044231) (lf 127008023044231)) (node (lf 16712114405) (lf 114361021104176) (lf 16712114405) (lf 16712114405))) (node (node (lf 172051) (lf 94568603549726) (lf 172051) (lf 172051)) (node (lf 62126769446953) (lf 9298194943326812946490) (lf 62126769446953) (lf 62126769446953)) (node (lf 14967038163) (lf 7305577262904345001996) (lf 14967038163) (lf 14967038163)) (node (lf 9445881521099734106334) (lf 140752387571806) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 155035032076306) (lf 123159664394326) (lf 155035032076306) (lf 155035032076306)) (node (lf 12416622745) (lf 806225706689396750) (lf 12416622745) (lf 12416622745)) (node (lf 17248821409) (lf 6493974567954688507918) (lf 17248821409) (lf 17248821409)) (lf 3293453)) (node (node (lf 106113677910173) (lf 8264925057125391384604) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341871) (lf 891820490371940420) (lf 8523341871) (lf 8523341871)) (node (lf 69826438291503) (lf 8781532965983954173972) (lf 69826438291503) (lf 69826438291503)) (lf 3162439))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1543626759) (lf 1543626759)) (node (lf 4094009357) (lf 7822257251347178405932) (lf 4094009357) (lf 4094009357)) (node (lf 114912455598217) (lf 9445453616455050592264) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023639) (lf 122058407919676) (lf 2023639) (lf 2023639))) (node (node (lf 99516339658901) (lf 95669054717996) (lf 99516339658901) (lf 99516339658901)) (node (lf 1080961229026328744) (lf 9372026971011221946454) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16711852185) (lf 9445453618654073847820) (lf 16711852185) (lf 16711852185)) (lf 70926889590897)) (node (node (lf 33537050976269) (lf 139654620758136) (lf 33537050976269) (lf 33537050976269)) (node (lf 137451705688242) (lf 1153019920428040206) (lf 137451705688242) (lf 137451705688242)) (node (lf 15906676933) (lf 8781442890692871716878) (lf 15906676933) (lf 15906676933)) (lf 3473689)) (node (node (lf 811043) (lf 9150422815860589019164) (lf 811043) (lf 811043)) (node (lf 70922862567473) (lf 16577511494) (lf 70922862567473) (lf 70922862567473)) (node (lf 70926084186193) (lf 140747421515796) (lf 70926084186193) (lf 70926084186193)) (lf 3293521))) (node (node (node (lf 9740205152082650513412) (lf 15033172035) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130304812884109) (lf 9150395804158429397038) (lf 130304812884109) (lf 130304812884109)) (node (lf 1071978771065127054) (lf 8707745983091911983112) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 139654890217658) (lf 8707863109667572662340) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 14429708439) (lf 123156980039726) (lf 14429708439) (lf 14429708439)) (node (lf 12685090997) (lf 891811141637423112) (lf 12685090997) (lf 12685090997)) (node (lf 191323345518620) (lf 8707745985290935238668) (lf 191323345518620) (lf 191323345518620)) (lf 141304358772929)) (node (node (lf 2214846479) (lf 7895918118056491204636) (lf 2214846479) (lf 2214846479)) (node (lf 33538661785629) (lf 936847139521822752) (lf 33538661785629) (lf 33538661785629)) (node (lf 1007723) (lf 9445624756539425865742) (lf 1007723) (lf 1007723)) (lf 3424553)) (node (node (lf 15369412741) (lf 8855401011470265925660) (lf 15369412741) (lf 15369412741)) (node (lf 106115288670369) (lf 15838576691) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153054011731837104) (lf 8707745996286051516448) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3162463)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309933) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26940786663433) (lf 9372062967922403770396) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377215173) (lf 76974940848136) (lf 125908377215173) (lf 125908377215173)) (node (lf 9224480056518695862450) (lf 7305793455477668479024) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11543879812) (lf 105563585773596) (lf 11543879812) (lf 11543879812)) (node (lf 8781505959783715618958) (lf 8486367063997741006900) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5704818709) (lf 9445795890026731372552) (lf 5704818709) (lf 5704818709)) (node (lf 1153060609204256956) (lf 9445804931310846591046) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10268876937) (lf 138551351017536) (lf 10268876937) (lf 10268876937)) (node (lf 1368215) (lf 936847138179645452) (lf 1368215) (lf 1368215)) (node (lf 70925010329633) (lf 8781713105571002810380) (lf 70925010329633) (lf 70925010329633)) (lf 3514795)) (node (node (lf 18144022470681) (lf 7084324429206577840156) (lf 18144022470681) (lf 18144022470681)) (node (lf 7084401006900703232156) (lf 1062946277069520944) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 138554573168812) (lf 7674638249566820237332) (lf 138554573168812) (lf 138554573168812)) (lf 3195197))) (node (node (node (lf 10000343173) (lf 3539315) (lf 10000343173) (lf 10000343173)) (node (lf 7181131821) (lf 7084333445201925619756) (lf 7181131821) (lf 7181131821)) (node (lf 40136939708425) (lf 7305577260705321746440) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980549845) (lf 8707863098672456384560) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161207443) (lf 117658348077086) (lf 14161207443) (lf 14161207443)) (node (lf 11216124835161333661736) (lf 9150593972437638709312) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 9076798001593970114710) (lf 8707529812508821061644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9408965512754617893054) (lf 140753327095916) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 4093911069) (lf 131956428636256) (lf 4093911069) (lf 4093911069)) (node (lf 16711688377) (lf 882783596854009870) (lf 16711688377) (lf 16711688377)) (node (lf 7181475939) (lf 7674566188674247294990) (lf 7181475939) (lf 7181475939)) (lf 3244303)) (node (node (lf 106113677893785) (lf 9150368772665060474908) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575583) (lf 1112503470323793988) (lf 12953575583) (lf 12953575583)) (node (lf 16175194343) (lf 8707754996888236507156) (lf 16175194343) (lf 16175194343)) (lf 3457353))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (node (lf 59927477755949) (lf 8855301941074556616748) (lf 59927477755949) (lf 59927477755949)) (node (lf 876611) (lf 8191147077034557440008) (lf 876611) (lf 876611)) (node (lf 1693419988264583224) (lf 7674737355146901635140) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 7822122132367603810436) (lf 109962706092076) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 434227) (lf 9298276029010826690656) (lf 434227) (lf 434227)) (node (lf 16711753881) (lf 7674638245168773726220) (lf 16711753881) (lf 16711753881)) (lf 70926889525313)) (node (node (lf 88521223348365) (lf 7084324427007554584600) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222026781) (lf 891811142442729492) (lf 35738222026781) (lf 35738222026781)) (node (lf 13208400238163494748198) (lf 8781496933888400261134) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3195163)) (node (node (lf 12148088995) (lf 7822320292945868685340) (lf 12148088995) (lf 12148088995)) (node (lf 96718788228421268288241696) (lf 1112511167710609488) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13577380161132323242032) (lf 7305703374689027883040) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3359063))) (node (node (node (lf 110512261111943) (lf 1080958476085649452) (lf 110512261111943) (lf 110512261111943)) (node (lf 7449485359) (lf 9297996778346138517550) (lf 7449485359) (lf 7449485359)) (node (lf 184724396580936) (lf 8191246156226359771144) (lf 184724396580936) (lf 184724396580936)) (node (lf 70926889492541) (lf 140750642741316) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 18143619768329) (lf 102266661453876) (lf 18143619768329) (lf 18143619768329)) (node (lf 9002857885867424759956) (lf 12013600776) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825498701911) (lf 8191246158425383026700) (lf 69825498701911) (lf 69825498701911)) (lf 141304224686273)) (node (node (lf 2080563215) (lf 9150296715071022415900) (lf 2080563215) (lf 2080563215)) (node (lf 95507501207548606221221916) (lf 10738393120) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 68726792478821) (lf 8781587005880947834894) (lf 68726792478821) (lf 68726792478821)) (lf 3309867)) (node (node (lf 1026919682362589316) (lf 8412724189696705167388) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 7121298999747529801888) (lf 15972810803) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1153054011597390000) (lf 108862389141536) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3342687)))) (node (node (node (node (lf 1204359) (lf 3260783) (lf 1204359) (lf 1204359)) (node (lf 1333096278779019272) (lf 8264916051025648255006) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1026937276696404100) (lf 5903597689503081414664) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8121131093) (lf 8707746005082144538672) (lf 8121131093) (lf 8121131093))) (node (node (lf 1215997190170861574) (lf 123155772080156) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 35737416622125) (lf 7896071256936496496698) (lf 35737416622125) (lf 35737416622125)) (node (lf 117112149942421) (lf 7305550241306580729868) (lf 117112149942421) (lf 117112149942421)) (node (lf 115457138711704186634616894) (lf 129756331606096) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12416393353) (lf 126457259802696) (lf 12416393353) (lf 12416393353)) (node (lf 3825639449) (lf 12013633548) (lf 3825639449) (lf 3825639449)) (node (lf 70925010214945) (lf 6493920524759159963662) (lf 70925010214945) (lf 70925010214945)) (lf 3211529)) (node (node (lf 53330676293663) (lf 8412490002516081475612) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298010295745849426076) (lf 891816092325429308) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 69826572574827) (lf 8781442893991406600212) (lf 69826572574827) (lf 69826572574827)) (lf 3440961))) (node (node (node (lf 1155205) (lf 3424633) (lf 1155205) (lf 1155205)) (node (lf 1342130966160048162) (lf 8855220876281263800364) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1477224663142154248) (lf 8781316786604770230280) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16443416757) (lf 140749300564016) (lf 16443416757) (lf 16443416757))) (node (node (lf 46732801155093) (lf 138549069316126) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849705) (lf 9298239982621621616704) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101255833) (lf 6936696424625011425292) (lf 15101255833) (lf 15101255833)) (lf 70927023841377)) (node (node (lf 237589) (lf 131956697071716) (lf 237589) (lf 237589)) (node (lf 9150449853405299277976) (lf 936826793187762190) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1876069) (lf 8781370833098833657870) (lf 1876069) (lf 1876069)) (lf 3178773)) (node (node (lf 864779649745649816) (lf 7084360458003596869660) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325179) (lf 16577495108) (lf 17114325179) (lf 17114325179)) (node (lf 1144046262788341934) (lf 114359142055956) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3244363))) (node (node (node (lf 11208351879) (lf 3473791) (lf 11208351879) (lf 11208351879)) (node (lf 11879686285) (lf 9371900847131911159852) (lf 11879686285) (lf 11879686285)) (node (lf 1958097) (lf 7231970428395444469768) (lf 1958097) (lf 1958097)) (node (lf 1153058410315284664) (lf 8781541999571487998020) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7822230220957885309060) (lf 131952938975276) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482931) (lf 806222407751811080) (lf 1482931) (lf 1482931)) (node (lf 1117015867253129368) (lf 8781442889593360089100) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 70926620958785)) (node (node (lf 846764701413179532) (lf 9297996766251510611992) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 68723570860085) (lf 999897533499818004) (lf 68723570860085) (lf 68723570860085)) (node (lf 1108016365720617126) (lf 107761669537806) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3326235)) (node (node (lf 15369412771) (lf 9298059818845317169180) (lf 15369412771) (lf 15369412771)) (node (lf 106115691323553) (lf 1062963873282097232) (lf 106115691323553) (lf 106115691323553)) (node (lf 141303419363537) (lf 8707655924293503942688) (lf 141303419363537) (lf 141303419363537)) (lf 3490135))) (node (node (node (lf 900812293645844612) (lf 1008916274136809539) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4228243471) (lf 8855446057362144362542) (lf 4228243471) (lf 4228243471)) (node (lf 132506252353737) (lf 9445624753240890982408) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389500989) (lf 8707800060372300988486) (lf 8389500989) (lf 8389500989))) (node (node (lf 10330428900450345598996) (lf 131953475846196) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93696104730989123072213014) (lf 1071931486091722760) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1576329145255452758) (lf 9445624755439914237964) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 141303956119745)) (node (node (lf 86441664369572614550765582) (lf 6420223628153316507676) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 106115557187765) (lf 1112519960582537248) (lf 106115557187765) (lf 106115557187765)) (node (lf 13429788193594314408036) (lf 130851414065166) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244337)) (node (node (lf 3154452519) (lf 9371954881531346681884) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933327044768) (lf 17181892736) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2023669) (lf 114359947362336) (lf 2023669) (lf 2023669)) (lf 3391845))))) (node (node (node (node (node (lf 548869) (lf 3424615) (lf 548869) (lf 548869)) (node (lf 11745419427) (lf 8855473069064303984668) (lf 11745419427) (lf 11745419427)) (node (lf 811075) (lf 5460866824533992112136) (lf 811075) (lf 811075)) (node (lf 2056439) (lf 8781650066171335786528) (lf 2056439) (lf 2056439))) (node (node (lf 24740957888517) (lf 131951596797976) (lf 24740957888517) (lf 24740957888517)) (node (lf 131403519221927) (lf 7084387492795500675124) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430150867) (lf 122054918258696) (lf 14430150867) (lf 14430150867)) (node (lf 141304224653501) (lf 8781650087062056714310) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 84122774184073) (lf 131953878499386) (lf 84122774184073) (lf 84122774184073)) (node (lf 2023609) (lf 806232303625043980) (lf 2023609) (lf 2023609)) (node (lf 1144037465621446814) (lf 9445669791436188024844) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 9482770504547611443392)) (node (node (lf 122608365609119) (lf 8855193845887406506012) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557138589) (lf 999895880608145456) (lf 106115557138589) (lf 106115557138589)) (node (lf 139104396091621) (lf 7674566191972782178324) (lf 139104396091621) (lf 139104396091621)) (lf 3522869))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 12416589993) (lf 8264925063722461151272) (lf 12416589993) (lf 12416589993)) (node (lf 12027664485213765386246) (lf 8190993954647226564616) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852564565) (lf 8707755012281399296048) (lf 7852564565) (lf 7852564565))) (node (node (lf 96217938911367) (lf 138548935098396) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416605737) (lf 8855337977568157040698) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104422856248672278) (lf 5903624713299868942348) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304358887615) (lf 9445804936808404729936) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 155033153011730) (lf 123159530176596) (lf 155033153011730) (lf 155033153011730)) (node (lf 8120639529) (lf 1062926485860220940) (lf 8120639529) (lf 8120639529)) (node (lf 141302345490593) (lf 81373390077966) (lf 141302345490593) (lf 141302345490593)) (lf 3195149)) (node (node (lf 10625756950164884652056) (lf 9371720694350722990108) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228341791) (lf 1062952878165819452) (lf 4228341791) (lf 4228341791)) (node (lf 69826438324327) (lf 8191237155624174780436) (lf 69826438324327) (lf 69826438324327)) (lf 3227973))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 4094042157) (lf 8264952087519248678956) (lf 4094042157) (lf 4094042157)) (node (lf 14027399367) (lf 87970057289736) (lf 14027399367) (lf 14027399367)) (node (lf 2040055) (lf 108864268189756) (lf 2040055) (lf 2040055))) (node (node (lf 86321931657363) (lf 109962437656616) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607913) (lf 9372026963314640552008) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101239449) (lf 87970325725196) (lf 15101239449) (lf 15101239449)) (lf 70927023743073)) (node (node (lf 2214830101) (lf 138554572243056) (lf 2214830101) (lf 2214830101)) (node (lf 1126004373065261234) (lf 16577052686) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15369789637) (lf 8191147080333092323342) (lf 15369789637) (lf 15369789637)) (lf 3375385)) (node (node (lf 1008911880453062808) (lf 8264979100320919928860) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 35738356162593) (lf 1112511167039520838) (lf 35738356162593) (lf 35738356162593)) (node (lf 70926084202577) (lf 8781650059574266019860) (lf 70926084202577) (lf 70926084202577)) (lf 3211601))) (node (node (node (lf 40134926082057) (lf 10603749406) (lf 40134926082057) (lf 40134926082057)) (node (lf 12684992653) (lf 9371954890327439704108) (lf 12684992653) (lf 12684992653)) (node (lf 1958111) (lf 7305793433487435923464) (lf 1958111) (lf 1958111)) (node (lf 17114833147) (lf 8781587035567761784900) (lf 17114833147) (lf 17114833147))) (node (node (lf 10671562903) (lf 102266258800686) (lf 10671562903) (lf 10671562903)) (node (lf 11363716799950966136882) (lf 882803942382665736) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8389304349) (lf 7674728317161321299980) (lf 8389304349) (lf 8389304349)) (lf 141304358969585)) (node (node (lf 846764701413179532) (lf 6346391615862070296604) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 68723839311925) (lf 882803943993278496) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449960547) (lf 108861181181966) (lf 7449960547) (lf 7449960547)) (lf 3326241)) (node (node (lf 15369314437) (lf 9298113862040845713436) (lf 15369314437) (lf 15369314437)) (node (lf 106115557105825) (lf 16577708126) (lf 106115557105825) (lf 106115557105825)) (node (lf 132507057660081) (lf 7305793446681575456800) (lf 132507057660081) (lf 132507057660081)) (lf 3277149)))) (node (node (node (node (lf 286739) (lf 3195245) (lf 286739) (lf 286739)) (node (lf 15503515783) (lf 9298239962830412316700) (lf 15503515783) (lf 15503515783)) (node (lf 11953868501719538221060) (lf 7231754255613330292744) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2056371) (lf 140748226822176) (lf 2056371) (lf 2056371))) (node (node (lf 1206988891270258692) (lf 95667980976156) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1071961176731410598) (lf 8486340042399976734772) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5704933445) (lf 130851011411976) (lf 5704933445) (lf 5704933445)) (node (lf 1153060609606975676) (lf 140750776959046) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 88520954912905) (lf 123158187999296) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564839) (lf 1112496869495832588) (lf 1564839) (lf 1564839)) (node (lf 6510338081) (lf 129751768203276) (lf 6510338081) (lf 6510338081)) (lf 3227907)) (node (node (lf 999903581619609742) (lf 6420241642551826022428) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 103915996946589) (lf 11812134960) (lf 103915996946589) (lf 103915996946589)) (node (lf 138554573168868) (lf 9445453623052120358932) (lf 138554573168868) (lf 138554573168868)) (lf 3473719))) (node (node (node (lf 4630618117) (lf 3424627) (lf 4630618117) (lf 4630618117)) (node (lf 828759099802173576) (lf 8855446054063609479208) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1035945575462789254) (lf 6493920521460625080328) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16712114389) (lf 8707800048277673082928) (lf 16712114389) (lf 16712114389))) (node (node (lf 188435) (lf 95668115193886) (lf 188435) (lf 188435)) (node (lf 91882494649641645491191848) (lf 9298239979323086733370) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14967038151) (lf 7674512144379207122956) (lf 14967038151) (lf 14967038151)) (node (lf 9445881521099734106302) (lf 8781713150650979549278) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1286173) (lf 131955757547606) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 806232303759261710) (lf 16711622837) (lf 16711622837)) (node (lf 141302345375905) (lf 6936696425724523053070) (lf 141302345375905) (lf 141302345375905)) (lf 3326221)) (node (node (lf 123705863954589) (lf 8412499009715336232988) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523341855) (lf 891820486345408580) (lf 8523341855) (lf 8523341855)) (node (lf 13503584177088541573222) (lf 7674737328758622568468) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3211591))) (node (node (node (lf 2617368583) (lf 3441021) (lf 2617368583) (lf 2617368583)) (node (lf 7315365933) (lf 9297996777246626889772) (lf 7315365933) (lf 7315365933)) (node (lf 13490495625) (lf 7231916385199915925512) (lf 13490495625) (lf 13490495625)) (node (lf 2039929) (lf 129754989428796) (lf 2039929) (lf 2039929))) (node (node (lf 99516071190661) (lf 98967589650476) (lf 99516071190661) (lf 99516071190661)) (node (lf 1080969475564880044) (lf 9150666047623862812768) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16711950537) (lf 6936768482219049484300) (lf 16711950537) (lf 16711950537)) (lf 70926889590881)) (node (node (lf 1946329101) (lf 139654889193596) (lf 1946329101) (lf 1946329101)) (node (lf 1548349) (lf 806232304161914900) (lf 1548349) (lf 1548349)) (node (lf 16443547845) (lf 7231970431693979353102) (lf 16443547845) (lf 16443547845)) (lf 3490073)) (node (node (lf 1368227) (lf 9297996768450533867548) (lf 1368227) (lf 1368227)) (node (lf 70922862567457) (lf 1062958375723958342) (lf 70922862567457) (lf 70922862567457)) (node (lf 70926084186161) (lf 8781713109969049321492) (lf 70926084186161) (lf 70926084186161)) (lf 3342673))) (node (node (node (lf 9740205152083657170950) (lf 16107044931) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1062952877965025420) (lf 9297969756748374245422) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1712209) (lf 8781532959386884407304) (lf 1712209) (lf 1712209)) (node (lf 2072701) (lf 8781650085962545086532) (lf 2072701) (lf 2072701))) (node (node (lf 7895918115861830975622) (lf 131953073193006) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622741) (lf 936847137911209992) (lf 12416622741) (lf 12416622741)) (node (lf 191323345420316) (lf 8781532961585907662860) (lf 191323345420316) (lf 191323345420316)) (lf 141304224751857)) (node (node (lf 6375612447) (lf 8264852999531353325596) (lf 6375612447) (lf 6375612447)) (node (lf 68723570810925) (lf 1112503467907874848) (lf 68723570810925) (lf 68723570810925)) (node (lf 1941613) (lf 8191291195521168441358) (lf 1941613) (lf 1941613)) (lf 3457321)) (node (node (lf 810742502202294404) (lf 9150548916650155622428) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 141300197695665) (lf 15839158380) (lf 141300197695665) (lf 141300197695665)) (node (lf 1085498367919390896) (lf 8781532972581023940640) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3211615)))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 1106053) (lf 1106053)) (node (lf 31339370061833) (lf 9372080982320913285148) (lf 31339370061833) (lf 31339370061833)) (node (lf 125358554284229) (lf 8707493781512778776584) (lf 125358554284229) (lf 125358554284229)) (node (lf 2007157) (lf 7674728336952530599984) (lf 2007157) (lf 2007157))) (node (node (lf 11544002701) (lf 109961632350236) (lf 11544002701) (lf 11544002701)) (node (lf 1071961176664227982) (lf 8855301945472603127860) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308434414017740820) (lf 9445804897225986129928) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2089087) (lf 122059750096976) (lf 2089087) (lf 2089087))) (node (node (lf 101715631349897) (lf 139650862661696) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023591) (lf 1112503466565697548) (lf 2023591) (lf 2023591)) (node (lf 8657838161) (lf 9445795892225754628108) (lf 8657838161) (lf 8657838161)) (lf 3547567)) (node (node (lf 53328528793629) (lf 7379472334386467536924) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808194401697964) (lf 1071955129416925232) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 138554371768492) (lf 8191147083631627206676) (lf 138554371768492) (lf 138554371768492)) (lf 3277117))) (node (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (node (lf 3959808035) (lf 7379481350381815316524) (lf 3959808035) (lf 3959808035)) (node (lf 44535120453641) (lf 7674512142180183867400) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980549813) (lf 8781650074967428808752) (lf 16980549813) (lf 16980549813))) (node (node (lf 945853788350218387) (lf 123155906297886) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 106114751783085) (lf 9298167925027583557696) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711868629) (lf 8781316788803793485836) (lf 16711868629) (lf 16711868629)) (node (lf 2105473) (lf 140753461313646) (lf 2105473) (lf 2105473))) (node (node (lf 270365) (lf 136354475212896) (lf 270365) (lf 270365)) (node (lf 12416524441) (lf 882803942785318926) (lf 12416524441) (lf 12416524441)) (node (lf 15504023779) (lf 8191075022739054264334) (lf 15504023779) (lf 15504023779)) (lf 3260687)) (node (node (lf 123705863938201) (lf 9297942725255005323292) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114341567) (lf 13153894451) (lf 17114341567) (lf 17114341567)) (node (lf 17114734831) (lf 8781541973183208931348) (lf 17114734831) (lf 17114734831)) (lf 3490121))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 9298023798844391161900) (lf 59926672416781) (lf 59926672416781)) (node (lf 22146793538) (lf 96766150443016) (lf 22146793538) (lf 22146793538)) (node (lf 1693423836756623416) (lf 8191246189211708604484) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 7822230220957885309074) (lf 116559775957036) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 483379) (lf 9372063005305799114848) (lf 483379) (lf 483379)) (node (lf 1117015867253227720) (lf 8191147079233580695564) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70926889394241)) (node (node (lf 103914654638229) (lf 8855211858086892765208) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311931) (lf 1112497969544347668) (lf 68723839311931) (lf 68723839311931)) (node (lf 1108016365720846534) (lf 7305793436785970806798) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3244315)) (node (node (lf 15369314467) (lf 8265042150715703230492) (lf 15369314467) (lf 15369314467)) (node (lf 106115691421873) (lf 13960110160) (lf 106115691421873) (lf 106115691421873)) (node (lf 141303419363565) (lf 7674638256163890004000) (lf 141303419363565) (lf 141303419363565)) (lf 3408215))) (node (node (node (lf 110512261243017) (lf 1080959575597277230) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026184060943) (lf 8265006131814288850990) (lf 61026184060943) (lf 61026184060943)) (node (lf 184725470322760) (lf 108860778528776) (lf 184725470322760) (lf 184725470322760)) (node (lf 8658067517) (lf 9445804930211334963268) (lf 8658067517) (lf 8658067517))) (node (node (lf 18143619751945) (lf 105565196386356) (lf 18143619751945) (lf 18143619751945)) (node (lf 466967) (lf 16577003528) (lf 466967) (lf 466967)) (node (lf 53332690001951) (lf 108861046964236) (lf 53332690001951) (lf 53332690001951)) (lf 141304224555201)) (node (node (lf 6375596055) (lf 9297870667660967264284) (lf 6375596055) (lf 6375596055)) (node (lf 95509714830349899919622172) (lf 16577200160) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 68727060930661) (lf 9445669792535699652622) (lf 68727060930661) (lf 68727060930661)) (lf 3326251)) (node (node (lf 1026919682631024772) (lf 8855446047466539712540) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 9445602264933595545776) (lf 15973376110) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 958563) (lf 8781541979780278698016) (lf 958563) (lf 958563)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 10920724719606218145800) (lf 9371720695450234617886) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 125358554259588) (lf 6493893499862860808200) (lf 125358554259588) (lf 125358554259588)) (node (lf 8121131061) (lf 8781532981377116962864) (lf 8121131061) (lf 8121131061))) (node (node (lf 148436083138566) (lf 125354795368476) (lf 148436083138566) (lf 148436083138566)) (node (lf 62125695688749) (lf 8265006138411358617658) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443416773) (lf 7674485122781442850828) (lf 16443416773) (lf 16443416773)) (node (lf 115457138711701987074490430) (lf 130855843250256) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 6789122479188201341064) (lf 131954818023496) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8120639541) (lf 9396215820) (lf 8120639541) (lf 8120639541)) (node (lf 12987084341976450596896) (lf 6936642382528994508814) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3227913)) (node (node (lf 53328528777241) (lf 8486276978811053899804) (lf 53328528777241) (lf 53328528777241)) (node (lf 9298023808193998979228) (lf 12616958003) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 62129856929839) (lf 103364025614356) (lf 62129856929839) (lf 62129856929839)) (lf 3522881))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 1342130966965370924) (lf 9150368781461153497132) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1477224663142137864) (lf 6936696422425988169736) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 991351) (lf 7305793462074738245692) (lf 991351) (lf 991351))) (node (node (lf 83417800140907063963435012) (lf 139648580960286) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132504104607919) (lf 9372026958916594040896) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430052505) (lf 7231844329804901122060) (lf 14430052505) (lf 14430052505)) (lf 70927023841345)) (node (node (lf 4093878285) (lf 138553766936676) (lf 4093878285) (lf 4093878285)) (node (lf 1531963) (lf 936847138313863182) (lf 1531963) (lf 1531963)) (node (lf 1603345246266892386) (lf 9445453619753585475598) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3195157)) (node (node (lf 1008894837821505688) (lf 7379508363183486566428) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12819226783) (lf 1062957276212330564) (lf 12819226783) (lf 12819226783)) (node (lf 1974385) (lf 8707800032884510294036) (lf 1974385) (lf 1974385)) (lf 3260747))) (node (node (node (lf 13355835527) (lf 3506559) (lf 13355835527) (lf 13355835527)) (node (lf 15906250925) (lf 8265105209906579554348) (lf 15906250925) (lf 15906250925)) (node (lf 1712271) (lf 7305757404690416893960) (lf 1712271) (lf 1712271)) (node (lf 2056315) (lf 9445624786226239815748) (lf 2056315) (lf 2056315))) (node (node (lf 1677910035) (lf 136350985551916) (lf 1677910035) (lf 1677910035)) (node (lf 1532083) (lf 806225706286743560) (lf 1532083) (lf 1532083)) (node (lf 1117015867118911640) (lf 7305757406889440149516) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 70926084087873)) (node (node (lf 87971467526284) (lf 8486511163792654336024) (lf 87971467526284) (lf 87971467526284)) (node (lf 33539064438813) (lf 12013699092) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449976939) (lf 8707745986390446866446) (lf 7449976939) (lf 7449976939)) (lf 3359007)) (node (node (lf 12148121769) (lf 8265096193911231774748) (lf 12148121769) (lf 12148121769)) (node (lf 141300197744817) (lf 1071971072536854608) (lf 141300197744817) (lf 141300197744817)) (node (lf 141303419363505) (lf 8781442900588476366880) (lf 141303419363505) (lf 141303419363505)) (lf 3539287))) (node (node (node (lf 7379454317793297612932) (lf 1144037459110920259) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7449600047) (lf 9150620984139798331438) (lf 7449600047) (lf 7449600047)) (node (lf 131956429430984) (lf 8191291192222633558024) (lf 131956429430984) (lf 131956429430984)) (node (lf 114852675792889672658419772) (lf 8781587036667273412678) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10330428896601853558792) (lf 138550545711156) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1515699) (lf 1153019920025387016) (lf 1515699) (lf 1515699)) (node (lf 1576312652513853470) (lf 8191291194421656813580) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 141303419248833)) (node (node (lf 88521357582479) (lf 6862945485923151052828) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557187741) (lf 1153057305031344160) (lf 106115557187741) (lf 106115557187741)) (node (lf 13429734148749317144620) (lf 140747018862606) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3309873)) (node (node (lf 6912548903) (lf 8855464061865049227292) (lf 6912548903) (lf 6912548903)) (node (lf 9445602263833815416992) (lf 1071986465699643500) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2056437) (lf 8707800039481580060704) (lf 2056437) (lf 2056437)) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p33791 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b767d4806b064a3b72814c53d0b09409e00e80789e1f3c3c10d4811902215fa812c433005e408423b5023804e408a391c79b0e45408e80e90218f8e407e3938088a03b10dc23b40839c9a144472540818102005c041501b8cfa13b2771c04b1f5107e617e85fb1dc61e2a0f8c1f9003607c280cc005001601a280bcf970b054056388875aa02720e4328479185fa1e843c84fc78e0a3f1c3834755908e1d52808c02101b1403e42d900d907a1942793c1ab0fc73c9c3f1500b8ec606aa65ec141026e32f2804c71d0e4f211c3935007808a106a802c3d31ca53afe16f8ebe8fcf1f9c40f87a8a007018c01150018cfa16027ffcdc9092a39c27fecef305653fee029803500f10d2616f83bb06913fe61e58ff7868224027fac917121e1b0c4894ff38a3613b23a9c7530182211439e4ff182320712403c83f100d3fbe095800f048120b641685fa9fdb007c0f94feb803e07ba7f4c6ff13413f9e09a8fce9fcb0ddc0948ec90f253f8e275880f9f721f1a39fc80f108e1f1a038c8470e7d01be038800100dd3f86395876503551d0641b87409fbf00b40188ce49fbb02b40954fdb8ea621143d147d9907e1f627ecc203051d3f5e3a988450ec13f5619d83189fa7014c019807c9fa31f3c3b3c79b0ecd3f3e1e581a89f9b00e4415c44f08351f4e41587d29f9703c406a4fc984de26827e3c62b0d250d1e33483468f2b211c3ca4fc58a1a13b27e1cf9503893f06087807a9f7f00f40494fbd891a03623cbc81f0f2d3eee12a825319f11cbe3cd872e8ecb207c3b24fb9908e1f8a7dbc34106ed3ed609b84ec9f670d044854fb1829613b27d7c02701153eb63bf87cc9f570c2c30985589eab04e47aa4fa9804e01b27d3c13f01193e9605580d49f4709440464fa182663e2c0568f528eb3207c3ac4f9f9f22022a7cec25b05913e6e33e825902a616047cccec301193e5e40a87e89f2b0f841f883189f270b8c17080229f233b0c2c04f8f81e2068c03f821305691dfe3f9877e9f1b1fac2754f4f805e3d3a7c5c02d028a02227c4c17f03060c627c3c1ff03c13e1628c847a9f0700b40478ec30afd20563f988149f03011420e4f1b8c920ef478d46b18c921ac27bfc039089e10727bec6610c821aec2d2869a9ef70b74066832d05e91cc639888450e353de608981c69eef050465d4f75860a0c040c847c38f86115a7b9c7a50f8d3dc60178f6f81163db623a8f6b8e5e1e6c3e74f69876e0fda79ac08b0e5201b438fc8370e3d215679a88549ecf1ccc7b2c847101d3d8e26e84d90dce3d86317865c9ebf215c42a4f5d82f6049a7adc0ad024d3d667a6808a9eaf1ccc3d2c8470f493d5605680891ea7049c7a8cec90e493d3e044840f1e9b1cbc3cd87aa9e971fb442287c49e93045403d46578c7e195a7a3c0e50fa93c867168e250866386a102c2050ab50ba61d98f46817702ec79082e89e8f080c15d828c9e8b046403d4f198c8e3c62796c2d50c3e3cb27a1c11903813cb631f831f1e593d0632383391e313cfe1878301045d197632383390cb93cf6323865c8fab18fc30e80cb0caa3cd43ea4edd84360bf476e87688f0f054c6cf47178e2e1e1a174c2d505d13cee32486670d593ce638a80fe9e6f0b741c4832b0c6e0bd278ec64b1e393cd642b8838843f0c9c31f821e8edf20a43b7483d907e20f2797c3631e5d18ce319868e8e2b1c54421434585be0d1210fc21f0caa3cce3b7882910813cc616e832b05e93cbe193863f05aa187c796c65505ce3cae3c1883a831f0ed40c4418b83160c440c74f29834e1c9c793c8470ec51e7e38b879e8e971d2c080434587620d12792c6670d151f6e3ed880990522022791c6470c620cbc32e4f219e3e03f2415c84d0e911c6638c882b0bf53c7e3c187489e3b14dc2ad4783909a1e0a78dc66b0d611e2638c878905f91db641f876c9007215c401479d81fa0bf476e87468e971d2c41f879c9e3318ac32e48279052209a78bc64907821ac4359860f050e0c623a7c11900fd1c5638a874e9e2b0b7c324866b0c293c4e08a807e9e23200c42b87469e1f200c42b87689e1b09442b285809e17215c3ea42938cce1aba148c291061e0a4a784c743018108460e782108e871ea434ac81f0e851a4634a85ff0d210d2e16f866906953b4e16f834487ff192c10485390ab10fee1ff830107f52b5e22b808f1da61ee255ccab915a61b6c56b46398c721542783c1550076024a1f7c3ef07be0c62782c26b1e0700f404a481190221e9e41b87a69e030cc41178eff861e0fda255c64509553bf601f841a9df700fc04a4ef986620cdc0e24ef784ba02522aec2050ab93bd61588ef38e4e211c3bd4771908a1dc2778c32b07f13bbe2768eed8e561dd640f87e68e231c443ba4eeb821e034a3b9c8470ee53ba613b80a09dcf0284762cec50ee53b962b5827504791f5e25385fb0fae3b8e426882c8f5b21143d64ee18b8a15fa76fc5650afd3b7642b87889db709c42df82cc9db308a403e4ed781ee069a76ac7711da721143924ed180a20282767c7251d9b21143984ecb82120c62764c8450ea53b1e3aa8ec5908e1cca761c8150fe61cb217cc2f705f20f52065c483094d031e06380cb00453b06325820506313afe1de866b06913af60eb81e700453aee10285589d7314cc29f41e18a66154a0e9c1d303c2008a328c63f0ca1) (ReplayFast.packedGroup 6 0x456a8aec00900d519ae0569132877b19ac1de86aea2b7444481c90c38062430a8acc265012944960b9850f2249455e3ba9138a2ab1d143e145498a86152430a51538eea115a8a8cf651dc1453e89c911f229b1cec3f5514b80520124888871d0eaa3d6a8a4c16d208542162218418802b100c028816d002a4212770c55f1dc1043608e810d0631451e899850f1d92419a245c48b0c29451619682f4a28743e4047514182de06a289fc115227b014c823513b806e014c76c51398a1e13aa89bc71d0e4e41120eec1dd004544d60e78318a26705bc09350dd828a4374888513183fe3c3c3d0512f808644b62508418a2573f5c0d3512982da4224093512782e6069a892d11f034e1d9439b4f13806a3c4a891c03700f53d6e0b68f5aa24302b4060511f82e6027a256c4ad09154476028911b82da04cc88cc09f1d9e022288bc54d21b54456024806aa22743e4044511181ee01aa841c53d2105443e28684e8a21b00cc049510b84d6025a884c265012d441e7a69050a20b1a54395510382f61efa880d0f71da143fe0bd80a283ab075401150fd8232411a87dc08b21f33d3420850f78e661c9c04550f5a1561652879c0ad02723d72878c01f00f143be124856b1f5e43b639787c2a1d71cbc1248faea1d315ac3c650e78ad61ee2803c7b90fdd03762a6900681af037400c80d6a1cb3ebc8048fa8a1c7046c0e350e18a6607fc2a98627100a1ff429f50df808207cc01080d4a1af435c04450dda012022286dc25f215143660a784951e9d435e394871f00d543560bd809ea1a71c94868cecd2161433e24a80c0a19b3b3c768509180724242865c44f00f520a639687250e223b3441450c980160282863c4450a9a40fa76aced51dc9431601c81192121430e24a840ea083097c82050c1a16242fe3998727011942f61328efaa1771c9404750b9808a153420f50b78cce1ad285ac3bd0cd61ad2859c4110b7e42923ffc53f0ffe1ef2858c2731da142be1408f5285fb202417e50ad8942107a855c66f09dd42a62ed8592a14f1d6422b50a58a7a164a851c03700a608a4850c11900f1427e3e1875d024d127e24c849f0c29410601b85db04520b3481682d3050e4104765c1171d9542763d5909b8e5e022284cc7250111425e01c84a120f1407e80f87ae8c6b18d4347507fa0fe423a84ac03d04ba0242849c489016d4246222805900f5423e056813d024d423607480eb0045422e766809ea1131d6439b809ea10f16fc10982d0a10b1ccc04f50838cde160a762c0a51d8a08f2840c6730b9e16123abc49500621d5c76487a70fc241442ba84eea0ff3f6c828507d803a01ea83dc78d0f4541e62278418a0ef016401150758ce6173c2c0507384e641c439980a0a0e31dcc2b282730f7241be009823ca0db09cc7738860a0d704640405069a0c608f2833c7e109d541968158078a0c71ddc3e15061807e024a82fc0491dd141760a0808c882b0fcc0de42ef803a007c81582ef03ea105406c505b87e6071282cc1cf0045415e1f985df05a141560a7802d011d414e021841e8a9f151c2a78614a0a31254209504f8d4a1c12826c109106541267649049024d1e2e3c5885aa0973b24095904980221e32823c037045201e281ac3dd206941160138088a087012404f5041a06a01e27c3c2571f5d0446082811106313d4e02480a09dbb022c431c001014121862b28273047d215e13b8ed0909b05ec7ae884b8012027a423c02101a521162af82770b6520fe137888c906f08f441ac00b014920ce112822d063120c60248725105f3b3405048298142002c11e47f7804e3b723dfc02d1ea51e863218f8683c3190c0f045558c8615522a9c6430aa5103e200840e88271004209440d88021032208c4010821129e32284a68197191406546538c7e194a32ac63f0ca912a632284a88d3b190434e469f8c821a7a34dc6410d3510ae201842a884b100c2124429880610a2173c2d505cd0bae16a82ea884f100c213434785be0d1a3a8c7a10ea11e6e41f87be8f1720fc3c547138f361c4a3bbc79b0eed1d763cd875c8e8b1e6c3a2473b8f361cea3dcc8470f71005642380148fbb1fdc3ee47b78fee1eda3ffc8290ffd1ed641487b4905b2134416481f909a212a3fec84d0ff91d7e42b875e8fe71fcc43147998fe61e6240cc81f10c11c3e41b870e8f6320dc3d84485908a12123c6c8450f191c2e422870a8fdb211440c47d1908a1fb22fdc8350bf51f0641985fa8f7f20bc2fd47bd906217ea242c7d10909115e3df84568f771ef422b47b98f76115a3c7c7c108ad1e363dc845685fb1e3c17e478b8f1a0bf2386c78b05f9005638680148e271c4c00a470f8e1e0052385c70b002940fe01c841a9efb0eb47be42058c960812149c64905251576325855c8d5b1924356434d85be0d3235ac6490d691abe32486ae8d67192435940b785c602da17ac2dd05e9156e325855a8aaf192c2ab4ebb8c963aea2acc64b0ab112d632684b49f5718247d547f1903e1fc27a9c139015a3d4c047503d80b2043c01a903b889201ea81cc7a50e390846142821090431fcc41050378d3216ca813c10f204d40d61f6902aa0670144201871d0e661ebc035806d013e028421380e3075607f476e50318e3a1ccc035809f01e240be0b481bea0570154815502d87ba0a2c168502b80ae0c62813d02701a9)) (q (ReplayFast.packedGroup 6 0x4b2e2e184789fe314ac7f852c98492022a963c55f0ad21ffa3c7c565049e0d0422b878f0eb21c44095800f240d4b16172833f0cde0e72961c26d012d4b061e582b4a57f04dc0935079806641e295ec14b0a1e406a95dc24b0ba2159423c92b98e7e15fa95bc02b0872103a95ac02f081d474e8e981e0a5673e240e252b1809610a2957c25701154ab620792ab8fce13a2954c52908fd11062208418a54f052484dc4ed21361faa952d23b011d4a8e7a88088a5431a1c2c851eba476023217bc31d23d5040e07280ca81f7040c17b80faa51b009c946529f862a08ba94ec84d0e494a6e22c845b09694a6634c85aea52f3a7494ac4331d154a4e21c80490e4a1ca4766871f0142027c036926f01c20eac0fe9291864a1e72947c13f1099107e01f841ea51b01248e5d1cb00d54a2e025843500d54a26010801b01b14046020901103ed4a1e10d92859e661952941c43122253db67b680888e630124821873124dd0fe619983f8a50310e423a527f8b9611da93ec04101b200840fa527b86a623da93cc17b208549de0a68088948b225c44c840b113d265630e865286db153c1b6499191fa24441a8890686db011420f435f86d20db41af8a8686cb0d941aa899106a226521aac36506aa0d6c5224ccf84be165252bc049211601b2525c251049a393a521c0ad005a496c09543659326290c1b28a4a949f09441278cce949349dc52b8a4906a2293a93bd27714960d74522527786ae0d9c521527597b610cc5e6527387d6070a938c4111ee611d2937c439005601aa936c02f011549ae57a8439177149a63e28476a4cf1f1423c484d9d923b3442652658eb21f2a931c7270f8e11da930c5d70b29497e7a6808ea4bb01240288c10a22700bc889525b8eb21cac0475259809202728b1c0510149214e30f91628e2f1c5c4294f59805e3d642075257809201b292ac04101a5494e05880d2944717448f349d9954e27640918a229ebb3b1c7ae5251a05601fa927c019002e03ba926c55f0f19492e2af85c31f3549262e88478a48f1c9491852459096049a921c141024d49062b8878ca47f00cc03d523d829e1c3491dceed09d548e63e387a5218548ce91987c6a46f01442145235a3fa2292919c72724630944045522f849609cc159877b0ef21dcc766883522d9452e098914aa45b04cc12b808ca4131c9c7669209011103ae07580e700f548ae01791cca4531dd4278522780664562912c6990a01208e2b585c104a216cc047872f10453e467c8808ea4470f9c167522180a2109a90fcfdd01860d74277521d8cfa13ba90dc03f083148663f384eea42f14b41f581c6a42b1d743f55213881e48463f384eaa41f3dac23c520d804e01247a9809f1f5201ac1d580e1053607f43fb520b886646c2904c001013d481e2b282408e1b00b40a780888aeb15d427645618096109a0bcc02b08021f1c3e287c90f4a1ee4766871f081e15842b1809f00d601b4249848f105a05d40bc832503fa1c32902cf73081d480e0a08f5b805e022239ec0f7026202b4060873d1d923d6a900c2eb1e3e03fa8ffcf2303dd47f630d8650a3f7040428f87510ff147e60118f93040e0c62842c043210947de1d6869aa3eb005c00f81f6847f09d411f51f3886611d28f8c61f0ca947be330869a8e2b382c3398e0e87ab187407e87150ca50e8e1d183d4a3db0e447bd51eb817a03f28f4c4731e9613f28f3c477237a02828f2c6670d61478e0bd918d013d44c639487270f4e44c420851e18a1611ca8efd1a9203947760a490212361476e1e186b4a3b3145c2e38472a3af19bc2ca51d58f1a20342c04ef7807a3bda412c5d5104a201c3ec85530bf2129a8e9c1cb040208f20e6c1cd03961daa898c04b0e3a1ebc035806d08520c948984fcb8e3e3f2a3c2c76f0f091dae10d853f0ffa1daa888c029222147468e78f6b2361473e01391cd829202228e5d1ab08e9042e08d810b0631422e845871aa393050427551c79e6e07c28e2c3f3038d470e76790aea3830fcc16951bfa1161f128dac51902da46d423a51bd8e761f3a8ddc565237346c48dbc78d0f8946d63e28ecd2085466e229919b1c2200fc77b4015815a00528d9c16d013d46c628c8474a3571c8c3e7519d8d4a141a8cdc453008a114c8cd919d0942107c2a68e4ea1bb012c01390dca33b466c22984311c96393c6708e111b3e46ac8ce91af8b7e46b62a6825f0b2546ae7258c611c8e09142a6814f0b2616fc81151a98f621f228d0c80f09e1466e6708e4718c2466c20191a0a34f009c2bf91a59d86022a8d1cf6b0115427e056909ea33b11dc3e38727233946867d7919f8aca43b28cecfaf20aa30c28cdc25119c146667668778a32f05cc0515195801645b28c9cecd22ed464600e807ea31f1c4439c809ca31b1cec3e1518b805610d48218f579eae10428c4d0a70255461e07880d8a30b128406c51838a7a3bf28c0c1151ff545a62b287c30eba1ddc8b4517f84260b328bec7a5082145a68b48126a2f71594125857f102a1e3a8bcc5650f1945de028809e9f9700ac207806b091a3f2a8bacf650ec545ce3fa873b223d45c62b287b8a10b1284842516f84ee028a8b6c565049608f28b5c565047945a6007823ca2cf125486187e722714596339851b09e1458e18f8652a2c30a04768515f862a0a3a8aed15d0181456e018804b086a) (ReplayFast.packedGroup 6 0x39ec21a8c809f9f052c28792bd0fc63f3a9fbc51b079e06a29fac053006e3e4a0eec1ed03b94fce16e82e103ed4fc6017814127df4fac9f6ceed011d4fae0a084ec873f0bc41cf53e9849a31921cfc15707ce0e7a908c4952422430a9f3c08f1e9a103a977c02f027e0d04977808ea7cb0a240c180a8a7c7430c7ed908e9ff7043c7fd5383a706430a8d1d1a308ed313628b8c4ca7c3312c2e38c4c9c13142c28b8e08a7bf053c6c44b7d886637d25bdcb7b16fa04329eec461190d4f6e0a49138a7b30ffc0f982271d814f5e1268c60a7474e8c9b253d5a1d23a7a037c2f1202207c4078821300dd4f4e0b78128a7a30b7416f839ca07310e402081f103ee084c010925501b603c4246806f20724ada9e7c43308ed4f3611580789f83014c7e053cb88221eac39792c8a793144c23c4f739ee611ea9e3c1f70042044c92a53c5805e4b229e1cf6b25914f063ba8fc4a77f483c0444ab98d322ae29dec64d01da0c629ddc70b0e354ee634c8948a76f052488953b5a6de1f129d9c41127633dcc9bb53af8a7a19bc2c8536185e207c29adcf6b26390de61268378a62b050c98a5201863a4802894c137225141fe018907ea0db092c8365071849641c299acf3b26c10e8e0cc83a2a487091c99a435f8282490a1aac35f06a9290e09c8a4287ab0ca41ea5147826e451a422c5c510893cae18f8f2aa5fb04dc97e53598d9a4d6a3adc0130eb549de01892768e7b00a439e50d988024362242c405090921861258860a0a300c482852df806a4b7a9a7c31f26b14b8601b92e0874b0e949a7534187524d028f8c31f23e13f7609e8fdc9023204420851ed8c6e47b2316c62d0cb94eb616b82d9275715ac120494f929a245c368894ea7534e8c23b53a787ce0b4a9d2d035038d4e8e7b98410a5df1cb42b592eea7430ecc14a539f850202829cec7250fa214027a5c5a50a0116ae285859f0b564b547a58500a44b14349124f518282480c7a882db05ae04aa9aac03726a93aee3d184108a6f14dc75d539b85b60b54016814f01854e662248f12a5cb01049725107805e441c38653978a2e11e29cac11124a94e4e2008f4ea72300fc04c40bf81ee02fa81fc445207d4e3e226903ea71b012c9375239a47246c29c5c4372561459e0a39166a09b4e2c03d904d00f94e2e02b80551d9620cc040538984da02529c3c50f24793f0601a8fc0a70b043c8234ed9806e3b629c1cf4d20a94e062e8825726ff4c747b5932e9e8b014c7a2537d80b240ea932d2650cd54dee02a929b09b946563e28ecd0f8e1dcc139919525b940c60249030a6f3032401153778a1611d29bac049223d19ae098866aa2bb09ac2cb47458a3210e4015849501ee051c7c687230e8a4572890c13122414ae695c901ca6e7112c77e53718b8611da8bfc27122fd4dbe201878ca6db14f420b50ad808642b29b5c039088a10629b4c7a30f561e9c76687230f92028403682a308ed4d9e86180fca6cb144c23a5363886a488227fc1730a1e13fa8c4c52b08fd155e23084670aad3cae9ac8f2b10a541661a0856b231101860309058a6c31acc78d83b707354d7e31086630aee19fa99fc621267d32f60a18cbca28b13dc081463d8c7a03448a2535d864e194a99fc57b0cc60d8433f4657865226521c0c3270cad0d2e1c0834aa01b0ea499f474ba01a213a1d1c0e106461d2c1d14f999f32160a9adc6190ca54d6630f82e6a6af03340ae5355845207ca9a9cf5f23dd4d461e086b2a69f1afc9a6c6610d394d2e1dc834ca693205478652e9826e4ba29a3c7711d9208ec007812aa68b207c41d5343a37a43fa921d2431ea202329a0c6650d3944de0138049226e01b2667c5db199d4cfe33284f90d390cbe19782f486f304fc1a0808f06f21e5e3cb872aa67b470c822533b8bca1a1c2ca476d8eda086a99cc00d0141430612490c09ed30cd43748f68a607111c23f4ef385663bcc0474f49806a3d2227fd30309fd4cde39d87f4a66b0d049759015047d4cce1c583faa333028c8cc82b2a6630f3433b86e0a65f0524046532d806e0bb411581eea65700cc973532985620c841594fa784a63e9a993c51725ad4c9605780e1024d4c8e02f8022a4d33b349345321a5ba46641585319807a4c6298fc27305614c7628c8478a63700f41338094a633099c04c4ed7828e3b5a97ac3cd25e908fe2b5823ea357012c21b91ab20394c2698480a0a62f11942295315868215ac82553138a2e19dc8ec880f901e13b2988c1bd09a2070a948cf5303fa012404f802700d603841d59290a61f46dc2394171809a05c404f530d822a0202845d08b00d54c2e024802708ee1f1c3e287c90e4e3b3438f9045013e01ac097816901e207027f6c0171fd94c2639c88210b654c1e36585b2a60b14dc2ab53038fea1cec04f530181e214240e252ff809211dc8d5d1ab00d94bf60b68128a5f700cc04a52f984ee4bde77a808ca5eb19dc1bb52f3849233b2978c4c301011d6e008845525d60d043ad92ef8e220902976c15904c20242975c341028604aa974c16d03521d8c3b087551d9a02740048126a5cf056404852e585e207ba971c15707d60e7a970c223039e07ba96fc0b1020e036296ec27301414b6e11482d2a53315ac94c52d98a96151430a52d7a41e1c3296ac50b08f14b4e01c841ca5a3430c7b991d8a59f07fc966c5330aa9))) (q (q (ReplayFast.packedGroup 6 0xbca44948d8ba2498c957548ba78649faa44c1a31c160924a16c5191ee14b9e9e18476a19f00f497341a3a19e068ca168e9d080200f497394859c96050ca425487806e3d12a42c78f1c951e468bc87a2847f0d0411f40f381e61e42a16cd01219f068ca1690cf086210e4a4294870066315aa43cf4518ad521601e9484a42b51e490a908ea90b11ac219843908623d14a42846908ca17442008c7518f6142c2af924d101a1f84a0d947918be0b5461a5485887210c47a28c8ca9073e5c2c25481a2f21f82a3fc50b28fb430c3f39478a8f7516c93f5479892a04f42754fc38a5a3f0aa32d17128c9433ea1690cf1c7211ac2349425080251cc719547788ca31e2973c26725cd516632686490a0d433ea2c846b219d51d612a867d0b09433e23485d1080251cc2b2824b08021f0c3c68777101a1e8c7558ee52836430c0028e4d219e3712a39d01523c151963e39376a8b35164200846b28463acc8f0945ba1ce1f1aa2cc4691d5151163dc881aa79b119467b536782263c460ab82f101ad1e863d08f1126cd1f7e3ef875126cd3f96025802b1fca01b2963c40122f13f962b08429271a038ca2c4fd78ace4b1a7dbc037022e4f32793c3b307ed0abe32384dc834b11a468441a3855e068ca2294651c5a06946fe47e9826a516c7eb942e834b51cc74e82d51c96069438e8795079609540a58fb6834b32042348e9d28e60b540d28e9686ef143c95e814b1e4d069672583cb005604d40d28e4b0796095433e814b06820ddc3f48fe4a8e732042349472834b05bc03581a500121d8c3aa9132a8e751cc8b38dbca8e71d0c6dd47e98f32066c3f4901aa8e310043c64fb78cfa3edaa37c02124a9461e2af87b88faf124c24787d6a19f1044207853d091a461a3a1d0c30e86433aa36c6ff07f551ae12a94158cfa5052a34c3b70d65519e035806d01e2084c93e44ad893612b2a32cd01288b068c1579444a813170ca0454638a32517e9fd84729f0b1f1c7c24f0f8f4207fc07c8f0ea88b518ca2f94451bb61464a159280a3a7032c3ed91d2a8c7511462b5229a18612540a392290f5151860b78500a8bf511471c545d826a516e1a093d2a1c3012c01587c70f8a1f243d287ad0e3e4adc20892b121c201b2a22d44528b6174423b545ba8565112256c0b309595116a228e0aa8b3032c3ed87a0a8af035c0979132a583174412a92c0a8ab074429d5445a88a1744a158f84a89f15941258580a88b5114235944f28463e12a27c02b0f8e1e9420892b70c4e1f2438f87c50f5a513c20090e6a89f513c2328e90a8770f2ca1d5453842607d2a28d42f1c9d513e02592b100da513610a8eb8a89704d40d55445a88a311a16ac03d05a951262858c44a88f157c2c05445991a17447c2942b1919510e33e8c609f6319f47d85187807a099c8c354418a7a1032a1dc275048e0aca8c3c15b05e2457e06d802103ed40562b291b69d733ae40f088030ff53eb60d380ab230d2ae6234818c83a750ac23b41a3834638b40d181d31bfa11a4235931b1c963a7c80a8e969023171474f41d39a02068e1578465285a3eb40d181d31bb51dc6188915e8d6b1dc48b641d3a876068c2e8846908d617bca2081d30066047423581151fa6134426a85d11b12383470180310abe092c408853d0d6a0f041d9870715711ad67018e0d051e081c0fa81f304ce0fd417a85ff0c6e1ad43848ab99c1e144455c54419c1a50fe13a88eea877014c0198079034611ac0e9c03300a61004886812f012a4c6c0e980ab1c1a41646f1494186ce3caa497cf330ca50f4616e82e103e9068e0d18469080238cc2b280330f8650043ae8e110cd60f4232bc56526dd0f466cc82d584ce50f20d1c5d12876068c03b891f08d617ba0d1c5d12876084c029803300f611dc3e6877f08d602542f7855d048a221c4a082b1056a068c321820107a20f1c1e989350986133c25d8929128a24bc32b80e310721e2416a81df11f950ee7e98053006601e426885d108d617bc28c89349f5b50b423282af287e382c0198095048a014c054827108d611a4a1d82131c72508c23b8fad056150ee2f780331c72508ca1d543f9c163a2c2358e390bde00cc2009423279e1f14234943b0aba25043e881691d523acc3c685130b4e1402a1ec15b012150ee48f805300f2134449a85131d5150e65f7810ca86f0b7417086050c2615440fa40b1806a041c05880d4a85b50b468754358456088c18c4fbd89d602ac7de54338fba032a513c2a7053a289aa18c0e7063150b6a168cd881df041c05880eea85f05bc7f3542d88ca33dc2e893cf28571f1ca14c40122e1509e0a1878ea84b170c71d54238b963acaa10c3411bc5507e289847296fb15ac5be541d804207ba867c137005603dc05690cea83709548004edf84963b7aa0cc43319ed505e13a85b2a82b157c2e291d4a82704dc275541187a614540d4540fa6de50363f092bca8174dbc833c50f028e12548335409a7f64c72a03c0f70cd604c40568752a02b091c09a8341047e40549e95405a14e19aaa01cf650ef5500609a878ea7ff0f2c1a08a70a7ab051c24a913896fb09d42d842af88621194234846b16fa34049fc8fd304264fe40198095048a10242008f211bfa3a7474f82750b8a4f543bc82af07964c6c7254b7d880210cc5be8e8b1d063a3428993fda5964fee92687c4a7f3) (ReplayFast.packedGroup 6 0x6f416485bf02d209c4a704b9f82222e7c6a9822926c214f49db4b9f8222091469c8d5305e23faa1dcc5bf08e506567b98410824301e481a82d2822300bc08881951c9631846a98b9f174604840cfc0890e4e53920cac111032a54bc6408133032f444c89b853d04264d820cac111005e10046148133222602247a7853d0e52123438f9520824300bc0ca9281032e067c8454111848a00bc20083b91c9631846f18ba51742354c5cf8ba329ca1c9c3d28089025e3f2c2df811104260482088c4110a7a010486f81f3039e04427e5c02f173e2e8ca728727011204bc3d28041009211dc9aa87c900423f2a088c11107ba0b4a52bc7a30f563b343918a568773091401782f1077234e46fe8c4716ea2dc4a7287270f4a0224208812f0a7a40e21dcc2f1048a4b1c0ab839f07ce0e54a71917d0d0e45fc3348c291ae22d1c81c858725b20b4c16780b304420ee28bfd17f1902548c10994c0a2ff055c178802f277614f420887ab0f4e1c8c3e4847522fe00bca91821324ad4eee02093c6a2fb09140178c8d17da2fc474e8d7b207214f48be94e4a22b445423a809f01e21424a5f517f8a2e324276dc5bf08ed295e92b917f1ea508ce024925708ee02841098eda824301240368723024208cc3e141218092295c03681212775550e1149532aa8305cc8bb525fa4be10429ccc059273154fea9c82cd05a60ecc1f783f88fb748dc91091771da208040f087db2289437e208840f0a7a123486f513185c644c2a9ec145011d531e01794c6aa770fa4169553985ba0b840f7553788a23b62a9ac5e9255154ce228930caa634d8429e9113025e18e2a97d1b12a5b3dac915552ba23a2134a94d3dd18ed168e76885a3246d474e0289237244245840b8911f23a5549e3d5872f0266023aa92c52108fd0cae16e832aaa4700bc9b082f125ca14f4010841124aa1eac07887232229548612d806eaa3f022c39387c70e4a3b34a6d9043033611d231cc04105e24d84972802103a218e406d41258682481c0078124aa3b14f47f6551b87d20b2a0cac7c70f8a1f243938ecd0e3e4114821819522291b2e34b8ff50d8a1b2c49b551997ae10cc5e455058b865412a8bd0e902a642eaa8ac4651d19544e228913aa88b511481b551188d23aaa9cac67527294a1e1939286aa1f1f847e24f9d87ce3e72a86c51108e5542e82a8f4d20a146968d28584a7833ebc0a993c10e55542612d82caaa0f1ea434a80c4aa0b17047505503803e006c03d50fd80b243f2a80c45729ff1dd427754fda14e43caa7dc059085d53e62e08e9ea9ef08a47f690fca0f741ec8614af595ee2bd418c54f581e203127bcc52b1ef14d565cf8ba3048a00bc23b87c70f8a1f243d28ecd0e3e1044906853d26aa31827f5c041021e08a47f59046a9e7157c2e0857ca9e305346de508b8092422aa77c15318c153b62e0855f0ce61602a75c1391a4953a628b93eaa7f74fec9b8544785e2511aa73c7c50f923b3438f920ca9cb1c74399920ca867142423a480ba866202aa71c2dd05be0e52a70c477237a028aa6fc675128d511ea3792e4a72b1704a2343b987724e52a6ec14d011d536e7d7900922294d8612d9360a9b31f1c7b294caa9870f9ca6150fb8a7a43eaa6bc43129ab08a483547078c8e192438354d3a70636f292cc8270f79027692c824505a60b3c109827101390a0e02487250e523b3438f809f01420a0c03551a5805e469204ec049226e3ea4097871b03863b3404e5259805e3ebc02487250e523b3438f806b00da03c410992588a5f17a429754d184b60e7aa67c28121914b1e128802f258e022aa66c271268d532e2af85c30b0153262af85c30afd531e14088299052022a297c52f08fd4326045872d0e4a1c4476690c922d548169028476a98b0d1c75f8704a4bf054c92f54c384b60b4aa60c141226d49660e282d102d209c492c54bf82d20702141c0e107560a0c3fb5347868204fc9a390baa97b02b482c409d82d20272a5dc1491fe552e6099816f28213fce3398ff29f5b493c0b78faca96f190432185aea96b170c8d154b38a1e13b21bdc3cb06f5074e1a093468347074c0d18e2ca96314b438254af892a4872a56d2af2957493439254a1a94236f2a54c6731f21529e21a8ee2a94b05a4a51c7bf1b79528673d8dfd21ba3202a4fc2490f7d4a8e09992a3249d52760e88022a2630b7406c41a3834644c2a48c66b1b79068e0d1802f2921526e5ea8bd302195266291919ca92f10c486c52e78ad21e32927c133226512c6258924ea2633a740e9c4652262074c2198e24a263119489885d125cd525642a869aa26311940e98439086210cc898948718ed3bd677a92aea92710cc21c8c76a263068c017913129234abc963d2c70e49523e2348e82a5cf4a540e9513183a610cc0d1802f0492022c39387c71d16118475493c91c15208e86c8d9a83a7523c41181a3226238e4a12948f03a638e2898ce3908ca0944712802f011616648988c56a48304e46e4432b86560c625c8c02f25cd208ea48948f2482068c5c68b910232014c7db846b006e01e41118469005e3e240548e331c7609c4147877107663f0c0de8e3d025e1a6441154919c72523e0d1802f291a068c23482491ee2142c754524188ca4902a44d01508ed49060d194891c72389401784011bb604cc0449113204a490439254898346)) (q (ReplayFast.packedGroup 6 0x2749c180af1b7a09f422e8dca815f00bc04587270f8e0f8c9bb8884813b295c5cf871b00de4364122809d040e362204ec0af1b7a02740ba8c38813b2d847a8809d1b1205240cf409d815e36f45b08f51033e1e1c1f3852b013902be86c880b2a5e36247a880af048a06f2057d52f1b122d840178c390f82067c940812f0f0e138c1f380ae94af01bc52b4b9f80de1c6c2f385db0b7e2e7a5d1d0c30f521dd434a849527c602b4a3c8169260203025cfcb4508ee1f1c86c840121ce372a5a2d0d91b79295e86c8d26946f144470149519ca2171c72948859b6611846e2480b849a367a3e0cc3916c2539a38dc06f0ad34b1c86c8dc887731184745412185960c0c090419f805e067a057c0af081d0bee9408279805e1f1c3e287a521c2104420794710c4e123c7eb41e188c23a4a0cbc16d0145037e0a98da0816309346d040af80921e8c3d587a71d9a1c8c3e4911480df01bc05780b12a86037a0bac52b08a211fa088c1411099037e7a8802f01be022c7ac872d0e4a1ca43888ecd0f5a1e9c208817517b237f413e8e9f08c639ec02892372442474c0b8911f0a6604420bac02f01161c9c3e383e323624ddc6fa84611c05040e32e84de81bf40f47a892c7005e0a640458f590e4a1ca476687ad0f4e10440818e7b01be45dc768923724420504426817504f2202c0f041039eb200bc04587290f4e104431387250802468c1f18f711796145c247827d0f1a175429a856d24b1037e5ec802f0802123c2498141011e1c9476687ad0f1a48dc91085670ad216a43e091630fba05ec08140b180de00bc87d80df0162097c2f38592816302bc037802f01161c9c3e380b119020f8c9bb9528816302e403780af005e022c3928ecd1ea24b1c14c819705324b1c05c8f51016200bc04587290e3e1c9476694db17b2495c0c980fc832f02c48a48dfc82430c0414b40b1805e547c05841118ada1f5a07ec32500923d4c04f81fd022102c6017808b0e521c7c3928ecd1ee2468c20094db24ae04847a9832505f603f43a688270a2e17542cf878c815f01bc0178401016202bc6a9845d2a2e35f2057c0df0162179c03780af005e098c1dc8d390292023c39487a7032d0ee613185e7037b08a49d340b180de02bc01a802f1ae250b469c810f0162354c0a9808f0e4e1f1c76d8229168e2d0c0178079206a533416840b181be098c0578b47168600d4087815707ce3dcc38d81bd07720b3c1df8833209a130c05843b9815e043c38d850901be35c420083b90bb61f148748d7c875700d405880db05c60c62057c0af00de00bc04583ab0e491fde131859287571004874845d1af902be06f806f005e35c404587290e561c9c3d387750f8e104429e8edb015e34e40a4851909da19bc12f8590815f037c6b88c2900de00bc04587270f8e3b6c39487a7082214f43928ec91eb22d147a8811326ee35e42928141075602bc6a943ab8326123405c826302ae066406b8f2307551e762888f708ea300bc0a993ed03f11c6e0ab83d587ce071a1d5c99b12a2268c28b932507a909063a880fc83f319dc7e241cd88ee4e2c7f2859b28e102be0a08f59091e00bc04587290f4e1044313871f0e4a3b243968711268e4bac1a0800f001202bc094824100d63cd41d5856d0a6a0c940fe81f88333098c95040df80de4b1c01780df006a073408a871b1d3a1144a99807b008e1e74705808b110a235439282c11d9a24340cc809e8f3b14ac23f85e105860af47598281146d1c6e96383e326fa3a2a1f1c02f01161ca43d384110e4e1f1c39287ad1d9a3d648d1902708e90e7e76687ad204d09f62b594c6839b4b1c6bd40df80de4b1c017840105322fb45f88d7b191a536c7d780490e4a1ca47ac871f0f4e495c20883250c4e0734385883101be09e413e87f682433ebc017951f2525044607083ab0f3901be126806e820f00d4087812080df09140888107073e01bc9638e4e80df0914083806f02220e7e2f3820782924294889406f80de091420482292a6101be083802f080201bc0998f4f22260224246853d0e4a1ca438f95212a5501be0838245005e100461481331e9e444c044848d0a7a1ca438f806e820f04449638107040e378c01a8245021e393c5d28ba10bce08a40904207820e044412292c7005e31846a98e4f0bce295c0cbd0a50821041e08892c7032e08a4122810702ae0e7a083c035048a2dcc5bb8e0b0bce0b3416983d707c641940838319040e4b921cfc10f07ce4e9c040847d038d065e1cf812f02ae311c0cb8d38873f04445d1839f048a00bc7bc8213173e311c92b871d0e361e9476684110a7a42a48578e0c9ef3179c12293a72a46311a1cfc5e7048a34e41f382cf05e20e7c1ca868526952e8e08892c71c162e7e1f38f78822304445cf8ba3005e54bc81c812f01121c9488e884d1cf6118474b5039806a10040a4922b1e9e1c942468ec9022a03540558feb82da4afa5d1cb9f022200bc2008ba31c96378c7f5812f1e9e444c04487250e4e3b343d687c7207a11d423b8e47204f168c3ed4feb97422e941148f73821e00d403c8f7327492e8e5d18dfd02ae043c1f381c704523dce087803525e2409a5d1c24517463fac1148f729fd700bc097911301123f2e29e87270f8e11dc2df85929ee700d412282f125ca008408a80d2974709149638e0b02ae08a408783e7274e) (q (ReplayFast.packedGroup 6 0x45643c5856b01ce318c1a087c320b21ddc00793aaa4e3392ca008c82a41f44ec9079271086244ba951c72f011949c690780af22761e2c72190a324e24a846465271a6e21f1c3938251265d483e057878b1c86428c1998c6a9f9714f49384e43815e3f921ffc55d260a0ffc0f940afa2763f2c01d80e722b202bc77d90ad048a14f47218437241e46c43e293151c9d483e2af92b89c87392c9c18e9c815f3f2c89d803b22b2039c05792a3086e390c9078e409c874d8472152a39f9644ec01d915901ce02bc2018e4b280239927e5d2a31f954ae62e192b89f9702bc89d8fcb1cc64a862a690ac9f97340474e80271f9546e687692309dc7009c178804100963b8c035821301e2211e42392e4815f44ec95080af1e9b00ec07340afa3724a8489d825b086a012c68091cf1e9a0bc40158411081e02bc29e848d025e519c8048f5aa54310d49509354a6fb49643e3520f849e483a9aad35526fa392a9c1c40328014df62018f0528023a729b0cb7b23614d569aa91b98ad610d420191b8a6ab15ac7258d0102a64d2e7ad94710e49429e85393d2a6031ee43e391e0a5e310cc91c52a3886e4a86201856b2371496620190e6a41f170c28c867d29b211ca8e9c43318d5471e2019462a2fb09840b0515f891a486a89dcef7227544fea83840ea27744ec680913b08421e2c89f93f9294144fe89d8dbd2276100c89f8dfd29563e2a89fd13b08421e2c7318e9d01ba10c4a504bf197e21ca289dd13b22be10cc89f8cc6a2bf44ec199843321b2362289dc78b22be45f460a8cb3086e012c89d517d998e457e3c5915f21f631ac8be917f1872146496b517f8b8632328bec25f0a9a42e406e848d086205248d784770f8e14647dc85970cde13c28afc78b188e10dc013915f1c16459e12894b4a2bf37ac8d685bf27be408a89fd239196544f68ec873f29d944ee888871f222b1f248d850fb886e4742870c83d23f929660b78a590cd5437e392931518c1428e3c58c14a11714742e38478a07310dc7314fe58f1632027e5d2311f4b100ca554f79826e3fca7b9c67329e5090e00782429e9f0c9c10d4cb18cfa13c23c5d13b089e32c489e81192276113c3c5913b0162112472c478ba276113c201878b01623cd62348e6a8f171e2c0588dea8f173cd489d843128b64d921e4c3c90f153cd689d844f0162014ca9b8e629db700b4a9e4e938072113c7a24da1a1d21c92662c80d299132c6058846b1ce52e7e01c8f9296ff1d6ca004b7ba62a1f125b7c16f02664a8c04480110e4a1c9c3e8878d0f8e14042ce93c896cb147423c4b09a0921f82058d13f0161221639f94c881cf0984a1e40b19dee2214073846b01623442464d0e90f45039e85195131dee039a092c24f0249039e0588d0101ce170c2af80b1080211a44648ca7196246dca0f48c981ce11a4058855f08023424a028cc681cf039c0588cb501ce02c4664840108d22dbc685456988663a32073c45f01ce2d9491380b108d6344407385690162489c232846900a64f945848b6102fe2dea2b4c0e708d2489c058846b08ca04642b48b091a2115a62b488c896132f2c6808b7f1a12100487487c52a1a344a582c0372a7129663aa87ef0a01039e89f822901cd084620090e881cf08440738289050a02c4913846508d22964122913d006e54e458240e781ce0846058922708be11945e5846908d62e7a073c0b1244e1194234846b00a602a452c824505920ed489e80372a72039c76d8211160b04345898b09160a2c642b5940a94b344fc22f8a5897e31e9c2094a5994b2489c0588465179750646804a5988be489c058913b227a097c26884cb08d22f2c5f68a59092a32ca5f6c5190a1633125e5ccc3195e459c67f4b9f999632dc8b38d0c96ff171c6894b7b963a2c844194b6f8ad65012058d5130161037e0a780de96cb014c9c240b1a14602c2464c3f311912d8608c852d20b52d6e32684da919314b410fc165038d02c689e821f01620a2414292c71795087e0588289050a44ec235806505322d6c5b28245227a00dc114953909a213545b084cb021a2f6c28c88c9126e24cc49381ff0c3a087a5b2c0850452097c8c0814102be22325adc22904be00dca9c913d01620a241428bec8ad3098c5f840b1845202c2199d52d241502c61998569048a2214963846b059a0b248c085eb07d24364058433384520cca5a8c14122250cce2b4824500a611a405484652276221423582cd059217941da91810d662d4489e803727ea039c19984d11db6084418c8b6516b6459ca4d4b65973e146449d893316ca16b44764b5188ca15a412282cd2302014c05482c9076a1794442846b227a00dc9fa80e706663b6c108831916f62dbc5a892d116fd15a644282291b4246042b44da180a602a489e80e727ea08a401b8465110a11ac12f82c923020ed476d8211021a368474991c70b2d3b6e98293d89d2700bc29e9527082136869c18b5096c3192c5b04bf18bca54ea5f6cb7702192dbe5b78b6d02192f2e5f99438973f05147c58fcb222506361da818c96c33eac0864a57a41e022a442c4312275212e3df8dc89017055c1788394815f0bc405747c19146225436488a8815f0104057471b871e0362103c2291fda07c482382e529e906f611382210631067e0b6884b257d02be208840f0a7a12348af409d891a3e92037c06f14ae) (ReplayFast.packedGroup 6 0x219c019830905fe039c1fa8b3b16922efc5cd8b370ba209541e5827302da466259dc29906160c2414682df16762e7413993fe96930b8416e939516922ccc2e893cf0f8e1f347b2877f1dbe4b0429e9452a72b42c476687c5279e49be2e88bee81cf00cc309860505c20b7413380e6a41300cc0298f929ff300cc9c44ff7879623a25d3c29906120bfc1fa82df1fed2b8618482ff05be0b741ca839d0d0e0ff2511c06305320c2417f939507ea062416f8a2316ce3fe45cd4a239e0a018c14c846f06160c240d1828d14450a76570829d11a60a9446e429d853e0a744884ae1919a23a415588ee944700f47c9806305323c1423781a3008e0c2417f939507ea288c21c8ae115c62b741e5926e9447018c14c846f03460c2417f83f524120b7c16e88e511ce23a41a88ba714462cca9cac03d00c60a6418582ff05c20b74133822f03dd062698d8188a57f10dc888418983122e82937c27311d106260318b730796062414c830905fe0fd430786050d26491616f82dd11ef23dc480835d122948261398b42831300fc1358b5281cf15440fb406381ce2dcc03181891685463601f8f92a263128490d4189831204cc89892fd011145f63e392090f8944c60b6818902661c947648b119d9a491256dc43300dd22b612e8b048c133bec830909722f9062658e8309061a06240b68bef0c1204c4056851922524afc00687591d921f2c22b87e1115a4c72433c03320ed18265f7816d05c20b8c304803310ce008c023809f11631ccc76687c51f72146409b931d0f7222b62b984ec8c1318241d58ade8c1305b401d8519026e18243b087e1034e13ac078848d22610eae0b690431d9a1f143998fb90092146409b9129263a13b400885730f71057e8b8873280c72dcc0738b8d06120c34031818907562c0456d816d026e0b7c43388b11112057c0b193b704c62c444569177046a463256dc3ab160205b4184830d03120b7c56d88671162410c1a0873b1616098c45682350f850eae09983ab24de4bf60008003225149be04491938e4a18267668ec9033d0eae099851923262cb4304848d0756058c131926f272a2b72937c51902660b7c16e91cf0e561d943ba93eb0cde0e5c1e281ab01e244c4021926e8c1313ac8f587eb048a1cbc8e78b0515b90eae185830905fe182416e82e301b60eac0218add24df2dfc59b5193817202b47c5815f0e4a1cac764877525d64fac599866f04c64f428c2c0390831435e343839697ff093413e4be984be2c125e2d1930e492d4e17082dd0a9a07da031c0e716e62e34132922700c62d4c5e2874517d2026401d91b516592fa628c802b025e484c24691b5165a00ec0ad9131166603c45f487c70f921d5438f92eb001249ba5f4c51925012f1656e8bada3622ea63e387c50eaa3b340cf4b5380c610245d64063a44e0c2c1868b5315ba2b9c01f8f93008e018c842935515bd2d4e5d48431244e09945a18519178a05b482187330e6e1d543b28ed716a600ec04c815b17360d0497e4bc586160c3401f921b1f26123403190850e7a2d7a5d6d22724d52ea69138ba9166e46d45734ba9a44e2eb456e803f1f26011c0b68ba9013d2eb6185830d244e00fc7c98063008e46d48d887c90e3e44448428b2c97533b343e291b096ff10e40374b0584522c12073c0e716e52d5602182dd05c6009c25080d901b603c409790d696534b1c58e4b039dee2e32576c2dd05c64612073cb8d01ce11ac576846917d12bb6232846f015e11a45e240e7971a1e2c2378b0301ce2ca42328aec965311bc58180e70f164eec210843723a22ca2576c51305ba2bb458891d10292411421c87250e562eb47648765008612847d640e7807611ac232915901ce2d545e78b9d049e2dfa5aac403015e2ffca008ba896071e2c9dd8ef70f16144c58187630f8e4d9421b816f16a92c0e3938755278e19ac58153d3880645c2594c46f162202bc2358b28a78f3e2c8e78adea7770c2c18482ff061a2bd25aaced708ca2d527b6c02d1ed941de17082e320ed4ede17082e3006a41da9d2c053173d4e5601a811522614e0e48288fb06a2243a9b0c26d01314d560569128a5df00bc126808f25de1c940078ec925d546de12695169fcb2dec7f2846519ee170c0a4931d0f8e1f1439391b70111471e09991c6a573144c73551d3801a49327f2cb7b1cf6474c7f252718e4a48aa919c761034d471e76491c6a3a7474c6804cb1829632c28e9c4610266009c2af80890e4a3b248e9520f84b24e528e9ce97238f1e340089132a36f001c926513ba4664b2a3a9c753211d3c563da87bc9c87170c2af8401087246dc23b4b7b96f644ec01d9159015e382c01d80e708064254097878f1bc52dee057878b188e02bc89d8f15238e2dec721824d1bc6474c9508e0aa3a7390c12284370b864dc481187c9025e3b8e38f8ee2a38f02bc6634f15815e44ec5bd8437198e390c6f58b7516e24b1c705827905f611dc8ec93770a1216fc7078e03095a09141268de305e2066434383e90a9615141cb8f150e09390e01384370806022c8d187250f5a4e2c2cd878c98c7009ca5a4b7b9bfa02be89d84030f1602bc907803b01ce45645bd90611df604bc12292712572128490d84310a32170c201945e96f7483c89d803b22b2039c057878b1c86474c8bf91c718c614645bd8472a38f474c8e352b98076))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc2896c44b22594e560a39124a6b7112c8af534f82b64b0a9a3c66b1d92419a991c17b211e3b1c8bb52c18e663fba93bd3db0292453c3f580010fff1cbc8e645358a6a1ffa7aac02d1ea93ca60a28f291f150a960b9850b09d61f843f587751d9a1d9c3e580a303520a9496a526f815a451a917c53d083d48260a894aea193095c13990c8a40f14f42c851df8b963b343e2931c9ffb09d412488f307a63ff28ccc77f05654376017840121b9435e39987af0f8e435a86ec78d0e4a2e7a141c7251d9a417c14150d78b4611da841c403249941de3bb87c2a09f157c2e2941aa09b149c8274fef84e6028a7e8d19508ed3f1e28c85d1263a1f1c7dc8fb09f37095c997872b0eea52ea775c51b07a609cc97449c187a648ba4dec141208926ee2e584788a73009c0474209841214e42ad494182da45da3c2ceef01190bbe01a904d021e4e1411482ee86cb1bec79e42eb8da2250210ec2e70f0a087205ec31d017a0baa1aaca11141a1b0c4fb435386ca0d544e089bb06a626f24e0c36306b2270276ec04105e207da762c6b912293006365893a979f172c77491bd08f52efe5df93df198d2efe0a3814919652e9e0aa910c973f050404448c59196231415288c291e7092499747778eba1ddc7f746a5a3be4e2a238c6a508e20c7c9638bb888e32e7c022831f00c60c2c18482ff05c20c3416f82dd15ea23cc396872b102a1dd4128856508e22e841f3825b072e420c0fb4471886219f47cd81530b0611c429e84f1091a3e02479c027063e018c045904504b204bc4798ba0973f10c4a6a80628d4b1a945cf831f0b862fda352c6a5173e0c7c2e68bfa973f0c7c23b8b9b95da1f1a5bcc68b072d1a963528b4296ab2bb4399856504a248c404680050002001c04f812320c6481a352c6a50f8e0c7c576c7272462001c8b846a58bbe018c1f9831f258e15bc307830b06120bfc170830d05ba11d42848bb9008a09449bb8be50d4a3f1c0a088f304b602340ab8b0503de1ca45af8af504261c7c01692568de7018c02186f2872b0c2c17f822f16a90c7e18f839517712b8693f85cb0f8e468c3b98adf800a3b923c1c0351dd50e565f78adf072a2e84570831f17de2b7c3c18aed08de0b7c0378341262e240a570c31f17de2b7c3c18aed016302c40374783872a2e84576846f24d6546405893b708c209345a18ae116bd0e56576802f00c60b7c16e83e704c60e5c3c183950cde04bc044872b0eea53a45fd4b698db63caa1cac2df05ba0f9c131839495db3c1458e4adf97de2b7c5768b6386160bfc1178b5516392bb656f830b06120bfc1868af515be2e3421c8b6906160bfc1178b6315d92da6017853d27952d8e17082dd008207d25aac2e105ba00f413581ee96a746f48b04b4b82b24b0a5a4c43924fe46f482f4b3b849209f259bc24917192be617082e326452b7e01b8ade95c3440c5f24adf95be4fd45a14adf97de3c1403182dd05c62b7c08780d302ae2e3459d8b1d005e2e84139934695bf2fbc5708ade95db43645af4ae19e0a0b8416e826903ee14f458e910716bd2b7e5f78f0520ee2c745af8adf174249dc3928ecd1da22f2256fc2731719288e3c581a291e70b7c16e83e704b60e52379c10f15d90c7e5f780450de60c2c17f8b53063e097c11746f3808a1bca3c1c2df05ba098c86b46f381ba0c7c03a8b9e863f0b8416e854d03e90a76285923c81cf24742d0892480c711bc0318299053a039c0d1831f177e1bcc0228f928de70a7418f80e700c60a6423781a3177e4e9457c8b79166e011c02f8bcf086e43745aa8b62863f039c9fa8063166e095c14c829d08de039c0d182dd05c60c7c3e38727011a41547d7808b025e2b7c57380250942036a18fc0630ba211dc073831f00be3e4c022926a863f2f2403185d11736039e5a1806304e6039a0d0c7c70f8a1c9c7668edc833b05b458040e7853a039c031819d04960924592419d80c60a7493780e700c60a6414e830b06120a34466826f069e0b7447288ef033a068435b8a2311da1be437988f111e6186418f934f0f0620ec3294a238a322b820d0c19d15c21dec393806305320c2c184828d05fe0ff447481a114452b863bc8ecd0ef61c9c0738b071dba2cba0d0c0e700c60f4c0d0808d1655288e14e806315c20f4c5bc8a23165d2b8614e806318022d34511d19508f1067603182b3053a039c0318b7317de2c745a1856510524654002800108f20674762489184ea2d2a429c27311dd0a765b9829d26b6288a14ec0630ba60a745fd43998266430214ecb7315c21464031856f16922da42e98687073216fc42982690539214e34385bf071616521ccc34f05be0b741cc88a71126224444e86250cc61bf433f88a5109e20f44294ae1966e05245b94a23966e2d245118ae100c52e767e881a895c30a64046812f04d22b825cdc42116ce11da5b4ca2316e6039c5b487c70e4e4cbc58e4b6996922dcc28c847500c60a641858309051a288c0738b1d265e1cac3ba8b6703122ee493593b716be11849ea8be496cf11bc185830905fe0c34a8c8bc9177210dc9d28af4969709cc5a54b4980c62dcc5d083cb174d2cee12482471615288e5118b3781ce2c72511c24900c50626022826916a5039e51188670312018c90480e716ce2da459790b11d9a3c143e28b790ba24f3a073cf0500c60a640c48a232412) (ReplayFast.packedGroup 6 0x6f41f9847f02ba42547c085ff01e2083c76c806103d20adc143859101be0d54291951681bf53fc20e8b77258e037a20ec06f125907a60e782cd03d2008a030c47f0d5e0a1c16681e900c1083e16e832d068a07cc2fe863b05e618dc318815d0c7a27740d883dd065606f41f9847f0c0203c400b80570416083c7f6825f00c210724eec15d212a3e044ecc11f177e1e2c0c789dc8a47373472994d91d6905760da811f04523b647f6825d02b907ce19682f5022607ca030d09505ba192449781bd050a0184166824503d63e044ec8ce10286148a20ec6910b7a27cc030832b17fa2e940a1835480c3088403082cd1e6607ac20e49f3a12a0b744968a4b13e606f419582cd050a07ac7c089d893e72ff45fc8bdb227a2fca4ecc06f13e631aa496cd0f1a2254144ec44fb927624b427d88b696ef305421c8d0093bb29144ebce411bd654646ae43778c8e192438041f3865a0bd408a81f306ed27564eb8361139a26a44ea897e93af25ec4c789a313ab07f44b749c3941e284c3608a1686ab0d544e186d30d7627f24e1ca130db227ea291c9d513ba13844eb43779ef642541bb43df828604dc6f14377865a3cf41fc83b7068a3dec1e280f129f60ddc29183df0682378c6708fe118c1148e4e589cd0d8227421f7ccc72a26378a1efc5090a365084a7443779c1e32446898fe10a12146423f8ea083e73dec196863d078a0b741ef81f3045206f41bb8ba483e70f7c19682f51ef618f41e281f3174a04541bbcb770c8e0c5c32680f115ea135c284852317ce0ddc7f08bf322162c820f9c32d05ea045419682f501923dec4e180cf05ba0fbc030863d03e607ac7c092a9112e3cce9fc8f33207239620f9c1cf059a07cc10581dcaa330d040b68968aa2f39046759513868209344c949c39ef6270aa7fc1431c81270e84a8cbc932f27744e18361132d10b6283896d1c99083e107855b085a135a497c649076e0caa10cc327125e0862106c3b30c96083419554fb87ba32f2a7cc5fd29eb044c17a5003865a047c064845308be400aa79cf7f023d53a64e389cd0d862742a73ca0313920d844ce49f393e6536e0378d5c9e674fe463549f3804e536a4f5c4e709ca249a4b7cf4f0c323ccc328469f864e1a7a4b6c96d12de27ac27d89fc92df13e427b89f292db25bc4b684f512f10a1602e828501511e5e1ba879701195396a71889d09c22262a71c8a71256138c49c54e1a9c2387c2e18e16a9c317442e28e668fab039419387d4a9b319f40a8849513cd4de60679378a99b19947af827523ed457e218915ea5231ca438f87251d9a4a42a64c141073d531e08c844f01011dc63b88fc2a077016408c903aa983142c92f4cc5a49a331291fc11900b2112491f523382da213491947ff8ffe1faa7a5c1730a321ccc3e387ef01463d2c98e41a7a7aa051c3f58767034d52fe0a3914ea97715cca5954b58ce63f12a58c73b26e9472e767911ea1ef00bc87b911e8b37166c95847df805610d402591f323961f1c3e287c90f4a1eb438f840f0ac201b424780e3064a1f7c25354af80de338287cc02b21f23eba7f0d1cf02923f82458d1952491027e0b69129013e004445854ab84ea004c8b653cb82e645ba910d177244213dc23a53bd9c824b1c670469f8b4a1b041d6865310aa1a7a92fc49524794686017925e9067080c14a471385b20b6c38944b1827a4f2a116c519234246c2112c11920d608b411284b1030e06049de82af106512c6835811928b2071481a83dd00f612c441954a188021e3aa4dc4512551524ea7f8812a8e316b4759485d904e2172a33c04920e5517e3bb87ea82f311dc0bc91e6873f00bc5cf939322264094393839f28bd518e8bb91bd23e5517e3e391f2a46f061ca1a501f804e407c91b545b825e4e42a1ec13328792dbe289802f16dd50f64269270a81b420ca06537b80a250f250ec44d143a4e3a763d0f31d8e49e285bc14f1ed9221644292ca94c3012c8e5439f873e1c9252fc495270d287e040807d00ae043250ec0390832126429581190102432c316937a87830f0485b4a1b8dc63cea29bc53714be287427d8a668a6f14dc50d84f5143d14de27b84f914c1111602c84450072424403e84b90a6e53eaa1ed365237a447aa1cd11f237a4f2297ec16f25f9438e29690e29c27093470940af832602baa12c5cd29f120462e88810a8471744a1154078ba250929fcd49327f1382601494068c5314647044365866a0d9205ec629017906662f2819881df01540775359864e4d625b6c06316d92f7618f8bdca0e7092c83951dfa3be215a3edcecd0f5a1f6aa16c4491e9146fe02491bf2501507e139817b20e245a4399800d0149506e766878d001a447a97ec66b0a2644ae09880f72255438e1f890e2a09305040b690490e4a4bf48e64e1384a20924709541980024b72a05c3f329610f8e21983e2a80300bc21991a2a7ff3c1451153f59fc64c729f6c16d12dd4f960aa9094a7bf110c06e53d9804e547a8e5c437239544b613585928087010c89650cb8072432a9e8c6730cfa394a9e5c031174541f600c907ca47712540a7923b20a93bbe0a78eef20a94f1e81a81c48037007c00d807ca76f0ecc1df81c490870aec1988f268f6f1edc4214bf1805e2fc4047509d805e427420953a582321144040852b08fe0af410193a5290e0a329d2c3b3077e)) (q (ReplayFast.packedGroup 6 0x16947be857710ba1752053c63d03d21a7405384e110b3273c11889a48f2f0d140c6820b019a193c02e892f06ca1bd4123879686db1b0c1b6479784160334327888c8edb438442d46f58c7a384437a8797134a26644d38993131e268c35c8e53299a2124270935f0ed91e5e3cb8e1090ab38441258e4e900f229c45486b911491f664dc89b50d8626b23eac29b11151bd6708853d065a18c417a888d0496393c2c886fb0cbf044c1fd4365819a193c105818d125e01741a2865f1c221bd431887d503ca0d943cb898f12f60a8c4d047d5939226bc118899c8deb384431e889f03ca1bd43cbc24919c11bd64d28999134e264c4c789a312f6188c35c94cd10724d7232fc0cd0c9e082c1a2832d29ce18ec17a811303ca082c066864f02ba0ed4497805d078a0b941fd865f0dfa1304283896d1a1238cc12983410f2d197e02e83fb0c7a0d1410580cd0c9e07a40ae83b507420634497869f0d6e1a7432f86f51426262c29189a48deb1adc4ea86f512ce269c4bd84f905461db67f4899a8deb0d8414d897e8d3b26a44db8361131d197e32f869d13520d844db469f8c3a188c509469d8cbe1a744e6836114251a763288523107225fc4c68f5f2681197e4d289a71346403c9a6464f836a4d5a31bc57b1ce1148e14d852287030c9c4ca40cd841605741da83a1031a24bc1a2863d019a18dc8f6910b0d221a4c35b86f70de21bd432f869d0d3e0e04327896b135627a44f289e3130240340fe832705461db442d469f93fa26b44ef89f913ee260c30e85a5292a4d7234ec03d23da077c048464f819a47b488586910dea1bc437b815d04160ed40c6892f0c9d0e064b489d1139a13e434e885b107a47f41c089c903ca25fa327d1ed007a02440ef88a50c3a223c45483df11461a7c44540cd8416017406683fb036a18f444c83fb036a06ec44e84e1114d17de36786bd142914de4fd897709f2285a27dca1312ee262c4f887d513cd029e4e380a713f5033616e815d06263e540668fbe897f292c6878cd904aa3382216c24719b51076287850b1bad0fe624a8d2687df06eca3643df913a222427c88a886f327e44e389fd06db194442a93408417082c0dd83de86ab171413a8a3c83a3074430a420b84160f7a15dc51311610ade28588b0841718f40898f3703e704bc4f594e283bb050c72541d9828638420c7c4fb031e22fc27a88b4839f050c72640838106394a0c7c4f709f224c20aec32d00ba05720c6c05d065a0ecc0aec3f529f20caa085c96d17cd033e0d8818c81930ecc105832a816f06c40c740a786c2266a03bc6b913f9018673a80b11a25017e4e186cd0d72284202ec077022601741da8ab9031d017602f8061097e134402e83b3056e01dc06480cf13ba425405b832d014e24bc0ae842c814f0ecc18b91f880bb18f414c80b713ba01741a280610862425403b811300be029c25f84d126f207640e7810b125e10b44b68507049a3422053c2bb05820794054905307de0774a8b405f80ee045408980cf13ba425405b806108620d1431e801f014e0b040f2822120a60fbca8b900300be063c0eed4af00de07ca053c05d0c9e277405b82990c7a029c29b8fec814f01dc08a811300c212fc268805d0c9e033c4ee9095016e0b940f581dd07660afc10583f92a7e24bc380866f06aa029c0c74355a8b210b44b68af31632009c1bc40af9d0602bc75541dd8c7a02dc4ee805d0c9e0a6420e410b92f626641aa898e80bb01dc4ee80b700c20d1431e84d1097e044c26a89f913de27944e6805d125e285427a810b0bee189c3118a01142607ac0f289a3131207741fc832b0d6e1bd43259341141a282442d85a103fe201c2a941dd939a0ecc11889b48217277405b806109aa134425f805d125e0d144e6810b076a0d04216410b816e0d144ee806109aa273402e892f142a199426889f9097e27bc27a82d70c7a27942418645022603241fc832b0d6e192c9a08a0910b2216c41687d90a6645142708a0112ea284c0f581dd03ca063c05386f50599017605b834513ba018426a89cd0c7a279425f89ef09a227e4089830f039e0fe49bc86b700ba063c4ba914509ee1f7442f9341142a1b942708a1280ef277484a80b700c20a641a2863d065a0b7417a8f370bfa180c30b85ff0c620db403b84d1023e0f741f9810b037a07ec496896f13ae284c27089f893af4a1c4bf898b12f6260c1b086cf1ca525be4ef89e51302279c367896e80ef0cb417a863100c2277405b83450c7a046403b878b0862063c4eb892d295e01bc0f983ee93bb06d4066c0cd02c127666638d011a124dec67b49978f1632840588d5c925b0a6429bc2b708390bce0a18ce0816f04bc84a83df0226083a030c32d016e0bd40898061057e02dc7bd9095058e0a64179452383fa4a1a179c63d05e632f420ec88b1132223c452835583fa3d3c193861d25090bce37d8f22850b2dec62041f3aa3232820aec92f06561934a2c8be71642093429b40b780c218dc31d82f3058a0d1431e832d02ba3e0484a820f016e265c0f99516816f3e0405b420f8286367c0a78ce083e7539c20581e9933227141b089e6816f2914720406183e618ec1a2863d065a0bcc7c0815d212a01840dd89d880c307cc1798603016e018206fc14f1b51018616e832d0c7a0d140f985fd0c6e18c431d82f313ba06c41ee832b050a) (q (ReplayFast.packedGroup 6 0x293406781231431033e28280ce87534d4c41c438183ca01ca0bbc177051f04dc09e805d03760bc46c4417780ba0d3c1c386b707d20f6c37f838906fa0e1405384c70dda14dc1c08a0d13422844507866302ee20e42a74177875218fc16b8f5f04624d0434d89b309e61664067828f12e607ec1018177130e0c9c3c4438180ba0d3c1c4837d070e0e1405384c70d6e1bfc37685370702268c4d289a70c32198c1d4861b10723d7c34d8f7d0b42263c106899e8c3719444d14381870201741a7838906fa0e1c1c280a7098e1adc37f86ed0a6e135450989e7142e1a7c80985d58cca0ea47af82310d3626dc2d0820d1415135633185790cfe1a7c30c89e4870301741a7838906fa0e1c1c280a7098e1adc37f86ed0a6e213c428883d104e135430d838126b208c44da820d0ba90e0602e86b7098e029c1c3838914260e044f345d585524d642bc8a09142a16842ea461b93464d644d244d590923d7c16e832d00ba0d3c1c4837d070e0e1405384c70d6e0f6c37f86ed0a6e186c26a89a712f60ea48f78ec10b42267a30dc98b142e3b041d486650d36168450544d590923d7c02e834f07120df41c38385014e131c35b86ff0dda14dc30d898d09aa0ea48f7820d0b42261230dc8491ebe0b74196805d069e0e241be8387070a029c26386b707b61bfc37685371d82186c5048a15075216848f7461b909e20f42a7c6190ca114de4c989cb139e27444e289cd0af2198434f874b0cfd1356118897c814f134c02e80a701a2193a066c3b70d61029e03984d500ba0cb405380cd023d13460189051092a541a1efc66d0a9d03360f681e50c8e0b7450f83db1e45029e37b805c80ef04f4655407380ee133403b80d1091a029c02e8385070e0df41c4832d01e20244039811f098e06c41f582e5019a0f7c485812311790f7e27288b702462412066c89f111a229c452889d0af61b3c6e880cd1a2d01ce02e838500ee034426581b5212601ca048c03d0121063609b93ec818b22c46ae407780ee0bc402e407780ba0e1c1c28389113213441968537023e01741c38385098253cc06283df0712193c37a829900ee186c0c688a680ef15ec2bc86730eda01dc56484e713fd1db61ed8ccd1972051c44f46f5865a017426883df018a14dc08f94f30c9e1bd42bd85790ce61db41ed885987ae38f23b6c05d070e0e141968537023e1304a7983df09a221646688ca900ee125456446f5870e0e1426083890dfa334465d8ca9092a051c4f345378a6e0172062c05d018a14de0dd864e818b0f7c26880a700ba0e141c3837d07120cb407882e5023e53cc37a84c1199233b465a876d006212540a389e1018a14dc3a085090fca51e23b6ccc919da32d424a8147133118de1258cd8819b00b406643df80ba0cb43b681bb07be01741c48387070a22643b681bb09a2029c969885d022a22d4453889f148a18da45ac149029e361412b8d8a9133238444684e711ad217602e8859870a1bf23cbc3b5076605723b6c64f00b914de4f389c513ca14dc99f934523f91bf611481b48def0fac79146f58c8e01741c282dd036a3c8c1ed943489a301741c3838909a207ca34ec46108a5197e0d18e1c8c9f0e1c31ec38903e5186e495893f0816248a2fbca3b081628e22d2cbcb19d515de0a28da880e700dc03981d4898300cc04c43ef82de4852105c17b242906d601b8fed00f9063e323864d031e2fac10581b487bf0bc408f43a18292361a0d3c50f034d0de609b8141198d07ce0f994e486db050409e8cb88417082c1b28123113a1b3c453436592161b3c482420b916e1b3c45e41b5914a242409188ba831b32fc0a38caa819b053c38691050189029e02e8389070a165a03bc1bb0dfe0ff202ec32d00ba01dc18783f5014e044c79b40a7868a03340c6890b09ce029a0c6c0cd014e139c196805d00ee0c3c1fa81b1117a048c05340cd8c7a24ac196805d00ee0c3c1fa81bb0c7a249c27280a7865a017403b830f07ea06d431e8899065a017403b830f07ea06d40dd80a709c22272053c0a700ba01dc1a2832d061e0fd40d883f7036a06ec31e88a70dca22740f483ee814f0cb402e8077061e0fd431894f480ef017403b8f37031a029c066864f041618f40f4c8990c3a22920c6c6f10cbd057602980a8814f017403b818d014e0334327820b02ba0ed44978345113a0f7c1d08892831b06ec37b83fa814f082c066864f114901de066864f041605741da892f068a18f405381eb031a07a403b89c912e228144f08a0113ea13e434f836c80ef07a40c680cd0c9e082c0ae83b5125e0d1431e84c106f253a41b285f700ee27e229bc9df0d9e27921bcc63d0416033432781e906f2130630d862713c90de631e8345125e05741da820b019a193c0c681e906f20fbe44983df114a0e861b688a886f3277c31383df06f10d9650b853713f60db450941e9831a029c0f580cd0c9e082c0ae83b5125e18f426a84c11f02141c4b68a451cd5063605380cd0c9e082c0ae818d125e01741a281bb07de0fec35b86fd111e18f41d081eb03d20d9450289e113fe28047be869f201d0d9645183a103d607a44548f7d10b620f491a41e9939e285c4db8a03141e284c33285a50eda1a6a053c0cd0c9e082c0c6892f00ba0d141b2853d0dea1a743cb80a703760fbc1fd85910d6e21640f4857b1c26336a0f4c9a71342) (ReplayFast.packedGroup 6 0xed42af85bf234d0ed60c783a78bce2fba1c2c18f0bce2fbc1c08b2917710e0677b818e86fb063c2f48bd686db063c1b2c47106a90cb6022832d05864fca1aacef716390a3e03a8bf6831f0a3c22f818e8643009c1aa808a831f063c5c6420d9d863b820c7c18f051e01d42df830b06120bfc186832106ca178c5fb8b4315ea2fbc13b905f00921ccc39c87271eca1dfc1598faf163a083401e853d2a721614836826706ae2e821b2c32100ea0a3c1b6847d06160c2414a85bf0c0a0bfc1868bf716862bd479e8bfb06ca01242b588ed11e21b0c984436d96860c8403a8bf70bda03745b1827d17710c860c7830b061201d414a82ff006e0c9ca9c858906da2fdc5a19437174209dc19082eb298e0fd2190c2df05ba23941a888e685d7183c30282df05ba29ac538835d0d2629ea10ec2df05ba0e04190821d14de29d45428a8106a2187c1be421d86420b7c16e82eb14fe29cc53681ff06ae189410e42eb85be0b7436882eb1ca60d5c5344381944a28a41758a2a86fb07fc10e436d831e0c9c01b95390b1214f42df826716862fbc1b68b1c831f0a3c03a85bf042611640c7436591222e5c1408b30831f2e345fb8b43031e2f221aad009294d0cae76691d31dd10c9e01b83d085c714cc40287fd0a810b5e16e82e30f050a3e03a8bd7063e15bc2f7418f80a2039613b932080eb0b5c5f780751dee039203ac07501ca0c2c17f822f031d067676f8f6725b9063e307860505c20b7c16e803d03de099c5d086930cfa3eca03ac075065601d407285bf064e06745eb8bdd00c622b48678b810aca19f40c7419d90ce2f2203ac0e50b7e067422e8075036315bc15f4075806601d4139828f2642011c7c94075a636026c14c830b06120bfc77d828d00ea078ca63806316da0fd40d88ff71c9501d68c68efd00ea0cb20cec46b168503962358b4301ca067458e8bd704e60c7c0fac565219200140008ee7047906765c68b1d01ca11ac2388bd681cb17845c683550bba17642f0846b0b7e2fbc07281f5042606741be827305621dec3bc87271d9a0d920fac5bf08d617842ec85dd06aa03945f782e105ba00dc0fa853d070206765958b01160e06744e0438186da0df65a68f9b165d0396072821306f903965f780e5163a2d0c5af811f805a4322072c60f0c0a0c2417f82dd05c600d408780d3025e055c34583f7023e0e0459580e516150e0613992f686fb00dc50e943686ab17742ec832b06aa2fba1b6cedf101a205c766872f06cb50649574355a7762c747c3872d102a159483a8bfa865b01141e8432b8bc22e32193c56f0bb60c7c5c142d78ade176415fc31f17ad0a3e1099436846f08a4a63421982b24182106c03d07a107ee138882e83e7009c8d141b184e62cfa0c7c40323a905de47f83511215047e5a68b3301cb0f3492240d18e7e4922053c04901164f6494890e480c324dc49c86b91275017e2f3859480bb01741c38061065a01cc08f80d100be18f2039c05d219e017402f80730972193a039c0730226079402e83eb0362017c0538385070e0df41c48177114e2294449888b1136222444686190c7e0c9c16b80e5074e19542918839111e1e2410681ff114105de0bb890906ca0db20bbc123116e139445e4061823201741c3838900be018426581f280c301cc03081ed03ca01f2085c41d1bb102de12583548123092c1288cd080c30cb402e82f100c200541ed805f070e0b7402b8053205624bc05b864d28b22efc085406180ba0e141c384c0802b01741c38385012200541788bbe802b0cb402e82f100e607b41c0805f014e0e141c3837d07120b7403084b9099607ec03e80b700ae0164497850712da00541eb818f143d005604883fd076605dc71e8e2319ae365c6a38dd929d21f640168237002905de44787d51119018602e8385070e1304196805d00e607b41c0805f014e0e1c16e817707660afc1fe82190862113c03088a5113a1b64451421989ae193450f417780ba0e04032805f014e0e141c3838902ed07ee3c5879707f905de447888b114e07a4452889d111a0a6c0fe86cf0431017e03981e5051e017a067cf33118d017e02f805d070e029c452405f814e01741c3832d037605dc19582bf076a131c1be8389069e153c02f898b12fe261c366874b09a9017e02e8389070e029c0dd84c70a9e0cb40bb832b057e0ed41be81fb139e283c067805f142e4d742ea8838819f06ec1d983fd097a033c78b84f309f507ee193805d07120e1c05381bb098e153c196817707660ff414c82bf041a0e141be834f09ce24bc25e80cf1e2e07ec27985050d9a278c4f68f4712e51416193829926ba21043b7821a89cf0c9c2a7805f26ba14dc420883b0ede207c26a8a0703fe086a195c3b500ba0e1c273897d00ba0e241c389b706fa26a433180a7136a18640dd8177069e0cb4282883b103e0cac14c83fd076e26e412586b90cfd0cae02e8387014e26d41c489b70c321414420876f064e05dc10d8389070e26dc0fd81ff125e26c44dc864b0d72216419544e7876a01741c3837d09cd153e34f861913cd139e1188892876b01741c28387076a223215fc3b3057e0ff21dac05d070a0e2447084e7076914161938654876b05dc0dd84c7014e01741c2837d065a296c526850514ba1ae40918a19026e050409e83b5199a363c7a683fc8a0b131c02e837d070a)))) (q (q (ReplayFast.packedGroup 6 0xc461ae8367154a2a7c5508a71153a16b427a8eae847f50d404040ed8a56114423f807502320204157823f0c0603b401b94352076061c25a423f82d214ac228847f0b7e04649d2845f062217742f1852f062612dc37786fb0dce071c097845b0c2612fc19791851c2608fc215802f0aa215947c8867d1c8d1546017808f0e4a3b348bb8d5325de35f2215c12f06930d242018630869338fc3ad8630847f08fc738432f806e40ea11fc02f0812393c0428119038e04bc25b80ed094a12d43068611069215441378e1311c62924047832f0e5a1c947a487110f5a011c2158e27047e3a42215c42b084e3acc2d685f6897f184c295845108fe0c442f185dd0a5e0c4c25b86fb08b612fc7278119038e04bc040907d0c32078c0ef826f007a4e3c06c8e7108023acca5e8dc88c334bec687442d848a4bec21644bf823214ac0e3812f08be186478384bf0c35186608c852b038e04bc0b4852b08a211fc2df845f02ca4bec22c907908af091431b856508ae395c6ab941f1c29115e20084570eb2186231bc4030c6e157c8418457101a1d642c0908f0cfa367a31bc4030f1e45a470882731aa918c63c791691c2209cc6a7461388b60464295831108a211fc18986fb038e04bc25b852f0bc617740b4845f02b2055c01b903b0832121c3098d0f0c373364650941f1a11184e42584df8c36137c017808f0c261c9230dc4df005e496c30cd08f1b65184e7648403211e49346e544df8f7e369c6c8941f1a41121e24386371a1d121e12882491c710c4e228852b01da046426f848725350c46076852b08a211fc03a811901020abc50e865d09be121c188923709690c4681e84a2820714ac187830906260c447e1860f2536180c24381028c1f13647b084dc8c0b0ec41dd8ff0855f193415740d18a2e034484045eda6864b521c0c68705e209a4971420384060e0224ec1c928a5074634286892172153424e81d10a6d17ae5678ad10da22aca2eac5110b434abc7b592488a9f176c2ca4339866e0ce426e45418e36035229bc2691db9148e339910e8a0b17447e844a9887212a485992fe89f702b424a90c30f461ea476486950eea487a273c437236108ce3d387c90f561c8c3d18ecd0465139624a84eb0fca1e9c852905089af3ee48eb84ec8133099404c44d58b8219cca4194b489a3113c112c5250449006e11486fd003602040f7863b1ef513062af8251050220a400280011dce45aa25ec48d26d912e612b8ee1101a205c766872f1dd2000495744ab8e4e3e12254c049005610e49b441cd88724ddc3d681cc89033f8c924447d9fba3f6c8284471909a1f821fac44b01b90f6e7f1847287af49fc75c938a87a301642248ed8877f0b9426843b58aca093c80043a784922b7c96443a5805e050490943959116228c1568894870b0cd479e436d89ea0e941b684aa87030efca1842f78c4a0d9c17340bd817a3c7c17b437d8e8e1d3478587b5095210ec240840909450406071810086db1f7442f432f8c620cba07fc0e301fd0d9679d859486ab19f4a65432d8b8e4e5a193c48d245d0c3606a80d905e2058a031c063057e2ee2170c43500dd0b7e21a92b085bb15ac3e142bf85c20afc5c682df0a562c0c03a847f0862117c16e42ff84ca164a16fc2df08be116417f8b7300562d0c88e8bc8861710c403742ff858a4eea175c55f0f850b8696382df96062c7216ec06f16390b1e2289524858b018c5c68be9045200dca1b42c38aca46e2147c48d24ed018e5c6828f00c6010c15ec0630de60d545f48b0504520c9c5ee824504b614f4725856502a619f47cc4175891a3dfa031c3550f1605d411b806316da2cfc5ac8133005a4734392884d17a6118488e8bc082eb00e43c5835500ea113423f841908b614242468175247a2d3c596927716b90a3e147845f05fe0c2c186830915ea01d410e845b16e62d0c0248be5223e1ccc3aa80430cd62d7a147cb8d06160c2417f830d051e2f5c57a8355004e0c7c0228af916ce459c2358bf68573142c84d428f97ae0d945c6421d8a56112c23f41b1a296457c39e418f8a7a331203ac18f036208741ca818f00ea2cdc58e421d8362063c03a824506160bfc117821c8363063c03a8245166e4bec58e418f9dee06c430285e90c1e179c03a824505be0b740c78b25043a0b1c1268b791c9d0876309860505c20b740f781f1008a15420d8c1b117ba063e03a8ef704a22c7203ac18f00ea0e9c15f8075843a0a3c0c7807508ca0ae42f4838117f62f2458e840304b62e84907924d10190ae65eb821d031e01d4232878b051e0974185830905fe0c3416140758ade063c10e878b051e01d415c85eb057a0df477b926b16522c346318ae6857b063c10e8efb0f160a3c185830905fe0c3415e846505872d9c57a8c6316390af65eb82b988be08760c782bd160a08741478281168508760c782c3058a0ae419682bd00ea3eac2f485e700ca096c302860f0d1a0bfc79e8ba1043a0baa196c36d17ad0af60c7828f06da0af459f8381162a2bbc013832d00ea0c2c184829705022332196c25f299e2f7215ec381051e063c03a860f0c0a0c2417f82df05ba179c2f486af1e7a0e1402283b5163a0cb456e8aff057a0ae4162825b15c61a3433a828114f629bc1a88a74857b0a3c0c79539057a0b1c1408a3514821b1451f432d831e0e14196853d051e) (ReplayFast.packedGroup 6 0x2c7414180eb1ff611ac6808fb703ca078c1118d110a164b7c06b8f890b9604bc7e191e10be6135c3e342838f16336408a853d198e117c68093a300060a0c8d88cf70f8e4e643aa81e528ad0a0e29e93a30006143c90587c70f9e1d543b3945705e250bc67040cd9a12045465082f501d611440668cc719ee014404081e50505033622880cc85eb328468481150a9a0bd4680854d19d6142c81e8cf702f6518a17ac33900b2112489141e78a9a079c230845b0b49079e2a681e701d640f42d241e79a1215342188115198e079c0f282f519420a0c023912285eb117c17a42838a1e010488f87331f721d5409b8fbd2265079e218930c819b01647a440258a06079c34380cd0082153429e80251b521e1c94140258a0603340208037007a00942a6866f0a7a12dca4b8c6b09be398c5dd8bb708621c3422e8e7306120a0c6ae450383ce1a1c020803d0a9a19bc29e8cb319d6338424a815109b9079e0668431008200f4012854d0cde079c6598ceb1a2612542818d09096f116c25b41e783ce03342188041006e00942a6858d0b0e14f46358c390822053c24a87a90eea43d20f3c0cd006e153429e81e7250639d4184854d17762edc0668431004a19bc6ae80890e560a0c3ba8e731f8a15462338e6a83cf0334218804103ce00f4012854d0b0e14f45df814f1b521e1c20894c30f5643ac6cc45038a1a4ab227acdc30a1a36ea25bc54d006e1a74066c4f50a12010401b803d004a15342c685870cde14f42a880cd0aae137c6358503187103362a880cd008200dc01e80250a9a14f425b455189ea1424020803d004a1534337853d0aae154428485570a12426c2958bbe8aaf32cc675849525564142281c14f09c913d6020803d0a9a161c29e84f50a0515466de8e63029e125426e45038a0611fc680450388fe140a29dcd010a0736f48838e6289eb03340208037007a00942a6853d0a0612de25b846709ea14ec6598ceb1a22125421c80e7240914ee27a846f0a7636a4739870d0e4e118472c8f3321ae11a46ae453b88722d42281c66f09ea137e26f8cb319d6342424a90510a164aaa26fc5031cd6137c6d445038872441c20893b11b8913d660a8c6b220e30e226fc14f0571137690c9050897f143484d44b78a8a155a259c14d1b51125e8898cf6885f387c1398d608783444c72c4353a9b63522184c45f262d0a4e46e88c1054623320f6c3cd14a90336066843103da00dc2a6858d0a7a0c24149846308ba114a149c041007a3cec85a86870dca05941a98e4105263382184c45b0d390a4e3438041007a083c88940cd83da01040f3803d0a9a16342c3853d05260c2434386e5019a0f0485a82cb02ca0d4c7208ce11b3e3844124950a819b117414981ed006e15342c68587019a118c79943098526199c32481ed006e15142a6858d0b0e1ac418492d909660332149c4670cce19240f6803703ce005c2a2854d0b1a12dc24b829306120edc96c842f097d12de3718f1906020a4a24bc6a90dca1a1c2818041007a15342c3853d092e531425b44bf918e235447c89211e5e243225bc1ed008200f42c6816506a5125e7208ce1220e367a066c041007a033450d8f3b216a1adc34386e5096d033606686b70d0e1a9c3718496896f059410789db06a63cac4df4497868e23e4481892111aa0d6479540cd8cce125c78d80cd06023c6447c89031242243446a891f06b22da2259c017085e0d94231845d1e6510be218830f0d56116c2ac8f33096610ba24bd1e508ce1aba243d21b1dfa123429e948309dd03962e2825701ca09dc0008ef48907472c7c544579f72145c33984e8866f10043e14203866e080a216c3c50b7e0ab4462442b84ce4e42194c3291e72187432a40ff890603fc3e98496870f0e1c79843df8de20e12160c33105820fda1bec62d0b210db6931808c869304f46c940bb863a187c05d43398b4a2762189c54d0b25017e12f805e86232ac45628357154d0bd623285a4847f14647a587b90b3e16740fac0a302074cdc2804101975211e2076c25704e607d2075c1190a561144157808101d63be423f8075020640ac89140eb81da08fc080845102320204295833908fe1374307852f01d6116c37d81c7025e11642ee855d0bc61bbc26c862f1ec605a403a9503055e117c01b94350c0a19b4188853b0c2a126c17a8159090e137c30d42f5825e11fc2df82f508ae07da188c4510a56046423f8075010203b426e860f0a5e03ac15794350c0a08fc08086fb038e04bc2f186ef09b2123422c816908be14f40f281e325f60e5c1888a4919c22fc41a44311849e215211fc451023214ac040847f0c1e13743778f630672136403a82af271e432c24c902b0c0a0f7a080c4510232020429580ed08fe1374307852f01d611642ee855d0bc61bec37780752a060abc1888e4f020208fc29d860503c607945248e13085903ae01b80ea862314ac228847f02320204076860f0bc6137437d81c702b2055c687852f02d2121c42541018a56114423f8119010203b422c860f0bba15742f184dd0df61bbc26c862f1ec60ce403a82af274a064c23780651c9e08fc30281870cda185424d82f5062223fc189835106362aac5568aa912ba040421180e306f90c4e53d8ac128e22aea188c31106260d5c54a8a9928e229aa189ca8b15122a1c546895b15222a3c21180e306d9)) (q (ReplayFast.packedGroup 6 0x8542018cc7004e0b0a10ac797042a1ed42df91ad1c151ed63cb82150f6a1e2410a8df5203a1f2438f87c51d9a1a94321843708de331c5b88e0d004e468c5bd920d1a711ed688b8e0a8f43142c85b47979bd61e2410a8df5086e11bc3cb8b7b00de331a3cbc4371c1a331c235806e8f133bdc10a4783a2c21e0692c87328a7f10dc9d49205279e1a948d585330c4e1f240ff871f0ed60c9433242159bb637d410a83d7080640743e391711c150f5e2e88e0a84f31e849d442159bb63c1410a8279004e00a49508ca684f337d421b8cc70a9a42e412491a31f5e42b424685bf0e562efc2c78775215508566ed8df50ade3c140258437198e37ac5ba8b71278a092487c82790e4a43947ac86270f5a08541eb4241805610dc9e791ab2752481435287c50f92189c24a85330f5a1c7c29f85610cca200407183250481032e21b93cf2752481435287c50f92189c29987ad0e3e14fc2b086650ff6038c065477982a6406a385cb7b1be90a163c5828518950b6e2b5827528890b6616c82db0e15027e028809e8edf05ec0a091188edb1234969475f8d7e1b144a546938d26388421c8c508e9b0144894800322391d2e8de93ca8e8f051428993be8e7b4084845435b920e228c1ad88fc8e370c6c9d04717982a053c61c46ffa17e250237ec1331eed0bde1b382f681b7036c26580d2896f052425b46fba57237aa11fc173047d1bde2859462885347cc8d484288deb3a2c7058d7b1d524dec74e46f39aa6056c69346f1a6ee1bbe10887c48cff31245d68c2a8c4b0144839432981c60ca217bc62505ee1c5c33f46ed84ee00bc88046e58ad64372367ce4b0866391a357c6af086a10cc64146af98f210e473e46ab8c8e2d6a1fcc1a307f11aa60d18ce681973c2c06546a18d4238b44088e9c8d43508c34fd4071c711a76a218c8c8d2710d4349469b83463532349c43318a51a3601791428c93191c32487028d17068c732466d84ea0a046a24305860a4a7a332c02b2515198e131933a8cab100c16e401580e60052327c78b18c11936017841087bf18ac1ef464b889a461213cc43504f10bee21982fa8c7f04cc7d6463d804e40ca31bc13d174518c601592928c5f17247fe461f806244fa30ec13f25dd02fe01480be8c37064c7f246198ad23a7a309c403230d18460a593f68c1f2fa482046058cee19cc72746038c563c922fbc09125e638722ecc3891de10a361d9828c80ef050403b442f885e0a0413a8d408b5b0c7c5d945a3827243022acc14121810c6e1818efe85ef0c6c17b45579c2a140e1248ce489f739cc1408d5c89bf043482344b782e6446224dc57326dd11f6124802f04e64402239c7330eaa1dcc092439fa8f244840cd908e86873b343d685a28673014487b42f5815a014489441018a320402141c433073d04ee09d828285cf3bb42774283806213ea0bec2810145035609e8cae80bf05f4684854d19d6100429e805f196641443d180d521d2344424a87a90eea0b9c3d387c904d20a0a173c66f0d0e13a42868d12850716542df85d925aa34020bec4f301aa0d3c2a68ceb00be32cc0188401163e2c6c29e80ad05061254828847d20fe04f43d187a90686137476486950182030c992831d0c4a0b9c3c0875f0f1205f402781cb0e150a0e141816d08d23282141c53d0a9a017c659907f19d5035602f8cb30a9a33ac29e8ce1068211f2066c04105e209a40ab884680bf1534675853d019a3054015805f198e03541418d0108221e9c88a428388b233dc02f8cc7019a30542a68ceb0a7a117c650816d2315041e0a581f881ab0334141405f8a9a33ac0668c15005614f402f85bf01aa344c2f18d0116ee4ea206ac0cd182a044c02f85bf020e1534675802b0a7a0bd4246828308221e8c3d48ec90eea0352141cc150a9a0a0c67542f5982a00ac20987a90eea0bd2184ccd920be3442083c54d19d600ac200853d05e2055c06b848d08261e9c3e487bb0ad63444231845d19ee4074680405f8a9a33ac5908113019a30540158b1d0a7a017c6898309020e104466c87a30f523b243ba80d5091a126c96c82f50d0a534217acce10cee0bcc27740d580820bd406a80d701560bc49758ce085eb04bc0ab8ce10cee07e42768d090a2e0bd2184cc1505072ddc21a845919ed041e2a68ceb00be344c0668c15005614f420887a31d9a041c684845b1a02145c2e98194820f079c680845908be33dc650804b25b9017e089854d19d6033460a802b00822c8458e853d020e342402f92d90166126c06a812f03ce340422f8459194233dc21a884d1d75017e0838d090a9a33ac0668c150056100429e86810506336402f940b16ee1a8420888c91a210a0e2a68ceb005614f40f38d0108be11646508cf700a210d47ab92dc83cf00ac21c93b2820f0e042968b21163a12b496c86810d4619b438283e11da503365908b1d022a03342308cf703ce0a0c29280eb08d2340465083090a2e344c0838cd908ce344442b91bd24fd041e12f82290bca041a184c46919420144590854d19d62c742338d1128c62f3c0b48cd9278e4e12141c0cd03ce0a0c17ac45b1a010a0e2348ca1175a331a066c54d19d614f468481e7019a0a0c246840d0f4e1f2417a8cc708be4d9468042f58f16336468480eb08d63404688850b0b9611ca141c0cd0f1633640298d0903ce153467581151642) (q (ReplayFast.packedGroup 6 0x347c7dc867d02860fe427748599096100c31290cf03b21e3c70842178ba2085a26ec031092a481424a907b027a15cc2b884dc90ab3fb4850484b9e0a212c01890c3092a02b409e813b0f461ea47278ec90d2a1dd40ac82671fba030c96284ee9097139c6e447fb8e661ebc3e39027279d0b3602882cc8f2b04ec25883f307ce394a3bbc13b1c211dae2e894888d4b20ac9bb44e788420214783809e84f3307c0d18c4e842f11dc3e287ad0ac21a943e4871f0f8e1e94015938d2356038c10b827889034ed49bb43758cfa13a2116c1430eed05ae3b587cc81970a6c53b409f831e032c0b5806d045a0dd43c591171942027c68743758a3233641ba853d00be4aec687437599b214642278f7f094203742468bbf0902343a116c06d031e032c0b5846f0b4a08b45d68996845b33ac90587c51d9a336423590b1194101b60c780cb02d601b460a8437236901b6065816b0b32100c0c78ca1182a012c27387c70f921c7c95f8cb300da33ac45f91711a1d01b627387c90e3e1f143d687c70f4a1464036856f116905ae0c7816b013e3bdc11640c9803e015406481ee845b063c28c816b06ea08b421884371dfa14f43ca889125761bd47084795a576315a37ac26725f50dd61ba8433079711ac6ae437582d6063c116c403237505ae0c7816b1126063c0b58f0510aa39c20b5c18f08d605ac1168d7a82d711ac0c785190b3235ec6ae910b25e2482c036812f0de61f1c3e788c11f721e543b392271f6a3524123834110ce3f9c0b5867b079648041ba406da4161f2438f87c50f5a1f1c3d284330a32012c42c802b256e4e2c208806d09265132065c8bb0196063c04f8403281235f2065c8bb031e032c37a8d0f1a22328406e843110951bd645d80cb031e34446758ca116a6482a065c18f019608b47598d7b23be3bdc71c422da216153406e90b9025e10c4246822d0cde4572065c46f01963c1473884330de9032e0c780cb0ff639c442a8d7a8ff7063c3fd88c1244e23246ae91df1c35232621992f124161f343bf8bad244e442c3798d490b9650ea460c18f08de30a47998bac8ff739cc42a8d7c819713cc0c784370a32032c3fd48bf80be42b245dc18f0a3222ec2378d1116f622f645e8cd89177100c0c788bb2812063c45d8ef71c763f1c98d8e50916b11bc45a81a29177063c28c8ef711763c1471c88bda6fa26ea45dcf051d6522de01593a281f33c1473840cba3e61f2438f87c50f5a1f1c3d284330056032c95b8411092603e245ac29910b122b63c58cd8913b068c6bd40cb8056032a44dc43123051fa628987e882eb14f40ba48918aca093c44848998a3222c2449c519175a457c4a0914d2825224633e803f2436106c246853d202e32c2445d541229a4af2212c6430c8a1092291c48d0a45219e1e5944a90bf09d48b6485d8ada1ee242cc433009600ac530938b00da3c3c208485588662eb2428c0192321212e5a991b08ff746d46ae47e59d9a45823ecc3cb200914d6208840f0c4e123c29a476b8efe50ea07cc433009629849c5806d01f214cc0ff8eb90b961daa3cbc2f125ca128408a9288831f063c6fa4715a60e0aca142c24d0119063e14287e5031e1e5c425844f01ba331c1148e0b10a2159438a8aed0e661f1c76882710fb2119c701850b26de1f843bc8de304b6546a3ecce0f0b9a1f6238ace0b0b7e177c3fd87150f8e3d9478648518fca1e5c22780dd1c160a140c7884b198e1304706484b8f1634e23fdc5bf0bbe1f663ec8478881b173428b93be831f376c206818f0ff5074613481d10b2d1fee124905d0e4a3b343fd418f88d6063a10ac72d102a3b7a0c7cddb1096103412482150fca311c201844f1c1a213c0168d890942063c7c0484f9f4a4aba425c7e5042a311c22780dd1c1521263e292d48e7f53b439f832c908f113c06e4841806e4b9400f811500f1017618a805d25c1203e9039112900302d496c47e59bd610343f288011bb609241f1846b1a71200601784331c1a522c6ed47e5886602c43cb4609886602c2206c285198d0ed690c840c8477172c11d42cd9eba4352096c27302590a163cb82cd0c120a12166d31b10010a166fa8deb0f2e0a143f283b5101e100c8b887330f8e3b449e782710b7e08a412e82cc901f00cc8ac86f708ce38121dac7970fca0a146fa8033076a098404a43b5806645644078de11bda37bc2e183b4907b09c42df91e6901f10cc01991590806382c9fd94271bc91f966fa8ddb0fca203c14247e59bea376c3cb803327121f941424827a6de20321dad1611ece0ed211dc27723cd04b61a0817b21fe1ccc3aa8773047604b23c0c78110ad203e1eb8827101d20e609784e4905f1254275482ba1a21f12142c2851a71209e2198dea903f174412a867d090d20064008dda902f21343e2480fa4d242c2402c80f08e920061428df51a721f9613990b10e661d543b98de3048e0d043f246f782f61bda3fec56b04ea091c921875b001e41a23fdd0b11a711f96975823b801e08ea3ddc32d0cee145c4074129a11204a2142c2150f7611bc23582848fbb100ca1347bb88d61eea3ecc5171c1d1f4e28584ec8f771eec3da87970fa637d23eac75b284d1f4e77d8e0d0806091401f8cc50a7a20aa3ddc46f0f6a15bc0d18dea8f6b3c147054797842a311a3bbc56b06821ddc32a47898aca478a10acdf50f12) (ReplayFast.packedGroup 6 0x1084141843108663c842e58141006e027c210824921824dfc41e818e850723040d2809f0506190470d4283813e0a0c8128f5b0b961c9c6a487c726ee11a471948c98162027a320c24915c118264238641013e053c464809f0c1236a2464c8470c82027c0a781a5013e36a46cc84330def00bca454641834a166432088470f16027c01e895b0dee0a0c01680890e4a3b3427d8ed08def36a4141895a8c83211c0d2809f0c82232401680890e4e1f1c70d85cb0dee4b5479a8d5c9193190404f84031b22172c2b590c1109234842348da68c83027c21990250b9643646cc42ef8452043c0408431270a0bbc81a828b205a190416447978452096c3cb41a592d606941148421119224bea63818e919306943c588c9125e35ea4b4c78b12d125ae04f81a50f1623244b4cadb1ce1232642388c912d239cc304809e92d3027c21085fd12cf05240c748c99192027c4b3878b013e18246b04967850639ca4aec03d12b71e2c4cb84331ab9232646484210bfa063c497c74d013d232621085fd031e1e2c04f83331ab906960d288c18282027a415cecf259106960d288471c7220ac45fd0c1013d20ae41581a5108e3aca448c4a1022a035a415c1a5108e11ac6bd4787829e1e1a0e8c54d03a115c62b885928d4b163c2cb86418b7e09141b6453782ae14dc178810f28dd0f2e23e8e38834b19047388641084206940c783cb013e386c3528e750dee36a41c08e4102a6430237bc5a3013d1a96415881e8c830f2c1ccc09f086653220d2c3cb034a027c1cc8e1a87971084320818f079639cc04f84331c7622fc1248f708ae315c42cb43cb88de1a941e5809f086611ac37b83530ba643646bf8d270702354c12988c11ee11bde235809f08ee500481287c70f4a43640a982491c22347408789308c83027c32083331ce51a9644e8e708c830f2c0d2c333013f10840d28193013d14fe320864523d1085e06e84c3217106960d2853f086e085a307c5cd1a2514fe29f81a5834a00f44ad453f807a10840c786a5042e10c4a6a8c14842f100ca32860f119210cc01e853f16462c9c10b9377112114fe352825f0c1e232414c802b0a7e16fc01e805f0b25183e01e860f0dee224668584670349183e35281a50842063c01e85fd0dee119c60945fd84be176c30782290bfa181c8e094c30d1e165237bc8910dee232601e8421031e0694352892f086e2322497c891125e00f40d2895d08ce342a4aec95d112124be35281a5007a445c497895d80a24ddc3e28ecd21a923264ae9117161e23224aecced046e305a464d1170c1e303a274c50b09d11a9601e8891119233640d28437007a1a944adc4671a11232601e8cd91192189444848c992b6224401e81a5119233aa4adc03d182a343c02f8fcc927f1284788417582ea51d210bc4370806085c3e34891807a2244650493185e2055c92a80d700421234a208536912311ac0d2c891034a00f43c18ca08903017c7f6421780561e9442e85350f71069610b803d1a2200f421b856b0902069245ec56b282d085e01e81a5042e142c3c5803d117a34420c2c185293124be2338ce8925b30643c58ca492571ccc3d787c72441249e29691c49217046486549098d461a04a0548ff8b8e24d22b9c1490e4a1cac393936f0eea1f1ca598573263923c62338e5091cf123420c48e584c6488a46bc1490f0b19f43c248cd8b8e3aaa07ececd01f9166e201859a9193119c37b8d089183142c2338d78917f35f4234850b1d5521263c688488b371e343d6859a9177357c2348e6c874f1c9c3b983a6916b1464449c149277d224601e8d1090cf00b4a4648598b9a2d92425c1852339207e2e99396881b0504206476d886e009ca46449b82a607e222bc50b005a053c38692d72136126c39240d18a2e49243e380d108ae14f43b647fb8546433239cc7c70f921c9c38f8faf05523ea2273d3770a161f147b78ecd053e028210bc03d182903e62888e1880db1ce41399198807b085c273806d212a097401e8085084210c400d92ed013d01b603687fb042e10cc07c47fb810a108404f84e700da085c21884331c36189401e883c89cf085c40f806d810a1084273806d042e10c421b80dd191901b6042842100da139e3ac809e80db0214210806d1dee08642738217086210dc61c8c610ff6315a41ecf451ab9207e23784211e65205e7a28d268ff7054440f476ba1d2367232fd3771c6518ee32f8d4a8ae31a1c2f944dd8c9e308210bcef709ba085c0428421013e18ec2b884031c36086470894271c7115c61358e1b0ae21f1c23b85bf062518ee782863a8eb33bec22794c703c63bf231dc0ad080618ec3b582191c9e091c975822d0eb21cdc8588d7b08d63aca2b8cfb90ae11f7e28c818e8fb705649b0463b88061dac7384571a21642e42a6812f091a42ac8ae44dd89ce36642738f0508061dac6e443f9902e4dda1c3c2a324ad085e0428421042e027a119c0332712058404942179096100c26e884b0326139c20193fb070e085c12e82331a4e11ac6e542338056100c9fd86f704661f7c95b84110fb61fec3e287b90ae24f3a10bc40327f6085c6cc43879096100c01e84e708de0fe412e92ed212a21641c393ff284e347a1c3c22900a2428400f8fed03de18ec1c382d3107a0b2242cd42718610fe6425856f09ce11bc0d188591a3a17449e790cf0f8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ddc13c4325807a30a217dc7c727a60b4601e82d10f8e0c94615937705f50c9607184770b7e46b40d242d1813e08d6201812b8eaa1c9c0a087b9173e023411a80030255069601e81a50e4e1f1c23b82d1007a323407190b9091a153404f81a50e561dd401e92a11872053c16cd0ab0d490b462e88c56834b2304420809f02820692162c03d18710696071803d013e0234044802d034a092462c41a58a9a42b40d24241813e009c025843708061c9439487271d9a1eb416c871f0f8e3b442128fa908ee0a8c31e421ba58e323209fc03d1919038e09f80e3013e07360a08437013e4114811806b0ff644da09fc0e3007a0e6463540e3813e073409f8299028201ae04f8027009610dc82290230e4a1ca439387ad0e3e1f1c2b092b11f5201ac9bb81ff064a038c10d876910063c2c25385f90b36154a0e6c2d1027e027c963802f0532100c162804b039a47cc17787130f9d073604f81cd0666090421984e30a2e142c95a87a30f561eb42cd87230ac24ac4a53938d01c607fc41242c5813e050416242fb88d23222162c09f08063d6c392843327261c9c3e3878d26ee1eb42129113091e189c01e8f511fae0b146168467184d0b16235827988d2322a09fc09f0282027c13c8437208a1c9c3e384750a121c943d68561094a408c09f842123a24ddc28b818f058a10dc2cd42c59aba39ac73a884b1ce509e6168813f84f204fc04f843302a60b141248e1084f3027c2198609013e10cc2018f5b0e4a1e3401787ad084a1ca43d38f510ada14d209fc09f0282027c09f82790ade11bc17d876d10790bee01e809f08de10846278f330fc909e609f856f007a027c2378433005e523413c88c1039904fe460813e85df012c04f84330852190c17d42c59eb2138c7b8413f827e0b14178803d013e11bc21083550226055c06b848d07c610dc025904520461ca4397871f1f1a0bbc7d443e388de313c636838118e2174c28b8f3307b50d5604f8421031e43ec16842c5827e00f404f846f08420b140c782d1086e012c82290230e521c9c38f87c71f5211d4177c51708a639d47388e1b07d609a415482ad14a10b4601e8c6a858b00f404f846f0842146487d8c331e663db209fc09f084210cc9c9848d0666063c9b3813e839b10cc04f8f5b0e4a1c9c3e387290e3e444c0e69392834b0924617413f813e10cc86c8f5b0e4a1c9c3e387290e3e444c9c9803d039a30e201ec03d07c608a4210892f027e052404f413f87c60a641628229034a027c210813f05de0fa40c7810f270a02042188355011a0db439287270b7e173476687c71da245dc23a827102d21424168905b17fa40d21f4c03d027e0bbc22b809f034a0d5404687251d9a55041f485c30abe0234396881506da15fc218853d09424b4a1aac457034a15bc525809e85df04fc01e83e305320b1404f81a50f16108422b8b471aa60964259808d031e1cb4177881506aa35f2259c2590a32235a22bc13f007a1e5c1f1413f807a04fc11b83e287d3146446b88f11c9904fe210818f027e069404f82510dfd04fe01e809f034a0f8c3c58d27168e3e2c39687270e221f1c42c8d7f027e35f4128844f07d2146446b8d5287d3177c14c82c5045200dc12d83e92a1209c4143828b22d60724086932d24a104fe0d285c3263900f61f1809f034a08a42b7803d08ae13ec09784b3027e4ef2259c25b0c71115e04f81a5258e00f422b84fb0aee15cc25993bc8aef13ec04f81a5258e15da27dc45707c60a64162809f034a4b1c1148037007a108427d818f214215cc9de8259011a1c947668ed104e22ef481a82d10b7e535c1b6457387c60144114825b274e3e742df827129ae479a27dc457013e06941f192c70f16094404687251d9a3b44aa0855109f5115e4ae83e387c6425c22b43e3909e15cc1f18e1a909f15cc0d2856f08de20f670d8817834635222d0c2f102ae49522b9c8c1013e069412b8403233e023222bc457013e053c6cc809f034a115c2b980ed013e04e40d285d1006e168423b8431102d168604f8b9b034915ce22b809f0842259a22bc83d0ae6366404f81a508ae38cc23384c11c7515ce2108573031e20f42d08e931a9115ce41e81a5013e146442087270ae61f1c23c8e3308ce501a420cfa3013d20f645f883c82eb095c046872b0eea1cb440a8175243920f60d2809f04ae023439387c724921f942188037084220f4420809f005a0694a438457109e35e42338d7c9083095c04687270f8e1f7c924483d902e1f7a2d0c83d1c36069404f80ed0b4120f62d083e3834a027c12883e28aef10842bb818e8fcb174412b836c8b43069401b809f08421f9421982851c3636a46ae818f005a16842898f348fcb027c3048e1b10ce36a2304c56f08de00bc0d1948d06a50a162188433107906961418609034a08a401b803d089e128408a906b10a20c320d2c2830f160a140d2809f2482027c6e48d7b005a02243f287248933126420c4609813e0a144b4828385060a1404f8609108204bc0a9889105e2393a420c28512de38e2304c285034a027c2018e39248225aa142c285086203744b68229013e00f4210895b20d61d340c74285908e25b412f8609013e2324420814112da069404f803d12b6390486b872705092106114884092df069404f840312d525b6423828292d715ac12490ed01190a0e0d2809f08de) (ReplayFast.packedGroup 6 0x1cc9708eca90832acc53182a7145d0d661ac88410daa1b6c4a5484192261b3448a46dd805600c40178c068d973fd43658c010dba253241ece971ae236f46408ec71a0120962868e609007035409c94eb005e1dbc6dd465d9e4619740f847938f263a82154c8ed11b208c448240b18a2e0924058429f8a1a145c715429389660a7c149429b918a0a4c14d82a911dd0a7e14f88cb053623ba085c5190215182640186088d93243c49a86c91275200e36c89490d7a251a36cc6d90d8e253214fc2a9053e230a3f4c9371e5a23ea304c6091271006600c941c8edb1db43f486db0d9225323fdc7391c951fa64a286c512911b467258e111ca6174c1acc947128a1b44488435186b20d421aecaa3152e0d7455e47e78e0a1c243538fd48f5b054c66847ab8e46392a2f5c5eb0f562b5436d8ab68f571b5436986cd15691e5e36f86c715811e4e73a8439192108061008eb88ebf253c3af8ec512251e1e71e82471ca51dde01793e68c53248435c892488af18a475040f981f238f21b1ce4b1c9a394c22b8d5286b30d8c1ac927a86c723d41b189008edb244448986c1122d137e28c8a3686cf392c1abcd0109be398a0bbc8f702ee0d5c1b388f485e7050417944b399b2386c2598d488ed314f429d47639a0e370c8838e688e7353c40a88cae85b30b6468044f5a20e13d2058c0b119fd1c8e3918c6086df344c6488b7f1ce90dae39c836b15360d8c55b436b86de0dac5494739948e29941b38a528e4710e472047139e6651f463346ff8a323132352c0f700924e52321ce8325fa36ca31ec4951b31074e0e993768c6b18d451646398a3251221e1c3c323c90d4646788d106a2234a31bc7251ae2213474b463594621afc51944e7a4f2352207ec049004e12dc285843921b24a04273928d0f8a03f497f462780921dba304c9350d9a24da2fcc6311379177e02484b68b4705ec28591be895712ac915459b84263fea2bbc13702da143ca1785738ec61d843aa8b108adb3b347f74561801244622a9c0592859153e8c9922a8a6b05cc79444fb8fd23a0a192c495064a441a274c1470549138e82887e7105d137e75087511d2d132e6b88e9702f6528a1f1c14f07c512ce71984ad8282129e94e920288af174c22b4499a20636ba22bc511109a499a14ece831b66125414e44339e3a16f2214c50b1fc64b5214ec29d1b65109611480370192137a1f4c039089e126205ac3410169041602082f102ae041492943e38a1a48421eac119242d074e3e38fb909d102d6123814325ea074c3c94023a05602d401143b5886241aa1ccc14125490d0e219863686671ddc68e4325a75e13c217dc4951a4908d60288234859b0b34426800321750906089824085a3135c3b1412d848e04b2162c02d29b909e686992c8848309a42d080211db9038e0ac8e4a81631434683409f895a152204cc09901c6445c1204099813e026c01e842104f2026417d809904f2038c031809f00a200f473180b1005e10c43a68dfd044a1dbc74b4099858a09e404f803d0842398c680803b244e099478390a90a9e02647998dfd0a7a19bc097846705a104a60bd812885a300f44a087331f721e94a598411005631fa162c279013e026c01e8421058a0b4417dcf3305b301bc73142d1858a09e404f8051007a36f416885fd1bf90b4624184671d2d0b1613c85db007a10841628f331cc636f4680849504ca0bfc2ca91090a7a19bc09783b4858b00f49138d0084f3038c120c03d1c5908d60b6812881c73c1411a809f007a038c95085a31b7908d604f803d1e0a038c23e8e6280db01b496e41cd84d20bc48084185822624c209fc06b0c6a42e204fc46b08ba027a067c453019d038e01e8d00813f00f46b8406b84d20c4a01ec09f027e009c01e8241173d00f6201809f027e009c161803d013e01ac0a98421027e10dc8e8818f01c64a8413c403d830a0a6404f806b02a6053c0978421027e10dc8e8818f01c600f42378dc901ba42e48cd84c309960f520c2c09f00d6053c6cc806b013e04fc0a78185086e19046e5406b830a04fc21b809f0096408c035873924fe4ddca888d7c830b100c04f813f004e0b0c04f813f039a08d4210813f086e027c8e8818f01c64a840c2815304f30d547274185846a108407192a104f204fc21b809f23a2063c025904500d61c9439c85d30f5a4ddc75a8561094a061213cc09f027e009c21b902308ee468c09781530f9209147718e4e846b09e42df823484f3108409f8437013e47440c780e304f20b140a7870d0f4242dc392872b0a2e1eb43ba8561094a0b6416881859d5206146bd42d99d6a0b4685c848d05b10b1604f80e3027e09e421b8dc921721234189824504d23ebc39587870eea0b6213cc4370a9a37243d08ea908d235ea11ac09f027e0504811413f827e027c128905d034b195c392413f81c6069421880dd027d069604f8279034a0c940d28333007a0b420d2c09f04f2069411a90d6834b0694199803d05f6324a0d2c333034a09e4071803d013e0e6423b85bf058a1c343928343235a324a1ccc09f0f8e1f143938ecd0e1a09e4199803d22c230f2199c33304f2027c5aa8279007a1c9c233892b190d0d56089893e866706940719117007a09e404f8403025624ac2338c88864b1f1c3938b5485f74a8407142d1a6e2323a13cc2d1007a0bec9b8832508d6)) (q (ReplayFast.packedGroup 6 0x4f0a08ec463063101de78280770132118c18a40778132118c330846b06fe0264231807700fb021c30b4077873a0264231856f0762018403e8f4102720e0c03b853105563a3c36585b9055101de2b7809908c60ec4030813900fa0e44178837f073a16fc7a080770b323a3c18785b50b760ecc077c4c303d21424077811d06b90ece28480ef06ba04740f6889686bb0424446430f8ade026423183b100c201f47a086cb0786070a09cc56f0132118c1d880610d0a1a2403e837f076600dc03b91f503ee00841e085310a6e0464a8184310976130c1ae830e8213042409c8db287830e742b7809908c60ec4030807d1e823a3c2db86ca87673d04109884f08a63cfc8f28921121a24943628e811cbe31f46b68e3d005612a21cec0770b250dfe03b90da8633213c04c84de80fb15bc04c84630762018418c858b00fa3bec04c846300fa0c5606e843125420c5203ecf0500f90c5673d8e8319ee075e3d08db280fb01dc2b7809908c60ec403083190b1607c479185bf03ae01f41a483151d1e14c415584ab0d96236448785b9144d0c56231856f01320ec403083190b1601dc0eb831500f90d2621881b480fb213c22988c700fa243219ec6010c161a3a18cc077225a0c642b7809908c60ec403081d38cde037421890b9091a39ec0e98e82863301dc23180990cc2164a100ce7b1d0639643ce8cf683af176c12f82d280ef119c0eb856f0132118c1d88061055614c403b8f410b0e0cf474741d788c601dc0f2856f01320ec40308f0503ae16342a5854d0a7a1a3c3a7866906a107b61008502832b2ec493a884a8047008c96c407780ee118c2b78099076201842c6858706fe14c41558e8f1cf638942e9884080ef118c2b78099076201841bf86cd08d60f04218811900ee3c142c3858d0a9a14f422b8e8f010e389418c81ec80ef16342a6853d2656033443383b3073a04241a48077027200bc18c81951b5d0f06231856f01320ec4030858d0b0e0dfc2a681d71d1e38947238319079a2ac452a8f0504a616920ebc4630ade02641d880610b1a0dfc366854d0a7a4cac73d8e8f1cb238940eb885119ee00bc18c820114ad0dfe2b7809908c60ec403083c106fd0f665d88bc3178e2dac589802f27450f062c6858725b50dfe04c84630a9a3c141bf43b390ce216428b84f51ca90ec618f8bc080c3119c03043718282337a1aecbb1162643645ab42a7831e37c203ec8d5054e3892030c0610bae01f42c7430fa93a122a086c30f076e0ecc219407d88c6043412f82690132391c03e8e7b06ba389203ec061021a0dc40f1807d006e175c1f083f10a5a04641bb906480fb0264231810d04d2391c0f580610bae15bc03e81771d7e1c1438184cf05ed01f603085d70c9204340f18371006e10c403e8081143e015c02a87e70d4e134c381437180c2175c2c78463109e0434134826b013214f42a681eb1c8e114c49188f91cb20dc424b422b8a163a0a086d26100c1017602e810c83af39ec67b8e8307ca3962011c0370456075c0119434873b0f0467a8cf307f232721bfc84f08d6137a1aec4fb1be9020e04183cd06ba2af478d86bd157d0c662e98e7a840309245e540619e0a0182067ce211a8604046ea40cb8402032c31a4061863201840678fcd0132118c330431980c2165a100ca6714a61afc53241e9913e223c45081e9040103be1a480ee862b00dc42a411d8492042609e8cac8197289c06540b1853e02c428b8cf31cf212646b240ef9c42334c70a802f277d021e4018e110492337a030c46301321534330846b00c216dc2ca4015806e0c54181822325c2005483240618132118c667854b0a9a14f406785951d1e38942df811d0ebe1ae408481d703ca021c058880300c21d3c29881b90739021e7478e250212088c11586b90ebe00dc1d883fd07ee0dfc40383d9109618a418c80730d6206cc25d80ef010d1ac684681be87b300dc21886b1205601cc03d41098d721d7c01b80b1100601843a7853103760f6408483b51096419235cc8df11c21ae4471411d806e18b479e91ff023a43c21aec3cd06b9200e123824d19a50a3614685bc895738846698e1509563752043c50900ee021c000819519e604e46d7408780ee200c9d48fdf010e32b2433ccfd1cbe441c6dc4335848a09a419a46b1a4ea2ec2067c6cd0b1e16dc23186b108a6085c06780991d1e2144030485999ea144467948518a2e39ea358c6cd22ba118c04c80dd0d623c6c3308463109e16442dc88eb11aa08c448146b1819e118c42780990c523a3a330c24504d2185e747833599ee3a0c72c87511c8d033e23180cf08a607f626490b8819f3c8c3668463199e02640678f1b0d6209a47b481771c8d033e06e86cd08c6213c667856f0b32198419a83850c2e18042cb82691e020c6c793855b1236033c47581fd1d722472330cf2308c6213c2b782f7924623e4492890d0cc21afc17b46b19e4619740f885ff1e7e1ac2427c43101ba3cca314c6291245212e5898bb117860f945e346cd8132118c29e854d1cf631dc74181e71cb110964918921123e1b34747428784be0a1c212474f9c96337c7268e3f005e1b3c9d944df99ee01bc72c44579c96337c7268e3f07cb00bc9d9433d921e24dc36d893485db0164224874e8557115c26f850d0a3637ea08bc2ab1c79042611582ed07ca045c19e40738212) (q (ReplayFast.packedGroup 6 0x48e541946914f10486065811b00ee048435b8123167e0062091c01916762c52090c6b70ade16b400c40778d6e01da08dc0cb0d6e00545ef801881cf2b4ca348ab2819b0e9c3e340cb8d6e15bc18f801881774cd44a440998d6e0a6403bc0630031019e6458dc7087204ea02fc0151d3d008606580211c59009624a8dc080333c1400c8037002a40ec23640218b923a7a00cc0250032019c03b824504d21634950801505223cec02f802107be06440dc84b305e60d8c45180cb06ad00863b6862b1e823c64791868f0042046c33480991c2101de1898067004a005414880191e76017c03b80bb04823c0414940bb802a3cec03b834b07be06440dc81bb017606542a585450d0a0bc406685a101ae07a424486148177032c46e88ef0462241a03bc76d1e823c64791829b06020484708834706a1019e012801500323cec033824504d201dc06e810d042e064422180e680ef3cec02f807707be3cdc1a580bb06cd019e1898025002a006479d80670a7a048c02f876d1e6e0d2c05d883c80bf0a4471e805f1d41048e315865c80cf0a4479d853b00ce0f7c79b834b024602ee0c98191019606e40d981bb06b6251447e88a31172221c07080ba80cf0a44033812380be38f2033c2911e761db40658f411e3223bc465829b023610bc44386dd2752019c62b40fd804e00bc634407380e6009c0178c5d0f7631ba039c517213501b65588ac30d8a2b1a02ec24d1a19009612f83130246017412f801901fa0094a7b806c804b097c01286330c0e01b41ee83ed00e503f612f80fc8247017412f83e701fb4b6c036c36f1d41017600a80191e7619bc07e834b07ce0f7c0ca81d1037206cc091803d12a201b41e8805c83a30f7c0c84195832206e40ee88a511461b044544123914622e4091890681fb005400c8f3b04be03f43b641218226033207ecf4102423c62058c141277d01b62e38d111ce62dfc647405f80be01b4a1f407d9cfe074c733406d8b96017e5fa8d191d62360c73b8c0301fa325a010c8c5004210b4058402192220a8447740199e0a005400c946900be0654010806d042e0644073406d832a017c00c806d004201f400a9469007a039c0e881dd100d00861c2810d0a961644122802083a7341423e8d7480db005400c946900be097c2c8854b070a01b2039c22900e64192036c06d01cd020e01e8e8e80db097c2c8854d010608a4835843100d9020e42784530c510066782805f032a006404181d30a9a163a073c0e71d1d074e122861706b2039e01e8ea08107091404140cb8ba6171c71d4083821a008630b8021007a0d5a010ce4b007a391a00cc05f032a16442a68019010600841ac80150ade3a3c3c382831d4e35dc683827d1cd1020e2c8854d25b63ccc036c4df007a0b6200cc5910a9600543168f3d06060c0408d806d002a16442a58f3d06021acc181862d1e4600642a6853d0ade008414a803703de007c03f84c9099e0364073808301960dac708406d852e0b2a02fcf05065e00540ca805f03a61654122825f28d20f140f68e3d1d423adc6bf8c910b96012403641ed83a20bcc40341d3870a152c2c7405f865e017c2c741778d661ab418085ff1e7904360fe80dc81070434041829e80bf165412f8015048a06542b7853d0a9a07ac0e986d106b205dc3c983bd05ee3b4c1dd9311025e017c3468e7483a716540f5854b0a9a065400a856f1e7a0c04359830106763dd476981c502ee133c3d582f683a306e4304411782ae043ca2340e790ce0a0c3b140218b220054982854b0a9a3ccc22980211246247c08b890d070a51a421280e7007a3a7a08bc6d5022d065613485948323064436c89450d8625220c8c93b126e1b0449a4189826e08d209fc5e5121104e621c88b6823b021437e410d8da61e5a077c18903a1036e2a29454814f009c05340cf80620e7a020c0410619032632287d6803700dc00d40b1854623a204cc99124fa13149c186df0d8e245a03bc20f02ca1f02035d08d032101860a18370802b15bc04c84630762018400a846703a50056233809908c600542eb806b225a15bc03b406b9e0a118c00a84670ade02641d880610a9a14f4035407787620184343866f00ba391a035c6870cde1d3c02ece7b1d06396467b8023805e142c0a9909a802b3c14235809908c6005488b854d00ee15bc1d880610046162c7e6854d008a4a8479b81f103ee0cc40f483051e7e44d2011d117027e01ac30586670636156c1464021909e114c46a401588d6119c04c8463023a01f42b7809908c60ec40308077023a04e401b8015004601742c585bf07be16641a7838d071207dc17480210412032406d80b101de1fa2058c0b11d1d0326a8181190a620aac06788d903da246202ec59304d2210c16083b7040a16f2011c0150132118c2b783b100c201dc08e81391d1e008c2c5834903e20e24043820080470cd42c940158132118c2b783b100c201dc08e81390a7a161c0868195002a0cc4011868507ed00562b7809908c60ec4030858700ee04348f2811d0a7a06542c68139006e017400a80791e3a03242de411d8bb6097c08e85fd0b2608a401b825f0bb601dc2b7809908c60ec4030853d021a47942ec81ef041216f41438bb124ea0f6203bc46700ed081619e82048273213c09c41e9860e0c5c11741399cf631dc7478e2519ee21442e9847b004e) (ReplayFast.packedGroup 6 0x5c35b85310046144449a4023802e1adc2988023002a171c02f806d00e6119401e8e2880e7171c2888073013602ec0838ef71259041e2888073250204e43e3853d1f720bfc0838ce281771e2c04d851104c602ec496934f02464b0a05dc2630a221adc09c853d0b223cec68892c3071a1b22039cccb04ca456404b803b025e13946c6406d8b8e144435b8cef1bde387c913826522b231bc04b8365007604bc3648dad09ae0f1407b900a80bf171c288806d00e633746a68ddf02e602ec02f8e1081774d3c90a8d9c80e7171c35b80730b8e144405d819502ee489c6528ce302e6017e0a5805f0c21065628892810f8e1f147dc8ecd26ea041c6aa41778a22319460c8c2d079e052c132817305a206a205dc26302ee02ec9138d1082ef10e494081390f8a14f4766859126ea19bc6529229269e34aa05dcc19269e30f405ac14709c901ce6658d3d244e168c9f0406d8a2235846778def1c3e05cc9138c6f20861cdc3b286111dae39149a78dac80cf1c9c7ad40238a22005c35b80150a62008c34c85c715a651a479d81770bd5008e2888017002a008c033806d005e14444498e0c80db37bc70f878b029231bc01393be80cf005473980210f160054706802f23ba10e46474023802e0054011405f8fc607e202ec14923ae0ae2011ce73010a0de47ad8725003321346be4017802e00640118e6100ba3c1467f405d80ba393400a861d1d3501762008b4b19fe00bc00a8e9b169633fc0a0805d1c5609242b58ad680bb2f545e9805a8047005c00c80150046017c02e80671c9a09d405a40679e0a343202fc0150032005c0118e4d00ba01b403385c70a2e005472680671e0a017c66b40679c6e34343c58f0700cd01b673785170cee050c27693150fc1017672681cf00ba094c04687270f8e0cb4755405d9c9a01b430e80850a2e19dc02e93f080db073c7268e190f1619dc0394023802e2d2c0118d0880bf10043c58c130ad610e49874023802e005401185d300be00bc2e9824925921cb4393877f10421f1c755856b04ea1c544dd405f8a2e4b5c0a08da702ae228a011c06d0ad6008c2b7831f002e017c86e8e1880bf017c00c406d804615bc18f80170032005471b805f8f1601b2011c017002a233200bc0bb0802008c00b801d8b920b6a00bc05f0046074470b8401002e33545a58f0703a6392a00bc05f03a2385c2008023005e005c8db8e4a802f017c0dc81d1053e065401180191c2e388434c856b042249643d187ef103613f428092990b66108c0b4827107c64ad432680a91b2a123429e801d002e044c2a0859283a306e40ca805f00461a6400c86b7002a1e2c731840103a2392c2298f33158e42d4a348f3b0621074647282710ad651120dcc4650031065605d805f032a06e40e841d39b2a0774a5e41b980be06e40cac01900c6017c5ed819483a3005468080211e0e099428681dd09ca36f20dcce4b01761004011802f236d065600a805b004102ee731805f8176017c01185110dde26ea05dc05f0a22008c34c801908ca171c01e881f0f8e1f343f993311c7e2d2c1d38ce480bf02ec02f80230b8e1a6400c86b7002a3c140ca8c0b037625220cacf05214502ee05d805f00463c140ca8cd10872171ca8687c71f7238440ec81f8832b3c1412f801900ca008c2e386990d6e0054675802b087254343e387a5082214f42c88f3b262e2b1a05dc023002a171c34c86b704d20d944a4406d80321adc00a83e711ca016c9a8864708ca213c229806c80bf065402f801500461a6428885c7037202ec708802300321adc00a81d10d664d440c1815d18ad07462e385110d322b4c0e981d1290e046426784c30976259456c8acb06522b320e9c49b0eea1f2c232869323b102ee01185c70d321adc00a825f017506ee3599351030605720dcc6b7004e11e49df87c70f9a1c9c3f9808b048a02ec708837306d21b820cac05f002a1adc00c80230d3214442e38195037206cc62741b98f16097c62e856b049a126c43a9152832b02140138479277e1f1c393808b048a02ec3d68e1081772524a349351059d017e134805f0046171c2b7831f0d32006435b8015032a06e40dd8157017506ee20081bb03a2521c21891d90ed61f120ddc1bb185d0746a43843125a106ee288925e83731e2c57b805a832b09a401785c7087242949d4405f84d2008c2e385110ade0c7c34c80190d6e005402f819503671e2c70d4195989e2bac02d405f804e4efc09780ba8047008c02f40b381664b62011c023003200540d98511037214442e981951e0a34420dcc5d31c8a0f347828cef04a611e43e387cd0e4e1dfc7d79055056a31bc2cd8dac8367005400c80230a22174c04c8b4b032a06cc60c8b4b290e0464218950d0f8e1e948618931196d06ce015843903ce481429e8495048232da0cac02f278611e204cc03d08ca3972011c02300bd016e472828904c60f9c16981bd00b6164c2ca8ebd0d0a2002011c0190132008a091c8391879008e00a8e73024638440118f0519b9008e33b80228247048c77b8d1082471e2c288812118ca4fa43a84121a502046e3e380cb8e4e26f204cc019002a01dc71d8511002a2d2c6888f510f1615bc2328c8f05de3a3203bc0151ce5006606580770d6e2f4c00c407781960264090811b00ee172434c866d0d6e00545a58e4b079a048c9a8871b157d)))) (q (q (ReplayFast.packedGroup 6 0xc046ed846518ae0a846a4410b832a038c17e831102160c562328300860b068c70d410b8602154c1829091021603c46cc8ddb0a6a3522182c3010aa6042c18242978aca0a5c918431181c60c440ca82fd1c7a14b428589350627118ca034305860a386a188c2fd061f038c180430d8af24faa183c50b060b497c6cc43038226055c0e34301807a389217fc43920610bf60718e2c85ef102425942058a160812177c251233e023a174c77f10423b3402642d988ca2ec2169c0ed1aad0b4607882c18a2614d2154c51305a50a6e0b78c1c83ff068c61441d1807a359a0cec19d101a002c35a40e381c607440ff8e70817f0b9405f410784ee041a0ffc1a303a206540ff850b05520a6c1608c2b1a7610e4940874523a21f3c6948ca30ece0b54a2842c18a16382c0b991bf19190a6e0e8889d055206540ff81d101c60a7c224805905363ee416082d10a16382c16c89bb05b7118c75942d982e61f3c3b38fe705aa393a160cf4905810b4e3a589ba85a337249ea8e0a85371f1c14d92d48597000477442c19a1e3ffc93b8e0a855306540ff81a303a20aa46bd85a319190aa615481ff03a20ae691f829e855306540ff81d1053e142c687925f207a3722144cdbf252e04ea0ffce9d03a3065414481d083f31a444a341d181c6074473140fd880203f482f41d183f2068c0e841f981c6398c0ff81a303f2065491f82a91ae10a9620082a4855337f4149c17305250a9607e93ca83ff07fc73d4293a0e24b02146c733014507fe0d186251ae107e614680e31cc6068c0ff40e383f20a4c071829f807a3a2a0fcc1f90526065407184432262486c246829f05520f5c6e48465028e0a946bd42a9832a038c0fc844324361234151d061025e10a214fc1f90526038c0ca829b0886486c24691310432393c21481511b9107e6071829f032a0a6c285893503f24242150c0270bbd0a7e149819508ca343c6468d7b004e189a14dc46328450a5e0038848852b22c46b3429381c60a360ca82898ba221bc143c565109109b6a3a832706e908d601e8cf6846322c4650422f97364922104c7c70e4e4172100c50b126907e6263936a81c7038c74e41b99d2615646b941a584924c7a071c1b90402038c0d281f91cf6100c10c948483f311940e8c1d1190106966408d011f0e1c940fc820881c706e40d282191c96038c3ea41d1a8ce35c20d2c1b90402320468081a51cf63e1c39587750e5a205412b844303a208bc72541d182a60742117cd0106aa119426541a5834a3e1a104c6571cf508160a98784840306e43ac81b91d2607fe68081fd81da35c20f3c05120e6327a0dcc1b9032a079c8428dfd190236f423280f7028e35c4024912483cf079c0ca8e7b080637f42b287c3281e1d74725842b02b652420f5c40322f506e60f38195037220446fe844f20f244c4231846b091a07aa0fbc44f1dfa3bec0f18fd28373079c83c80650812113c77e8efb048a06e426681e3010107d60b98fce83d739ec6de81eb1ae1079e0ca81f51a0207e40fb848d0942079a0fbc44303ee3e020fcc463102107de29e82571bfa085499741f59a0239ec20182571bfa07b68cf932e83d70144a5f41e98292143c8f541e79bfa4e1c6de40e3848a0954071939083a7003483441cf81da34920dcc91f11ba251421f87b723fa47c449e81eb11f906567198ea9039e06540dc8e96839f3aa40ca8e97039e174401e8e83190e11946bc80490a0a226c0ce41d1a8ea12f490e41cf9d2e00f47418d0908ca04e20cace97032a073c01e923f1d05073e7548e97007a0654741803708923d1409c8d0882eb17440a98174832b065475441b99cd6321c0d184390a0a35e20cace97007a3a0c23281779af20394458413981da35e2072c5191c05013612b85c50abe09dc25c80e51dd2211442b916f265216c40ff92cf009a0ebc17e4107852229f207ec73b05d5039e81f844526d502ee1f485491f9902d6a34835880e714740b68b9d2115019e017873c8047008c0338e9680db05249158eed0649019e01180170d6e0aac298801511fe3aaa011c06d0046019c725814b03f21f84764945c80cf005c35b853100da1454011801500e602ec083869900ce4d3c136836515a6172405a8d9480cf008c03680170d6e14c403980150176041c34c851500ce039c1e980fd19a9019e08386990a2a17240334123811e0844392406799aa05240338138820f005471881071a0a48ac39587652971041e00a934f268e370205dc5150d6e385c73385c907a61a640734073802e1adc298806d0a2a008c00a826300e602ec34c8e67020e34149a78122820f1a6428a802f029250f46ba878b190a473c84d872b0d7e041a05dc6b701ce2b4c1e28f3b26a217ac1be82ca80e7098c0368515004601cc05d934f02461a64961812f09ae04e63f79460824700546e0814709c614f43fb40bb80e601b401180bb1a0203f610892708177005405d85151a0a00bc0a480fd1aea1e2c64291cf21361cac36a81078eca450207ec173273a3d6a05dc5150d321aec682802f254d01ce00b806d0a2a008c00a8e670d3201cc9a78a591b4901ce00a86b70a62339c0a48e670d32145435b856b00e61e2c63480fd239e426c39286d50f1a21fca34887880e735640b9828103e901b600b80231bf9017e00a8e0c8047008c2e98511002e1adc29889348047) (ReplayFast.packedGroup 6 0x1c94393877f10421f1c6b38ecd007a174423b829d17562ebc0268e5c853b10049268568850f095c01e85d1209a0424337808d0e5a1cac40a87750b0a1f94277840b1cb10a0e01e8cf70ba2095c0b2820f1f9109562308e26817702ec0f0c019016e00f4087c4611c4902ee05d8355021d000e0a0835f00061582087c10f016e00f400c825503c1077e67e80ed1ad9043e00c80bb016e00f412a81df021e149c0ab83eb038205a401e846908c2396c6b48467252a0504a11917d08ed095612a8019016e00f42308ce508ce10045e593fb19f5095600c8461017600640ab80b708ce050412b85d1007a21cc04687e50e4a49340cac6191cb902ee84b8019016e065401e80bb1c9e095c01e85d108c20dc471f86cf06d9065600c80b7032a07520efc46119f1075601e83b8832b02dc0878195003206b62308234832b19f412a85d1006a3e9c0a988dd0e561dd41b684ef0862123483e808103be036205dc46119bd02de71680b7017605fe01987db002a392c123923f02fd02ee75080b70eb202dc18b8e4b1cc61004a138e9c816f38b46808141016e005400c8469017635dc0128ea68177065405b801908d2149c34383eb06ee1c1435181ad08c202ec5e090c1167d06b60d68195016e1a1c13487690b2106b612481d4832b02dc00c8283108e11847258253002a11a414382c50e4a3b340ca81ac8507392c12981d484df35640128e6683ab425c00c8461016e005423481d5217e06b20eac46108d201f423084691ae21bb473d407d802a01f20d6ce67035a395205bc2830032149408c846909e6064c032829103aa02dc66a8e310cda0a741a783eb0d4209ba14ece4b02a60b2a05bc01908d2075414182910a4a0464279819300ca02dc1a783eb053a340c64f8d050b8a09dc137429d85220b34336826f0b8a00946b9426f94fa29e44ac851f06461fe48fd879f05f102de141801908d20a44137829d1a0602dc682429d9c96054c14e42cd9d4603b46ba42cb9c6238bc12884611c42100c95182ea853b094c23084691d3e02343928ecd0e5a20548278d7310ae39f2143cdc11b5e34943768da48507119c00c42019cca03b46ac41d59c7a3a9468380ed1aed00660858f05003105fe73d822d1d3d041e01e8cf481df11e43e38727007a2f447d380ef1c9101fe2e58e72804b09dc2b58249074e20a439982ca8033042c4238019004a344c0858e3d08ca005473a8eb7167635fa00cc0250216006466c817f0a5a00542328d111a12172c650850b020d006608580250032386c0bf903d060e38ca00cc10b004a05fc296801500fe0fac34387050d2e42d40ea8465052204bc00c8e73085e172c47740199eb61cb4410801904023aaa00ccf5b0e5a208439280190403172c45e407f821600940bf852d08ca0094085801500fe39cc73585cb040101fe22480590232005481e82830b960a1c7268253041e35e497c8213006e01fa143c02f0b96083c28593be85073aaca608dca82ff00540bf8e311c2e33547158401207a3654232856b29fa35120bfcd011cc614b400a817f07d61a1c38290b503aa04bc232802f0c6e02220bfce4b207a1fec23280151d3e3d44210806504a600bc047872b0eea1c9476684011d2e2f646de8d7125ce1e3486c882f092a3ba48b78567087a13bc00484f70f6619ec2428718804b05fc041802482ff00940c1810b004a05fc06981bf179600f4656947f19e906fe01e829c82ff05fc0c1c03d1cb105fe0bf81831c4905fe0bf8cf7030715bc141417f802a15bc14180a9805e3a0c74685cb0a1601849df402582163a842968119015206fc1f586870e121c1432c80251c2e339c6d281c502d2527a012cd011c5a04640df8015216a07540978025023200540e2817f23b6183425a84a309b210c45a24025802a00946b284a71cf100967ad87251d9a00940c18245101d06fe7258165037e385c6738da504a640bc3df41bf82ca392c0df8169059a0a1c71642cd979604ec65742879c96094ca5141d584d20e6a0d6ce1710ae35620cac7fb1c96340471682531cf600967ad87251d9a060c3bb82fb10ae00920c1c61910ae35c2054c52d0232060c0548e9683072c5c5da8b8506ee1aac15781410d0e12342188e4b04a61dda054c0a901a7055c1ea40a9806a14b408c801501a606548c080531f2602a40e2818302fe50d2054c3e1035a3f6405440e98e76458a069c0350a5a046416b81bf038e438c1f0902b20ca50d401a80e903aa034a0cace4b03ba065470b8ce71caa356412982cc832b07747258195193e18746ba4195894e34020b8cbc50119042e0718e390216038c18a82fc8217038c18882870602376c0b8810b032a038c221921b091a0c6c0a3831308510c6e8428d98861f221418d8428850f05c4188810b01c606546eb8d45050e38846a281730886421490d8d95091a52fc006830f08c638c2143c403064d05c60718305032a038c18881711c5a376c23183291a825384a1c800d050d0ca6200850b27fa38ea187cd4505d61cec33680a2809f143c95e804f0fc2157ca0d4171861e0ca2027c173257a052c3f087eb1d9a1f44a0d8767223e05c405185010ac606a402791f7075a0f22194c31101c606546eb8e171c4210040d18d45064f05cc0af917686370914a2d43199d9a139a18bc15907a9042e0718cd90622065417e80e30216)) (q (ReplayFast.packedGroup 6 0x3e60128e728117355c0458d210e1a1c9c23087c725aa356a045c03d207a355a03ec017002a0064738832f0329005e00b8019065e08d2030c2570162022a00bc00b0b7e006400b8139002a018407c81d080c3018401b82ed0426092403e4139803200f409c832f1acd04e60058019006e16fc81d802f2192075207ccd2708c24b5c2858d7880c300f459d8e8c802f005c00580d301dd005e00b8019207a002c01e80150b7e08d4043802f234600d40ba80250ad1005e01a903b0032002c2df803d1c8e00f47dd803d00c208d4017801703aa0db49df84e10816469200cc0f902fe006207cce63001600642df8f07219e48fc7258289219e392c33e84010105006600580190d6e03be2fa80150be502c639682e90e49013629e909c8033002c03a8119003200540268e69176a02c402980ee8163339c00a826e809b013423280b11a0103be01b8fb72142088c7c4877102b902c600c8015001617cc296804d0232002c12480150b7e49b4396877f1d3e02c4a6983b504260ad41e294a5038902c6936872d0efe1c9400a84010b7e3f047fd8431042615747ac82b10f1a16a449988db09c2162c4a1404d9a02006400a800b0b7e013401b82ed04260924936807d0e4a08446ba407da4da0694396404d9ae2005423e8b3b1cfd006600c81a31cc500661978d01040207f400c8d72802f054c936872b0eea1ddc90e92968017002c02690c700f9002e03e804d0016118400b407d809a211c03e804d002a002c0778f05007a38547148cd30b8e00bc28b80b081df01f471640d1807a33ec077923d1b6d0246129802d029a3bca03ec04d108e013400a800b002e11a403e85d3007a0a44477827304ea35aa03ec04d0016005c2348d71009a3c1400580171a023c14234802500f9013602680911c71013602690c5001603442e98091009a03e400580d1012201342e9803d19f2145c96b90971b6903e610c80f881a3024473e804d0eb2024402680b78372340a048c04d0eb202440268039001602dc81d803d0b9a334c28b92d7212e364a05bce2d01230134048800b0496113c06840918016013401c8e93089e40ec84b824b0122327c04ac1e719e502460e780b720aa123439692d3102a14f4840404d809a38e404a800b009a024435b90cf0d22002c2e690cf29be384207cc6b70d22393c33b8946809b013404a82b901210136048800b219e025435b86910099024609c8e39027206ec04a800b0b9a1adc04881b31a810246668803d1c2a118470c80f908f21f1c3e287271d9a0244045800121a906ee09c8cd9012a00bc005803d0b9a38942308e330a22094452b41398272025400585d3006e06ec676803d1cb6118422482ed1cda521c10985111abe11e43e681a58efe06920ddc1391a1e04e404a800b03c211842e98249037507862e981d5a52a2e420ddc02f14ae14447544139837604e467541bb812a00f412b81390016174c07681bb08c21124a438d5b0a22082423c41bb8d6e355c234846b1cae06ec9dc8e5c832b00f416941398272288c04a800b032a118468485110461065609c8a23012a2f2c01e8505193904e604a8a23001600bc2ea80bb08c204e205dc03d01da359a05bc14f03a902567168e9d016e433c04a40b7816e02ec3458d72817702dc05d825703c200d481d819483c3002c0f081a308d220946d286731ddd07866ac8d2529d60bec0eac67305ce41520cac2570016173c0ca81a308d2395473086730282195ca8741959ab200bc339814127e23e44286855f1ade119c6ba40bb8d52327a05bce9d001603b467384010b9e19cc041409580161adc2e78e4b0cea07e2041d179101a513a00cc47d1cf9002e0058759003101362e893d1128d006600c800b016e48fc04140198032002c01980b708d248fc18b804d002a2e9c04a8291048a02ec0ba81951aae353c1168d60817702ec01e81a110a5074e09d8e4e809b006423480b7001600cc91f8f07009a05d418b84f303a622ec6ab87dd1a9d074e01e8d23027635420cacd27027612c41f58d5282eb0a146b3404d80163c1c05b923f009a02ee790803d1c2a364c09d84b107d63842026c0b70032002c08c923f0a4e00cc234803d009a119c05d810f04ee08ec4778047276e20cc850410f807a3a3205dc0b7007a0464005923f003211a42188195010209dc47793b7106501362e88e8a801702dc00c800b009a211c2348461007a005474a8e3d19fa397c59d8d6c809b02dc01e804d021e0062026c019016e002c2b7831f009a113c01c841b0a8610642938119055e127c35186810e021c1432d83e12056432a026c01908c202dc11a8019016e00f4293800b002a11a40268175017606862e58e8c82eb00f46ab86f71ad502ee01e84770f8e1f143938ecd017609dc11d916f034200040b48253011204bc7a183eb06e102ee01e92031cb9013600c80b7007a002c00a8469032a00946b3400b83c202dc00c81d5016e0064026803d08d2118464e824b0aca09cc839800b03a5013605b804d0176006401e85d108d2019408c846101da35b469181750e1a3544233872507d635ac764924d211e21c41d1887a83bf123427090291efd013605d80b70032013401e84611b6a396c67c929521b1013605b801908d21184026803d03bd013600c8461016e02ec234803d05060fac0848cf7007a095c143808d0e5a) (q (ReplayFast.packedGroup 6 0x4f7c6158e4f013e04fa0d2d3df03724b5c0d2850b249606ca0dccc3b249630c20d9c4611c99069638687270f8e4b5409fc461191104a624690b88197170c9fe8007277d027e947817b0e4a1f8400180890fa600041b08128812b16ac051405b80ae016c04f84650129027e77b809f012a170c210813f0b86157c013825124623e7c39f872d0e4a1c9c33c867110421c443e394b7275a4b548bc8013080e101411e93ab0f361ef413d885b10124d042aa85ae813f025404f80ca827f32848578ecd0f8a4b542308d088197110c06e8d0e813f110c06e809f215e35ea04fc0cb0e65025677b8095027e027c67b8469086e100c2e1855f2602342209fcef7027e027c6878469086e100c2b58d09235e4c0209fc13f217a3a2a09fccf7013f027c234803d0456009c89d409f807a027c0c791d108620374745409f88d200f44de87250e4e1f1c1968e831d1e15ac285878d0a5a21b204ac09f027e025401e8d670b86063c0d2931c812b00f404a80fa827f027c01e84c11acd027e04f813e834b1f1476690ae832b10c45d6413f807a04fc85e8cf6827f3bdc67c409f813e04fc8e7409f831e00f40318195013e069409fc03d0e4a3b348578d66813f00f4250829f20a626f439387c7065a2f347478e83027e027a0cac195053e00f4237884f03ad06963868db2832b44bc218811b26ed016e02d8465021e11ac02d417f802a0a7a07dc0771c8d016e02b8ef701f6016c6888027007a0124746846102eb1dbc755405b82ba016c013804902ea11bc00a84670ede3aa20bac027007a119c23181750a5a3a0c2858565246221b48764175807a1034747415d9dee053601e846319ed03ee0698d7c81bf096ca2340d3807a118c6b3405b9dee053406980fb02ba00f40ba805b0542474421880df225e36da0bac049007a33ec8428cb701ee4e5406f415d80920574013911a82bb11bc00a8d0e829b05340ae83ab1c1905760a6815d0756063a0aecef7029a05741d590851b110576014804902ba053c02d911908ce05ec701415d8756331a0a6cef7194226f4392814104a205340b188650f1e354a0a6c25b10d245e204cc0991f6104e68cf870c821335ac00a8d6881f7383423780151c15037e2308eaa81a711bc6be80151af502ee1329159012e00ec0b040b78ad642bc39987550f72004497540a988c239aa04cc34128bd015e77b805680ef093c3ea40698a5a0c0a02bc05719d631ac03480a91c82054c03b904480d311bc7398e41002a292c73882050aa1015e02b80a919d601a404c80b7184615ac82440b780ee473a04ccc6b00d2026423780151aba0eac7384099a39e1c9476691491ac101a667580a91bd631aca68825b07ce202c334834d0776055c034811b065a0dbc089841480d3096c1f3880b067e11bc73980151ce205044de856520961c9202bcceb00ae36a40548c6b1aba016e28c80f71fc20f1438687270f8e1ca438f87251d9a00b40248f5300d24c74138908680af33ac03180570132016c054c03d08ca396204cc0a908d60262054cda91ce6357438687251d9243cc2a8405b80b602a46d584c11a4102a638680778e4a3b34054405b98461304636405780ee37ac02b80df00b61c343928ecd18d602a68578d5c80ef11bc03b405b9a424cf46194057807a0b6402d85bf0bca119409c4055815a00c409b84e320a241fc0cd8f088017002c00b805508c2015c0548095843208d2005c32f012a015c054800b002e015410c80390b7e113c20c848d007a33d4084842880af002c02b832f01760cbc00b8e93016d02ee712803d015102de0548015007a3a2c05d80a9802e015410c8d01002e3a4c05b80a9065e388205bc0a90016005c05b85ef218e39fc0128d64816f0054054832f1aca03b473e40a9802e015410c8d011c5a002c02b80a9012a021400a801701a6095c05b40d3802a100c2ac8d731a4a467c82a405580aa02a67498016811719f40414055802e431402a800b00af17bc423801680ab01540058015002e16fc04a80570eb23844107803d1c4e022c6694057812a005c2278e11001616fc71780570cfa02a477d8245090d02a67088017001616fc66a808b84a2022a04ad097002d01d67b3904e80af04bc830873880ab005c01c903b00ae015400b87590469015e02a80170016015c7e685891df6340202bc0170eb2015464f80951a05015600b800b01de01d4042844f023214b4157890b212e015c02a8f95043d022e046872b0eea1cb440a921d03be1de200bc0171c5a00f41978e2480fb09d46be4019802a3a3200bc017247e01f40c1801880fb005c78280171e0e002c00c80ef0b7e0c5c03e8031092a48142009295284e1b3a03ec03d1b65005e00b84650032060c00b846500fa2f2c00580ef002e11a40d18015003216fc0458cb321861e9c3e491e11a11022e296811908d2064c03280b91ff6034c2ae8d111a1216fc8f087c50a1614fc35b840116360bcc3c683db25ce159c2478493105a1d2441d80fb0ca2257c4b085a70dce258a03ec01708ca005c0d180150032002c077807d08d206fa03ec469007a034c05440178016006400b807d1936022c6778277007a33942df84610bda33a207cd2d506561f12045c019002e01f464d801519da00f46728461056e33a203ec019002e00f400585bf011601f400b80f8827300f46d193271cbd) (ReplayFast.packedGroup 6 0x46e02b805b016e048403980bb0462102408d81638e46075a08dc401023600f4101840120b215ac00487b90e6646cc614411b983a312c61f82810ad6418c08d40bb807a193c05d8465031e1f7c0498c7880e7016c0908231016e015c0b181bb037208c4039846f002a10240df81c5191901ce04d80730802082c6068c13125a0d042b590a6841748ac3928ec904163194a2e8c8a84172dbc98a8e4c8377015c02d8121041609c428c846f002a00f40dd8c8d00b6094402b846f002a1a749f8427188de005460492c71891082e118803d040606ec86f8f5a8377118460840739812312c30e8c3e809f18e40ec840100e61adc105821f009e4ff411d81ba809f322c6498c6515fa2bec027423b8b8608fc644421f98565024616420b98924ff462541d9846219fc31c81d70cfa20120ebcc3f175a13720cfc46f002a323c31c8c47043e067c2df85e5020235fa0cfc59509ae19bc39987c70fde13b498e87e11d921e340cf859d28c2309a0dcc18b111206e4622816d184d071623787ab03ae30520dfc1bf17da07120dfc03d258e51da039c23100e606fc64b8c2d1896173408041bf8dfe082c2e1855f0f8e06fc7dc8f650cfa076427840739c9e31246498c2b00e63252118c143026e30fa10fc5c70f7606fa039c3cf00e5082e19686ff25963252101c46118f5078660992c71911048602d812103c232320ecc40b0af9071660b8401202a11d20c0c50b04150486782805b182a016c0318057016e0484204872308de016c00a81df191d05e68e089270e0e0b3c10181c282433054a778121005e11bc00a8c6504221c949eb808e82430484237801503be322c126850b23421d449f8853d192e19bc2f2858e824311bc00a8179181a3064090814303024c4c60d4181822614941f981c5030e060412f83f30a4e17948e08707037905e6234806e8243303409d8c06816f016c62b40a78bde042a02dc0a700b6015c05b8ddb005610e4204840123621f1c3d284111f7214642378bad026e1ee42ba863a814f048402d8057014e076402484390b462e1c5c48e3503fa05e2053c0a700b6015c21c8f071696384409d8d988243029c02d8057016e119c09041d988de205a090c03d0242389c7218e28824300ac21c812103b21a7c902849504e2366a0ecc4af0a4a00ac21c815502261a7c23b92050f8a123476680d709b6410c79181690a0e1ba40e0412188de1024200863b27f61a6a05bcf05014f016c053805719b210e48e88dda814f016c66c805b014e38f428b812100ad029e02d8cd9014e015c21c90d900b63664034c3eb00d1029e02b805b014e02dc23780150872076466e86f119ad076602d8e1100ae02dc21c81531eb61c9c3e3865e816f11a4053805b00ae0bdc293846f002a10e405b83eb060608ec0ec84b11a39076621c84010092087c985812f1eb61c94766878d046238ea05bc439081202dc1a98c98816f064c708846f002a10e4200804903b202dc7a890d91eb61c9439386311d9a1e343e38283173102de2378015016e3372141c0a10b3e11da053c05b00ae00f414180a71c490a0e23781a305ed029e02b805b0872149c05383eb060608ec41184af050652640b48f551b310a0e21c90d904e3390c6ce423b896232a210fc1c3043e071a053c05708de016c0d180a7005610e41998165047618f420740a780b611bc02b8193081202e40538cdb0c762e545c985f8814f02e402b846f00b6068c21c8a4f1a9233645c78b8b014d09be2e38e8e84a701242008788849f005468840938aca024a02dcef700b5090e01e818f247236da11dc02b08721e9c3d287c928660bfa118c59f0141016e02d846b007a016c02b84390812118c26f411b8ad6050c1a0824320b1016e02d8057046210e4372846902364ddc755423180b608ae01e93cc80b7015c21c806f1a22015c21c806f00ae100402d8223a1ce1cca10fc16901e21cc2107cc110982309209ac13502da11cc8d94209a16a0e5a102c2511f3d079e351870481331a1c0f3405b9a2242bc650405780ae315c02b805b0601024e09b824f0131016e02d80571c35016e2328057040a016c049805b0412086403b8e10841311bc00a8e3881273bec01f809304ce42140b0420580ae081402d8efb08c2091423785ef041211bc71a8e370e7e042a104c46f0bde0914279810b1c761cfc71c420580b608061358efa80b7016c10089bd06321c92100cc9902f649e43998755211e421465441fd88de16fc2e6810a80b71184719405780b6015c04f41e78bca502a0efc14103bd078603b8c60812b3b3404a409f807a31da02bc05700b6119404f41df8ad609341a0875b20ed027e77b809e83ab040462341cf84a24dfa088d4bb2835027e04f81cf03aa30546148c8d27ba142c0bd811100061f8418641d5813e073c60a81df185607840ea41df88c2077c64381e1a5aa1f1c393829683bf118464492d502221f120ebc259040a321a0eac461184d073e2378015191d06fe26e8101187d06ee61581011891027e77b809e81973b346238c87012b05cc04a941a813f3054230809f0c72421422180ca837305ec14d40cb81ba032a04fc443013e0d5406e81b90a1632242608c26837330a40dc917f25ad06e62608c3a8367142c64340cb8e2e032c64641a59d9a0a0499c90e8827f05b47d0409fa10a083c60a81a50b86))))) (q (q (q (ReplayFast.packedGroup 6 0x63c23c87c7116a001c095405b80fa015c065931b08de00743c5800b0fbe334c67c85cb13761f1c3e68f650ee62084204805a81a304a4068407d819601f206ec16b1375021e043937e8197211c00e40b38b96389203ec05700fa063c00e846f015308dc005407d80fa146402b803d015238a46b588b11d2102a601e807d0a32015c0548e271ad22ea44dd40a9807a015c6b385c3020101f603e8057021d01f603e85c300ae0a7a03ecef700ae00f403e851908f21f147668235116a00049cf407d9ad2073c64e405781ce0072027c7c502e615b200ec01d009e01f4635401d80fa00f463b8463015202cc0a0801d0152013c02b8257011a1cb4388872529564932059c07d009e015c01e8c7b01660a6400e856f08de11846458511014d02ce0278057003a08bc054c0a9007a01f463b40a988c201f423280a9182630140278057056e0072054c01d009e015c2e880a908863bf429e80a0815301f461440a184e6067476f407d803a013c02b80a1004e02a403e803d2192359a050c0a100fa08d2054c07d009e015c01e801d014233dc7c387270f8e174496a948e80fb118c237804f00ae00742b785d108ca0a642f7829100f90286027803d01663964059803d003a032c059803d0fbe02a40508e46815300f405980a908de0a9c16a84670c8502de9e48e6a8167118c054c0a9009e00f472c80a9003a00f405980b70197086407d40b7809e015c01e846f054e00742e8931d0f8e1f347b287731042016a059c10f0153119405980dd009e015c00e85d11aba03e405440b388ca11bc00e856f009e015c14c85ef0886118408580b30432032c28b80b701423932065c51701423942059c0cb016503760278e728197486c246804f00ae00742e882a2816f486c2468efd0a7a007402780570ba2142c18740b3a436123477e853d009e015c00e8efb20c2091409780b31dc222144068ecd20be146469b40b3803a013c02b85d11c0e14649fa405b9dbe513c310885f16fa072c02d40a1803a013c02b85d124921f1c7dc8f6504d9027e2fd831d01e5016e17192cc803b00f400e8c77007a00747458f0508de005401e801d1d1a016c06e8431009e015c01e801d0c8233da02dc01d009e015c01e846f19ca005472e85cb0532213c2ab81f2803b016c7828465003a4f7c027805708de00546118c0f004a31ba02dcc8d003b118c027805708ca016c6bd829908de0a442f7942308c2038c1398ea91d6621dc00e407d80e623ba02dd3df00b501ce139807c80b7016c0278e7080b73c1402780570532119402d8ced0bee357c13988311f5d016e027805708ca11bc00a805b053210bc1488ceb10d643ba02dc299085e358467780490142009c415404f809e016c204846f1e6602cc2318c8e809f04440cf804f016e027c039805b188e48e47a68c3880e701cc04f80cb00b630542e8805b005e22d4623409f8236044404f80cb1162016c0d9411b88ce046a065c0cb00b6323208dc05b0166323a088c0cb00b611bc0b1846f00b602dc0278073007a027c20481110fbe3d343898c348223119402d8c2880e700f402d80730196046a02dc05b022210e40cfc0cb0166141401e82db1d15044605980cb00b60444231846f0532068c0e8411188de0a640d18d7c819b0a6423785bf0ba6038a059c1bb019a02cc0dc819f022218e445840b3819a06ec0dc819f0b9602cc20080f928d6433c72641b9819a06fc0cf81b908c21f7c45841b9819a0a64065846f034606e20dfc0cd007a067c08880b308021184a3590cf18bd06ee065846f019a0a640d18111185103360cf85c30222027c06681d5037304442cc80cb0802087c60e419f8196044464640cd813e033420084652812063a066c03d0222032ca3b40b3816606e4065846f033e0a640d18c05182e033460485cb232a4c720dcc19f080200bca5680cb08de067c14c81a301662cec615419f807a02cc06680cb08de02dc0398c79031e186c10740b3819611bc02d8b4901650336065809f019a305459d80cb08de058e14c81fe819b2d2423780b38532068c0598ca08197032c01e8c771e0a0332090cb3b184d03362378015019603346474091879a0242066c0cb182a01cc0658461036603344dd40cb82223c14065846f049d044602d8439080251ea065c05b007a11bc00a80cb01663a32065c05b08ca02cc12484391f5e00ac3928ecd0e521c7c06591a3070e3d4a065c46f002a35f2059c4390c8101ce02d8c1500ae016c05b804f013e11840598465188e00bc2008149245622d4392872b00e61dd42318c931916044461640b3982a11942378c47002a00bc131922b116a1c942df80b300ba322a059c0cb1851027e059805b013d02ce02790cf00b6015c059846f182a005410d40b380b6015c059846508c207840908c051832305c14085c30bd9048696386e5192502ce02780b700b6015c03184650166118409040b382262bdca6882410b421a1405941219852321c0c08c38823730449638c7880e7170c0394095812a1f1205dc21120cd024e3dc8f4a80e708ec615404f80e6016c09080b700ae046c31c82310812100423780bb009e00540ec81b90e4611bc00a80931919013e05d8231009e0994200819e8237016c090823100ae1004237811b002a06e464681630a32024a0b1c121016e016c02b840902c506e661f878f1891) (ReplayFast.packedGroup 6 0x1ac02d84611b9600cc755405b803611bc00e82990016005c00a856900b501ae062801b00ce11bc00a800700fe0402033c017003a11bc00d801500ba489c71d405d802e02ca02dc46f00360054121401780b6005c2e5810080b70174200805b002e00f471284610ad6024c719405d80b6005c0038e1b00ae11841548e6a80b7016c00d825f003a08a404d846f00ba01bc218806727323c4c00f92e517fe1b3a033c05d0136016c03784310036097c00e9227002e064c5df80671eb61c943958ecd0eea01b402c8461224603c403585e502fa05cc07283251b8901b601e819300361f7c6d98e8f0bca01b2035cdcd05823ab202ec05b0036097c00e8229002e00f4003814900d6422c72c8e7508c24e642f28e6b1b5200b402e406b80b60a043e387c50e4e3b34431808880b7016c200801d0036489c00b823508c2342411f806a802f007400b818f00b203142249123022a11840658e0329823622065c017000e37aa00bc0c50196006c003846f003a005c12f8229016e00f401b856f063e535481d8431214209bc5d88477008e40d43e281fb0591032e017801b000e11bc00e801704be08a405b803d006e535481d8431214209bca8e93a8818b007423780c50016006c7828cc6818b006c782801d006e08a412f83d1031e120485040b78bca470204ac00d00f70044894405b803a016c00d406b9a1202549e4405f87e605e200cc46f0032006a02dd2270189013e02f801b803601ea019c49509d1006e035803308c2006c066805b1d52013c9e4406b80b60a7a019c01b08de007414c800b01a1006e02d8e390066006c035801d08de288c02d8d7b00d6016c05b8461287a3aa205bc06b00b600742378a23252a01ba019c01b007a00cc06580b70039032e02d8e8a806700cc03dc06b003a11bc511805b1af500ce035805b003a48e421880cb0066037402c846100f63aa40788173034d02de2a980b681bb01ac02d9294816f016c6e4401b80b6382c035801d08de288c00d80b700de10c402d831f044a4a5c75485532982372200dc0b7003a006c07390cf01b9039e12d801d045201ac02d8cc907ce045c65a803107a20d0c67c401b803a02dc065801b01ce11240c740e7803a006c218805b1c9e4f946e4813b00d5034602d8e0a8197016c68740b780b60074237800b1bb901ae02d80071ce1016e02d92c7019601ac2e8800700ae118405b80cb00b648b403540b78e4e1f1c05b40cb819601aa03ec0071ab901ae003801d08de01ac3c5830480d7001c6ae805b01da016c00e846f00d6016403e800b1bb6118422485531c66448c1688d9880fb016c963801d045201ac02d80d100fa4e6400e8059000e112489180f11b52064c00386fb0a6a39aa071c01d00b2001c2308449273239bc89182d11b59034603580071bd643f400e4087800e386a03ec46100d7016c01e8007258e396202dc0e300b6021c035807d03fa0344a1593c881c7016c043806b01a211bc00e807d0016288c6ed82b71a71034603e846f003a002c51181771c6501f600e846f1446034484a80f301f2038c07386f300fa3d340ca801a80fb03e484a80e70de603cc03e80e281cf03cc07c80e30a260fba03ec01d07a201f2071c0e301cd03e684a812f294103ce00e803d07a23a0a073cde31e9a3622071c1811a7103761e8818e81a3007401992ed01a242549f2801b025e10c406e8d9f0a16484206ec401284d034e200879120a1034600e803325da39349f2801b1b8a10c409d406b803a11bc0438a2300b601ac14c800b1a12328415d8cc680d7336403585c301670534688406b80b60074114806b1a1208d466393990a2611e49328cb280d70074114803708de021c511805b0232411c00f80b30b86183c6888b6120ae0a2c03540b3803a53542188087080251cc02d801d006e40ec083408780b6021c06280d108ca034c06e85130165037600e846508de0a640058007056e34c2069c46f003a0a6400580071ab61bec45840d188de007414c800b0ba2001c0c7803d1cae4f243e387551f8e38fc16a866b1b45032e00e800708de0a640058dea810f016c0628007007a032c06881fd1c32374c70a93c908ca1f140438d4081a300f400380d10b8639cc2318e5881a300743c580cb000e37ac0808d5c81970074019800708de005c976923f1c821f7472c40c5800e33aa059c0070189021e2b2941a8037425412e801a80b711bc043805b03461184180846f003a002c0c7803d0a320a52043cef7035901f612e801d045200f45d68431036a36cc29e8055892a015202dc46100af060c003c00708d600f402b807d08de001c2cc84630211015e02d801d016611bc02b800b031e4e0404340b3803a08d40fb803d1ace01f602d807d08de05fc003407d800e118c043889900f9021e01e80571c4901f6237801d00ae002c0038463031d015e02b805b88c6001a02bc00708de005414f801d000e015c3c580d280af001c231801d00ae094411b818f23264cba02bc15d000f00f400e807d03ee007402d805700fa1e2c0038e29034211bc00587df01a1016e01e800700ae11bc00e807d0f16002c0c78e291d224e040fb8cfa800f00f4003805708de007403e878b0016063c059805b010e0074059846f00161f7c0c78cd301ba337a02dc01d03ee01f2003c03d00ae01f400e805b0f1602cc237800b0fbe)) (q (ReplayFast.packedGroup 6 0x1f40dc817f00da05cc0fa81d90316056c09b8888802f01542cc809b0456062c00b81b3034e067c2bb81370a1e076442685732466056c3f081a905160634a0994b306460f1c0d6810b0df21bac249897512f20ea432940178456100401d80170aca092c139907120d21ccc41a403b81e600ec0ec81dd08e24af201dc22b00aa045401d840102b6143c2b287c30eba04dc11d809d024d096e0dd80551e9a081e03b81d883a7060c0e581d5080205168b881730e6645dc23180b28207143c0814055841611740b582071b920514103805504b6436412d8d0f2636074a12dc46104d905161038dc904b6081c02a8ea908b20514136c4351d15096e0dd820788ce117410381c482bf057c9ba420781e61004056813d02f6427c3ab8126828b05ec9f1405588ba015407c40ed8fc23fca02ac05508ba05aa02ac46300aa081c0a2825b1b6603b423e8d9a84b7096c0758d8884b7026c03784310bc2096c6da922b029254d4163872b1b720a146d8425b805e01442f082c7096e37120a2c20700aa118c0a2829701d609b20a2c46300aa081c14b825b1d1611440a282958bba4aa20a2cf8b0e561dd40a282951f363a3a14ac2951c79096e02a8463040e0a5c1e5845b00a2120c042825b1c650a5e04d806f08620a5c14d829d81d6382a14dc5e108fe1424128923a852f026c03785e11f161cac3ba829705364f541638e8485373e2c3958775028a17842189535058e297c14a8e88852f17840288483052e0b1c7544297813601bc21881451f161cac02884830eea1784a9a82c7052a3ab2103c20703890a5624a9164840f015423182070016039c0628f8b0e4a3b34768827301f5081e02a809b00de118c963929680ab117402a41f181d6331a02ac0550376118c062862501f5034e14380fa80ab118c02e909504ba04bc06981a10062125494b840f0f521a54103853d00aa04ec0ec4055a19e01540d340d3838a097484a812f01a608a429e8349045214f47f681f1208e0b9424a80f10c3d0a2e0b99410845705b411542899bba50f471a41e78d06079a143c5bf0b9e042a131c34104c50a163ba94b48507002c0bf42058aca0812138d4671c3503b60768d9884df055c06f426d9c1603b46ed42658e824482131c273231e2182130c8b911560ab4459425b81da34220d8c17f036204aa0c4c3410311096622c8cd2849f43040bb42438982366a120c14503fd08fe39d80a2847704dc0b68b09282508de3dc8733236504860908c54812f0564130809680eb01d482f406180c200b46194235a09e19f4a4940cf892a033a118d1c3173d08be2018141173e407c3928ecd0f1a16a47a94061989e2b94574806118d908ae0bd8180843f05ac96381ba841f0964047420b88ba0052101c291115d03560dc81b10341001e00380d483ff001c1d041dd800e07720fec0071d4507ee0038e9e83e7001c5eb41e1800e2bc20ecc0071c95075e0038d0483ab001c68141d1800e38020e7c0071681072e0038cc2838b001c6de41bf800e2f820ddc0071d3906e60038c82836b001c73e41b3800e3a620d6c0071d49069e0038dfe8343001c6df419f800e38ba0cec007087506560038e16831f001c7184183800e33fa0c0c0071bf505fe0038c7e82fb001c6344179800e39920bbc0071ca905ae0038e6282c7001c6f4415d800e35620a6c0071b4904ae0038dba8253001c6e0411b800e30da08cc007195d045e0038d868223001c6ca410f800e399a084c0071d35041e0038ea68203001c71540fb800e38b207cc007190103ce0038e9681cf001c6fe40e5800e3a82071c00717b503760038e7e81a3001c73c40cd800e36ba065c00718e503160038e7a8167001c6794093800e3882043c007178501fe0038e8080fb001c621406d800e314a035c00719cd019e0038cd480bb001c680405b800e349202bc0071ae9013e0038d34807b001c6b74033800e35c200ec0071679006e0038d648033001c6b94017800e002c6eb4007800e11bc00d8015002e35f401e9514800f013c2328033003200bc003846f003a0a6400585cb116a063a027c033003200bc003803d08de007414c800b0b96005c69c8d670aa6118469387471af1001e019846f003a013c003878b0016376c01e8e2508c22dbc7194007809e00cc0428017000e00746a4835312b610c46b394d5002e11846bc803316de34e2019c46f003a006401993ff08de007402b82990016172c00c80171a721bbc98e4033845600ca02bc01908de007402d93ff00ad016e00e88ad0065015e00d8017003a00cc9138d488067005c650401980660062027c01d00321e2c043403388ca015a00cc07d002f007400c8553003a11bc00c80590066112489180f108c2013c00b801b002a3aac1608dca809f11bc00e805b0532002c00b804e80b700cc00b846f0036005400e805b003201642308449224603c402e851902923d6c3958765224e3aaa02ec033002e11bc00d8015000e007470f822901c5006601e80170031016e00b801d00ba01642248ed908de006c00a805b00390176019803d002e007401b846f003600540038e5d1c5215a40c7802f0452097c05b90a11d2a3fb428b8fca80b7002c6ef403380ce005c237801b002a01740628033269e01ac02d84611d5615dc728405b802e11bc00d80150ad22eb2019c0c500ce005c237801b002a) (q (ReplayFast.packedGroup 6 0x200bc04100030004204801700c2372c59d8d988083013402a800100822cec1248409002e11f40d8811b08b63a1a020c04100aa00040178409002e035c714911d1bbd035e7088bff0001013602080010812005c0ec804d17fe063a026c02f0812005c59d827901b9010608a805501be0004042826905e2013424681cd0082035c29e907d025e4a0a026c04d08623d649c9824902390136891907d23ea4954097804c81bf04d4128805501be3774000802f0512447412a40df81be2cec000413581be09f4000412184a2067a08dd26d0e4a3b3420480170672465c1398e2881bf037c000802f0812005c74682791c75037e2a980010812005c03080df1676102400b813481bf090c6ce400180c2000408d81210086037c22d8d968243386c06fc02501bd046e030800b024205340ca811b02c5048600080610242425c09541218016037c0308461212e045c0888241019a215c3998727011a095c42381a081bf000c00080df0212002c23081d10e9a037206fc00300c2037c001800108b639ba06fc0431b95000603080010016037c0b19097022d037e06f8001000601840908129029a4f2c399872724ee4cbc246825721720682090c0df0002425c08dc1330aa6093a06fc00100c2044484b81948003000c032806101d6046c0ba81730242010c70f814924ee143c05c80cb00021d843f084ff224a037c0d4411b81d605c408d80eb008600940d2417189e6092405181710006018493b932f091a1c9432580cb1b5905c60be8043000609240a4817302e2116472e417d84ee4f2c39987550ee615ac124823d001e493a0bacd850086374a090c0611b220a3c325411b80c23622051c0a3004e08c40ba40a3824205fc0ba817b098206e42b5828100c2046c051873b25420cdc0be412182ea026c0e9822b024208ac0fa8c750436322422381d303da153c622422b895a074e0e981f500861164633421f8d3205cc28a80b90a0200048b941f583ea074c0218c6a843713040ba41f5843607d4399872724060fd463541f5a2c205d20e9c061187106f6246936682eb074c0018027009205d209ac0611b9502e609a91cc80c302e422c80608363000c6fb41a5802e37ba09fcf731c1d0186001813f00c238340d281ad8806368438641a580c204fc3868725000606946fb419788a254d209ac72501973b3414091968173000c0fd80b90195047e2e090368197018407340b99f161c947668281032d01860308003017207ea04ec00303f50186030870d0e4a3b347a9827308b6000c05c8eab013a032c0f6852f0172000c0168eb7026a3aca065c0a9017301848e1870c8163000c74640a9800638ea04ec44b002e525c2188061005a111c72c822f1ce5018605480eb00c20274635406180c20fd4054c0f9013a02a40b5406180c202c404e80f902d6053c862802d019502c6030809d037202a40bc4061813a018400180eb18de112c0d880b100060184075811e8163018407581bc80c3018404e80eb18da112c0d88c590e1a1c94766885703e9018604e80b901d606b4030844b016106b6075809d0362112c63540b1817202740308251035a157c0a7802d011e3e0c39687290a7a20843a08417296e12349cd80b118ad047e08f8c5a836314bc0d881d3191a053c2af8c91296a1f8422c936f18ed074e0018c8e837b000c64941b188b6321a04ec09b037a06c496381d300de06e404e81f588b231e20e9c09b036201bc0d8843103a607b62f3918883a706f407c41b1837a315c59d81b0837b06f402a41c18a7a0efc0f741bd813608a4185906a836306c4204801701d607ea0d8c409002e323a0d6c5c518ad06368278f971f61060638581d0815f02bc0c0418784ea171440a877f0e223b841588ee50a7a12720aac17904320752093c5c5209e500ca1d41038492009c87792c900263b52059c17302064dd2001c45d002a06ec10380b3000605540a08461004e032e09380c4816702cc00b83550006057c0aa811b08c2050401681270195057e00582bd09a1000e0aa825101e605ec001815482af228c1c9894682ab017498d8206828b3bdc02e4135829e19cc25f412d88860312093c40305dd02ce23380b281ab03dc1e98fe08167117407380f3016603540b98015054206e4128800281ab02cc00b8039089e239c93b40b3802a005c05984a100ba41e484282d503b2035403b81a681ab0b540ec801501aa03440d98051026903560ec801501aa06240da40d5a57a1f8476693751116032a059c0b3024e039c00b80d50886486c2468065036249e43998fb90a1e504a06ac0e700ca005400b80d503621a940af84030199049e08c81cb0d4a060a059c463016605fc08d9323019502ce00b80b320f212340938117054e4c8c0c04127824e04b409b914e825b00248a3412782560bd406840b38166100c0c1801503aa05140e54105a9620cda07fc25103d9037ea5983230c4603fa04ec4351919005e105801680ab03ac005401788ba087c22e801700ba00540dd820700aa055498c403b8532018c0ab83e7020a037c0e081870379005e22e816b08ce082c00b803b1c16094c701403b8076005c77b8127013a393475480491c6605b4131409d9dee0274727812d1c71049e01d82d500a902769ba94290e6500ee6638d09002e4dd439994291a1d005e105845d00aa026c0e9825b002e) (ReplayFast.packedGroup 6 0x26c0018291001a05cc28780250ad60a0447685291c7a48943f787f50ee61cec41b403b98ae026c0018291001a143c012804701661a6414080991c79009602080a9004a00ec006800300020b540c48e50804b0094024800d26aa000c6e5403b808e11640584025808e0094294809b00060a64148800d08b609cc476850f1d55009604d800305320a440128001221a0a64006819325f64ccc13988e926361f62012c003001a3bac64b4017807e1102006c001002e0094006803b190e00047828c8d00a2000402384590a56000c6478c7704ee100c309946b0e66206c6309163013a05640b49273192101460208c568077000400b803b00a2016477b8001008e116478380031c4a366471d84030abe1e343f0806d26363842036c67d02a201ec277935b1c3501660208e3880a33c14000403b802e519c01d905f0e7609dc14c800301360a4443582dc807700040238459004a000c0008f071e0a373c74893231d5d005e03680410076005c006800100a200fc20d853d00b2376a036c0410076005c0068047089601466f58c4701fa376a020cef7000100ee3da8000801b003401d829d008d00ee000826b25f5003602380eb08a2000422c800d0a7a3bf401d84010806379a01dc001008e00ec2af845125f60914075878d101a010495485bf2636160433e8de280834bec122855f0f1a2034a768e0e8077011c075801780063832006c04701d6114422d84590006005c0cb92a90b7e003401d917b1bbd00ee00092fb048a157c2bf88271be900360008047221a04bc97d824508021154201800d1bce15fc6f981b11baa192c406881304ee123476687ed0eea02942d984f909d5005e000910d025e4bec1228e0d002e100c6f984d51bf1005e2af878d101a04fa000c0170002343c023804100764e3c29e800300a2065c0008d1119b201662e280a0807701b401d405180a201b4023804101d6005c00180011a1e3444675804308b20162036c06d014601d400b80030002343c66c80951a2101d600180011a2200040238041032e100400b8d0f1a26157c03a406d8802010400b8003008e0004028817300da065c6888d0f1a26157c803922480db014400b8003000201b468a829319b901b600b80011a1e014400082a519b1014602380b90083000402080cb00a20124036855f19d60cdc39d939e8147000466380a31a11010602080cb802e000468740418002000c688804708b6010202cc00119ee2efc689908301d9010602384590002497402c804120e6334a020c0590002497400186130e6601040008ee91815010630987330081016606e80cb0abe011c225800100b24dbc07a87e1198e14f429784170a46344a07ac55f008e00049b7880d198e3dcc2978d128197000468480470086000465980cb0fc2011c2258147227203a6246807d808a106203ad1531ef1005e0018001002e3424030c45b008d005e030800119b2011c1fa800119d6005c030805500ea011c000845900fa1e0460840178002005c2878cc6802f01d404d80610522005c03080010502011c1fa8cd1197e4f2c0b987370fe2489467880998a5223b200bc0610132011c0008cbb02e6005c12c40998802000402380990ad60cdc39d845922c2330204cc223279501860008061008e116c04c80dd80023422064c7a5080600ac21a80dd05be4d8c332885d081e14cc07a80c8813315ac04c80e90d4a041402380010076010c65940e9809215ac1408047000205ec052873b066e33ac2f38001043a331a04cc047000202640b981f100a102e60758001198d026604c8047000202e40cb8017182102e614080990172000400b8cfc8173489411f87f481331164023405f8bca0fcc29680b700be05940cc80990d0e0794104409d8abe047a023c0470172027406fd0cf040d0276073809d001202e203dc4010abe037a004c009001a01ec004c55f046e0bac004875d1fd5037e8a9920881af062c10140958abe09dc04a80d6817302e40dd40dd886a104206bc16d0f720a3205ccf05008d028e012845b008d0096051845b01f64f94012845b0389009601280a3057e116c2928495006202e40ec813b0862089423093f8817304f4056815907ce070c0e3816901e21d4a051c45b000607ec051802500fb100403e40a388b60a6402a80f880fb088c82f407580023442036c00100c3000c6884059800233da028c0011829009622d8024808300041844025804a0004020805d1dee014404e931b01f601d40ec4051808e08040dd404780020172020c02502be03e2012c02500770004675402582d603ac0128ef71c3500967828c6b1ce20a641384001804a0004023402580c20714000805103c20104051856b004a077c824806d03b201f429281130075014601382310081011e22d80a280830004051845b01390006001804103f6000411480410ad6011c9cc805120921e0c1534051822a08a4137804d83be0762023c04100c20712020c459008203ac0018e8d0e9a3832020c04108b601840268dc5009a014473584511e92011c91587251d9a4e7a028c0eb1c0501360288001032e03ac030804d043e36242a98df480a300040cb80eb00c2014402680592a86362202cc173223e4cdc912404d9cea383c01780b8808303ac03080431b12010c22d864b091a018493b8dc4802f0a0407486548003005c02c84491e92)))) (q (q (ReplayFast.packedGroup 6 0xb54082409380da17149b984590a7a07ac058406d9dee000a028c017024e037200bc55f002e01440498f0700da19f40a18ef702a2032420084952a01024e00b809280a3005c049805104320372049cef7023d014633e855f1df6091402885810b7e0872028d3151019005e028813d002e01b698d80dc802f413c11a880d091a125484180a1002e02c2028c1051e0e0032000d2fb04ba1bd40198001089a3bf429e921b091a443409792fb048a157c0288e110cfa524c2c140518066000422692fb048a019407580510019000697d826700da1004049803308b603ac97d82450132000408f946b01ad026606394151c990006049803308b2143c000818d281a02e2000c09900024432036c099012600cc88684590236056c03640998066116c07584590abe002404c80b3023a100ca024099806603ac22d800901760032049c25d25f501b605980d90192100ca3540519dfa14f490d848d01464434770812f08b6204c8ab8008806300c40ec80f9006601447fc8a23013901862b5936e80a71ffc9ed405181f2018424680330f1601740b38a2302d612840288053022249bc080405381f201840198a2302d612840a580530f163e6c053405380c212340c981a100da48f2028c05d029603e40198167144605ac03084a108c201440d081fd035a06d2028c0f900661e2c0b38a2302d6052c03084a100ba1234028818f0252095c016870d1f4206641cc405181f200cc3c58167144605ac230805d00c21284246855f00a2024c08884031f4200b40be819b2479014607c803300ba059c0308193144605ac250846100a2095c2e2932f0e5e069407c8033144605ac997872d0efe113c01b8061091a014c01680991f1e0e620b3c05d0062076413480f9108e05ac0a5814900c2123484e853d00661e2c2b8414b81f200cc00a8a2302d6052c0fb805c8297052c07c8033002a288c0b58061094207120a5c0f900c21c3439487410e561dd4016848d224247240cd8fa082430f4c0724099805a018424680330f16021c04782650e51021e1248120806300c407c407988ca021a018c03100c21284019878b02d64ffc07d8099006500c603c834f032606240a58167006200cc3c5834f108e20fa0c4c03327fe027203cc0330f16091409b80791df605aa09bc24d048e019a04cc16b1446005404c409d83ee05aa03cc193081200c60b58079006607140188465013900c624a813714460054119803103ad027607c93f90e8501e62cc813702d6027407c803300f2288c24682330312143c89c816f0fd648543978f5b0231062604e80f9006605ac5118233026e062408c812b1eb6118439781a58caa03320c4c09d01f205ac09b859900f212340c4803180623d6c7d0923d03331ca40cd8264831305ac04e80f90066288c119805c813b05ac032809d038a38243a193f908c203ca04ec09d02d505f68aa912082f7143c335816f2255000600086f282eb00041a94173800230aa0b8c001039d05b60008d6882d300046af41658002352a0b1c0011a7505860008b3882bb00040ae415f800234a20acc0011a3505460008d1c829b00046b5413f8002348a09ac001184904c60008d3e823f0004696411d800234c208dc0011a4104160008d2681fb0004695405b8002016a07ac0011b0503b60008d3c80af000402b40dd8002354a06cc0011a9d035e0008d2e809f000402740cf8002358a065c0011ac103260008d40818f00046a3403d800200f205cc0011a8502ce0008d56816300046b340ab800234ca054c0011b0102960008d7c8147000461440a18002357204ac00116690076000801c8037000400d401980020062030c0610066025403c409b8cfa0dea03cc0330f1603ec03c805d013615ac03080330f16002c1248141014223cc39687250e223b94009878c8143058c0178122813b12540e2409b80c201e404c81d900661e2c00581d1021e075c4798a23006e09240a487250e521cac76487410eea033c09482f1022a073406c853d01561a34927810908c2186204cc0330f16002c3fe81d103ae23cc3928ec900661e2c00581d128ba11a40844095802a288c0b5407980c200cc9ff816a80c300cc3c5800b00a600e4030910d083e3bec98d81db03c601e4063816080c342e4019878b001603ec07381bb00ba095c0a4808d0e5a20547bf853d1dbe00cc02e878b0016039c85c80fb03763e6c07280610b7e1adc233810a80f7053c0ff40758396143c0c1406d834e143c0d94061a17200cc0fb8f7f0a7a0184019878b001603ec07381bb00ba23cc12b820c80c300cc3c5800b03a2075c0c781fd11e6204410a40598376031484181fa80a309040284021804200540dd85cf01f5014609881188067000401940499f2e513a023c0011afd0106000855f21061e342008d56807700046504025800235ea006c0011a7100260008d7880073524000c0011dee011c02080090bc6526c0308003190e01840018be300760094006804910ae1cd43d8871f0e66011c0288dc500860324735405180c20124004800d0006011c8ad83f51cd50106030803b004a003413b800300810126023845b0006011c22c8e8280830104756400980c200240018ea88083146c1e992e8807701840018e3280130094004800c8007003401d802502e609dc27980030326026c06b403b808e000401d92fb048a) (ReplayFast.packedGroup 6 0x66000878b109e007c049801d00ae06fc0178107003214340ec8025021e0f8c1d281bd025100960128685013900ce000856b0f16213c00f801d005e03949b781df0a1a1f840ec91c9091a42e49b3816b07c60712017c00104be007c049829900c6007404285e50a5a0fcc383805f016e044c11082272565007e004801f01cd009614c806304be011485c83ff01b6127a00fc009003e005401281fa803f00240dd8093001203cc000878b00ae0074099802701121c9476480090cd6007c2b2936f08ca033200fc0010012007c0b580450f16015c00e802702de04cc044872b0eca1c94764872d0e22128409281d905e2143c31f401f8012102400f40258012024c0798001003a1e2c02b80270ad604cc04f401f803a4b1c0b5401d8002117c0a2401b88d6000200cc1090cee09349e0401388ca0002008d4250375003601380528013117c0004005804e4fba001c88711060ab44404001800a00cc0008047002200ec7828ef71e0e0094001800d0ce6146c1e980130d220fec55b85210012062c0b78a2080270b5400240118066006400080470066166400980eb001a00443178002802300cc2cc80132a860012000c0010066009410585e32936004a000c033000a010c0008ef7032e00ec02b801308c60102000c033002200ec000801988ba0292008c0330022001401a80eb0086006408e80c90292095c046872d102a02bc065904f00ee036200cc02f006600442288005022a03ac0068003239a095c396877f052a4aa404085bf042601cc1584011806614a4002804300ae004c02785dd00220a5498184310032003400180b10292473412b911327261cb439483210a7a12343cc871f04261994078927d05ca0bc404d80dc802300440348004802f45d4a27400580da00cc22e8009002e001408280a11dee00ec0a78033002601bc21880eb032e00dc1148ed9010203c400f8245247614342878130800b004c004801700660144002811b01fa057c07580010abe056400d803a800b004c032803301d611440028161012a032c064811d02d2143c0a380010076025c12b801d1db614a40f486790ce21c94248924d2106101c43e8f1503390016009803301d6016c01d910d000a04bc41787e1042210048bc80a880b712540a7805b00c2297c076405b94be058a028cf05007600cc0098009002e014408d80fd02a200bc07581590292016a028cf050076014406580c90e1a1cb43928711085e15ac874824920dd0146009803301d63c1401d802d092a02d200bc00900a2005c01980af08b2053403e803b1e0a00040b6407d815604fc01980130c9612349c34051802e00cc22e80330026019422c8050802f00cc22e807d091a02cc01d80330026443409780eb1e0a100c00b80ed0152520489c40b3806602cc07580128167123405980b90806143c05d923d01f902ee9ed87e10a1e493491e815e8173100c0ac813902c502ce019844b0166153420d40b580a60564002923c816700e4009407d8066112c03e40af88ba00ca051c1911e7602d204fd1c72131025e0678f9b02d1010605882e1014100f6128803c8027015c05280970076004c4de8033013e1c9422c8040813f1c948418043013e116409f409f88961cac3ba80e90076053c00284ea802700940198057014a025c01d84590162040c32a800300261cbc0f691cf00190276134854d0b2d025e05280179e0a005c012407785e2061a030c55f080200bc19b924d2a021cbc3d1808f0af6104a02bc05701f1016e124812280af117c051404f805e009c635403d8aca52a2003c141000d00769978eed2965006e0a4934a8033112c050401180ee0372002c509000a117c0088019003a179c23f82991e0a006a00ec45f08ba0294075845f0146000c78281030075006604e800508be11740088019003a00ec027803c80a303ac09a404f8022001422c845d08be02940588003016603ac051403d81520594075810302e5007622e845f004a00040524019803203d4054852f0896032c9638ef70075006602382990a5e17a421880190037004c01d40199e0e005c04b815f1c9e04ec10e8168802710c422581748023001422f80930012001422f850f001900160498011000a00f4287804e800b024c0028011013a11ac23280af014d00460198011000a02742358465002607f40ea8f07034202b400c815503b2490c77b819e8033002c35787950345004e06f805c8023002c07c8027000a0184028801d02e2006400d856504a2118c02b92c702ba110c842805b029e4154177872d0e521cac00984070022101440a87110e821dd411e827f04f602e427086710cf2030c04f80c0817313bc25e858280a3002c07c806108ca0312005c05100150186002802708060b0c0dd400580c203ec0308005001603e4782805d041601d608181fa800b024c0028f0500e9001604980f30126018405d803308ca02e4201820b0a1e074412482750ad643a48348725000a4b2205dc41d020102e6068850f054d02be057850f0301018604e80e500a203e4782803308ca082c33181d900ba009c1268153011e1c940fd8061018902ce7d28f86813b024c28680f30a1a117c0044099850601440bf409388d201b622d803280a31e2c019401f803e07047f640178066000603680510126000405180a10056100400b855f013203dc24a817c8133)) (q (ReplayFast.packedGroup 5 0x1adc073821903b21a4433a83cd157a0d141a08aae807f003c004802500b601340d3821903b202b4921801b03f9003e00481bb001200c4007804f08ce05ec079400f801200c40228043001200c4012801d001e01bc0fd400f83f600c4109800102d6013c01f80250b8a019c218806b22221c7439080710ee61dfc42f943b001e07240ec8267085607bc09780be80d700c4025812c80cf00942e28213000205ac35b803f0836486c29e854700a600dc07181f300e61dec033943b078a0764133806b098e079c24f4073a2a20092037c2750b8a0ac43bd877d0ee61c7c80c885e808b03dc0274043801200040c9816b004a418477d804502420104488802101c9007600e82451e05007600e8249003a0944021401d9a1e092c00e406d8bba06ea035c95712aa0ab44a940698062072a033c5c504ea092c1594057889e015a028c05100ad00e601c805680c3018401240658d6e028a031c6e30c05001e002800680b32044012405581260262027c0050389013600281a0807700140954033800a04a2015c0050231009e0028116803f00c40d34019809e06ea002c00500260312005c025001601d402b4005804a001416a80051e0a006c20181d9037651ac0fd400580ba00140738031004e108400c801f2542473402c8724803f006400280e70062009c0b591cd0e4a08440fd4019800a039c00a840301fe06ea002c01902d6001435b809308063c1c9508355008e07642df802b03aa022c00f402ba54206ec950800b00ae009c04980050d6e011c2df835503b20774107872d0cfa4d22002c0190016015c0028f07254200ac01d810300d500160498033000a013478381d4809b19cc04984031e0e007c0268082800b015400281ba8067010402340058aca002c02b80930ce60184019803b0a1a0d540ee800480c3002c02b8027012601347cf402b802a4a840874019881200040308113081200047838421002a002c02b84350056012c296838103b2018c0ee845309b2129400c84270f5e1c9c047822d03ad018e0058057086a12340008f07070207749c9805c80c3024c020802301c9017e000816a80b700040bc4019803204da02ac019010d014e00c80a680a3006402a404f8032034a026c019050d011e00c810a804300640104001800200640d1404580324cca021c0191c71010600c80ee807700640ca4037803217ba01ac0190be100ce00c8100805f00641fd4025803203ea00fc01900cd007666c80198002117c00d800108ca000400c878b00ae00740138059248e06ea00cc09301e6007400c804d0002006401980790f16213c00f801d004a00bc0bb821100fe0f8c3d181850199) (q (ReplayFast.packedGroup 4 0x5c0d540078ce600942e7800101260074008850d1dde001c0074011812601540c180290409000e01786b7000e000c0088019000e0082019c103006500860108093004a005401a402184d2008201bc51b01a9008612280210a721cac3ba8015000600940ec86770936229c2c580931146172408440118082228a001c02f012600940018015002200d60c181d70a1a172434c8269117a076440e881926610046001801501260094008803b0212172413a826901220762008c245004204bc29c872b0eea000c24d826903b1003e01281d50306173c0248fc48007006c35b805f025e00d400886050716000c00740118d6e00d4008812f02ae1adc01a801103f10086010802f9e0a0002010c6b7005e024c010402f848a00bc097809300a21adc01b803100d2009c82a872b24761dd40b584eb0072015c473402f8126009435b8037007e07640ee83cd13a60144017403f8d6e00dc13486b70082006400389f6806f0144155402180a214c200cc01b0021000e001866f0726055c44a87c10db6018c452400386b2024c01286b70a62133c2628021072a0e3c00c8002804318b47c0400f804224440ab86d71269000e0c98025035e06dc26784c51f0218b4494800304c2038405e88fc80030024000816b0036024c01f800900b200dc007802500a6) (ReplayFast.packedGroup 3 0x24c00480011e0a01740048003004a000400a80310066000c0048031000a00340794005801200042468495217205aa000c0010012024c00d805280070024001802f00b9000e001804f00021c340498015008e004c3928041002a01b432b80c48007002c00480e68003002435b80410126000400a8023042e043403240018002009400281d5009a000c00f8037034d000e002804d000207540168003003a4154392872900a221a400981b5015a290c025936f04721c3a002c001004a19cc002802b04ae3e6c013856500c1001601285cf00020014003800f039600b403d803c801f19cc01285cf028e146c01883d301ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33791 : (runProg 6 (evenMask 217) (s33791,get4 s33791 0) p33791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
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
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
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
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h21 h38 h46 h52 h72 h77 h82 h85 h103 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u44 := (R u108 Z2223 108)
  have u45 := (R u46 (R u37 (R u13 Z2285 13) 37) 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s33791 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3783,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z954 27),Z5180,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6706,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2932 121),Z7466,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z4735 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1164 21),Z5579,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2064,(R (R Z6859 u52 52) u116 116),Z2064,Z2064⟩,⟨Z3186,Z7775,Z3186,Z3186⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4838 u8 8) u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1379 91),Z6030,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z7012 u52 52) u116 116),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,Z3311⟩,⟨⟨Z757,Z5079,Z757,Z757⟩,⟨Z1530,Z6450,Z1530,Z1530⟩,⟨(R Z2777 u38 38),Z7170,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z1016 82),Z5266,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1765,Z6737,Z1765,Z1765⟩,⟨(R u57 Z2951 57),Z7652,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z4763 u8 8) u72 72),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1206,Z5658,Z1206,Z1206⟩,⟨(R u108 Z2158 108),(R (R Z6897 u52 52) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z3239,(R (R Z7814 u52 52) u116 116),Z3239,Z3239⟩⟩,⟨⟨(R u13 Z619 13),(R (R Z4865 u8 8) u72 72),(R u13 Z619 13),(R u13 Z619 13)⟩,⟨(R u27 Z1399 27),(R (R Z6088 u52 52) u116 116),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2466 108),Z7043,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3357⟩,⟨⟨Z793,Z5098,Z793,Z793⟩,⟨Z1553,(R (R Z6518 u52 52) u116 116),Z1553,Z1553⟩,⟨Z2811,Z7245,Z2811,Z2811⟩,Z3620⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3862,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5430,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1845,Z6784,Z1845,Z1845⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7693 u52 52) u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z481,(R (R Z4784 u8 8) u72 72),Z481,Z481⟩,⟨Z1238,Z5752,Z1238,Z1238⟩,⟨(R u108 Z2259 108),Z6937,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3269⟩,⟨⟨(R u46 (R u13 Z680 13) 46),(R (R Z4894 u8 8) u72 72),(R u46 (R u13 Z680 13) 46),(R u46 (R u13 Z680 13) 46)⟩,⟨(R u21 (R u13 Z1455 13) 21),Z6139,(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨(R (R Z2565 u18 18) u52 52),Z7108,(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩,Z3415⟩,⟨⟨Z826,Z5127,Z826,Z826⟩,⟨(R u91 Z1597 91),Z6570,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2861,Z7270,Z2861,Z2861⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3890,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1135,Z5487,Z1135,Z1135⟩,⟨(R u103 (R u101 Z1995 101) 103),(R (R Z6835 u52 52) u116 116),(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨(R u57 Z3106 57),Z7743,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4811 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5970,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u46 Z2341 46),(R (R Z6988 u52 52) u116 116),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3288⟩,⟨⟨(R (R Z720 u77 77) u110 110),Z5039,(R (R Z720 u77 77) u110 110),(R (R Z720 u77 77) u110 110)⟩,⟨Z1509,(R (R Z6219 u52 52) u116 116),Z1509,Z1509⟩,⟨(R u37 Z2706 37),Z7135,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3469⟩,⟨⟨(R u82 Z921 82),Z5159,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1642,Z6624,Z1642,Z1642⟩,⟨Z2895,Z7434,Z2895,Z2895⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3789,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z977 91),Z5184,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1712,Z6716,Z1712,Z1712⟩,⟨(R u121 Z2938 121),Z7482,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4751 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1182,Z5588,Z1182,Z1182⟩,⟨(R u121 Z2100 121),Z6875,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3202,Z7790,Z3202,Z3202⟩⟩,⟨⟨Z596,(R (R Z4846 u8 8) u72 72),Z596,Z596⟩,⟨(R u91 Z1383 91),Z6044,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2435,(R (R Z7027 u52 52) u116 116),Z2435,Z2435⟩,Z3316⟩,⟨⟨(R Z771 u77 77),Z5085,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1539,Z6475,Z1539,Z1539⟩,⟨Z2792,(R (R Z7198 u52 52) u116 116),Z2792,Z2792⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1027 82),Z5337,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R Z1788 u39 39),(R (R Z6744 u52 52) u116 116),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u57 Z2956 57),Z7658,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4767 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1214,Z5670,Z1214,Z1214⟩,⟨(R Z2194 u44 44),Z6905,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3247,(R (R Z7843 u52 52) u116 116),Z3247,Z3247⟩⟩,⟨⟨(R (R u13 (R Z642 u5 5) 13) u45 45),(R (R Z4872 u8 8) u72 72),(R (R u13 (R Z642 u5 5) 13) u45 45),(R (R u13 (R Z642 u5 5) 13) u45 45)⟩,⟨(R u27 Z1404 27),Z6094,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2478 108),Z7050,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3375⟩,⟨⟨(R Z801 u8 8),Z5103,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1566 27),Z6526,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2819,(R (R Z7253 u52 52) u116 116),Z2819,Z2819⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1098 21),Z5441,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u108 Z1853 108),Z6790,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7703,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z488,(R (R Z4792 u8 8) u72 72),Z488,Z488⟩,⟨(R Z1248 u72 72),Z5803,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2263 108),Z6943,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3273⟩,⟨⟨(R u46 Z686 46),(R (R Z4900 u8 8) u72 72),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R Z1496 u77 77),Z6158,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2584,(R (R Z7114 u52 52) u116 116),Z2584,Z2584⟩,Z3433⟩,⟨⟨Z830,Z5132,Z830,Z830⟩,⟨Z1618,(R (R Z6586 u52 52) u116 116),Z1618,Z1618⟩,⟨Z2868,(R (R Z7287 u52 52) u116 116),Z2868,Z2868⟩,Z3691⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z3991 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u82 Z1139 82),Z5509,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u103 (R u101 Z1999 101) 103),Z6840,(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨(R u121 Z3138 121),Z7747,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4815 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1330,Z5991,Z1330,Z1330⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),Z6996,(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,Z3297⟩,⟨⟨Z724,Z5061,Z724,Z724⟩,⟨Z1514,Z6314,Z1514,Z1514⟩,⟨(R u37 Z2714 37),Z7142,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3508⟩,⟨⟨(R u82 Z926 82),Z5164,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1647,Z6682,Z1647,Z1647⟩,⟨Z2905,Z7445,Z2905,Z2905⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3813,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z985,Z5189,Z985,Z985⟩,⟨(R Z1735 u38 38),Z6722,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2942 121),(R (R Z7639 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4755 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1197 u85 85),Z5597,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u46 Z2124 46),(R (R Z6880 u52 52) u116 116),(R u46 Z2124 46),(R u46 Z2124 46)⟩,⟨(R Z3208 u110 110),Z7794,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z603,(R (R Z4855 u8 8) u72 72),Z603,Z603⟩,⟨(R u91 Z1388 91),Z6066,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2443,(R (R Z7032 u52 52) u116 116),Z2443,Z2443⟩,Z3326⟩,⟨⟨(R Z776 u77 77),Z5089,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1545,(R (R Z6480 u52 52) u116 116),Z1545,Z1545⟩,⟨(R Z2801 u117 117),Z7228,(R Z2801 u117 117),(R Z2801 u117 117)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3839,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1044 21),Z5401,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1818,Z6753,Z1818,Z1818⟩,⟨(R u121 Z2976 121),Z7665,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4772 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1224 u8 8),Z5713,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2203 108),Z6912,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3260,Z7848,Z3260,Z3260⟩⟩,⟨⟨(R u13 Z672 13),(R (R Z4882 u8 8) u72 72),(R u13 Z672 13),(R u13 Z672 13)⟩,⟨(R u91 Z1425 91),Z6122,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2485 u110 110),Z7072,(R Z2485 u110 110),(R Z2485 u110 110)⟩,Z3382⟩,⟨⟨Z809,Z5110,Z809,Z809⟩,⟨(R u91 Z1580 91),Z6536,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2829 u39 39),Z7260,(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3877,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1105 21),Z5454,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u108 Z1862 108),Z6820,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7728 u52 52) u116 116),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z501,(R (R Z4801 u8 8) u72 72),Z501,Z501⟩,⟨(R Z1252 u72 72),Z5848,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2267 108),Z6972,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3277⟩,⟨⟨(R u46 Z690 46),Z4906,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1501,Z6176,Z1501,Z1501⟩,⟨(R Z2588 u116 116),Z7119,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3439⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z5137,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1623,Z6596,Z1623,Z1623⟩,⟨Z2875,Z7291,Z2875,Z2875⟩,Z3697⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4107,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1148,Z5521,Z1148,Z1148⟩,⟨Z2028,Z6847,Z2028,Z2028⟩,⟨(R u46 Z3166 46),(R (R Z7763 u52 52) u116 116),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z565,(R (R Z4823 u8 8) u72 72),Z565,Z565⟩,⟨(R u82 Z1350 82),Z6000,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z7000,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3303⟩,⟨⟨Z729,Z5067,Z729,Z729⟩,⟨Z1519,(R (R Z6333 u52 52) u116 116),Z1519,Z1519⟩,⟨Z2754,(R (R Z7148 u52 52) u116 116),Z2754,Z2754⟩,Z3517⟩,⟨⟨(R u82 Z931 82),Z5170,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1651,(R (R Z6691 u52 52) u116 116),Z1651,Z1651⟩,⟨Z2909,Z7453,Z2909,Z2909⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1010 u18 18),Z5213,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R (R Z1760 u97 97) u102 102),Z6729,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u57 Z2947 57),Z7647,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4759 u8 8) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1201,Z5607,Z1201,Z1201⟩,⟨(R u108 Z2145 108),Z6889,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z3219,Z7809,Z3219,Z3219⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4861 u8 8) u72 72),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1393 91),Z6084,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u46 Z2450 46),Z7036,(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3341⟩,⟨⟨Z783,Z5093,Z783,Z783⟩,⟨Z1549,Z6487,Z1549,Z1549⟩,⟨Z2806,(R (R Z7234 u52 52) u116 116),Z2806,Z2806⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1060 21),Z5422,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨Z1831,(R (R Z6760 u52 52) u116 116),Z1831,Z1831⟩,⟨(R u121 Z2980 121),(R (R Z7682 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z459,(R (R Z4780 u8 8) u72 72),Z459,Z459⟩,⟨Z1231,Z5737,Z1231,Z1231⟩,⟨(R u108 Z2253 108),Z6916,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3265⟩,⟨⟨(R u13 Z676 13),(R (R Z4887 u8 8) u72 72),(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u91 Z1429 91),Z6131,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2529 121),(R (R Z7078 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3388⟩,⟨⟨Z819,Z5114,Z819,Z819⟩,⟨(R u91 Z1590 91),(R (R Z6554 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2841,Z7264,Z2841,Z2841⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1115,Z5474,Z1115,Z1115⟩,⟨(R u103 (R u101 Z1985 101) 103),Z6826,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨(R u108 Z3090 108),(R (R Z7737 u52 52) u116 116),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z509,(R (R Z4806 u8 8) u72 72),Z509,Z509⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5870,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2271 108),(R (R Z6978 u52 52) u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3281⟩,⟨⟨Z711,Z4975,Z711,Z711⟩,⟨Z1505,Z6202,Z1505,Z1505⟩,⟨(R Z2642 u116 116),Z7129,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3446⟩,⟨⟨(R u82 Z914 82),Z5153,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1635,(R (R Z6615 u52 52) u116 116),Z1635,Z1635⟩,⟨Z2888,Z7429,Z2888,Z2888⟩,Z3719⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4527,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u21 Z1160 21),Z5538,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),Z6853,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨(R u46 Z3175 46),Z7771,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨Z582,(R (R Z4828 u8 8) u72 72),Z582,Z582⟩,⟨(R u27 Z1372 27),Z6018,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2392,Z7006,Z2392,Z2392⟩,Z3307⟩,⟨⟨(R u13 Z738 13),Z5072,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨Z1525,Z6338,Z1525,Z1525⟩,⟨Z2768,(R (R Z7163 u52 52) u116 116),Z2768,Z2768⟩,Z3545⟩,⟨⟨(R u82 Z935 82),Z5175,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨Z1655,(R (R Z6696 u52 52) u116 116),Z1655,Z1655⟩,⟨(R u57 Z2926 57),Z7460,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z967 91),Z5181,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6711,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2933 121),(R (R Z7479 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4740 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1167,Z5583,Z1167,Z1167⟩,⟨(R u57 Z2067 57),Z6860,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3188,(R (R Z7787 u52 52) u116 116),Z3188,Z3188⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4839 u8 8) u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u91 Z1380 91),Z6034,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u103 Z2416 103),Z7013,(R u103 Z2416 103),(R u103 Z2416 103)⟩,Z3312⟩,⟨⟨Z758,Z5081,Z758,Z758⟩,⟨Z1533,Z6462,Z1533,Z1533⟩,⟨(R Z2778 u38 38),Z7172,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3564⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3825,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u82 Z1018 82),Z5273,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1773,Z6738,Z1773,Z1773⟩,⟨(R u57 Z2952 57),Z7655,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z4764 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1208,Z5659,Z1208,Z1208⟩,⟨(R Z2168 u110 110),Z6898,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨Z3240,Z7815,Z3240,Z3240⟩⟩,⟨⟨(R u13 Z621 13),(R (R Z4866 u8 8) u72 72),(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u27 Z1400 27),Z6089,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2467 108),Z7044,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3359⟩,⟨⟨Z796,Z5099,Z796,Z796⟩,⟨(R u27 Z1559 27),(R (R Z6519 u52 52) u116 116),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2813,Z7248,Z2813,Z2813⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5431,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u108 Z1846 108),Z6785,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7694,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z484,(R (R Z4785 u8 8) u72 72),Z484,Z484⟩,⟨Z1240,Z5783,Z1240,Z1240⟩,⟨(R u108 Z2260 108),Z6938,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3270⟩,⟨⟨(R u46 (R u13 Z681 13) 46),(R (R Z4896 u8 8) u72 72),(R u46 (R u13 Z681 13) 46),(R u46 (R u13 Z681 13) 46)⟩,⟨(R u21 (R u13 Z1461 13) 21),(R (R Z6154 u52 52) u116 116),(R u21 (R u13 Z1461 13) 21),(R u21 (R u13 Z1461 13) 21)⟩,⟨Z2573,Z7109,Z2573,Z2573⟩,Z3417⟩,⟨⟨(R Z827 u72 72),Z5128,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1598 91),Z6572,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2862,Z7271,Z2862,Z2862⟩,Z3670⟩⟩,⟨⟨⟨Z139,Z3891,Z139,Z139⟩,⟨Z1136,Z5490,Z1136,Z1136⟩,⟨(R u103 (R u101 Z1996 101) 103),Z6836,(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨(R u57 Z3112 57),(R (R Z7744 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4812 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5986,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 Z2342 46),Z6990,(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3291⟩,⟨⟨(R (R Z721 u77 77) u110 110),Z5041,(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨Z1511,Z6222,Z1511,Z1511⟩,⟨(R u37 Z2708 37),Z7136,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3470⟩,⟨⟨(R u82 Z922 82),Z5161,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1643,(R (R Z6673 u52 52) u116 116),Z1643,Z1643⟩,⟨Z2899,(R (R Z7440 u52 52) u116 116),Z2899,Z2899⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3791,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z979 91),Z5185,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1726,Z6719,Z1726,Z1726⟩,⟨(R u121 Z2939 121),(R (R Z7483 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4752 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1183,Z5590,Z1183,Z1183⟩,⟨(R (R Z2112 u97 97) u109 109),Z6876,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R Z3205 u110 110),(R (R Z7791 u52 52) u116 116),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u108 Z598 108),(R (R Z4847 u8 8) u72 72),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1384 91),Z6058,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u46 Z2437 46),Z7028,(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3317⟩,⟨⟨(R Z772 u77 77),Z5086,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1540,(R (R Z6477 u52 52) u116 116),Z1540,Z1540⟩,⟨Z2794,Z7199,Z2794,Z2794⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1029 82),Z5338,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R Z1791 u39 39),Z6745,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u121 Z2973 121),Z7662,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z406,(R (R Z4768 u8 8) u72 72),Z406,Z406⟩,⟨Z1216,Z5685,Z1216,Z1216⟩,⟨(R Z2195 u44 44),Z6907,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3257,(R (R Z7844 u52 52) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R (R u13 (R Z643 u5 5) 13) u45 45),(R (R Z4874 u8 8) u72 72),(R (R u13 (R Z643 u5 5) 13) u45 45),(R (R u13 (R Z643 u5 5) 13) u45 45)⟩,⟨(R u91 Z1421 91),Z6098,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2479 108),Z7051,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3376⟩,⟨⟨(R Z803 u8 8),Z5106,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1570 27),Z6533,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2821,Z7254,Z2821,Z2821⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1099 21),Z5443,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u108 Z1855 108),Z6791,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7708 u52 52) u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z496,(R (R Z4795 u8 8) u72 72),Z496,Z496⟩,⟨Z1249,Z5813,Z1249,Z1249⟩,⟨(R u108 Z2264 108),Z6944,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3274⟩,⟨⟨(R u46 Z687 46),(R (R Z4901 u8 8) u72 72),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R (R Z1498 u77 77) u85 85),Z6162,(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨(R u82 Z2585 82),Z7115,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3434⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5134,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1620,(R (R Z6587 u52 52) u116 116),Z1620,Z1620⟩,⟨Z2869,(R (R Z7288 u52 52) u116 116),Z2869,Z2869⟩,Z3692⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z3995 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u82 Z1140 82),Z5510,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u103 (R u101 Z2000 101) 103),(R (R Z6844 u52 52) u116 116),(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨(R u121 Z3144 121),(R (R Z7759 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4816 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1331 u18 18),Z5992,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u46 (R (R Z2351 u38 38) u45 45) 46),(R (R Z6997 u52 52) u116 116),(R u46 (R (R Z2351 u38 38) u45 45) 46),(R u46 (R (R Z2351 u38 38) u45 45) 46)⟩,Z3298⟩,⟨⟨(R u13 Z725 13),Z5064,(R u13 Z725 13),(R u13 Z725 13)⟩,⟨Z1515,Z6316,Z1515,Z1515⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7143,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3509⟩,⟨⟨(R u82 Z927 82),Z5165,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1648,Z6688,Z1648,Z1648⟩,⟨(R Z2906 u116 116),(R (R Z7449 u52 52) u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3814,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z989,Z5190,Z989,Z989⟩,⟨(R Z1737 u38 38),Z6726,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2943 121),Z7640,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4756 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R Z1198 u85 85),Z5601,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u46 Z2134 46),Z6881,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R Z3209 u110 110),Z7795,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4856 u8 8) u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1389 91),Z6068,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2444,(R (R Z7033 u52 52) u116 116),Z2444,Z2444⟩,Z3327⟩,⟨⟨Z777,Z5090,Z777,Z777⟩,⟨Z1546,Z6481,Z1546,Z1546⟩,⟨(R (R Z2802 u102 102) u117 117),Z7229,(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3840,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1049 21),Z5402,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨Z1819,Z6754,Z1819,Z1819⟩,⟨(R u121 Z2977 121),(R (R Z7678 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4773 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1225 u8 8),Z5734,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2207,(R (R Z6913 u52 52) u116 116),Z2207,Z2207⟩,⟨Z3262,(R (R Z7849 u52 52) u116 116),Z3262,Z3262⟩⟩,⟨⟨(R u13 Z673 13),(R (R Z4884 u8 8) u72 72),(R u13 Z673 13),(R u13 Z673 13)⟩,⟨(R u91 Z1426 91),Z6126,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2490 57),Z7073,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3384⟩,⟨⟨Z813,Z5111,Z813,Z813⟩,⟨(R u91 Z1584 91),Z6538,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2830 u39 39),(R (R Z7261 u52 52) u116 116),(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1109,Z5457,Z1109,Z1109⟩,⟨(R Z1867 u116 116),Z6821,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z3074 u52 52),(R (R Z7729 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z506,(R (R Z4802 u8 8) u72 72),Z506,Z506⟩,⟨(R Z1253 u72 72),Z5849,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2268 108),Z6973,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3278⟩,⟨⟨(R u46 Z691 46),Z4937,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1502,Z6194,Z1502,Z1502⟩,⟨(R Z2616 u52 52),(R (R Z7124 u52 52) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3441⟩,⟨⟨(R u82 Z910 82),Z5141,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1626,Z6610,Z1626,Z1626⟩,⟨Z2879,Z7424,Z2879,Z2879⟩,Z3708⟩⟩,⟨⟨⟨Z175,Z4175,Z175,Z175⟩,⟨(R u21 Z1151 21),Z5529,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2032 u38 38) u39 39),Z6848,(R (R Z2032 u38 38) u39 39),(R (R Z2032 u38 38) u39 39)⟩,⟨(R u46 Z3172 46),(R (R Z7764 u52 52) u116 116),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z567,(R (R Z4824 u8 8) u72 72),Z567,Z567⟩,⟨(R u82 Z1353 82),Z6012,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2382,Z7001,Z2382,Z2382⟩,Z3304⟩,⟨⟨Z733,Z5069,Z733,Z733⟩,⟨Z1520,(R (R Z6334 u52 52) u116 116),Z1520,Z1520⟩,⟨Z2755,Z7149,Z2755,Z2755⟩,Z3519⟩,⟨⟨(R u82 Z932 82),Z5171,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1652,(R (R Z6692 u52 52) u116 116),Z1652,Z1652⟩,⟨(R Z2910 u116 116),Z7456,(R Z2910 u116 116),(R Z2910 u116 116)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3820,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1011 u18 18) u52 52),Z5214,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R (R Z1761 u97 97) u102 102),Z6730,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u57 Z2948 57),(R (R Z7648 u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z300,(R (R Z4760 u8 8) u72 72),Z300,Z300⟩,⟨Z1202,Z5636,Z1202,Z1202⟩,⟨(R u108 Z2147 108),Z6891,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z3233,Z7810,Z3233,Z3233⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4862 u8 8) u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1395 27),(R (R Z6085 u52 52) u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 Z2451 46),Z7038,(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3351⟩,⟨⟨Z784,Z5095,Z784,Z784⟩,⟨Z1550,Z6494,Z1550,Z1550⟩,⟨Z2807,Z7235,Z2807,Z2807⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5425,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z1840 u44 44),Z6761,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u121 Z2981 121),(R (R Z7683 u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z471,(R (R Z4781 u8 8) u72 72),Z471,Z471⟩,⟨Z1232,Z5745,Z1232,Z1232⟩,⟨(R u108 Z2254 108),Z6934,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3266⟩,⟨⟨(R u13 Z677 13),(R (R Z4888 u8 8) u72 72),(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u91 Z1430 91),Z6134,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2537 u97 97) u117 117),Z7079,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3390⟩,⟨⟨Z822,Z5115,Z822,Z822⟩,⟨(R u91 Z1591 91),(R (R Z6555 u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u103 Z2842 103),Z7267,(R u103 Z2842 103),(R u103 Z2842 103)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u82 Z1132 82),Z5478,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u103 (R u101 Z1986 101) 103),Z6827,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨(R u108 Z3097 108),Z7738,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z510,(R (R Z4808 u8 8) u72 72),Z510,Z510⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5954,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2272 108),Z6979,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3282⟩,⟨⟨Z714,Z4979,Z714,Z714⟩,⟨Z1506,Z6204,Z1506,Z1506⟩,⟨(R Z2644 u116 116),Z7132,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3447⟩,⟨⟨(R u82 Z916 82),Z5154,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1636,(R (R Z6616 u52 52) u116 116),Z1636,Z1636⟩,⟨Z2889,(R (R Z7430 u52 52) u116 116),Z2889,Z2889⟩,Z3721⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4539,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u21 Z1161 21),Z5540,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6854,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u46 Z3177 46),(R (R Z7772 u52 52) u116 116),(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4831 u8 8) u72 72),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u27 Z1376 27),Z6021,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2401,Z7007,Z2401,Z2401⟩,Z3308⟩,⟨⟨(R u13 Z739 13),Z5073,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1526,Z6342,Z1526,Z1526⟩,⟨Z2771,(R (R Z7167 u52 52) u116 116),Z2771,Z2771⟩,Z3546⟩,⟨⟨Z936,Z5176,Z936,Z936⟩,⟨Z1656,(R (R Z6698 u52 52) u116 116),Z1656,Z1656⟩,⟨(R u57 Z2929 57),Z7463,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z971 91),Z5182,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6713,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u121 Z2934 121),Z7480,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z247,(R (R Z4741 u8 8) u72 72),Z247,Z247⟩,⟨Z1180,Z5584,Z1180,Z1180⟩,⟨(R Z2086 u45 45),Z6861,(R Z2086 u45 45),(R Z2086 u45 45)⟩,⟨Z3193,Z7788,Z3193,Z3193⟩⟩,⟨⟨Z592,(R (R Z4842 u8 8) u72 72),Z592,Z592⟩,⟨(R u91 Z1381 91),Z6036,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2418,Z7014,Z2418,Z2418⟩,Z3314⟩,⟨⟨Z759,Z5083,Z759,Z759⟩,⟨Z1537,Z6464,Z1537,Z1537⟩,⟨(R Z2779 u38 38),Z7190,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3568⟩⟩,⟨⟨⟨Z35,Z3828,Z35,Z35⟩,⟨Z1021,Z5327,Z1021,Z1021⟩,⟨(R Z1786 u39 39),Z6739,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u57 Z2953 57),(R (R Z7656 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z4765 u8 8) u72 72),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1210,Z5662,Z1210,Z1210⟩,⟨Z2170,Z6899,Z2170,Z2170⟩,⟨Z3245,Z7816,Z3245,Z3245⟩⟩,⟨⟨(R u13 (R Z639 u5 5) 13),(R (R Z4867 u8 8) u72 72),(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨(R u27 Z1402 27),Z6090,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2468 108),Z7045,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3372⟩,⟨⟨(R Z798 u8 8),Z5100,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1560 27),(R (R Z6520 u52 52) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2815,Z7249,Z2815,Z2815⟩,Z3633⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3866,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1095,Z5432,Z1095,Z1095⟩,⟨Z1848,Z6788,Z1848,Z1848⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7695,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z485,(R (R Z4788 u8 8) u72 72),Z485,Z485⟩,⟨Z1242,Z5784,Z1242,Z1242⟩,⟨(R u108 Z2261 108),Z6941,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3271⟩,⟨⟨Z682,(R (R Z4898 u8 8) u72 72),Z682,Z682⟩,⟨(R (R Z1494 u77 77) u85 85),(R (R Z6155 u52 52) u116 116),(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨(R u82 Z2574 82),Z7110,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3420⟩,⟨⟨(R Z828 u72 72),Z5129,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1606,Z6582,Z1606,Z1606⟩,⟨Z2863,(R (R Z7283 u52 52) u116 116),Z2863,Z2863⟩,Z3689⟩⟩,⟨⟨⟨Z141,(R (R Z3979 u8 8) u72 72),Z141,Z141⟩,⟨Z1137,Z5492,Z1137,Z1137⟩,⟨(R u103 (R u101 Z1997 101) 103),Z6837,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨(R u57 Z3118 57),Z7745,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4813 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1307,Z5989,Z1307,Z1307⟩,⟨(R u46 Z2345 46),Z6992,(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3294⟩,⟨⟨(R (R Z722 u77 77) u110 110),Z5053,(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,⟨Z1512,Z6228,Z1512,Z1512⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7137,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3472⟩,⟨⟨(R u82 Z924 82),Z5162,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1644,(R (R Z6674 u52 52) u116 116),Z1644,Z1644⟩,⟨Z2900,Z7442,Z2900,Z2900⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3810,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z980 91),Z5187,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1733 u38 38),Z6720,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u121 Z2940 121),(R (R Z7484 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4753 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1195 u85 85),Z5591,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2117,(R (R Z6878 u52 52) u116 116),Z2117,Z2117⟩,⟨Z3206,(R (R Z7792 u52 52) u116 116),Z3206,Z3206⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4849 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1385 91),Z6062,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u46 Z2438 46),Z7029,(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3319⟩,⟨⟨(R Z773 u77 77),Z5087,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1542,(R (R Z6478 u52 52) u116 116),Z1542,Z1542⟩,⟨Z2797,Z7200,Z2797,Z2797⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3835,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,Z5366,Z1032,Z1032⟩,⟨Z1811,Z6746,Z1811,Z1811⟩,⟨(R u121 Z2974 121),(R (R Z7663 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),(R (R Z4769 u8 8) u72 72),(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨Z1219,Z5700,Z1219,Z1219⟩,⟨(R u108 Z2197 108),Z6908,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3258,(R (R Z7845 u52 52) u116 116),Z3258,Z3258⟩⟩,⟨⟨(R (R u13 (R Z644 u5 5) 13) u45 45),(R (R Z4876 u8 8) u72 72),(R (R u13 (R Z644 u5 5) 13) u45 45),(R (R u13 (R Z644 u5 5) 13) u45 45)⟩,⟨(R u91 Z1423 91),Z6102,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2480 108),Z7070,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3378⟩,⟨⟨Z806,Z5108,Z806,Z806⟩,⟨(R u27 Z1571 27),Z6534,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2824,Z7255,Z2824,Z2824⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1103 21),Z5445,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1857,Z6792,Z1857,Z1857⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7723 u52 52) u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z497,(R (R Z4799 u8 8) u72 72),Z497,Z497⟩,⟨(R Z1250 u72 72),Z5834,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2265 108),Z6945,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3275⟩,⟨⟨Z688,(R (R Z4902 u8 8) u72 72),Z688,Z688⟩,⟨(R (R Z1499 u77 77) u85 85),Z6166,(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨(R u82 Z2586 82),Z7116,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3436⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5135,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1621,(R (R Z6588 u52 52) u116 116),Z1621,Z1621⟩,⟨Z2873,(R (R Z7289 u52 52) u116 116),Z2873,Z2873⟩,Z3694⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4023 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1141,Z5518,Z1141,Z1141⟩,⟨(R u103 Z2009 103),Z6845,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z3155 u109 109) u117 117),Z7760,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4819 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u82 Z1344 82),Z5994,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u46 (R (R Z2353 u38 38) u45 45) 46),Z6998,(R u46 (R (R Z2353 u38 38) u45 45) 46),(R u46 (R (R Z2353 u38 38) u45 45) 46)⟩,Z3300⟩,⟨⟨(R u13 Z726 13),Z5065,(R u13 Z726 13),(R u13 Z726 13)⟩,⟨Z1517,Z6318,Z1517,Z1517⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7144,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3510⟩,⟨⟨(R u82 Z929 82),Z5168,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1649,(R (R Z6689 u52 52) u116 116),Z1649,Z1649⟩,⟨(R Z2907 u116 116),Z7450,(R Z2907 u116 116),(R Z2907 u116 116)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3816,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z995,Z5191,Z995,Z995⟩,⟨Z1752,(R (R Z6727 u52 52) u116 116),Z1752,Z1752⟩,⟨(R u121 Z2945 121),Z7643,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4757 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1199,Z5603,Z1199,Z1199⟩,⟨(R u46 Z2135 46),Z6882,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R Z3210 u110 110),Z7796,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4857 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1390 91),Z6070,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2445,Z7034,Z2445,Z2445⟩,Z3337⟩,⟨⟨Z778,Z5091,Z778,Z778⟩,⟨Z1547,Z6483,Z1547,Z1547⟩,⟨(R (R Z2803 u102 102) u117 117),Z7230,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3841,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1051 21),Z5420,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1822,Z6755,Z1822,Z1822⟩,⟨(R u121 Z2978 121),Z7679,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4776 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1227 u8 8),Z5735,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2222,Z6914,Z2222,Z2222⟩,⟨Z3263,(R (R Z7850 u52 52) u116 116),Z3263,Z3263⟩⟩,⟨⟨(R u13 Z674 13),(R (R Z4885 u8 8) u72 72),(R u13 Z674 13),(R u13 Z674 13)⟩,⟨(R u91 Z1427 91),Z6129,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2493 57),Z7074,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3385⟩,⟨⟨Z815,Z5112,Z815,Z815⟩,⟨(R u91 Z1585 91),Z6540,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u103 Z2838 103),Z7262,(R u103 Z2838 103),(R u103 Z2838 103)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1110,Z5460,Z1110,Z1110⟩,⟨(R u37 Z1883 37),Z6824,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7733,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z507,(R (R Z4803 u8 8) u72 72),Z507,Z507⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5850,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2269 108),Z6974,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3279⟩,⟨⟨Z708,Z4955,Z708,Z708⟩,⟨Z1503,Z6198,Z1503,Z1503⟩,⟨(R Z2618 u52 52),Z7126,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3443⟩,⟨⟨(R u82 Z911 82),Z5148,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1629,Z6612,Z1629,Z1629⟩,⟨(R Z2881 u52 52),Z7425,(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3716⟩⟩,⟨⟨⟨Z177,Z4355,Z177,Z177⟩,⟨(R u21 Z1152 21),Z5530,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z6851,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,⟨Z3173,(R (R Z7765 u52 52) u116 116),Z3173,Z3173⟩⟩,⟨⟨Z570,(R (R Z4826 u8 8) u72 72),Z570,Z570⟩,⟨Z1356,(R (R Z6014 u52 52) u116 116),Z1356,Z1356⟩,⟨Z2388,Z7004,Z2388,Z2388⟩,Z3305⟩,⟨⟨(R u13 Z735 13),Z5070,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨Z1521,(R (R Z6335 u52 52) u116 116),Z1521,Z1521⟩,⟨Z2758,Z7150,Z2758,Z2758⟩,Z3524⟩,⟨⟨(R u82 Z933 82),Z5172,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1653,(R (R Z6693 u52 52) u116 116),Z1653,Z1653⟩,⟨(R Z2911 u116 116),(R (R Z7457 u52 52) u116 116),(R Z2911 u116 116),(R Z2911 u116 116)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3822,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1013 u18 18) u52 52),Z5215,(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨(R Z1762 u97 97),Z6733,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u57 Z2949 57),Z7649,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4761 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1203,Z5655,Z1203,Z1203⟩,⟨Z2152,Z6892,Z2152,Z2152⟩,⟨Z3234,(R (R Z7812 u52 52) u116 116),Z3234,Z3234⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4863 u8 8) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1397 27),(R (R Z6086 u52 52) u116 116),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2455,Z7041,Z2455,Z2455⟩,Z3352⟩,⟨⟨Z787,Z5096,Z787,Z787⟩,⟨Z1551,Z6498,Z1551,Z1551⟩,⟨Z2808,Z7236,Z2808,Z2808⟩,Z3616⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3860,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5427,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6762,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u121 Z2982 121),(R (R Z7684 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z475,(R (R Z4782 u8 8) u72 72),Z475,Z475⟩,⟨Z1234,Z5748,Z1234,Z1234⟩,⟨(R u108 Z2256 108),Z6935,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3267⟩,⟨⟨(R u46 (R u13 Z678 13) 46),(R (R Z4890 u8 8) u72 72),(R u46 (R u13 Z678 13) 46),(R u46 (R u13 Z678 13) 46)⟩,⟨Z1446,Z6137,Z1446,Z1446⟩,⟨Z2541,Z7080,Z2541,Z2541⟩,Z3412⟩,⟨⟨(R Z824 u72 72),Z5116,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1592 91),(R (R Z6556 u52 52) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2854 u117 117),(R (R Z7268 u52 52) u116 116),(R Z2854 u117 117),(R Z2854 u117 117)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z1133 82),Z5480,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u103 (R u101 Z1987 101) 103),Z6829,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨(R Z3100 u116 116),Z7739,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z511,(R (R Z4809 u8 8) u72 72),Z511,Z511⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5958,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2274 108),Z6980,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3283⟩,⟨⟨(R Z718 u77 77),Z5000,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1507,Z6214,Z1507,Z1507⟩,⟨(R Z2645 u116 116),(R (R Z7133 u52 52) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3449⟩,⟨⟨(R u82 Z918 82),Z5155,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1640,Z6618,Z1640,Z1640⟩,⟨Z2893,Z7431,Z2893,Z2893⟩,Z3722⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4563,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 Z1162 21),Z5568,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2054,Z6855,Z2054,Z2054⟩,⟨(R u46 Z3178 46),Z7773,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4834 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1377 27),Z6023,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2403 u39 39) u45 45),Z7008,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,Z3309⟩,⟨⟨Z749,Z5074,Z749,Z749⟩,⟨Z1527,Z6344,Z1527,Z1527⟩,⟨(R Z2774 u38 38),(R (R Z7168 u52 52) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3547⟩,⟨⟨(R u27 Z941 27),Z5177,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1657,(R (R Z6700 u52 52) u116 116),Z1657,Z1657⟩,⟨(R u121 Z2930 121),(R (R Z7464 u52 52) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3787,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z973 91),Z5183,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6714,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u121 Z2935 121),Z7481,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z264,(R (R Z4747 u8 8) u72 72),Z264,Z264⟩,⟨Z1181,Z5587,Z1181,Z1181⟩,⟨(R u121 Z2093 121),(R (R Z6874 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3199,Z7789,Z3199,Z3199⟩⟩,⟨⟨Z593,(R (R Z4845 u8 8) u72 72),Z593,Z593⟩,⟨(R u91 Z1382 91),Z6042,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2431 u109 109),Z7015,(R Z2431 u109 109),(R Z2431 u109 109)⟩,Z3315⟩,⟨⟨Z760,Z5084,Z760,Z760⟩,⟨Z1538,Z6473,Z1538,Z1538⟩,⟨Z2790,Z7194,Z2790,Z2790⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1026 82),Z5333,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z1787 u39 39),Z6743,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u57 Z2954 57),Z7657,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z343,(R (R Z4766 u8 8) u72 72),Z343,Z343⟩,⟨Z1212,Z5668,Z1212,Z1212⟩,⟨(R Z2193 u44 44),Z6902,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3246,Z7817,Z3246,Z3246⟩⟩,⟨⟨(R (R u13 (R Z640 u5 5) 13) u45 45),(R (R Z4869 u8 8) u72 72),(R (R u13 (R Z640 u5 5) 13) u45 45),(R (R u13 (R Z640 u5 5) 13) u45 45)⟩,⟨(R u27 Z1403 27),Z6091,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2471,(R (R Z7049 u52 52) u116 116),Z2471,Z2471⟩,Z3373⟩,⟨⟨(R Z799 u8 8),Z5101,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1565 27),Z6522,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2817,Z7252,Z2817,Z2817⟩,Z3635⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨(R u21 Z1097 21),Z5436,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u108 Z1849 108),(R (R Z6789 u52 52) u116 116),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7701 u52 52) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z486,(R (R Z4789 u8 8) u72 72),Z486,Z486⟩,⟨Z1245,Z5785,Z1245,Z1245⟩,⟨(R u108 Z2262 108),(R (R Z6942 u52 52) u116 116),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3272⟩,⟨⟨(R u46 Z684 46),(R (R Z4899 u8 8) u72 72),(R u46 Z684 46),(R u46 Z684 46)⟩,⟨(R Z1495 u85 85),(R (R Z6156 u52 52) u116 116),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u82 Z2577 82),Z7113,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3432⟩,⟨⟨(R Z829 u72 72),Z5131,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1614,Z6584,Z1614,Z1614⟩,⟨Z2867,Z7285,Z2867,Z2867⟩,Z3690⟩⟩,⟨⟨⟨Z161,(R (R Z3983 u8 8) u72 72),Z161,Z161⟩,⟨(R u82 Z1138 82),Z5493,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u103 (R u101 Z1998 101) 103),Z6839,(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨(R u121 Z3132 121),Z7746,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4814 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1329 u18 18),Z5990,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u46 Z2348 46),Z6993,(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3295⟩,⟨⟨(R Z723 u110 110),Z5058,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1513,Z6310,Z1513,Z1513⟩,⟨(R u37 Z2712 37),(R (R Z7141 u52 52) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3475⟩,⟨⟨(R u82 Z925 82),Z5163,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1646,(R (R Z6676 u52 52) u116 116),Z1646,Z1646⟩,⟨Z2901,Z7444,Z2901,Z2901⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3811,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z982 91),Z5188,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1734 u38 38),Z6721,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2941 121),(R (R Z7485 u52 52) u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4754 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1196 u85 85),Z5593,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u46 Z2122 46),(R (R Z6879 u52 52) u116 116),(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R Z3207 u110 110),(R (R Z7793 u52 52) u116 116),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z602,(R (R Z4852 u8 8) u72 72),Z602,Z602⟩,⟨(R u91 Z1387 91),Z6064,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u46 Z2439 46),(R (R Z7031 u52 52) u116 116),(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3321⟩,⟨⟨(R Z774 u77 77),Z5088,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1543,(R (R Z6479 u52 52) u116 116),Z1543,Z1543⟩,⟨(R (R Z2800 u102 102) u117 117),Z7201,(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3837,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1040 u116 116),Z5399,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1815 u97 97),Z6752,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u121 Z2975 121),Z7664,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),(R (R Z4770 u8 8) u72 72),(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨Z1223,Z5703,Z1223,Z1223⟩,⟨(R u108 Z2201 108),Z6909,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3259,Z7846,Z3259,Z3259⟩⟩,⟨⟨Z671,(R (R Z4879 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1424 91),Z6110,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2481,Z7071,Z2481,Z2481⟩,Z3380⟩,⟨⟨Z807,Z5109,Z807,Z807⟩,⟨(R u27 Z1572 27),Z6535,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2827 u39 39),Z7257,(R Z2827 u39 39),(R Z2827 u39 39)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1104 21),Z5452,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u108 Z1859 108),Z6819,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z3052,(R (R Z7727 u52 52) u116 116),Z3052,Z3052⟩⟩,⟨⟨Z499,(R (R Z4800 u8 8) u72 72),Z499,Z499⟩,⟨(R Z1251 u72 72),Z5847,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2266 108),Z6971,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3276⟩,⟨⟨(R u46 Z689 46),(R (R Z4903 u8 8) u72 72),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1500,Z6174,Z1500,Z1500⟩,⟨(R u82 Z2587 82),Z7118,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3437⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z5136,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1622,Z6590,Z1622,Z1622⟩,⟨Z2874,Z7290,Z2874,Z2874⟩,Z3696⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4035 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1145 u85 85),Z5519,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2011,Z6846,Z2011,Z2011⟩,⟨Z3158,Z7761,Z3158,Z3158⟩⟩,⟨⟨Z560,(R (R Z4822 u8 8) u72 72),Z560,Z560⟩,⟨(R u82 Z1347 82),Z5998,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u46 (R (R Z2354 u38 38) u45 45) 46),Z6999,(R u46 (R (R Z2354 u38 38) u45 45) 46),(R u46 (R (R Z2354 u38 38) u45 45) 46)⟩,Z3301⟩,⟨⟨(R u13 Z728 13),Z5066,(R u13 Z728 13),(R u13 Z728 13)⟩,⟨Z1518,Z6320,Z1518,Z1518⟩,⟨Z2753,Z7147,Z2753,Z2753⟩,Z3512⟩,⟨⟨(R u82 Z930 82),Z5169,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨Z1650,(R (R Z6690 u52 52) u116 116),Z1650,Z1650⟩,⟨(R Z2908 u116 116),Z7451,(R Z2908 u116 116),(R Z2908 u116 116)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1006,Z5192,Z1006,Z1006⟩,⟨(R (R Z1759 u97 97) u102 102),Z6728,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨Z2946,Z7644,Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4758 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1200 u85 85),Z5604,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2141 u44 44),Z6883,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z3211,(R (R Z7808 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z608,(R (R Z4858 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1391 91),Z6072,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 Z2449 46),Z7035,(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3339⟩,⟨⟨Z781,Z5092,Z781,Z781⟩,⟨Z1548,Z6486,Z1548,Z1548⟩,⟨(R (R Z2804 u102 102) u117 117),Z7233,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3602⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3854,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u21 Z1053 21),Z5421,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z1825,Z6756,Z1825,Z1825⟩,⟨(R u121 Z2979 121),Z7680,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4777 u8 8) u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1229,Z5736,Z1229,Z1229⟩,⟨(R u108 Z2252 108),Z6915,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3264,(R (R Z7851 u52 52) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u46 (R u13 Z675 13) 46),(R (R Z4886 u8 8) u72 72),(R u46 (R u13 Z675 13) 46),(R u46 (R u13 Z675 13) 46)⟩,⟨(R u91 Z1428 91),Z6130,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2516 121),Z7077,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3386⟩,⟨⟨Z816,Z5113,Z816,Z816⟩,⟨(R u91 Z1586 91),(R (R Z6553 u52 52) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u103 Z2840 103),Z7263,(R u103 Z2840 103),(R u103 Z2840 103)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1111,Z5462,Z1111,Z1111⟩,⟨(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u45 45),(R (R Z6825 u52 52) u116 116),(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u45 45),(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u45 45)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7736,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z508,(R (R Z4804 u8 8) u72 72),Z508,Z508⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5851,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2270 108),Z6977,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3280⟩,⟨⟨Z709,Z4962,Z709,Z709⟩,⟨Z1504,Z6200,Z1504,Z1504⟩,⟨(R Z2641 u116 116),Z7128,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3445⟩,⟨⟨(R u82 Z913 82),Z5150,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1634,(R (R Z6614 u52 52) u116 116),Z1634,Z1634⟩,⟨Z2887,Z7426,Z2887,Z2887⟩,Z3718⟩⟩,⟨⟨⟨Z187,Z4407,Z187,Z187⟩,⟨Z1158,Z5535,Z1158,Z1158⟩,⟨(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R Z6852 u52 52) u116 116),(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R (R Z2034 u8 8) u38 38) u39 39)⟩,⟨(R u46 Z3174 46),Z7768,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z576,(R (R Z4827 u8 8) u72 72),Z576,Z576⟩,⟨(R u27 Z1365 27),(R (R Z6016 u52 52) u116 116),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2389,(R (R Z7005 u52 52) u116 116),Z2389,Z2389⟩,Z3306⟩,⟨⟨(R u13 Z737 13),Z5071,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨Z1524,(R (R Z6336 u52 52) u116 116),Z1524,Z1524⟩,⟨Z2764,Z7151,Z2764,Z2764⟩,Z3525⟩,⟨⟨(R u82 Z934 82),Z5174,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z1654,(R (R Z6694 u52 52) u116 116),Z1654,Z1654⟩,⟨(R u57 Z2916 57),Z7459,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1014 u52 52),Z5221,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6736,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u57 Z2950 57),Z7650,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z4762 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1205,Z5656,Z1205,Z1205⟩,⟨(R u108 Z2157 108),Z6893,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3236,(R (R Z7813 u52 52) u116 116),Z3236,Z3236⟩⟩,⟨⟨Z612,(R (R Z4864 u8 8) u72 72),Z612,Z612⟩,⟨(R u27 Z1398 27),(R (R Z6087 u52 52) u116 116),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2460 u44 44),Z7042,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3353⟩,⟨⟨Z790,Z5097,Z790,Z790⟩,⟨Z1552,(R (R Z6517 u52 52) u116 116),Z1552,Z1552⟩,⟨Z2810,(R (R Z7244 u52 52) u116 116),Z2810,Z2810⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5428,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6782,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7688,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z480,(R (R Z4783 u8 8) u72 72),Z480,Z480⟩,⟨Z1236,Z5749,Z1236,Z1236⟩,⟨(R u108 Z2258 108),Z6936,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3268⟩,⟨⟨(R u13 Z679 13),(R (R Z4892 u8 8) u72 72),(R u13 Z679 13),(R u13 Z679 13)⟩,⟨Z1447,Z6138,Z1447,Z1447⟩,⟨(R (R Z2563 u18 18) u52 52),Z7081,(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩,Z3413⟩,⟨⟨(R Z825 u72 72),Z5117,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1596 91),Z6558,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2859,Z7269,Z2859,Z2859⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z1134 82),Z5481,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u103 (R u101 Z1988 101) 103),Z6830,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨Z3105,Z7740,Z3105,Z3105⟩⟩,⟨⟨(R u27 Z515 27),(R (R Z4810 u8 8) u72 72),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5962,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2275 108),Z6983,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3284⟩,⟨⟨(R (R Z719 u77 77) u110 110),Z5037,(R (R Z719 u77 77) u110 110),(R (R Z719 u77 77) u110 110)⟩,⟨Z1508,(R (R Z6218 u52 52) u116 116),Z1508,Z1508⟩,⟨(R u37 Z2703 37),Z7134,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3460⟩,⟨⟨(R u82 Z920 82),Z5158,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1641,Z6622,Z1641,Z1641⟩,⟨Z2894,Z7432,Z2894,Z2894⟩,Z3724⟩⟩,⟨⟨⟨Z191,Z4671,Z191,Z191⟩,⟨(R u21 Z1163 21),Z5578,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R Z2063 u72 72) u102 102),Z6858,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨Z3180,Z7774,Z3180,Z3180⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4836 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1378 91),Z6026,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2404 u39 39) u45 45),Z7011,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,Z3310⟩,⟨⟨Z755,Z5076,Z755,Z755⟩,⟨Z1529,Z6348,Z1529,Z1529⟩,⟨(R Z2776 u38 38),(R (R Z7169 u52 52) u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3550⟩,⟨⟨(R u27 Z945 27),Z5179,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1658,Z6702,Z1658,Z1658⟩,⟨(R u121 Z2931 121),Z7465,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33791 ok33791)
