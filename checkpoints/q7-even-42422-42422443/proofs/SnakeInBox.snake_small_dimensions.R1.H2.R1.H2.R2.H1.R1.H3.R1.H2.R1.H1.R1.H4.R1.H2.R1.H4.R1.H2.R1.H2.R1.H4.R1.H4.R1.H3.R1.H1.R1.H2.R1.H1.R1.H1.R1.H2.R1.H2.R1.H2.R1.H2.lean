import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s32216 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342673) (lf 8781650099156684619868) (lf 57349)) (node (lf 11745419427) (lf 109963242962996) (lf 11745419427) (lf 11745419427)) (node (lf 1744981) (lf 9150593983432754987092) (lf 1744981) (lf 1744981)) (node (lf 16980484325) (lf 127553281785876) (lf 16980484325) (lf 16980484325))) (node (node (lf 11544002692) (lf 13087801408) (lf 11544002692) (lf 11544002692)) (node (lf 855780147877691534) (lf 7896161310237346398232) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 136904298930377) (lf 13960110160) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712114405) (lf 1071975465952673818) (lf 16712114405) (lf 16712114405))) (node (node (lf 88520954929289) (lf 1116999921649516590) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526441) (lf 8412490009113151242280) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329681) (lf 8560009900915381501960) (lf 70925010329681) (lf 70925010329681)) (node (lf 1153060609204256988) (lf 120957285662756) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 53330676293661) (lf 109961363914776) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620231119008) (lf 9297996777246626889772) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1062977070778040484) (lf 6051252710184853962766) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3293455) (lf 120960238452816) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597603) (lf 3440993) (lf 1597603) (lf 1597603)) (node (lf 128105521160329) (lf 126456722931776) (lf 128105521160329) (lf 128105521160329)) (node (lf 1761367) (lf 1062947927477813256) (lf 1761367) (lf 1761367)) (node (lf 17114718383) (lf 8781623037976501747732) (lf 17114718383) (lf 17114718383))) (node (node (lf 1220629) (lf 900827138058944536) (lf 1220629) (lf 1220629)) (node (lf 1482931) (lf 8264898035527627112476) (lf 1482931) (lf 1482931)) (node (lf 1810525) (lf 936857586157355078) (lf 1810525) (lf 1810525)) (node (lf 2023655) (lf 7674611234566125731872) (lf 2023655) (lf 2023655))) (node (node (lf 7969822190145161576584) (lf 954870336271843392) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4362559517) (lf 8264952085320225423400) (lf 4362559517) (lf 4362559517)) (node (lf 106390194929469984315408416) (lf 8560054936911655288840) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (node (lf 9408965512754617893054) (lf 9445705833427346587684) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123708011454621) (lf 125354795368476) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486466154191170060422) (lf 8265006131814288850990) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 108861181181966) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326235) (lf 140752253354076) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4764917767) (lf 3211631) (lf 4764917767) (lf 4764917767)) (node (lf 1053937981860438178) (lf 126458199326806) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 66526426882133) (lf 135803645329434) (lf 66526426882133) (lf 66526426882133)) (node (lf 130857723298000) (lf 1071946878649925658) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 117110136316053) (lf 1008913529518686238) (lf 117110136316053) (lf 117110136316053)) (node (lf 466967) (lf 9298023790048298139676) (lf 466967) (lf 466967)) (node (lf 1135030266232520860) (lf 1153049059969204328) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445854497302812360888) (lf 8117459193125526880288) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129505521685) (lf 963886881576763476) (lf 51129505521685) (lf 51129505521685)) (node (lf 11658900736126495326236) (lf 9371810772940340330536) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 141302345474209) (lf 8191246156226359771144) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304359002305) (lf 7674737340853250474026) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1351717) (lf 102265856147496) (lf 1351717) (lf 1351717)) (node (lf 128107668906183) (lf 9371810779537410097204) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835916005) (lf 738671705165348884) (lf 136904835916005) (lf 136904835916005)) (node (lf 3162411) (lf 8191345269503022563398) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205152083657170950) (lf 3219847) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 130303739125925) (lf 6198817661073102192664) (lf 130303739125925) (lf 130303739125925)) (node (lf 66526426767385) (lf 891811143516471332) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056371) (lf 936857579513495578) (lf 2056371) (lf 2056371))) (node (node (lf 10671546515) (lf 878297596391964716) (lf 10671546515) (lf 10671546515)) (node (lf 2023591) (lf 6346436652957855711262) (lf 2023591) (lf 2023591)) (node (lf 122610245099679) (lf 8707529810309797806088) (lf 122610245099679) (lf 122610245099679)) (node (lf 9372081034554964132026) (lf 8781641058972081029152) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 105014166282383) (lf 1117018065000661092) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325167) (lf 9150611973642008690728) (lf 17114325167) (lf 17114325167)) (node (lf 8634112179769926238370) (lf 9445723832432693313544) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3219847) (lf 8560289142783976652842) (lf 3219847) (lf 3219847))) (node (node (lf 125906229502117) (lf 126455380754476) (lf 125906229502117) (lf 125906229502117)) (node (lf 15705260226) (lf 9298276011418640646208) (lf 15705260226) (lf 15705260226)) (node (lf 15906726115) (lf 7969732111551181389844) (lf 15906726115) (lf 15906726115)) (node (lf 3277117) (lf 8560289163674697580624) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 286727) (lf 3424599) (lf 9445777922907221852254) (lf 286727)) (node (lf 15503515783) (lf 105565599039546) (lf 15503515783) (lf 15503515783)) (node (lf 12544308436063486623764) (lf 9372081019704308629600) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1135037413930598572) (lf 7674737328758622568468) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 148437157003279) (lf 15033983072) (lf 148437157003279) (lf 148437157003279)) (node (lf 1071961176664227982) (lf 9150548914451132366872) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9150593986187843240136) (lf 14765416540) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 16980549845) (lf 1044957166320730138) (lf 16980549845) (lf 16980549845))) (node (node (lf 119307817394325) (lf 900827139937992756) (lf 119307817394325) (lf 119307817394325)) (node (lf 16711622825) (lf 9371720700947792756776) (lf 16711622825) (lf 16711622825)) (node (lf 70925010313305) (lf 6272631650169745866760) (lf 70925010313305) (lf 70925010313305)) (node (lf 115457138711704186634747966) (lf 130852890460196) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 87046201075363972919820312) (lf 125354526933016) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1859779) (lf 9150539918246993887276) (lf 1859779) (lf 1859779)) (node (lf 1892455) (lf 7969714093854136991758) (lf 1892455) (lf 1892455)) (node (lf 3227925) (lf 130855843250256) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483101701) (lf 3375461) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279962468488) (lf 116561655005256) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 122610110882003) (lf 806237801317482510) (lf 122610110882003) (lf 122610110882003)) (node (lf 1144045712696983726) (lf 8781650059574266019860) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 83417800140907063963435012) (lf 1026927927625547800) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557072917) (lf 9297915703657241051164) (lf 3557072917) (lf 3557072917)) (node (lf 68725987057693) (lf 1062958375723958342) (lf 68725987057693) (lf 68725987057693)) (node (lf 113643749955258445950943320) (lf 9445498665645463912480) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1270031589472165906) (lf 1035935129564659776) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 8389091381) (lf 9371756729744811786280) (lf 8389091381) (lf 8389091381)) (node (lf 123710025212065) (lf 108860778528776) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023841345) (lf 8781713118765142343716) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8265006124671624773784) (lf 92369580261406) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 57729796874311) (lf 8486403089496225153070) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273498697) (lf 122055320911886) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244321) (lf 140752387571806) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13355786375) (lf 3309935) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 136354475212896) (lf 1417261) (lf 1417261)) (node (lf 53332287348761) (lf 1112497970349654048) (lf 53332287348761) (lf 53332287348761)) (node (lf 958547) (lf 972870983906312218) (lf 958547) (lf 958547))) (node (node (lf 7822230220957885309074) (lf 878297596123529256) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515699) (lf 8486457122796149047324) (lf 1515699) (lf 1515699)) (node (lf 69825498701911) (lf 1153052358504087662) (lf 69825498701911) (lf 69825498701911)) (node (lf 2056315) (lf 7969930276531855818784) (lf 2056315) (lf 2056315))) (node (node (lf 121506840682645) (lf 1008923977362178134) (lf 121506840682645) (lf 121506840682645)) (node (lf 8523341883) (lf 8486403086197690269736) (lf 8523341883) (lf 8523341883)) (node (lf 141302345375905) (lf 8117504215927661133832) (lf 141302345375905) (lf 141302345375905)) (node (lf 17249067201) (lf 8560181056392919564330) (lf 17249067201) (lf 17249067201))) (node (node (lf 88253503491431971867082756) (lf 125355600674856) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 119311039013001) (lf 9150449853951027707962) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835915977) (lf 1044916484389945364) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309867) (lf 9445732873716808532038) (lf 3309867) (lf 3309867)))) (node (node (node (lf 110512261243017) (lf 3441023) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433647) (lf 7379454317788934766616) (lf 1433647) (lf 1433647)) (node (lf 119311441764505) (lf 999897534573559844) (lf 119311441764505) (lf 119311441764505)) (node (lf 9224480056518695862450) (lf 1044943972181000218) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429642887) (lf 1026927928967725100) (lf 14429642887) (lf 14429642887)) (node (lf 4362543157) (lf 6641602572536254922782) (lf 4362543157) (lf 4362543157)) (node (lf 1008928926708973726) (lf 765686706262458376) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 8658067549) (lf 9445732852826087604256) (lf 8658067549) (lf 8658067549))) (node (node (lf 122608365592719) (lf 1135033563021803622) (lf 122608365592719) (lf 122608365592719)) (node (lf 532537) (lf 9298275998224501112872) (lf 532537) (lf 532537)) (node (lf 107598678076773038304280612) (lf 9445732839631948070920) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3547567) (lf 8781695107665167712298) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113757855906) (lf 98967723868206) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1712209) (lf 8265096218100487585864) (lf 1712209) (lf 1712209)) (node (lf 16846282987) (lf 93468420816916) (lf 16846282987) (lf 16846282987)) (node (lf 3547567) (lf 8191345279398627213400) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3195229) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 136351925076026) (lf 7046766629) (lf 7046766629)) (node (lf 134705007239381) (lf 806232303356608520) (lf 134705007239381) (lf 134705007239381)) (node (lf 201218077802542) (lf 7969930269934786052116) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 11678113926) (lf 16913031292) (lf 11678113926) (lf 11678113926)) (node (lf 4362444841) (lf 8264852999531353325596) (lf 4362444841) (lf 4362444841)) (node (lf 9150593986187843141784) (lf 15838576691) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16443416757) (lf 1153049056546455578) (lf 16443416757) (lf 16443416757))) (node (node (lf 101715631349897) (lf 1026927929504596020) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959775259) (lf 8486285992607378423848) (lf 3959775259) (lf 3959775259)) (node (lf 70925010313249) (lf 8117306057544056471560) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358887615) (lf 8117459195324550135844) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88521357631641) (lf 139648178307096) (lf 88521357631641) (lf 88521357631641)) (node (lf 1468229559387750471) (lf 9150611975841031946284) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 108203214755541699262988326) (lf 6272631653468280750094) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3424537) (lf 127557845188696) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074084997) (lf 3359079) (lf 11074084997) (lf 11074084997)) (node (lf 10994520702001000833058) (lf 126457259802696) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 9076798002144061571270) (lf 1062947927880466446) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248936169) (lf 10737680410) (lf 17248936169) (lf 17248936169))) (node (node (lf 83418980840616371656237060) (lf 878307490923020316) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702322458773) (lf 7084360458003596869660) (lf 134702322458773) (lf 134702322458773)) (node (lf 139103053766869) (lf 990910677290549336) (lf 139103053766869) (lf 139103053766869)) (node (lf 113643749955258445145505848) (lf 120957017227296) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1286173) (lf 954873085252239432) (lf 1286173) (lf 1286173)) (node (lf 4362510365) (lf 9371783751342576058408) (lf 4362510365) (lf 4362510365)) (node (lf 141302345490641) (lf 122054918258696) (lf 141302345490641) (lf 141302345490641)) (node (lf 70926889590881) (lf 114360618450986) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1335331) (lf 105563719991326) (lf 1335331) (lf 1335331)) (node (lf 57729259986953) (lf 9150611976940543574062) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273269289) (lf 140747018862606) (lf 57731273269289) (lf 57731273269289)) (node (lf 3178789) (lf 130857722298476) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355901063) (lf 3375481) (lf 13355901063) (lf 13355901063)) (node (lf 3020251173) (lf 138553766936676) (lf 3020251173) (lf 3020251173)) (node (lf 53332287332425) (lf 990890335050367008) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007267) (lf 13959299098) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 954870334661230632) (lf 1237015) (lf 1237015)) (node (lf 2023609) (lf 8486511165991677591580) (lf 2023609) (lf 2023609)) (node (lf 1576329145255452758) (lf 8559928836122088685576) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 16980599019) (lf 9445669802431304302624) (lf 16980599019) (lf 16980599019))) (node (node (lf 1302559) (lf 1135024766928781398) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 8265096200508301541416) (lf 12953575611) (lf 12953575611)) (node (lf 9445746397716005126304) (lf 9445669789237164769288) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17249050849) (lf 8781587021274110623786) (lf 17249050849) (lf 17249050849))) (node (node (lf 95119098552483) (lf 139649252048936) (lf 95119098552483) (lf 95119098552483)) (node (lf 972891882211819656) (lf 9298276008120105762874) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 136904835899593) (lf 7674566191972782178324) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244337) (lf 8191327260602071187536) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7379454317793297612932) (lf 13087473688) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026049810447) (lf 7822194189957278826520) (lf 61026049810447) (lf 61026049810447)) (node (lf 119311441666201) (lf 12013879338) (lf 119311441666201) (lf 119311441666201)) (node (lf 8121131093) (lf 999913472794427418) (lf 8121131093) (lf 8121131093))) (node (node (lf 48929945329673) (lf 1144021519279570988) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362543129) (lf 7896107270340352737310) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 990866690986426376) (lf 1843297) (lf 1843297)) (node (lf 141304224719069) (lf 9445804910420125663264) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 999903581619609742) (lf 1144052856904466556) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 4362543137) (lf 7379481350381815316524) (lf 4362543137) (lf 4362543137)) (node (lf 128108474425509) (lf 6051198666989325418510) (lf 128108474425509) (lf 128108474425509)) (node (lf 3227913) (lf 118760544075846) (lf 3227913) (lf 3227913))) (node (node (lf 8412526040113757855876) (lf 116559910174766) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15034097864) (lf 9371909869724328706120) (lf 15034097864) (lf 15034097864)) (node (lf 9224444023324234498218) (lf 8560054943508725055508) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3260743) (lf 9445723876413158424664) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335431) (lf 3293535) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 116561118134336) (lf 92919941079177) (lf 92919941079177)) (node (lf 990910679573217428) (lf 1112503466297262088) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 17114718443) (lf 8781587009179482718228) (lf 17114718443) (lf 17114718443))) (node (node (lf 1812111379) (lf 878297595049787416) (lf 1812111379) (lf 1812111379)) (node (lf 167130062766124) (lf 6862945485923151052828) (lf 167130062766124) (lf 167130062766124)) (node (lf 16846135515) (lf 15973376110) (lf 16846135515) (lf 16846135515)) (node (lf 974951) (lf 8117306070738196004896) (lf 974951) (lf 974951))) (node (node (lf 6789122479188201341064) (lf 963877535123947578) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 137451504287914) (lf 6862999535715749363752) (lf 137451504287914) (lf 137451504287914)) (node (lf 70925010214945) (lf 9445471630853560107016) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445881521099734106334) (lf 8781587017975575740452) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 123705863954585) (lf 102265050841116) (lf 123705863954585) (lf 123705863954585)) (node (lf 127008023044231) (lf 9297969756748374245422) (lf 127008023044231) (lf 127008023044231)) (node (lf 131407143297191) (lf 93468018163726) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195163) (lf 122060555403356) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1105927) (lf 3195245) (lf 1105927) (lf 1105927)) (node (lf 96218878664867) (lf 117661971955796) (lf 96218878664867) (lf 96218878664867)) (node (lf 9076798001593970114710) (lf 16577101844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 15906709713) (lf 11006148634) (lf 15906709713) (lf 15906709713))) (node (node (lf 117108525670547) (lf 878300893987373086) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 8264979100320919928860) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103322218653) (lf 1112516666208354398) (lf 139103322218653) (lf 139103322218653)) (node (lf 136905641107641) (lf 130852622024736) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1946378261) (lf 1035937878545055816) (lf 1946378261) (lf 1946378261)) (node (lf 8389042221) (lf 8265006128515753967656) (lf 8389042221) (lf 8389042221)) (node (lf 141302345474265) (lf 140746616209416) (lf 141302345474265) (lf 141302345474265)) (node (lf 14167680482238421270592) (lf 127554758180906) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 15235063971) (lf 138549069316126) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745161) (lf 9297996781644673400884) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500509225) (lf 8191327224318187470862) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309861) (lf 8117504250012521594950) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740061028098481635332) (lf 3473785) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7315234853) (lf 139654620758136) (lf 7315234853) (lf 7315234853)) (node (lf 66526426865689) (lf 1153057305031344160) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023651) (lf 15570108442) (lf 2023651) (lf 2023651))) (node (node (lf 10268893331) (lf 1035935127954047016) (lf 10268893331) (lf 10268893331)) (node (lf 1564839) (lf 9150620974244193681436) (lf 1564839) (lf 1564839)) (node (lf 123710025195679) (lf 7674512142180183867400) (lf 123710025195679) (lf 123710025195679)) (node (lf 17114816731) (lf 8781623044573571514400) (lf 17114816731) (lf 17114816731))) (node (node (lf 52228882915343) (lf 1117015865977405536) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325103) (lf 9150593959243499175976) (lf 12819325103) (lf 12819325103)) (node (lf 15772459235) (lf 8781623031379431981064) (lf 15772459235) (lf 15772459235)) (node (lf 17248821441) (lf 8560262121186212380714) (lf 17248821441) (lf 17248821441))) (node (node (lf 95119098552453) (lf 109962706092076) (lf 95119098552453) (lf 95119098552453)) (node (lf 1044953874766045320) (lf 8265096213702441074752) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 15638012073) (lf 8781370836397368541204) (lf 15638012073) (lf 15638012073)) (node (lf 3522869) (lf 9445705857616602398800) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11544002692) (lf 13087637548) (lf 11544002692) (lf 11544002692)) (node (lf 131404458746027) (lf 7822320290746845429784) (lf 131404458746027) (lf 131404458746027)) (node (lf 123709622493337) (lf 1071955129014272042) (lf 123709622493337) (lf 123709622493337)) (node (lf 8389566517) (lf 990910671452045338) (lf 8389566517) (lf 8389566517))) (node (node (lf 84628054252196339615170568) (lf 900827139535339566) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953526453) (lf 6641602578033813061672) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051105) (lf 6272613635771236352008) (lf 53332690051105) (lf 53332690051105)) (node (lf 1153060609606975724) (lf 9445498667844487168036) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 18144022470681) (lf 94568200896536) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115624272032) (lf 7084360466799689891884) (lf 106115624272032) (lf 106115624272032)) (node (lf 134705812644005) (lf 738668406630465550) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162383) (lf 129755660517446) (lf 3162383) (lf 3162383))) (node (node (lf 11342766243) (lf 138550143057966) (lf 11342766243) (lf 11342766243)) (node (lf 14698602707) (lf 9150620998433449492552) (lf 14698602707) (lf 14698602707)) (node (lf 15906726117) (lf 114359142055956) (lf 15906726117) (lf 15906726117)) (node (lf 3211601) (lf 9445732883612413182040) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 9445732885811436437596) (lf 155653)) (node (lf 15503515811) (lf 123157382692916) (lf 15503515811) (lf 15503515811)) (node (lf 51133264076821) (lf 9150593984532266614870) (lf 51133264076821) (lf 51133264076821)) (node (lf 15906676909) (lf 129752305074196) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171471) (lf 13423370312) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260774) (lf 8265096191712208519192) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123709622395033) (lf 16577593424) (lf 123709622395033) (lf 123709622395033)) (node (lf 16712114389) (lf 1044956066809085978) (lf 16712114389) (lf 16712114389))) (node (node (lf 119307817394327) (lf 1135014320159031342) (lf 119307817394327) (lf 119307817394327)) (node (lf 12953526425) (lf 8486276985408123666472) (lf 12953526425) (lf 12953526425)) (node (lf 53332689952801) (lf 8707583853505326350344) (lf 53332689952801) (lf 53332689952801)) (node (lf 2089087) (lf 122056797306916) (lf 2089087) (lf 2089087))) (node (node (lf 53330676293657) (lf 116558433779736) (lf 53330676293657) (lf 53330676293657)) (node (lf 140750441873568) (lf 8265006130714777223212) (lf 140750441873568) (lf 140750441873568)) (node (lf 1099005867797004452) (lf 6272613639069771235342) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3326223) (lf 122059750096976) (lf 3326223) (lf 3326223)))) (node (node (node (lf 873787397950718084) (lf 3490145) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 828755251310133384) (lf 136352327729216) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 52232775721031) (lf 1071955126732570632) (lf 52232775721031) (lf 52232775721031)) (node (lf 131407411994799) (lf 9445705824631253565460) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 29138736029715) (lf 954870333587488792) (lf 29138736029715) (lf 29138736029715)) (node (lf 1532083) (lf 8412471988117571960860) (lf 1532083) (lf 1532083)) (node (lf 68725987057749) (lf 1112510067527876678) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023639) (lf 8117333092335960277024) (lf 2023639) (lf 2023639))) (node (node (lf 7969822190145161560200) (lf 963877535526600768) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8389140539) (lf 8412526037910170271784) (lf 8389140539) (lf 8389140539)) (node (lf 123710025212121) (lf 8707628889501600137224) (lf 123710025212121) (lf 123710025212121)) (node (lf 2105473) (lf 8781641061171104284708) (lf 2105473) (lf 2105473))) (node (node (lf 123708011454617) (lf 136349911810076) (lf 123708011454617) (lf 123708011454617)) (node (lf 1035945575395639430) (lf 9150449847353957941294) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870067985174806694) (lf 114358739402766) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359007) (lf 127558247841886) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3244399) (lf 9597689991) (lf 9597689991)) (node (lf 1053944579064430763) (lf 138552827412566) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 48934106603545) (lf 129754385448986) (lf 48934106603545) (lf 48934106603545)) (node (lf 140753462198480) (lf 11408850970) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 117110136348821) (lf 1135014319085289502) (lf 117110136348821) (lf 117110136348821)) (node (lf 516135) (lf 8486403079600620503068) (lf 516135) (lf 516135)) (node (lf 1135028616763703452) (lf 1071986465699643500) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445854497302812229816) (lf 8191246169420499304480) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6241394717) (lf 1008922877850550356) (lf 6241394717) (lf 6241394717)) (node (lf 11658900736126092673052) (lf 7822320299542938452008) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 141302345441489) (lf 8560181037701221892104) (lf 141302345441489) (lf 141302345441489)) (node (lf 17249067257) (lf 7969885246033140170794) (lf 17249067257) (lf 17249067257))) (node (node (lf 29140078370853) (lf 105564391079976) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502125705) (lf 7896107282434980642868) (lf 119310502125705) (lf 119310502125705)) (node (lf 16712016103) (lf 9932324884) (lf 16712016103) (lf 16712016103)) (node (lf 3195179) (lf 8560280150977884684358) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740205152083657170948) (lf 3416479) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15906218155) (lf 8264852997332330070040) (lf 15906218155) (lf 15906218155)) (node (lf 103971162662587912732344344) (lf 936847139790258212) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1859795) (lf 972886377069330458) (lf 1859795) (lf 1859795))) (node (node (lf 14429642899) (lf 878300894926897196) (lf 14429642899) (lf 14429642899)) (node (lf 2023575) (lf 7379454321087469649950) (lf 2023575) (lf 2023575)) (node (lf 140202699612319) (lf 8781316786604770230280) (lf 140202699612319) (lf 140202699612319)) (node (lf 2072701) (lf 9445723845626832846880) (lf 2072701) (lf 2072701))) (node (node (lf 122606352326799) (lf 1135032463510175844) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114325151) (lf 9298185926231953539112) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 8560289124092278980616) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 8707863095373921501226) (lf 3227907) (lf 3227907))) (node (node (lf 125905692565637) (lf 136350985551916) (lf 125905692565637) (lf 125905692565637)) (node (lf 761937) (lf 9372062987713613070400) (lf 761937) (lf 761937)) (node (lf 16846266603) (lf 8117306064141126238228) (lf 16846266603) (lf 16846266603)) (node (lf 3309885) (lf 8707863116264642429008) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 286739) (lf 3490135) (lf 8781713150650979549278) (lf 286739)) (node (lf 8486285992611741450374) (lf 109963645616186) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12544308438262711230484) (lf 9150621013826612281444) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1957999) (lf 8191246162823429537812) (lf 1957999) (lf 1957999))) (node (node (lf 1215997190170861574) (lf 15302418532) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 3154485289) (lf 9150593950447406153752) (lf 3154485289) (lf 3154485289)) (node (lf 8265118743802991411352) (lf 16577691740) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 16980549813) (lf 1062971565098647578) (lf 16980549813) (lf 16980549813))) (node (node (lf 101715094446217) (lf 954870335466537012) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622809) (lf 7379481348182792060968) (lf 16711622809) (lf 16711622809)) (node (lf 53332555800609) (lf 90169080578056) (lf 53332555800609) (lf 53332555800609)) (node (lf 115457138711704186634616894) (lf 140748495257636) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10625756967207516225564) (lf 126454038577176) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1630279) (lf 9150593961442522431532) (lf 1630279) (lf 1630279)) (node (lf 61029942616135) (lf 8191075022739054264334) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277077) (lf 140751448047696) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3391845) (lf 2483200005) (lf 2483200005)) (node (lf 1044936279962452104) (lf 117661166649416) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 122610110881991) (lf 12013649934) (lf 122610110881991) (lf 122610110881991)) (node (lf 16040960233) (lf 8707908119275567382548) (lf 16040960233) (lf 16040960233))) (node (node (lf 83418980732527781374738436) (lf 1035935126880305176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568007182266614972436) (lf 8264916049926136627228) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 68725718556701) (lf 1153030368271532102) (lf 68725718556701) (lf 68725718556701)) (node (lf 113643749955258445950943288) (lf 108862389141536) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1270046982769180699) (lf 1116999922857476160) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8389091373) (lf 7084387486198430908456) (lf 8389091373) (lf 8389091373)) (node (lf 123710025179345) (lf 114358336749576) (lf 123710025179345) (lf 123710025179345)) (node (lf 70927023808609) (lf 9445795905419894161444) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1008911880453079196) (lf 94568603549726) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 44535120453641) (lf 9150485876150976970798) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273498665) (lf 127552879132686) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277089) (lf 129757942218856) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10134610055) (lf 3342703) (lf 10134610055) (lf 10134610055)) (node (lf 3020251173) (lf 138553498501216) (lf 3020251173) (lf 3020251173)) (node (lf 66526426882121) (lf 936847139521822752) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007699) (lf 1044928579017981978) (lf 1007699) (lf 1007699))) (node (node (lf 7822230218758660702340) (lf 878300894658461736) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564857) (lf 9150539909450900865052) (lf 1564857) (lf 1564857)) (node (lf 53332690001951) (lf 5460875831733246869512) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523849851) (lf 8191291205416773091360) (lf 8523849851) (lf 8523849851))) (node (node (lf 14832378013) (lf 1026938375871692886) (lf 14832378013) (lf 14832378013)) (node (lf 4228243487) (lf 9150485872852442087464) (lf 4228243487) (lf 4228243487)) (node (lf 9445746397716005191888) (lf 8191291192222633558024) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 17249050873) (lf 7969930282029413957674) (lf 17249050873) (lf 17249050873))) (node (node (lf 88255274414894044227608610) (lf 126455112319016) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128107132035209) (lf 9298023806540972556346) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712016101) (lf 1071938082556821524) (lf 16712016101) (lf 16712016101)) (node (lf 3326251) (lf 9445777909713082318918) (lf 3326251) (lf 3326251)))) (node (node (node (lf 756688309476966532) (lf 3506559) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3154468879) (lf 7822176175558769311768) (lf 3154468879) (lf 3154468879)) (node (lf 123709622509769) (lf 1062947929356861476) (lf 123709622509769) (lf 123709622509769)) (node (lf 2007157) (lf 1062958370958917658) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 1035935128222482476) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 7084324430306089467934) (lf 3825639465) (lf 3825639465)) (node (lf 1144037465621479582) (lf 9127018504) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 8389501021) (lf 8707908125872637149216) (lf 8389501021) (lf 8389501021))) (node (node (lf 855771900802154638) (lf 1144040762276560998) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 532513) (lf 9372062974519473537064) (lf 532513) (lf 532513)) (node (lf 13134604255219359170596) (lf 8707908112678497615880) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3383707) (lf 9445777894319919530026) (lf 3383707) (lf 3383707))) (node (node (lf 8412490009117514285188) (lf 102266258800686) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6510223433) (lf 9150539933640156676168) (lf 6510223433) (lf 6510223433)) (node (lf 16040943787) (lf 7305676346494193844244) (lf 16040943787) (lf 16040943787)) (node (lf 3162439) (lf 8560280160873489334360) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3162463) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 138550948364346) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510599237781) (lf 806234502379896840) (lf 121510599237781) (lf 121510599237781)) (node (lf 201219084509230) (lf 8117504222524730900500) (lf 201219084509230) (lf 201219084509230))) (node (node (lf 11678236815) (lf 17047249022) (lf 11678236815) (lf 11678236815)) (node (lf 1369129474180087848) (lf 9371657643955939688476) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 9150593986187708924056) (lf 15839158380) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 9298276040562678857908) (lf 1071986461069115418) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 119307817394313) (lf 1116999922052169780) (lf 119307817394313) (lf 119307817394313)) (node (lf 104466155454634) (lf 9150368779262130241576) (lf 104466155454634) (lf 104466155454634)) (node (lf 70925010280529) (lf 8191093033839028895752) (lf 70925010280529) (lf 70925010280529)) (node (lf 141304358756543) (lf 7969930278730879074340) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 106113677910173) (lf 86871887822876) (lf 106113677910173) (lf 106113677910173)) (node (lf 1468220762355195910) (lf 9372062976718496792620) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 131407277777095) (lf 90169483231246) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490073) (lf 129756868477016) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1220741) (lf 3424615) (lf 1220741) (lf 1220741)) (node (lf 1342097980676988962) (lf 136352864600136) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 9076798002144061571222) (lf 1071955127135223822) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16040927441) (lf 972865486348091418) (lf 16040927441) (lf 16040927441))) (node (node (lf 86321931657363) (lf 963877533110681628) (lf 86321931657363) (lf 86321931657363)) (node (lf 828761849185206420) (lf 8412526031313100505116) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 121510733455517) (lf 1112510068735836248) (lf 121510733455517) (lf 121510733455517)) (node (lf 141303956283609) (lf 122056528871456) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 18143888236565) (lf 963880284506996808) (lf 18143888236565) (lf 18143888236565)) (node (lf 8389140533) (lf 7379562412976084877352) (lf 8389140533) (lf 8389140533)) (node (lf 123710025113761) (lf 127552476479496) (lf 123710025113761) (lf 123710025113761)) (node (lf 70926889590849) (lf 118758665027626) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 2885984291) (lf 109961766567966) (lf 2885984291) (lf 2885984291)) (node (lf 57730333810761) (lf 9150620984139798331438) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500738633) (lf 8560181040999756775438) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195173) (lf 140753327095916) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13356032135) (lf 3408249) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964965) (lf 136354877866086) (lf 59926403964965) (lf 59926403964965)) (node (lf 66526963769429) (lf 1044933530578911264) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007251) (lf 14496235546) (lf 2007251) (lf 2007251))) (node (node (lf 2080579607) (lf 963877533915988008) (lf 2080579607) (lf 2080579607)) (node (lf 1564851) (lf 9298167905236374257692) (lf 1564851) (lf 1564851)) (node (lf 1576312652513853470) (lf 666607513386516488) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 16980599003) (lf 8117540257918819696672) (lf 16980599003) (lf 16980599003))) (node (node (lf 18144022454287) (lf 1144031966183538774) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953575599) (lf 9150539916047970631720) (lf 12953575599) (lf 12953575599)) (node (lf 9445746397715736690848) (lf 8117540244724680163336) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 17249050817) (lf 9445669807928862441514) (lf 17249050817) (lf 17249050817))) (node (node (lf 99517413499043) (lf 95669054717996) (lf 99517413499043) (lf 99517413499043)) (node (lf 1044949476249747592) (lf 8265042170506912530496) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835899561) (lf 7969714097152671875092) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260721) (lf 8560262142076933308496) (lf 3260721) (lf 3260721)))) (node (node (node (lf 900812294652502150) (lf 13087506460) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 96218744414351) (lf 8264916047727113371672) (lf 96218744414351) (lf 96218744414351)) (node (lf 136903762043033) (lf 936847140192911402) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121131061) (lf 1044949469739221018) (lf 8121131061) (lf 8121131061))) (node (node (lf 48930482233353) (lf 878300895061114926) (lf 48930482233353) (lf 48930482233353)) (node (lf 8120705081) (lf 8265042151815214858270) (lf 8120705081) (lf 8120705081)) (node (lf 53332690051161) (lf 1044909887320178696) (lf 53332690051161) (lf 53332690051161)) (node (lf 141304224653533) (lf 93469494558756) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8191210140627843072142) (lf 85772107743256) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8657575969) (lf 8486285994806401679404) (lf 8657575969) (lf 8657575969)) (node (lf 130307497681061) (lf 6272559595874242691086) (lf 130307497681061) (lf 130307497681061)) (node (lf 3260681) (lf 120959567364166) (lf 3260681) (lf 3260681))) (node (node (lf 3154452519) (lf 123156980039726) (lf 3154452519) (lf 3154452519)) (node (lf 5839167571) (lf 9150593976835685220424) (lf 5839167571) (lf 5839167571)) (node (lf 1941613) (lf 8781415872393642328084) (lf 1941613) (lf 1941613)) (node (lf 3293511) (lf 8560289168072744091736) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 128104447402121) (lf 117660629778496) (lf 128104447402121) (lf 128104447402121)) (node (lf 1098997070630109332) (lf 990890333439754248) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16040943791) (lf 8117540251321749930004) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812127763) (lf 878300893584719896) (lf 1812127763) (lf 1812127763)) (node (lf 167130062766120) (lf 7084306414808068325404) (lf 167130062766120) (lf 167130062766120)) (node (lf 14967070931) (lf 16577839214) (lf 14967070931) (lf 14967070931)) (node (lf 974935) (lf 8191093047033168429088) (lf 974935) (lf 974935))) (node (node (lf 7969714099905612644488) (lf 1116999922454822970) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1126004372998078634) (lf 7084360464600666636328) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 106390194929471084095537232) (lf 93467615510536) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445881521099734106302) (lf 8117540260117842952228) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 123708011454623) (lf 109961632350236) (lf 123708011454623) (lf 123708011454623)) (node (lf 1035945575462789314) (lf 7084387489496965791790) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9076870068535266394310) (lf 7674611224670521081870) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244315) (lf 127558113624156) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1006706695) (lf 3309933) (lf 1006706695) (lf 1006706695)) (node (lf 102816082665643) (lf 125358553464916) (lf 102816082665643) (lf 102816082665643)) (node (lf 1777753) (lf 135800692178970) (lf 1777753) (lf 1777753)) (node (lf 17248919761) (lf 891802890870751258) (lf 17248919761) (lf 17248919761))) (node (node (lf 86321931657349) (lf 878304192522305566) (lf 86321931657349) (lf 86321931657349)) (node (lf 1098977826827436180) (lf 8412553052910864777244) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 139103053717661) (lf 1062971569863491678) (lf 139103053717661) (lf 139103053717661)) (node (lf 141303956185305) (lf 140748226822176) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 51129237069845) (lf 1117002671837872200) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389042205) (lf 8412580081105698816040) (lf 8389042205) (lf 8389042205)) (node (lf 123709890961569) (lf 7674737322161552801800) (lf 123709890961569) (lf 123709890961569)) (node (lf 14167680481138641207360) (lf 129753781469226) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 11476983971) (lf 94569274638376) (lf 11476983971) (lf 11476983971)) (node (lf 119311039013063) (lf 8265006135112823734324) (lf 119311039013063) (lf 119311039013063)) (node (lf 13282128667113555558440) (lf 8560280120191559106574) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3326245) (lf 8117540278809540624454) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205143286557491204) (lf 3506553) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 892973) (lf 139654889193596) (lf 892973) (lf 892973)) (node (lf 66526963769417) (lf 806237802793877540) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023603) (lf 15838576666) (lf 2023603) (lf 2023603))) (node (node (lf 10671562903) (lf 1116999921246863400) (lf 10671562903) (lf 10671562903)) (node (lf 1564823) (lf 9298275991627431346204) (lf 1564823) (lf 1564823)) (node (lf 140202833862871) (lf 7969660047360073564168) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816699) (lf 9445705831228323332128) (lf 17114816699) (lf 17114816699))) (node (node (lf 86441664369572614550765582) (lf 1135030264486920288) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325087) (lf 9298167911833444024360) (lf 12819325087) (lf 12819325087)) (node (lf 15772475619) (lf 8191345235418162102280) (lf 15772475619) (lf 15772475619)) (node (lf 9482770506747171569856) (lf 8781623050071129653290) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 125905692598437) (lf 117659287601196) (lf 125905692598437) (lf 125905692598437)) (node (lf 1794243) (lf 9150593972437638709312) (lf 1794243) (lf 1794243)) (node (lf 136904835670185) (lf 9445453623052120358932) (lf 136904835670185) (lf 136904835670185)) (node (lf 3359031) (lf 8191345275000580702288) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1278084) (lf 13087653934) (lf 1278084) (lf 1278084)) (node (lf 131403384971407) (lf 7896107267041817853976) (lf 131403384971407) (lf 131403384971407)) (node (lf 136903762026697) (lf 1153019922307088426) (lf 136903762026697) (lf 136903762026697)) (node (lf 7852564565) (lf 999917870841004058) (lf 7852564565) (lf 7852564565))) (node (node (lf 84628054252200188107210760) (lf 963877534318641198) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416622761) (lf 7084324435803647606824) (lf 12416622761) (lf 12416622761)) (node (lf 53332690018385) (lf 87970057289736) (lf 53332690018385) (lf 53332690018385)) (node (lf 1153060609606975708) (lf 108862657576996) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 35736342749209) (lf 95667712540696) (lf 35736342749209) (lf 35736342749209)) (node (lf 140750441922744) (lf 8264952087519248678956) (lf 140750441922744) (lf 140750441922744)) (node (lf 134706081079461) (lf 9529671694) (lf 134706081079461) (lf 134706081079461)) (node (lf 3211535) (lf 130855172161606) (lf 3211535) (lf 3211535))) (node (node (lf 11745435815) (lf 139649654702126) (lf 11745435815) (lf 11745435815)) (node (lf 14430134419) (lf 9298276015816687157320) (lf 14430134419) (lf 14430134419)) (node (lf 16980484331) (lf 118757188632596) (lf 16980484331) (lf 16980484331)) (node (lf 3244369) (lf 8707908156658962727000) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 286725) (lf 3473749) (lf 8781695135152958406748) (lf 286725)) (node (lf 11745419399) (lf 126455917625396) (lf 11745419399) (lf 11745419399)) (node (lf 12544200349672429731860) (lf 9371954913417183887446) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16980484269) (lf 130851816718356) (lf 16980484269) (lf 16980484269))) (node (node (lf 148436083138566) (lf 14228676692) (lf 148436083138566) (lf 148436083138566)) (node (lf 1071952929991475342) (lf 9150539907251877609496) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 136904298930329) (lf 14496981080) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712114357) (lf 1071977664975962138) (lf 16712114357) (lf 16712114357))) (node (node (lf 119307280507017) (lf 1144021519413788718) (lf 119307280507017) (lf 119307280507017)) (node (lf 16711688377) (lf 9150359772062875484200) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329633) (lf 8781370829800298774536) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023726687) (lf 127554355527716) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10625612834976808796184) (lf 117657945423896) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1630403) (lf 9298023798844391161900) (lf 1630403) (lf 1630403)) (node (lf 1099008066820260004) (lf 87970459942926) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178773) (lf 127557308317776) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 1044936279962468516) (lf 138551351017536) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 103367511432038939215151126) (lf 1153019920025387016) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203773485231) (lf 8560280123490093989908) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801155093) (lf 963877532842246168) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466531) (lf 8486258964412544385052) (lf 1466531) (lf 1466531)) (node (lf 53332555767837) (lf 1044943977214443590) (lf 53332555767837) (lf 53332555767837)) (node (lf 2039929) (lf 8560054950105794822176) (lf 2039929) (lf 2039929))) (node (node (lf 32437673631771) (lf 1008913531800387648) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959857197) (lf 9150395800859894513704) (lf 3959857197) (lf 3959857197)) (node (lf 123710025212113) (lf 8781415865796572561416) (lf 123710025212113) (lf 123710025212113)) (node (lf 70927023841401) (lf 8707863092075386617892) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 864779649745649816) (lf 138548935098396) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1646665) (lf 9298023799943902789678) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 118756785979406) (lf 1908841) (lf 1908841)) (node (lf 3178785) (lf 129757271130206) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10134560903) (lf 3260783) (lf 10134560903) (lf 10134560903)) (node (lf 1053944578930204834) (lf 125359358771296) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 53332287348809) (lf 806234503990509600) (lf 53332287348809) (lf 53332287348809)) (node (lf 140753462165712) (lf 891806189405683738) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 6641530511650192507012) (lf 1144021518340046878) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516119) (lf 9150485866255372320796) (lf 516119) (lf 516119)) (node (lf 1135030266232471708) (lf 1112519965682810988) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9187586568371679461560) (lf 8560181050895361425440) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6241361941) (lf 1026937276360065108) (lf 6241361941) (lf 6241361941)) (node (lf 4362592287) (lf 8265042157312772997160) (lf 4362592287) (lf 4362592287)) (node (lf 123709622460577) (lf 8781541966586139164680) (lf 123709622460577) (lf 123709622460577)) (node (lf 141304358969537) (lf 8117459198623085019178) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 55528357437477) (lf 109962437656616) (lf 55528357437477) (lf 55528357437477)) (node (lf 128106595147913) (lf 9298167918430513791028) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257865) (lf 936830091722440724) (lf 15638257865) (lf 15638257865)) (node (lf 3244331) (lf 8560289158177139441734) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110511187370119) (lf 3359103) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906218149) (lf 9297870665461944008728) (lf 15906218149) (lf 15906218149)) (node (lf 103972048137830297584074776) (lf 972875936809287716) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1859763) (lf 990900775847247898) (lf 1859763) (lf 1859763))) (node (node (lf 10671546503) (lf 878307491996762156) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361316282518) (lf 9297915704756752678942) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699579551) (lf 9445399573259522048008) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889492573) (lf 8560289137286418513952) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122608365609119) (lf 1144039662764933220) (lf 122608365609119) (lf 122608365609119)) (node (lf 1581121) (lf 9150620980841263448104) (lf 1581121) (lf 1581121)) (node (lf 59930430971941) (lf 8707863076682223829000) (lf 59930430971941) (lf 59930430971941)) (node (lf 3318163) (lf 8781650071668893925418) (lf 3318163) (lf 3318163))) (node (node (lf 125906229436549) (lf 138550008840236) (lf 125906229436549) (lf 125906229436549)) (node (lf 893009) (lf 9372081002112122585152) (lf 893009) (lf 893009)) (node (lf 15906726059) (lf 8707601874500905631764) (lf 15906726059) (lf 15906726059)) (node (lf 3326269) (lf 8781650092559614853200) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1161947396767268868) (lf 3178841) (lf 8781713156148537688168) (lf 1161947396767268868)) (node (lf 1384489) (lf 116560715481146) (lf 1384489) (lf 1384489)) (node (lf 121510599237843) (lf 9372081032898448162936) (lf 121510599237843) (lf 121510599237843)) (node (lf 69826438291503) (lf 8560181044298291658772) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 96217938911367) (lf 15436636262) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362461229) (lf 7084261378811794538524) (lf 4362461229) (lf 4362461229)) (node (lf 9150593986187843240088) (lf 15570722920) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 16443547861) (lf 1071978764487606298) (lf 16443547861) (lf 16443547861))) (node (node (lf 119307280490633) (lf 963877534721294388) (lf 119307280490633) (lf 119307280490633)) (node (lf 9150449853405299277976) (lf 8264925063722461151272) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010313297) (lf 7674584199774221926408) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358985951) (lf 7674737337554715590692) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10625756967207516225560) (lf 136349643374616) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 56630687899719) (lf 9298167914032467279916) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 8560009904213916385294) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293461) (lf 120960775323736) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1122437) (lf 3457381) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 123158724870216) (lf 1400875) (lf 1400875)) (node (lf 119311441649815) (lf 936847138313863182) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248936173) (lf 8781713109969049321492) (lf 17248936173) (lf 17248936173))) (node (node (lf 83418980840616371656237074) (lf 1116999920173121560) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 101716973625493) (lf 9150359765465805717532) (lf 101716973625493) (lf 101716973625493)) (node (lf 12839492374438441811996) (lf 1044949474772582480) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 113643749955258445950812216) (lf 114359947362336) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1270046982634954770) (lf 1135014321366990912) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 8389091357) (lf 7379535391378320605224) (lf 8389091357) (lf 8389091357)) (node (lf 141302345490649) (lf 118756383326216) (lf 141302345490649) (lf 141302345490649)) (node (lf 70927023808577) (lf 9445804912619148918820) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1008911880453079192) (lf 95668115193886) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57730333745223) (lf 8265096203806836424750) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500755017) (lf 129751902421006) (lf 66527500755017) (lf 66527500755017)) (node (lf 3293473) (lf 130857453863016) (lf 3293473) (lf 3293473)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (node (lf 368683) (lf 139653010145376) (lf 368683) (lf 368683)) (node (lf 48934106505241) (lf 1112503467907874848) (lf 48934106505241) (lf 48934106505241)) (node (lf 2023669) (lf 1071950177184858138) (lf 2023669) (lf 2023669))) (node (node (lf 7822230220957683957892) (lf 878307491728326696) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515687) (lf 8265105201110486532124) (lf 1515687) (lf 1515687)) (node (lf 69825498701855) (lf 6051171642093026263048) (lf 69825498701855) (lf 69825498701855)) (node (lf 8523833403) (lf 8560226086891635212320) (lf 8523833403) (lf 8523833403))) (node (node (lf 14832345237) (lf 1035945575126450262) (lf 14832345237) (lf 14832345237)) (node (lf 8523341871) (lf 9298059825442386935848) (lf 8523341871) (lf 8523341871)) (node (lf 8302034753247350751392) (lf 8560226073697495678984) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 141304224751841) (lf 8117504234619358806058) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 88255274378863047984037892) (lf 136350717116456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107668906121) (lf 9371810782835944980538) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241481) (lf 87970862596116) (lf 15638241481) (lf 15638241481)) (node (lf 3178801) (lf 8781713137456840015942) (lf 3178801) (lf 3178801)))) (node (node (node (lf 900803497552822404) (lf 3277185) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449468971) (lf 8412471985918548705304) (lf 7449468971) (lf 7449468971)) (node (lf 123709622509721) (lf 1071955128611618852) (lf 123709622509721) (lf 123709622509721)) (node (lf 8389599349) (lf 972891874627551258) (lf 8389599349) (lf 8389599349))) (node (node (lf 18143619751945) (lf 1116999921515298860) (lf 18143619751945) (lf 18143619751945)) (node (lf 3825639449) (lf 7822203200455068467230) (lf 3825639449) (lf 3825639449)) (node (lf 1144037465621446814) (lf 936823494652674056) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224768221) (lf 9445777888822361391136) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 999887088878010510) (lf 1135043458626453624) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1056833) (lf 9372080988917983051816) (lf 1056833) (lf 1056833)) (node (lf 13134604257418382426148) (lf 8781713103371979554824) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3178761) (lf 9445795908718429044778) (lf 3178761) (lf 3178761))) (node (node (lf 8412526037914533249156) (lf 105564793733166) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 184724396580936) (lf 8265105225299742343240) (lf 184724396580936) (lf 184724396580936)) (node (lf 15772442795) (lf 7674611227969055965204) (lf 15772442795) (lf 15772442795)) (node (lf 3211591) (lf 8707854113463434182744) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3211615) (lf 1597573) (lf 1597573)) (node (lf 7046766601) (lf 139650460008506) (lf 7046766601) (lf 7046766601)) (node (lf 134705007206549) (lf 12013600776) (lf 134705007206549) (lf 134705007206549)) (node (lf 1648386740300070958) (lf 8191291198819703324692) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 95668115988614) (lf 878288798956634136) (lf 95668115988614) (lf 95668115988614)) (node (lf 1369129474180087848) (lf 6346436651858344083484) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 14967087323) (lf 15838666860) (lf 14967087323) (lf 14967087323)) (node (lf 991351) (lf 90170691190816) (lf 991351) (lf 991351))) (node (node (lf 119309428072601) (lf 1144021519816441908) (lf 119309428072601) (lf 119309428072601)) (node (lf 1126004372998078634) (lf 9297942731852075089960) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332287299617) (lf 8707601867903835865096) (lf 53332287299617) (lf 53332287299617)) (node (lf 140204578824415) (lf 8117504231320823922724) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 123705863954589) (lf 92369446043676) (lf 123705863954589) (lf 123705863954589)) (node (lf 1468229558448218118) (lf 6862999539014284247086) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 131407277777063) (lf 7305649321597894688782) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522841) (lf 130856380121176) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1351813) (lf 3211625) (lf 1351813) (lf 1351813)) (node (lf 1342104577880981547) (lf 138551887888456) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 9076770979996205891734) (lf 1153019920428040206) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248936145) (lf 1153009474127265818) (lf 17248936145) (lf 17248936145))) (node (node (lf 99516071190675) (lf 1144021518205829148) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098979476296319140) (lf 9297969746852769595420) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103053766813) (lf 1153040263876182104) (lf 139103053766813) (lf 139103053766813)) (node (lf 136905641238745) (lf 127554087092256) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2214830107) (lf 1008916280780783688) (lf 2214830107) (lf 2214830107)) (node (lf 8389140525) (lf 7822284270745919422504) (lf 8389140525) (lf 8389140525)) (node (lf 141302345490593) (lf 129751499767816) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926889394241) (lf 120957688315946) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 11208532131) (lf 123155906297886) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852041) (lf 7084387492795500675124) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500738601) (lf 9445624756539425865742) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227941) (lf 140753461313646) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 7315234859) (lf 138553901154406) (lf 7315234859) (lf 7315234859)) (node (lf 53332287332377) (lf 1062947929088426016) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007219) (lf 14764703770) (lf 2007219) (lf 2007219))) (node (node (lf 5838675991) (lf 1008913530189774888) (lf 5838675991) (lf 5838675991)) (node (lf 1466535) (lf 9371954881531346681884) (lf 1466535) (lf 1466535)) (node (lf 1576329145255452702) (lf 6051198663690790535176) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 16980598971) (lf 8191327234213792120864) (lf 16980598971) (lf 16980598971))) (node (node (lf 52229017165851) (lf 1026943873429831776) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575583) (lf 8265105207707556298792) (lf 12953575583) (lf 12953575583)) (node (lf 6913040483) (lf 8560262102494514708488) (lf 6913040483) (lf 6913040483)) (node (lf 17249018081) (lf 8117540263416377835562) (lf 17249018081) (lf 17249018081))) (node (node (lf 125906229436579) (lf 98967589650476) (lf 125906229436579) (lf 125906229436579)) (node (lf 1044953874296258696) (lf 9150485886046581620800) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16712016073) (lf 8191075026037589147668) (lf 16712016073) (lf 16712016073)) (node (lf 3309873) (lf 8707836094666878156880) (lf 3309873) (lf 3309873)))) (node (node (node (lf 900812294652502148) (lf 13087522846) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131403384971431) (lf 9150359763266782461976) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709622493385) (lf 1044933531249999914) (lf 123709622493385) (lf 123709622493385)) (node (lf 8389566565) (lf 1071971067906097178) (lf 8389566565) (lf 8389566565))) (node (node (lf 84628054144109948558278664) (lf 878304193596047406) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8120639529) (lf 9150485867354883948574) (lf 8120639529) (lf 8120639529)) (node (lf 53332690051153) (lf 1071931485487054856) (lf 53332690051153) (lf 53332690051153)) (node (lf 139104664527069) (lf 7305676355290286866468) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 999903581552427150) (lf 86871619387416) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 141300197744801) (lf 9150368781461153497132) (lf 141300197744801) (lf 141300197744801)) (node (lf 134706081112293) (lf 81373390077966) (lf 134706081112293) (lf 134706081112293)) (node (lf 3293449) (lf 122059079008326) (lf 3293449) (lf 3293449))) (node (node (lf 6912548903) (lf 126455514972206) (lf 6912548903) (lf 6912548903)) (node (lf 14430150867) (lf 8486529204579442917448) (lf 14430150867) (lf 14430150867)) (node (lf 68726792429613) (lf 9445498659048394145812) (lf 68726792429613) (lf 68726792429613)) (node (lf 3342663) (lf 8707863120662688940120) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335443) (lf 3342687) (lf 1335443) (lf 1335443)) (node (lf 101716168319113) (lf 123158187999296) (lf 101716168319113) (lf 101716168319113)) (node (lf 1098999269653364884) (lf 1044933528968298504) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114718439) (lf 8560262109091584475156) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 878304192119652376) (lf 10134659219) (lf 10134659219)) (node (lf 167130062749736) (lf 7379454319987958022172) (lf 167130062749736) (lf 167130062749736)) (node (lf 16846151899) (lf 17181335680) (lf 16846151899) (lf 16846151899)) (node (lf 2040055) (lf 8781388857392947822624) (lf 2040055) (lf 2040055))) (node (node (lf 7969822190145161576596) (lf 1135014320964337722) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4362559541) (lf 7379508369780556333096) (lf 4362559541) (lf 4362559541)) (node (lf 106390194929471084095537184) (lf 7674611221371986198536) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445881521099733975230) (lf 8707836070477622345764) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 106113677893785) (lf 116558702215196) (lf 106113677893785) (lf 106113677893785)) (node (lf 963880284776317062) (lf 7822257252446690033710) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076870068535266394278) (lf 7969759129850410778638) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277083) (lf 129757136912476) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4764803079) (lf 3342701) (lf 4764803079) (lf 4764803079)) (node (lf 129204361732267) (lf 138552693194836) (lf 129204361732267) (lf 129204361732267)) (node (lf 53332287348821) (lf 1466394) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248886993) (lf 936838887815544858) (lf 17248886993) (lf 17248886993))) (node (node (lf 99516339658901) (lf 878307491057238046) (lf 99516339658901) (lf 99516339658901)) (node (lf 516153) (lf 9150422815860589019164) (lf 516153) (lf 516153)) (node (lf 1135030266232520916) (lf 1062977067421630568) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141303956054201) (lf 7674737335355692335136) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6241361947) (lf 1135017070347386952) (lf 6241361947) (lf 6241361947)) (node (lf 8388976669) (lf 9150449844055423057960) (lf 8388976669) (lf 8388976669)) (node (lf 141302345474257) (lf 7969885227341442498568) (lf 141302345474257) (lf 141302345474257)) (node (lf 17249067261) (lf 130853293113386) (lf 17249067261) (lf 17249067261))) (node (node (lf 15235113123) (lf 95668786282536) (lf 15235113123) (lf 15235113123)) (node (lf 128107132035271) (lf 9150449850652492824628) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196222757367775272) (lf 9445732842930482954254) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3457321) (lf 8560262136579375169606) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9740205152082650513412) (lf 3539321) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7315234853) (lf 5829873772398985314328) (lf 7315234853) (lf 7315234853)) (node (lf 53332287234073) (lf 12013830180) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056419) (lf 15972810778) (lf 2056419) (lf 2056419))) (node (node (lf 10268893319) (lf 1135014319756378152) (lf 10268893319) (lf 10268893319)) (node (lf 2023615) (lf 9372062967922403770396) (lf 2023615) (lf 2023615)) (node (lf 123710025162911) (lf 8117233999950018412552) (lf 123710025162911) (lf 123710025162911)) (node (lf 16846250171) (lf 8191345248612301635616) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521357582479) (lf 1144037463741677664) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325179) (lf 9371954888128416448552) (lf 17114325179) (lf 17114325179)) (node (lf 15504007331) (lf 8560280116893024223240) (lf 15504007331) (lf 15504007331)) (node (lf 3162371) (lf 8560280135584721895466) (lf 3162371) (lf 3162371))) (node (node (lf 99517145063557) (lf 123156845821996) (lf 99517145063557) (lf 99517145063557)) (node (lf 1925315) (lf 9298167925027583557696) (lf 1925315) (lf 1925315)) (node (lf 9150634525732254580904) (lf 90169885884436) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3178813) (lf 8781641085360360095824) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1409156) (lf 13087703092) (lf 1409156) (lf 1409156)) (node (lf 131403384938639) (lf 8265042148516679974936) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311307448473) (lf 13289021510) (lf 119311307448473) (lf 119311307448473)) (node (lf 7852433461) (lf 1044953867785797658) (lf 7852433461) (lf 7852433461))) (node (node (lf 84628054252200188107194376) (lf 1008913530592428078) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416622745) (lf 7379472340983537303592) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329689) (lf 7305631303900850290696) (lf 70925010329689) (lf 70925010329689)) (node (lf 1153060609606910172) (lf 114360215797796) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 53328528793625) (lf 98966247473176) (lf 53328528793625) (lf 53328528793625)) (node (lf 1153027620231119008) (lf 9297969755648862617644) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1099008067021611234) (lf 972855590743392270) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3244303) (lf 140750776959046) (lf 3244303) (lf 3244303))) (node (node (lf 11342766215) (lf 102266661453876) (lf 11342766215) (lf 11342766215)) (node (lf 14698569875) (lf 8265105231896812109908) (lf 14698569875) (lf 14698569875)) (node (lf 15906726061) (lf 120956211920916) (lf 15906726061) (lf 15906726061)) (node (lf 3260753) (lf 8781713147352444665944) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 155655) (lf 3359063) (lf 8781695136252470034526) (lf 155655)) (node (lf 15503581351) (lf 138550545711156) (lf 15503581351) (lf 15503581351)) (node (lf 102762974726248130400632852) (lf 9372063005305799114848) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104127590573) (lf 140747421515796) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 148437156880390) (lf 14362894422) (lf 148437156880390) (lf 148437156880390)) (node (lf 1071961176664260750) (lf 8265105198911463276568) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 136903761928345) (lf 16577658968) (lf 136903761928345) (lf 136903761928345)) (node (lf 16980549861) (lf 1153042459476590618) (lf 16980549861) (lf 16980549861))) (node (node (lf 88520954912905) (lf 878307492533633076) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416524441) (lf 9297933724652820332584) (lf 12416524441) (lf 12416524441)) (node (lf 53332555800657) (lf 9445453616455050592264) (lf 53332555800657) (lf 53332555800657)) (node (lf 115457138711704186634747998) (lf 129753378816036) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10625756950164884652056) (lf 123155503644696) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1728707) (lf 8265096202707324796972) (lf 1728707) (lf 1728707)) (node (lf 1099008067021611172) (lf 7305631307199385174030) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3195157) (lf 129756331606096) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 1409359877) (lf 1409359877)) (node (lf 1044928033423917192) (lf 139650862661696) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 103367511432038939215052822) (lf 806234502782550030) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140203773452463) (lf 8707854076080038838292) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801187861) (lf 1008913529116033048) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466515) (lf 9150341751067296202780) (lf 1466515) (lf 1466515)) (node (lf 8389402717) (lf 1112516664597741638) (lf 8389402717) (lf 8389402717)) (node (lf 70926621024345) (lf 8781415878990712094752) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10404224882845128286226) (lf 1026927930309902400) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959857181) (lf 9297969753449839362088) (lf 3959857181) (lf 3959857181)) (node (lf 141302345490653) (lf 9445498652451324379144) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023841377) (lf 9445732855025110859812) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1008894837821505688) (lf 139648446742556) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 48933703852103) (lf 8412616113201252728878) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500755045) (lf 120955809267726) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211553) (lf 130856782774366) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 1053944579064422562) (lf 126458870415456) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 66526963769431) (lf 12013797408) (lf 66526963769431) (lf 66526963769431)) (node (lf 140753327947984) (lf 936842186350477338) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 7822122132367603810436) (lf 878296496611885096) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123072213014) (lf 7896161312436369653788) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1826911) (lf 1153051258992459884) (lf 1826911) (lf 1826911)) (node (lf 9445854497302006923448) (lf 8707755003485306273824) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10805813397) (lf 1117009268907638868) (lf 10805813397) (lf 10805813397)) (node (lf 8523358271) (lf 8412616109902717845544) (lf 8523358271) (lf 8523358271)) (node (lf 141302345441441) (lf 7969930263337716285448) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249067233) (lf 8191246174918057443370) (lf 17249067233) (lf 17249067233))) (node (node (lf 55528894308389) (lf 123156577386536) (lf 55528894308389) (lf 55528894308389)) (node (lf 128107668971721) (lf 8265006138411358617658) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257833) (lf 990873288056193044) (lf 15638257833) (lf 15638257833)) (node (lf 3260715) (lf 8781650087062056714310) (lf 3260715) (lf 3260715)))) (node (node (node (lf 110511187370117) (lf 3383707) (lf 110511187370117) (lf 110511187370117)) (node (lf 129753983303844) (lf 6641584554839210524696) (lf 129753983303844) (lf 129753983303844)) (node (lf 119311441764553) (lf 990890335318802468) (lf 119311441764553) (lf 119311441764553)) (node (lf 1728691) (lf 999907975236206618) (lf 1728691) (lf 1728691))) (node (node (lf 14429708439) (lf 963877534184423468) (lf 14429708439) (lf 14429708439)) (node (lf 1515577) (lf 9371702681051725103134) (lf 1515577) (lf 1515577)) (node (lf 1144037465621479638) (lf 738665108095582216) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 8658067565) (lf 8781650066171335786528) (lf 8658067565) (lf 8658067565))) (node (node (lf 122606218043535) (lf 1117019164512288870) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592289) (lf 9298194933431208296488) (lf 4362592289) (lf 4362592289)) (node (lf 13134604257418583777378) (lf 8781650052977196253192) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3514795) (lf 8707908131370195288106) (lf 3514795) (lf 3514795))) (node (node (lf 6641602578041397330052) (lf 139649520484396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 893021) (lf 7896161336625625464904) (lf 893021) (lf 893021)) (node (lf 16040943843) (lf 8781388850795878055956) (lf 16040943843) (lf 16040943843)) (node (lf 3350935) (lf 9445732879214366670928) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3227993) (lf 9445804952201567518828) (lf 1106053)) (node (lf 2751766537) (lf 123157785346106) (lf 2751766537) (lf 2751766537)) (node (lf 121510330785941) (lf 806222407751811080) (lf 121510330785941) (lf 121510330785941)) (node (lf 201219084509286) (lf 8781541973183208931348) (lf 201219084509286) (lf 201219084509286))) (node (node (lf 10604372102) (lf 16644595832) (lf 10604372102) (lf 10604372102)) (node (lf 4362461225) (lf 7895918118056491204636) (lf 4362461225) (lf 4362461225)) (node (lf 9150562459341049888920) (lf 16577790056) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 16443547829) (lf 1062977062656868378) (lf 16443547829) (lf 16443547829))) (node (node (lf 119309428007061) (lf 1008913530995081268) (lf 119309428007061) (lf 119309428007061)) (node (lf 1531963) (lf 8412499016312405999656) (lf 1531963) (lf 1531963)) (node (lf 53332555735073) (lf 7969732104954111623176) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358887647) (lf 7969885242734605287460) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10625756967207516209176) (lf 138548666662936) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 56629748359175) (lf 8486529189186280128556) (lf 56629748359175) (lf 56629748359175)) (node (lf 108203214782563847118798886) (lf 9445453619753585475598) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408153) (lf 122060286967896) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000343173) (lf 3539301) (lf 10000343173) (lf 10000343173)) (node (lf 32438747504683) (lf 125357748158536) (lf 32438747504683) (lf 32438747504683)) (node (lf 122609976631495) (lf 1044933529370951694) (lf 122609976631495) (lf 122609976631495)) (node (lf 16040960209) (lf 9445795896623801139220) (lf 16040960209) (lf 16040960209))) (node (node (lf 83418980840616371454885892) (lf 1144021517937393688) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702591025301) (lf 6862999529118679597084) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709890977949) (lf 1062963873282097232) (lf 123709890977949) (lf 123709890977949)) (node (lf 113643491687329514818043960) (lf 118757993938976) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1270046982769172498) (lf 1144021520621748288) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 4362510381) (lf 9297996775047603634216) (lf 4362510381) (lf 4362510381)) (node (lf 123710025179297) (lf 120955406614536) (lf 123710025179297) (lf 123710025179297)) (node (lf 70927023611969) (lf 108863060230186) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1008911880453062808) (lf 102265185058846) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 48933166964745) (lf 8486529190285791756334) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500754985) (lf 130851414065166) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326241) (lf 140753058660456) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 7315234859) (lf 126459138850916) (lf 7315234859) (lf 7315234859)) (node (lf 66526426882073) (lf 1112507865954451488) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056437) (lf 13288128538) (lf 2056437) (lf 2056437))) (node (node (lf 7822230220957885309060) (lf 900827139132686376) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515671) (lf 9371909845535072895004) (lf 1515671) (lf 1515671)) (node (lf 69825364418591) (lf 78074452492296) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114833147) (lf 8781587015776552484896) (lf 17114833147) (lf 17114833147))) (node (node (lf 120957017759892) (lf 1117010368419266646) (lf 120957017759892) (lf 120957017759892)) (node (lf 8523341855) (lf 7896161319033439420456) (lf 8523341855) (lf 8523341855)) (node (lf 9445746397716005191840) (lf 8781587002582412951560) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 141304224751809) (lf 8191291210914331230250) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 88255274414894044227608580) (lf 138549740404776) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1044953874766045382) (lf 9298167921729048674362) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15638241449) (lf 7305631310497920057364) (lf 15638241449) (lf 15638241449)) (node (lf 3211569) (lf 8117540284307098763344) (lf 3211569) (lf 3211569)))) (node (node (node (lf 900812293645844612) (lf 3309953) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449468943) (lf 9297915701458217795608) (lf 7449468943) (lf 7449468943)) (node (lf 136903762043081) (lf 1153019921904435236) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121131109) (lf 990906273405468698) (lf 8121131109) (lf 8121131109))) (node (node (lf 48930482233365) (lf 1135014320024813612) (lf 48930482233365) (lf 48930482233365)) (node (lf 8120639541) (lf 8265006123018195828766) (lf 8120639541) (lf 8120639541)) (node (lf 1144036915530088606) (lf 972852292208508936) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 139105067180253) (lf 8781713116566119088160) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 999903581619609750) (lf 1144050657881211000) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8657575969) (lf 6862972516317008347180) (lf 8657575969) (lf 8657575969)) (node (lf 130307766132963) (lf 9445795890026731372552) (lf 130307766132963) (lf 130307766132963)) (node (lf 3211529) (lf 114362497499206) (lf 3211529) (lf 3211529))) (node (node (lf 8412526040113556504708) (lf 109962840309806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15101206729) (lf 9150548940839411433544) (lf 15101206729) (lf 15101206729)) (node (lf 16846250155) (lf 8117333085738890510356) (lf 16846250155) (lf 16846250155)) (node (lf 3227975) (lf 8781641089758406606936) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3277151) (lf 1204359) (lf 1204359)) (node (lf 89464347826474012186542088) (lf 109964048269376) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1098999269854716114) (lf 936847137911209992) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16040943847) (lf 8560226080294565445652) (lf 16040943847) (lf 16040943847))) (node (node (lf 1204243) (lf 878294296514854936) (lf 1204243) (lf 1204243)) (node (lf 167128854790184) (lf 6641584557038233780252) (lf 167128854790184) (lf 167128854790184)) (node (lf 14832853203) (lf 16577822828) (lf 14832853203) (lf 14832853203)) (node (lf 1040503) (lf 7674584212968361459744) (lf 1040503) (lf 1040503))) (node (node (lf 119309428007049) (lf 878307492936286266) (lf 119309428007049) (lf 119309428007049)) (node (lf 137451705688242) (lf 9371729708147047514152) (lf 137451705688242) (lf 137451705688242)) (node (lf 70925010280481) (lf 8781388844198808289288) (lf 70925010280481) (lf 70925010280481)) (node (lf 140203773386943) (lf 8191291207615796346916) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 106113677910169) (lf 98966515908636) (lf 106113677910169) (lf 106113677910169)) (node (lf 1468229559387742214) (lf 7084360467899201519662) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 131407143526599) (lf 9445471634152094990350) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162395) (lf 140751984918616) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074183301) (lf 3309929) (lf 11074183301) (lf 11074183301)) (node (lf 1342104577746755618) (lf 139651399532616) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 9076798002144061472918) (lf 12013699092) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248919785) (lf 765702099425329178) (lf 17248919785) (lf 17248919785))) (node (node (lf 99516339626131) (lf 878294296917508126) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098979476296319124) (lf 7084387479601361141788) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709890928797) (lf 1044956071842349148) (lf 123709890928797) (lf 123709890928797)) (node (lf 136905641238713) (lf 129753110380576) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51129505521691) (lf 1026930679290298440) (lf 51129505521691) (lf 51129505521691)) (node (lf 8389140509) (lf 7896071247040891846696) (lf 8389140509) (lf 8389140509)) (node (lf 123709890961617) (lf 130851011411976) (lf 123709890961617) (lf 123709890961617)) (node (lf 70926620958785) (lf 122057199960106) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 11476967587) (lf 125354929586206) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874249) (lf 8264979113515059462196) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731139051561) (lf 8560226076996030562318) (lf 57731139051561) (lf 57731139051561)) (node (lf 3260709) (lf 7969930297422576746566) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 368677) (lf 138555109113976) (lf 368677) (lf 368677)) (node (lf 66526426865737) (lf 1112518861070893088) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056439) (lf 14898937882) (lf 2056439) (lf 2056439))) (node (node (lf 5838725143) (lf 1026927928699289640) (lf 5838725143) (lf 5838725143)) (node (lf 1466519) (lf 9298185919634883772444) (lf 1466519) (lf 1466519)) (node (lf 123710025195735) (lf 81372987424776) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114816747) (lf 8560262115688654241824) (lf 17114816747) (lf 17114816747))) (node (node (lf 52229017165839) (lf 1035951072684589152) (lf 52229017165839) (lf 52229017165839)) (node (lf 17114341567) (lf 9150548923247225389096) (lf 17114341567) (lf 17114341567)) (node (lf 15504023779) (lf 8707836055084459556872) (lf 15504023779) (lf 15504023779)) (node (lf 17249018049) (lf 8191327239711350259754) (lf 17249018049) (lf 17249018049))) (node (node (lf 99517413531813) (lf 105564659515436) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443769480) (lf 9298059838636526469184) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16712016041) (lf 8560009907512451268628) (lf 16712016041) (lf 16712016041)) (node (lf 3391797) (lf 8781623070961850581072) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11611119749) (lf 13087604776) (lf 11611119749) (lf 11611119749)) (node (lf 105015105904783) (lf 7379535382582227583000) (lf 105015105904783) (lf 105015105904783)) (node (lf 136904298930389) (lf 1062947929759514666) (lf 136904298930389) (lf 136904298930389)) (node (lf 8389566549) (lf 1153035862406725658) (lf 8389566549) (lf 8389566549))) (node (node (lf 84628054252200188107210772) (lf 878307492130979886) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8120639513) (lf 6420241649148895789096) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329693) (lf 6051252706886319079432) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513900345131228) (lf 7674611236765148987428) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1318945) (lf 92369177608216) (lf 1318945) (lf 1318945)) (node (lf 141300197695649) (lf 6862999537914772619308) (lf 141300197695649) (lf 141300197695649)) (node (lf 130307766132901) (lf 8559955861018387841038) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326217) (lf 127556637229126) (lf 3326217) (lf 3326217))) (node (node (lf 6912598055) (lf 136351119769646) (lf 6912598055) (lf 6912598055)) (node (lf 14295916691) (lf 9150611991234194735176) (lf 14295916691) (lf 14295916691)) (node (lf 1639378441399468076) (lf 108861583835156) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3178833) (lf 8781650096957661364312) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 128104447385737) (lf 125357211287616) (lf 128104447385737) (lf 128104447385737)) (node (lf 1098999269854716052) (lf 1112516660436992008) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16040911023) (lf 8707836061681529323540) (lf 16040911023) (lf 16040911023))) (node (node (lf 945853788350218387) (lf 878307490654584856) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 434227) (lf 7822176177757792567324) (lf 434227) (lf 434227)) (node (lf 1126021967399051474) (lf 17181892736) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2089207) (lf 93469226123296) (lf 2089207) (lf 2089207))) (node (node (lf 7969822186296669536392) (lf 900827140743299136) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362559533) (lf 7896017203845363302440) (lf 4362559533) (lf 4362559533)) (node (lf 106390194929471083827036192) (lf 8191120055436793167880) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 9445881518900173848766) (lf 8781623046772594769956) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 123705863938201) (lf 123155772080156) (lf 123705863938201) (lf 123705863938201)) (node (lf 1035937878814244998) (lf 9297996778346138517550) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076843046387410583718) (lf 9445498655749859262478) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293467) (lf 130856648556636) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4764852231) (lf 3162479) (lf 4764852231) (lf 4764852231)) (node (lf 837765199746654370) (lf 123159664394326) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 48934106603593) (lf 2023450) (lf 48934106603593) (lf 48934106603593)) (node (lf 140753462198504) (lf 972867685371379738) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 99516071190661) (lf 963877533244899358) (lf 99516071190661) (lf 99516071190661)) (node (lf 466983) (lf 9297996768450533867548) (lf 466983) (lf 466983)) (node (lf 1008927827197329564) (lf 1071984266676387944) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9445854497302812360920) (lf 7969885240535582031904) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 2214830101) (lf 1144024269602144328) (lf 2214830101) (lf 2214830101)) (node (lf 11658630516849915559964) (lf 9298023796645367906344) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 123709890896033) (lf 8117459179931387346952) (lf 123709890896033) (lf 123709890896033)) (node (lf 141304359002337) (lf 140748897910826) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8338730055520019054755) (lf 98967321215016) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455614601) (lf 9298023803242437673012) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196222757233557544) (lf 9445777878926756741134) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3522857) (lf 8707836089169320017990) (lf 3522857) (lf 3522857)))) (node (node (node (lf 79791760605869319544422404) (lf 3187075) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11611234469) (lf 6198808653873847435288) (lf 11611234469) (lf 11611234469)) (node (lf 66526963769369) (lf 16577232932) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056403) (lf 17180917786) (lf 2056403) (lf 2056403))) (node (node (lf 14429659287) (lf 1144021519011135528) (lf 14429659287) (lf 14429659287)) (node (lf 1368215) (lf 9372080982320913285148) (lf 1368215) (lf 1368215)) (node (lf 140202833862815) (lf 8559955857719852957704) (lf 140202833862815) (lf 140202833862815)) (node (lf 16846119099) (lf 8560280130087163756576) (lf 16846119099) (lf 16846119099))) (node (node (lf 122606352326807) (lf 1035953271707844708) (lf 122606352326807) (lf 122606352326807)) (node (lf 12819226783) (lf 8486529186987256873000) (lf 12819226783) (lf 12819226783)) (node (lf 15772442787) (lf 8781641045777941495816) (lf 15772442787) (lf 15772442787)) (node (lf 3195139) (lf 8781641064469639168042) (lf 3195139) (lf 3195139))) (node (node (lf 125906229469349) (lf 125355869110316) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925339) (lf 9371954901322555981888) (lf 1925339) (lf 1925339)) (node (lf 16040960235) (lf 7674584206371291693076) (lf 16040960235) (lf 16040960235)) (node (lf 3195197) (lf 9445723872015111913552) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1409180) (lf 13087752250) (lf 1409180) (lf 1409180)) (node (lf 131404458745999) (lf 9150485864056349065240) (lf 131404458745999) (lf 131404458745999)) (node (lf 136903762026649) (lf 16577511494) (lf 136903762026649) (lf 136903762026649)) (node (lf 16980582645) (lf 1062968266563715098) (lf 16980582645) (lf 16980582645))) (node (node (lf 84122774184073) (lf 1026927929101942830) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622837) (lf 8264916056523206393896) (lf 16711622837) (lf 16711622837)) (node (lf 53332690018337) (lf 8117288043145546956808) (lf 53332690018337) (lf 53332690018337)) (node (lf 1139548161054703836) (lf 118758262374436) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 53330676293663) (lf 105563317338136) (lf 53330676293663) (lf 53330676293663)) (node (lf 140750441922720) (lf 7084387488397454164012) (lf 140750441922720) (lf 140750441922720)) (node (lf 9003074085041039229092) (lf 1062927584632979470) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260687) (lf 118761215164496) (lf 3260687) (lf 3260687))) (node (node (lf 15503532199) (lf 105565196386356) (lf 15503532199) (lf 15503532199)) (node (lf 8043744303020015894674) (lf 9150548947436481200212) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104127639725) (lf 122055723565076) (lf 139104127639725) (lf 139104127639725)) (node (lf 3293521) (lf 8560289170271767347292) (lf 3293521) (lf 3293521)))))))
set_option maxRecDepth 524288 in
private def p32216 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x85482e4f539cee0c447a9480384f617ac4015169826a04fc6e2511fa23e1e5a8b3c8470ee5459606d90eea2c70fbc50b5161842a457e0798060a2bb006c1f047878ede1dc6430878680c7213c3b8806180c60004030515b85b60de28acc29d0ee2213c3e850c18d4643028abc4e70d46039c21a4789909e1e228aac8551041202642b8808a2a74404274808f07ea119c0258434a2a30e242f683e0a29f06148a6c79710be1e928a5c0430121436e24a90daa293010c016806e8f5f1f9c3d751478bd2179c3345141876e45028a2c36b0315200e123801901291e3e3c78802a287026405450378a7e0fc241cd0371071450610a805ca27f03ac063513d837a091a89dc0310222087403a51398c360f82040c03504be020289bc3e1226b0e2433451338bd629d2898c5eb07c129d612f8a74a25f1f3c3efc8610fbd44b6597831d164d44ae18183788f830d043e0885f0fb90ab615680caa253042c172512784be41aa892c035036e097c0f347e1908e1f82891c8470f5544863e0911f90be1f32408c861102144762f5824700420f8288dc83310ae21a288cc3111425445e8829115801e023a889c49509d5444624a870f0a4e13aa887c27b0bd629d2886c5290296125427584bf09821c54885c6890df14426021808ea20f17ac1235105829601ea881c5130ffd4406351869f09dd43fe351869f09cd43f616a86650b391e76423879ca1f73e3428a8eb0a1f3159477f50f7836e07aa87ac37506ee0b927f3c2a7054a008a7edc20d05391f56310875a8a27206c3ea45078a263f6c27d850720053f6e2898fdf09e63f9a289c4fd0a2614247ed50f3a1e6086c17250f38442042c03850f18bca0f82877c06f00da0c1c08e50ed82ba058417250eb83ea163a41dc81b107543a61ef84e8a1cf18641f050e581c610ca38ec69f0e39438e1848228a1c30a8405e82fd056d0c4e1518312a1bf021402d87798ef2217c3b650dd859e0b2c0ba50db8a521302189c35b0625436634e8481083d435e42787708d8f1a7418285d50d8d435634e86c6a133100425e4865a1322192869c8611071410634e9040a1a30c2c82050cf86ae1d241c050cd86aa0de2865c2cf059605aa864c86710c9431e34e83090d8143160ac8128a18706841bf47c990361f2411a441f8bb6107a860c0e707ea10d285fc2df02d542f63f7884f0ef942ee0428007025142e6086806c9beb09ac6fa50b78596089285ac5c7216142ce0ac8e30a16307fc2cf50af899e3dd22b7c56f0cd1174e34e85d30d81420e34e9082a15b0f241f850ab885613a2854c3c90451429e2068668a14b044c03650a38d3a0c2433f90a28faf1a1c3eb50a38bae1b02850c3010fb1427e06084be900f426440347d986ae0dea3b4c7690fb142764318802a123424407c509b86aa0df284cc86710a11ef642687bc86370a8c36d831aa12f0be41bd50958c0a1bf2849c6890df5215642b8854a1231d9c42d42bb85420aea3b5c76b10a5423e1b1816a82e3104c066416d82da0b6c0b8508d8d161bea3c8c8570f21422e05080f68aaf1a743408557059a1b02844c69d0d0a0bfc360478f90c61e3a3edc4a31e011f5e30086f88aaf155c2cf476b90c61f5a163c76b0fb60b1a418c8671061421e36a831aa10b081c30f85a0a10719fc36047938cc20b923b3c7670f254206151869f0db619a215ac2a105690ae615082b8a0ff0f34037507d90ce201a143c6cf0e350a1614282d9050d41ee2f28a75836e0902538ca7508a629c283cc1b504151e2e423878a8e030fd420d42b385420aca37ec7010c9e1bf254dca9b16360c9c59550778d46037c1fa843296a30a8c18945878d121bfa2c0c69d16a10e0e35082030aba1672091c5810ca2161a08dc123059e046a1bfc38305960dfa59ecb4116721cac59e50758d1a15f2839c3070451047e090811f20e3051c837c03300f520de215839c8ecb1d9441b506d84ca41ae01a807ca0d30c04114906785b20dea213c69b084d4196019814d00f50e7e1c2839e96af1a7420fc3090d8d10661808307035908ae20c8653083d089e11382cd04552a1618486c495072a0c5428a89087a2a2a5aac0c108352d4e18586c696a30c2c3624b4f969e2d5c5ac843d16a52d3e5a78b5508822d425a7c44708a62d3a541ca81150e11045414a81888e114c54050638a6613b2830c2070aae167282fc6810d7d4086047809100de01b4073835f060e408282ec3b12089416e1c2804f073a008c1f8807b0122023c070835f09ba06540b747c390be1f023b0c7610f8608ca82cc15320af00fc04250558d0e19a2829c7650f9141462ef83e08f73206c3dc504f90c21f0a826c03b010d412e01f904984de021a823c087204b40943e15045807a0172821c26d0465410633f86c2a07f004c81ec26300f940ee037806d20730c1c11247eb90be1faa81bc8610edd40d60768186a06700fc0435031843e01ba39fc3630d9e1cfa817c85f0ef140b608082e4a0571db4814c85f0f2d409e3cc902590c21dea3dac84f0f69208e4128822a0470fcc212473f8d3e137c39f871c817702cc05d8022a0431a840ff82e4a03f0d7436d8316a03b0c0c0ce811c8c4f1a7c313901b840e168a80cc1ff0b39405e2389012a02b10c421c80df0925404e06f8432a02301441d1458f8aaa163a0ecc1d103b2008a354c6950d51) (ReplayFast.packedGroup 6 0x17bc1f052938f32413c9418128a2db12540a6916ca5231e0c915528f83c20ad2946d10906be452a945c16922114a261378088a50f093c119484d80920e7c426839ca50b01241c283c3106d4a0e0058232a5030bbc355527f84e240ca93ec77b0f3204a293dc4c1097e1a243688668a4f30e141e08836a4ef02649235275945a28fc1c68a468f571eac0c35273807a009c1d890eb23b24892938c08924df1844936c8490f0149ae013803b244a1db4817922ea4d313fc21191f38f3247ca8b2d16500d9499e0a99014a4cb48dc04452638fde1e6a8e4c03f02a600348e452618a4612f292fc2e50216462a92ec0e7086d468610d91a0a4b7045c08282e4a26f125429184bf0982104420686ef240e44da92cc2fd056d495e13e827f05c949562079206a4a706dc13081eaa31f09cc8c7525182ce05a4172524f87f610d28dec1f1007a108c8de524d892a12f2925c1d500454926165816ea48f055409452458a7212f2156c10f05590d76025804d05c90c6e1ae831aa487054c0949241a29a061a8e6c153239a04a291fc01903d948f68128088a4770e148285239830e48de891877ea46b40bc915523380a60b92918c11b12e548be0a98084a45b0264055522b82ae021220ac6f5082a130a0dec1bd0ac148a6109905ca44f00ec02d522581da016a911c1fb050548861ac8288a43f09ac043521d8366092c0e480a30ec5486e132803500f148663c4879aa42f1a1417f86c2a42b0c04112521382b20222908c6d5062d483e0b19108a41b46a48769108a4171504260520985f60ad21c8c58b0721481e2f185e10cd1481606280c70d220ad2901c68f057548060f381eb0af60ada8ffc513052d47f62118392a36b06cc8da51fb8c121bcc32251f9a37247de3bc8058a35f089c4e240cfa35e0ada064c0cf002203228ccc6f50dde46948cc8668a3eb056404251f3902a134a8f5d1eb053947c60048394a3df0bec15b51ed85f61a4415b51eb86ca06b28f4c35d0db61c822b7c5750add479e1359032a3cb023c02582e4a05b044481651e386b245f28f0c4d323bf205c3f851dd81860ada8edc401015547663f5876c87ef0fdc04f51d7809201b2387c70f09cd475604c813b0251474e36f8316a3a303840728022a39f40bc04251cd8f3a1dfc04251cb813204a28e4c77b0109471e346841ca38b06cc11951c38b260e6a8e0c049004546fe215839aa37b1db43f58392a37709ac823d04715010116022806aa37300ec82451b78a8e12428dac271046546260da8022a1e7026409650eb8b160e52872c611210f21243f950238b121c0c3075021820e462280ac03b01092d5602780948b2b16541054a8184d608d2437c159218a001c042486d84de184a433c593073d218e027808e90c340bc043485f80920e148d9484f805e43ca426c0432041211e3519014904b1a6487547e98d222d5234dc45f1501163e34c858e8b231a642c844258d361092385c69b20451ab634a86ac8d631a5435846ab8d2a1aaa357c6950d5d1a5e34b870a8e0f1a5c38347098d2e1c22155c29f05551f9e15190868f7f1fa43df47958fd21e523f2c7e70fc91f2e3f387ca8f771f9c3dd47a18fce1e823c1c7e70f050036430800c8f6721843d9480b904a202a416c84d105920ae431882a8f47219c3d1481b903621ba3f1c81b0fc520fe423886c8ec7213c3b1480f909e203a3f7c84f0fdd1d7642f875c9027217c41f475f90be204a006c75f00191d8e3b1800c8ebb1d7400650d18d3a4342363c7570d8d107e34e841ea1631a8485850b58d4242d2842c3fb21c90a1e34f82868ba70c242e945c18d4242122abc5c10aad42863a490a096a71a745a9505f8d3a417a542c69d15094186350906087470e141d1439b870a0e6a808c38520211c6634f871886330a8c18c47218d3e1c8238dc69f0e350c56151831487ff0e1c1ff46c58d3a1b12360c69d0d811afe34e86be8e3f1a7c38f409f854e027a361c69d0d850ade15082b68b3f1a842cf501b8d42406a2d1c6a10b45166e350859aa0331a8480c459d8d4216722d0c6a10b410e861c283a0873b0e141ce4561871215820dfc2a5037d405e3519016a0271a8c80944318d4610c221cc6a3087110ce3518432886f1a8c21b50fd8cb643f2851c74b214541de2349076a0f7098483d4845908a205e4238816a34b12648d251b3806206dc0114849903621228d8c7050c2546be01b81ea808b011402382e4a35b009c078805aa357052c3bbc02d00f501d63f3877680e701cc0078074a32f03cc285818e83e300f48cb41e983e2004c0f451a9809a09f404851a78d0e1bfa8d2c4970cd1468e1e6806ca34308841725167a0a61e7a3ccc8610f311eae8b387aaa21f097c887519f86020de289ec5ed227946760ed8226a3370dcc3728a24a3330e1c1f0519781e60ebc02d501f8546407a8cac495097d464e36c871ca3232da45ad872b16d9463e13b82e4a31b0c0c8ad8120a317010c8c4c02f00d5461e10a89c2862f0a8c1ad8316a30b1ba451251838dd628928c0c311141145fe5138a1d0e56288a89cc08f0126006c89c517d85460c5a21ac6a3086945ee3518387086945e689181848f2f1e5c055885f0f0945de1b58298a2eb0db41a0517384be44360db824490af4444886483390ae20ca8b8c3f50cd145be07580a8a2db148c20984bea2d7)) (q (ReplayFast.packedGroup 6 0x4d167c98d35076a3e1a9a1d2af07d94cfe1c283e0a67b3adc09f8e02a66f4abc0305335809e0e72998c0df08694c8616d82cb02414a5e01e91fca47f20ac429499782720aa44cb51cf801e48fa868c23d07c11dae3b582aaa0ef268c229899e9a77054c0934c19806e032c5f6c01d03d92f0e91f806a970b00bc94b806a970317641134b7f813243125bec15920292dde2e3839e95eb052c03f4af188b219c43564abb890a434226fc4df06c61c7a3eacd931b5a15946d54711887610cc34d46598076473c02e417185420a9c0b844b189622e145be831d170112c62588b7f06522de2258c32306662dda13ac3b5075e3dba0d4cf7107563dfa072c0e504ea1bc40d484b50e2206aa0d4c49523a612c40d4827b0cb11c463a982748cb3036c0ba4275a67a4cdc07284970932125499a84b315ea41dc8d5808126624c8413186350faa41c403d800f0026441c13a861f04460e8c578841b020611f487a86590b0a18c4647933f0e222aec60c4af1a66a12cc07287d500f6003c24a9077266e126457a808115124cc400991070c3e0e8c8d58275044609a48388197222e0d9499082630c6a0924208868d07a234ec3188bed1f222bcc5788bc31336049450547d5a66e4cd425987d4951303045444af5a66a12cc072933706061f563ea84992662441c009807a95e70ebc7bb4af195e62bd42238af0a683037406c8022a67f187c5a44711874a1c4430f839e984f309c01d8c12a67b18b431a8c8126770f94649533781ca4cdc23f874b26694ce61478a16a66f4cdc072830b0c621b1299bc6f10d064cd60a584c481cb052c07251b387b646ca999cdad1f4a396c437d029205e21ba3fec79d0ff94cc680f92df0eb5404610882a9039d34f61548d7497e71ed43cd4a8b81c6008a541c69b190906a65458a8281cb06a40724bed87ae35346b18d431aaa13ec69e842317d92fbe2cb83a295170f7c350869f0c512a2634882b881cb01ec0d383df002603940f1d1d30489039607281e30c5a18c409140e5834e1254009827902ea039c072427986be0d6c88340e58c6218d4316801301ca069c24a83df23a6441c0d782790c3e1d4c3ab8175202206f426282d705c6469420883cf26622a1e5438a89151629f42238a7e9517113c2248bf295132a1c5f68a7b08be2fba543ca8b26662a1c22d8a88a667118422e8c0295171114225844d15154cc67fd83e51fa50396072880309894cbe264870aa657432440f53298c6a0f3a401c753035d12c616e835f150503960d780e5034e200c24a837502ea0b8c16b91a52656125c258877726514cb601f808aa657165c80853298c6a16941e9875709212b5e3888d2b15770ec47b7471187520edc69444b1a0e2106a072c4b1034e125432884110d1a1a0c388837706ea18d40ba82df01ce03942d28081235608941ec839d0b3e34ea388d1d30b4a12543ad87110c3a188431a8175220e0b3c16f80e7036e46ac112901107b234ea559cad715660ca455d53279f0605646d152818ce64a02992c6bb079a124269dcd3b16914c8e01d805ca6430f7c03c801304894c7e09c8aa2a63b0f946fc4d7f87ca394269ec3a70756355269dcd3d1a760eb41d88d469a7734f47db83b91a7534f61d483b7076634f25e1c4951afe2f0c1f28e7297870f947368dc51ce239846768e3d0772108c1548bc2a637078c09145c98b9211ec36253198aca317298bc099262135fe6bf93131cd54c5604c813926214c4e14c92a320654c46909913da04e4312541d107227a0a948d2469b95061a6c988844908863002988cbff08aa300a34dc4590d36113c5fe48038d461254073817523a60b4c1af913d234906a624c827b0352474c8838013220906a60d492df10054c3e0a884e8a61b013c41b530b805a01b2984c03f07294c1e07280db00d940e6036806f03f640e28b2c06d00de45940fd925aa60b1c1426a47c98f921e7a981c423260300fc1c952ff8bca091297ec26901214bee1df83f0a5f305940d6447588ea0f3a97bc03d07254bd60768133013202ac3c2902f24cd4bce0fa85ab042d4bc60f381eb0b964222542c5db08f62a12977c66f0d514bb630f82070b39209e07d851f0f2a209a975c0231fce080417246d387ea11a421a46d18da21b4c1f052e9869a1c22973c27f02c2024a972c26d04694b8e1e2804910cd4b860a584bea5bf0d448be52dd809e024296dc6cb0e114b66024839d08da01b2776ceeb1dda1b9476f52d78e7a0d843108286a5ab439c38d4bf988a61ab25fbc68b21c12fd605280f696932fd45a58b490b4e2d1a5facbf70b6a16bc5fa4bf797f216ac5fb52d3892a0f82968c58b259f16ec3b287f2a59b1b5412252cb86c61c82955c53925554b2687484e706c61c6a963c49509d14b16293870ea58700cc0a68078a583009c91252bf822a040c17251cfa39e1db295ec1b100194aee0b1808ea573198c2f852b784d2024a95ac15122214ace0d9800ca5631e0c40051c9813247223ddc7bb10794abe03a8800a55b125427352ab8de612f2954c1b303994a9e01390d724494a9614b8089254740bc3e652a18a4e1302943c26b205e1f0c8248009250d2a068128a80a53f04c483751bb849e46ea94ec13100f54a3e347928ea34704348d1529b8ac61b8c30452998daa45f28dec3af2379059e0b3808ea52f005c0655295893a) (ReplayFast.packedGroup 6 0xdac9d593b5276e3e748328e031cb6009c1888a6b0ede1f3c912822100724bf29dbc3a50a1614447c98fb307760f1c31a8f791f563ec4872c58b04da43929dac055143a0dfc31e86351f563ec410a826d138e27cc18081fb04514ece1f893ab9f0e4eac9d8d3931f394eae1f5803500fa097c79d807b026244148328eb71c06396c076836b062229ac3d387cf031e061411085030a3205441368fa51f6644447d84a6b81321e6409643eb9e0e2814216820f20ca380c1f88f87256e29ac7bc804f25ba0e7c30f86410b8e27141f589c6a56f3c1c10780551f2603c49a291eb930247ac4e24a6b9e0e00a41078a0514d60fc47c34a6b887600f402a83ab138a017411385d70b9e1db42d285c7146628bc3f58a310cde155497b8567084220ac248848910a60c1c3578a8905de28023d5cf8700aa13c429c934526861eaa433c64310ce191a3d5c0551f264d148af442d94d63adc7ce8a051e0e00a4107936b1f0e0fc427893ab1ef200f4216800f0066023c701815101da05043d58058885b13c475b807b00fa4ec43ba87730a26448c11092b708594ec675b802903e23e4c2a193af86fe46129d5c4f1009e4b74431839d04d2054421084dd1f4a134c40c881d0a261ebc110842d00fd29ae7ce93931f3a2814783820f00aa0fc483885451c0608ac7c980f108064eac1d783b91ef23eac0278863073e06642e38a6aa75729e45a191eb860e047c16f822294bf14cc1f84a059e0e083c02a83a51702281452f8f87245236b49d58fa526d613c41d290651c064eb475b851501da3e4c03089770ede11c43cc91eb258d4eae107850309ea3adc7ce90650296380c4ca81391cb548a62788029041e00ec32c805d07c61db47ce902f2372487c7d88f3b0bd648a47d281591cb548a624a92d3261e0e147bc51eb82a2396c8e5c1332395297e502805517024e6478383a5041e297c75b91eb00c21dd4289922926130dac4e1522986ca095c14e51eb9d6e00a4107818301e6270c7c983bb078e0dfc7bc8fab0c6a41747d84a5f89e20e94014820f20e2095c7018a5f01d603c47c983bb078e3de47d5803d23d636b498493ab035e052c7ce51eb8052083c91486590eea054428991eaa75703ac2789309035a05440b18e5b1f4a13dc8ea8fb30f3618d43f790eb1f614c261b293090122024c007819300f54c2613482950f9e1f343e887b30fd643ac7d8827b243a3cea52fc25709e20e94014820f00aa4c249d58dad14be0eec1e38f791f5600f402f87750eda144c3f590eb1f6218d47d993b11f3a13dc7d2816301264ebc0d653b1a20a052c00781af01224ebe1b282690529297e8388e031f264ebc7d9863d07aa19247d28e5b09e63e740a5813914bd4c269848f9320e2380c12b83a5041e01549d58dad275e3ecc31e83d510c605740c88e5b023e0bf41548139152d4ebe27e85091f4a3e749d6c163222d4eae03087750eda144c817829d23723ec431a836d1f654c261d28029041e324c64b848707760f1c7bc8fab007a017c3b687eb21d63ec49d58dad261227242d389cca75746a497392be940b01545c08a051e0d4ea617e82b2940b0e94014820f138e0fbc7c383ed0ffe1fec28990d700ba00ec01e8dad1ef24b74407c26904ae0a5a3b0c20f07da1ffc232c51326b910b60989144844309248bb40a7809e324c64b92dd10c60d7c05383c3073a0e7c216861f040e0b9492d8073044218fc320854307e1029e96e886306be0544134804f1926325c7c993a9074a0f141df8fab1f0e190413d91a90c3e3cec1d1842101ce0b949d587611e0e00c403580eb205a0bf40858eb71c0614541f687fb1002203c3d7846508c6061c05389bf0b5e28123b0c24b04221d829d5cf3b041a0874783824b0ec306cc14b87610f9d4ea6649802d10994e9e29883f0a6c3013c9b05391a722021a9d2c42b25594e8e024806ea7430c4411b539f807e43aa9cec03300f905ee04c87710f321f7c054812702f60cfa9cdc40313e146162508fb30dfa0dbc8c253998b9a048a9cbc7051f654e560868072a7270f8c7c353918f022124309438380320e0c1cf538f805248a29c6c9cd138e270c35f87350cfe273a872d0e526a14e2e308884b8f96212a9c4c5890b164e1e7bc9385877e4e0e024839ea7030fbc524537f8ca6197c37c537d8a8a0fc23c3c05f0f0e02a29bdc3a5206d2dde7bc8b771f554de60a9812aa6ef452c6d65375805a01f282ec03d076241748ec90eaa6e71ba41a053718f3e414c11b536f862204f4096536da3564dae1f18f9ca4cb054c932818aa6d30bec159536782864512433c04f10cd4d9610c81b503cd4d8e2bd85730cd14d863ff87f710921d7c26a84d102a2108404a83a304d2162430a535f832a218a2c8c5550b214436130910ca6bb0dac14e5291a60600fc94887f4a3c30ebc01e842323c20e4a9adc52b07e14b661e4802d25b24bea9acd0290f8604ac11892b782a24ada9abc043229644249469164a61f1fac817803f26020214210930ea6ab14dc9a9c3bb07e14d4601e8394a69f14941f8534d836e08fa9a5c08f035a012c02690f4a1df01b41ce80df21dd4d2628a83b501e64cde99b83ec8c93058c431440b892a43c2202c40b0c9210125fac2ed17e903f606b870a81eb03f416080f4a68f0bbc35651b78b8646dc321523380a248ca203c3f3080d))) (q (q (ReplayFast.packedGroup 6 0x32447d8826f09a21c147d9863d0a9227cc97682070cc60a2416d843289a3185442284d09923325c1f58d3500920e7484280a71b5a0e7c1c28f93008218cc31a861f0b32185c7d58fb30d4e28cc4fb826b07c23cec1fc91b30866404c1678a3f844a01ca519cb5316ae01ca515c0410fe240dc7ce8f9309e6131c7bc8423147e36b401f8c9120923ec431986351f563ecc1d686a7145628cc21b82cf21a9324621180410efa1dfc3f78817260613441d68fab0c6618f49cb8fb097b71e0c40e4a3f87d634d4021808f02ba10dc51f81950eed1fc67c984c700820fac69a83a5077e0fbc1e58f791f56108c3f8930307220e4c6d68fb10072023c0ae8635086e3ecc27e8a3e8fe33e4c1f58d3500820efc7bc842307963eac26387f50f061fc427e8fb30c6a3ec49c4904b1b5a010c047914b02ba170421b8a408fe31fc440b8f9307d634d402083bf1ef2108c72d83eb1a6a134c0a88159221236b2544c159218a409c9964a3986224dbc8b392e494530c1c17240a387d634d4020914b04f609fc021808f2352324c64b802d26ea028c51483ef26ae4c1c894806c9453010431a83eb1a6a4dd464b8c93229609fc13d80a306fe3ecc75b8373005a010c3198fab07e20f247c985170d4e2f6c502c41f0b1b2d4c03540a3805a46a4021920d205a01ac10e82668083028c1f58d351f0e4ec48d58eb7145236b472d81530b1a01041b58135011209ac79d85eb10ea4b4c7d293330a061e948a240a387d634d49d891ab1d6e28a46d68e5b02a600b42c6804102da12541b5808904d228141358f3b226244741c2801f061e0d6c7bc816b007e0b3c06d808506f2227c51c933d1c061dec3cc87df067e028c0934a39829a4812044c089145f4a8c14c4a29a762163402083eb1a6a00b48d5914b22123adc832807b04d209ec0a88e0302623cec72d836b0622026414c911f024d280e1b686e90e7128061e68faa8b1b0fac69a837184924dd2080c2571e0d01067c38fb10c8201049b583eb1a6a0f1408091ab1d6d04061f58d35014e36b413780490202204c3088589073d04061f58d35005a05dc0538dad04de01243e687a506d60a6c14c820d049201c403c80eb029a0dc2020cf871f62190c3208f79008204046d6446984ae45da1b8ceb7267a0dac0c2822182a6396a080c03f04de021c3c0851304de040475b822107d60d9e9ba8d3482030fac9b68d3480830fac69a80431ef200b49b980411d6e483c8d58107022604047d28f9d1c0608ac7c984370846100c51c404187d634d40208f07043e4a748a44041a53a1c8c0e0846907d634d401680430b4a3254648806f0b9e171c2eb8a011f2614541d38a33145e28c41f68a2d145219c42aa858d0fee1d6422085670fd6285c1c9882906ce0dc402082c694030fac69a802d008601bc10d9373060e07046498c972346496c701928b1f4a140c1f18f9d0a720acc1548a0288d30fac69a8043005a4dcc2d28c93192e4a7403785cf0b8e175c183821b151228041d38f9308f211a492d92752516140c7d24a01946628bc5188a010cde1554940923f0acd4a761f58d35008600b49b980eb074a0f347c9851507da20043d7808f02a24a740c3537380da176403552b78366410a8f5c49523d548a61b6829896ef03c45bb409b8136034c0945225809e008a8f5c52509d5476e0d9823687d70fac72d51b784ae4d725bbc3b900c12816134826b22663cea42bd1b904de14ea1f5c3eb1b5a2ddc7018099027210b475b8a051f0e215c3bd902f0ee21e643fb90c51f4a46dc1f6922907c63c1c7ce91c3806a44128dbcf87004e01541d2934507560edc2978f791f5610ac8e1839b236e170c07591db0911215e1f58dad140a3e1c5bb8e03085a3adc8dc8b7d202a3ec47d2815110ae4daa502c3eb1b5a2ddc701842d1d6e04e4013803b23d646e45be8fb11f4a18d431985331f663eac1f8836d042a0e94502805d224e41ac3ba8f3b0492144c91251eb8132009c01d877b0efa1e6486b90c51f4a14cc1f883a5235a01747c98215078e3eaa216c13902a60dac076842c96ef0fac6d690651f3a2ddc8dc8fb123d618d483893af1d6d47ae83293b096ef41947ce939320ca3e7401983eb1b5a2ddc75b814700f52dde3bf91230f02144c0a9836b26ce14447d986350c7a3ec47d5826f042a0a6a3b0c26b243e14ee9518296885b061491b901487d7396c3b08eb70a7604c41f584f100aa0dac2168f9d20ca380c076818f0f4e1e6493b8fa50a4e148c8618867823625fa216c7611d6e0dac29d8131094210b401a807d0492097c79d9393244a1f3c3e6879910cd1d8629d81310296051c7ce842d1c06396c01a809900fa092412f93731e7514ee3b08eb70a764eaa433c31126de002c9ac453b87d6441429d853f20ca00d47018a05256d1d8698687608f570f743144761a75601fc124817707d601547838a05041e00a403d906f001e380c07687611f0e14dc2928f9323d6046c7d291bd07722ddc4bb47619e0e083c50284f107d21d843d583ab10ce3de29d5c42d261b00d403d4a6b870a4c321f5c3eb006a01f403d824904be04c479d8a6b1d6e44148388f9d1c06396c04c937386224dbc3cf90530fc64b947d892fd1f6618d49c952fd86da4dca912c29d053208541368fab0c663ec2535d3b3074a0fac01a807d04be3cec03d813102ee) (ReplayFast.packedGroup 6 0x451213fc16904fe2d52a02c36106a61d6aa01c27b22955006097830f220d20f613686128fcb1f9441e53f7a7ee17da9ffc3730a0a062a9fec13f031d1e5e0769277026602643cb53fb849a04d418892e522ce4f729fcc15509a54fde14e90d30f9d4fd61b58311053236e43e653f38a724fb29dac863276a4b729f8c26d0c214fbe30888130f9946969f686f123494fb626084c5082246929f5c51106de062a9f4c043009e0f52925c1e524954f9e27083a2a7cb406c1de859c82cf012c0b353e3870a0f4c44153e18d421a8c02783a2a7bf1a841d153dd82aa04aa9edc5030a32400a9ecc1b727a94f5e10e806aa7ab09148f18240a7a70f7c30453d182c6024a9e7c68f05694f36327865d0b05479687691e4a7971a8c07382e481ff03fc8c5537981b60472808c02b2021473609b91cca48704dc921515390c6454a648c271192128e61268a38a65f00fc8dd511f826e4de213ac535223d06a613a81a895e70ee457952f5887a4cba2a0c02725e903962a080e497f319c45fc53b384c24eca91ec43d24794d960189364a0c70d1c83146cd86921b322e4c6830b91443609d90f2904b16ac4124abb8bca44323a6c74d157506f62f681bc8da7037c36950858d4642122e9c6810ba54f2652c8a270e66296a3aec75d0eda0172067c0cf03d14f1e1a98288a78b087c03953c38ec61df241bc385106d4f060168078a77f0ed48d653bd8f8608da9ddc53707e1498624a9260a77313fc21184d2a34700bc02191a2a76f44248a593b586be0a0a9d9c031043e06dc9d7c57703d5429602190a4a757044c1e753a78a2a03bc0c3539784de4c42877c02d00920efc96c90eea727098c03c538d8f6a1f129c4c0b500454e1e01d922aa4f3013c93c537787c244d61c39134a0b701f41dd804f25ba416c431839f04020d7c11c861f05054db60a8808ea4ef04cc93b522d81da04cc91653478d061afa811c42b237e408c276533d8bca0902999c20f007600a4983c05d253b1db493ad02f243d49c60cc806ca1d70ec48754a8984de2a2292cc09915111f9e11d83590fcd445688a807aa3130e1402991888c4b18941f0523d899603f2060c691018249628d9c2f50d552bc617b8af0948b0d2452251858cda1ab2542c683150945962eb8b56a23b0be43a246738ce64d1a85ec67f0d7d42e61b0871ea0c71ca4830c6cb0d2d39ee09b92649b731f0c11a4c91a47a46d2366c6cd0d2d2e160ab8e7a948f0bec34781df0571291636684cd0d2d213e342884e945b0bfc15b484f85fe1b123f8c2ff0d0a0ad23ecc1b303911d1634582b48d8f1b1c6c481551b711b1e0ac81531da913461c2838726610fae4448022872b0c143a287d8844314541f640a786be01b4037930722ca042c0fd82e4814701041f58d35044236b48a5910906be010c05383951926325c01680a30c7e0f2c9ab9149260e213a110c3951d6e029c7d9837300820fac69a808304423cec135802d00fa0dfc12489ed05320a1430f87cd205e479c9c3422181060e5475b82211f4a055c1ca8eb7014e3ecc1b9837f02da26c2110c3951d6e029c7d9837307d634d411084d11f6209bc1b8808889a317ac1ca8eb7014e3ecc1b9837f230a22049698f9c84430e541108eb683ff0dfc4f640a7808218d47d883eb1a6a029c134826f26ed029e02086351f620fac69a863d1f564e242688fa50a62029c4f98a4725da41842e08651148a4a141df81ff0b021fc451640a7808213447d285310c6a3ec41f58d350c7a3eac9c483951d6e1b1c6d680a722963de42e08b85074a0f247c9850b1f3a125430888430fde0e44210844709ce1d0c5294b8589a23e949d38040947700bc85c46c7808213447d285310c6a42f2268c04107d634d41ca8eb709a213c427f90ad1f25134602086351f620fac69a863d1f564e242688dad014e452c2e08a4707de150c88e8f9289a3010431a8fb107d634d431e8fab27120e5475b815724e10e5602084d11f4a14cc1f891b3072a188413480410c6a3ecc3198fab07d634d42688fa5241e36b429983a5077e0f247bc8f9320661a9c3bd877d0f321fbc980842109ce418c24a81511f3a396c93a850923aa292470186bf21122d4c3418b84872b01048d986351f6618cc7d584d11f4a14cc1f58d35072a12541f88f9d079249d47c986a70a1227cc52489c7051e1b1c50e4395808246cc31a8fb30c663eac1f58d3509a23e949078dad0a6632441d283bf07923de47c9803f0d4e4a7427484e702a202143be87ef26020e5451d8b53111e439a51dcfab1f6601041f58d3507923e4c35393330d8e1afc20f908920be1a0c33f938d170a12f42d58e031f3a100c51d5333949211244c6529d808218cc7d586351f660fac69a83c91f261a9c1df8f79074a108498087f50f06479c79d913100360e1c00a888f2662107c03552759f663eac7c98b570d4e142452451b387d634d42688fa5241e36b40208533217b3ec485e83f0a253081c144511f8e260594275511d9f563de41d689ef0b8228c285ec04107d634d41d283bf07963de47d58c95a09600fc85e90ea992313447d28a5f008128ae1e4935a89a301041f58d3509a221161e4937c83ff28b40398049073e01b40ff80310246089452283090fe316cc52444d180820fac69a87f1206e3e747c984f3098e28ac02480a7073a0e7c6d684210b12)) (q (ReplayFast.packedGroup 6 0x13dc2808fce9ff3141c7fc8fd10a1a3fa22b0c5e10ac10fde07080b907ed1c3e24a870f21824442a7cd04925634ac41f6549181220d7c0475469828e1dda3e5c51128d10fee1fd80e3013d1e863d087cb292153de1a886e0a9eb0f9461954e580860b5416982a315760a0c04851c5809e0e7a064c413019130ce64994e51866304261ed025238930ce836907118ba30dc6198c3ca60f083c01d9306a9e70a94150803529e309940f35225854a0a9c1c29224a9df177c96954ed844a01aaa3dc5e528f553ae1548af8a383410c1368ca5a2420a5a619c2a305424702614cc3304da09bc6144c61994a08446305103a2060fb299dd2a3052531e615182a1156e2ac2619cc3304d631e297fc2a505464bfa608cc1126765396a6b8c70a39b00fc8e64c11982208b416a82d329ca30ac140826b188e0b4c164837906d627b2a72cc47005a0b4c16480431fce0de4a6cc36b11013046a728c1105920b5411182a3054253641b58c45041e53a64df831d13815366a728c1105a60b241bc82d50446270c1078c5c98230b4c164837905aa088c332865505423044609825706d6275ca6c94e1143e181c2c254e786622c62a72c2d305920de4151906d188e324c1b5825b1412275c12f8c71062230f211fc25f047d538e812940aa74f04cc9d3423f85aa0b4c15282a3047e09142f58288a9af1794a6b4fdb8a263f6aa70c2a30542537e4ff8a0906522892a6ecc23041e31b2a6dd2a322ed53664e181c713fd535e15282a304c60912560c02d1581031609080c498370f9c60d51c185520c444fe4ac1854a0a9c1c291c0956f2b041948ab6a39b02648e640c7818e0bf4066437d85b20df2a6acd2d076634caa69c3b7076a3e42a68c7a5030d533e1888f30a507039c21940aba50602aaa66c55b0b3920b61f28eb68ad720b42b554cb84a247120f8c515268607c2a64c3e31d61531e1f18d2ea98b0f8c6fe54c38dc649828edc1b323b510a62918429259143ae01e90ea89ab055426a927686df04fc154825d0dce0dba8edc09906221d8c3e291daa74309449d053518052084c82e52cf87ce3ac23f2c58b0762084c2b292cf26a10dbe1b787e50bed53061f38f80a97f0f9c7c654bd87ce37f2a5dc3e71e6952e62018982a3e31a2c15d484387ce34ba119c6111082210c82787ef23e208ca3b2c799239516f63b285bca4d349dc0aa9268a96f0f9c7d8536b87ca4daa7c3cf8107ce3e1aa5ac3e5014552ce8b390f2a9630f9c7cd54af80d60b349bc538ba7164712a56d1c50b164e2a471c8e3038e23a2a55c02b027e0aa405454a981be10da9b8c139062206cc128937121e5529e2c58610a9070954a4154a5a2ce049aa51c14f0a4a05ba26ac799102a135292fc78b0f6d2e469d48072971f2e3c58085af172133161e493ba98af330c66282e481ff03fc92f4c5598aa315c17254958a0652529edc50f27b51e4e32b8792a94319442f84acb86060472564c03b25812a7e54f8ac90b5e2b2aa4fc4952155527640991b0a93701241df839ca9330b7c166811ca92f4bac10282e4a59b4b349ea4b8b88b211545c554958a323fe2987c525261d524e33f86faa92304b40058236a74306cc9d0548f8fe2124a602c42309fa1c1460244c387be130a8cac525232952361e2839ca60b0564982548b82ae415aa44c30b090a0472a43d2170d861a040f6548585420a940f3539587924e529d1c3bf27454aa610992a8a8bf0a84a2f5483862208dc005812686df1b9c1b78342a903036c08c547f8e0645fc396872f14914e36a05938d25514eae03593ab00dd51f63f592f6a8f70a8c1528246a8f3127c1f04c1f8b0a17721d0c0490741307660f8c1d05c951de29f84c0a1bf00ec86f5475a4da46c2987c495261d2f56394872517a911fe341847f0b01429e20890a6a8e7010c8a580a7814e4422651d3e119454936292924ca41b0c446dc411180860444906547187862132a37c35904760a0aa36c09d02dd0ab601b82aca8d7085482e546986e6063aa33c3890372008aa32c50506e60632a31c2070b41122621c8488a6571a5c995851ca8c317bc120545f85f20b92a2ec51907d940c60189030a8b7013c1cf9459a5ba081c9da545781e204ec05552e586224b928d0c26715e940b681691a100d55156351869f09d9514e12d86eb0bed51463a08286a7af42141d14111806204449eb544f83f60892a26c35306f5512e34e848ca28704d407682a9228551261b68ed0a8870554a2153dd826a4f748a6940ca88f1e649235445a0864484a12513f812e44fa8a7c155229e49daa21c1350309510607980ed1c2150fe1fa8434a7fb03bc9fe543da2461f4a38fc3570e3d50ee36e8318a87316641d15437826a4f7618893dca86b04e48795433892a50ca35ec6bd0619509ea1383d8a867149c25f543185520722a17c36b284950b613693f4a85710a43875429862204d455b52a1892a4a82a13c42b074543de01a825f21ed5096136824d0531508e1e0839ea8030c4411a401d803a025ca00542185b60b7c14147c98f92049aa0fc2a1054a07b2a0ec1d726d1506e016941984ce01f2a0bc58b27e1505615082a50caa19942be81eca827087410c82e4a82309ec04853f988464fe2a07c0db05c945de12d9176a81b0554a03540b84a64712a04c35905054fd612693f489cb13943ad5407826a) (q (ReplayFast.packedGroup 6 0x2d7c1bf86530d0a4ea480e80310a72498492283db00ca3fe40e9807c89130bd40f9821680cb0124032848895bb2aac832945e958b0bd45fc4aab85fa2aac5fb874524361d4c37e4aaba53e2b140608aab06fe068c0ce8add133a10ec90b907695bb0dfc0ce80c1133a0dfc0ce81a315ba269490b899f09462b4c7f84add8212517a569c7310e4e2b7255cc24704cd2aae150943905ba43d4ab2956320dd2a9e55c8aab15a52a965528aa6934326844d185b513295596150943905ba43d4a2f9563817a053a528ca5114ae16d44e7556187ce028a4c9c5a50b3e2a4a1ffc99f132613344d342b18d5207f643286cc817f0ac405a80bf054207f4a3383db07ba13441ff555faabe3ac409a8e54aabf050c09e8e30aabb09ac9fa529fa53e04c4a2fd30d275112960988a13147a129452b812508a639e2a1cc2fd06f2517c0ce864d20de0ada7fcc2fd03fa008c9d480310231321e0cb835502dd2b5617e80b515a913d627a8ff895570cac5554adf8e562b7a641c05328712d7e17e8b5e981706d40f54b6587b612fa5b0cced0622347207ec4cf01f92b66a698f8495a31ba43738f9c958734cc7bb83ab1f092a8654f845315a216bc5504aa5958616b42dc8aa495872a742d78ac287ff0ffc3708668958b1a7c1ab945e954f2b1455385b115b12d7e0ce80bd02312d263928b5c952b2a64554832b15292a4e5498b4895ab0adc329809e95272a4c2d485b70b662d92549ca930b5a16c45b04a9396be16e460542b585fa2a4caae82b4959f01340484a9386a20bf45498378959b321c64183b3191d2a4e0ce835101022d42548c423110d2a3e5478a91159a133c56a4a91899a132c5674a8f95222a3c2648a928b2b013404744a5934a28f42528a4a8417082c2ca85992755557632792dea713405c1cf8438a497492c9e741fd817e4e220fcc1fd03f1515e013840328ad47ce21091f2aa6b05642799534aab7044c02483c32615556609994d182a621bca6855578c420a0a2f4c5e907c15556298863e874310842c483a0aaa7149424a816327a247ac8a992d72499205627f8814aaa3055c9444a29808646a4036806f29220374514552b83ae54aaaa7c069060e176411441f983f2008a408c68b056d12b60c787a7102212b2aa6c6d70e314ab61548004a15707ec144508f8de61312719c523092a10ac41b90ab255a01448474b858e260d7c275443790c6023c02584368d8f1b1c7198b851af9073e2f28242839700a402c4005839e00140e554d58dbe4f52a23d44729aa3442a23c211041e35729fcc5651f354d4e2a19352a3bf15642be864f0be120560aa83ad27f2477c40a8007288d552e1c283d4aa933ce41888e58aa8f38e41888ef2a1f343e47c8553daa7a3ad2aa2cbc5063a2f72aa1c4dd24b95506331865d093d4aa601492a8aa7738c41888e9ea8f3193ca9d455f804206fc331865d0abe51e28aed15d012154fe0ab81531d1154f675b85651d2954ee32e8584a10b3e445798d3287334214011839901d210da748ce8307ce3a3a2aece9106223daa101c2030aba06faa9cc5b7038e3c129bbc2d90596088a61ed21f049630f2377c1590cb117ee37785fb0dea4ddaa97c53302c6059c049952d2a5e10d2a9bc03320b554d621191f3a3e6475291ad2350f6154ce2089260a7b317949ec55318256459c118552f8cbe126c5f384eaaa5b13a4276849d17cd54ae17d8744aa1b07eca864e359d520c4471a4bb98b864bb25dac6e70dd23fb23f9c33906562ed227ac4c70a0e13d218fc31f066a0cbc5dc475d807a0eac3ae45bd8b7a1fca822c029041e4112a8fc20f29ab0854782524182aa49029dcc72d277151c69129470a9a7534ca6a5423832643323cbc0270f2d4f9610393e4909b489442652b78a52547a33ec24b256d0bb618282ec855719f4155524f809e508a071c0e3249d312e6088c4a995f30cc657417b827e05ea3c3c0270f0d4d5e0169356a4f70f7c93d55298dae0f82937d1b904de49baa93c77d042a018a94bc3af252d5496517904aaa470eb464a5521a70a00b42e393a2aa3f12549704a3b878628ea53ac26914e954768d492e723c9490693b8503026603b4920551b8a8a4d4aa8cc3bb14d5545e000921eaa2b00a4107805c83c7098c2f2807d07c2004c0f15271a59a18220e6c259039945e6a0885eb04f6006400d83e10126474c8835087842a196283ac3c727751d963b2877a980745e43bf4c01a212010c9384bffa73e421ca534beba0ea1a34331841697d3114421f845718052f9e31083610e3511165f4844517ce116c5ff4445888a111c5f54bfd8032004c0374be997fa2fa42258c00aa270a141ac8244aa23198c809550f86be0a22a86c35f27954ee6392872b17b94e9e180944c8a7714ec04350df82ae437a8ecc3af007a4a5c8ec91aca04f05648ea902720ad47f602994cc8c47188c10394cca3bf47f48ef93b8a29b05549d3914d24ed542e1b58088a4171bcc9055509874e4a42a83c26f053154162898298aa0701f400993d4aa03218c1f884dd266945ee292849502ce452c66286210c36139c8bd92d2a9ff010c04a4db9862236e43ee833e85db1d5c2e586c085570bb405282aa8b3b170c35f90d50ca20b342ce50c18b96417a7ecc2570961037606d80dd011d13d68608ff109ea3f62a7ec725144953eea3f8a4ca183) (ReplayFast.packedGroup 6 0x2b5a56ec489182a171c16a82d30cb60a2454b8c8d0c72218414c8297041e3264436d1b90ef61e04869884915ba31bc635837307ce21b46228c670e5e14fc4f94add95ba21b464e87290bee158c4d74add86da331a56bd4dd06f61be43738b3e90c300ec43087cc8913171c54b8489191a0f2c03983cb07e218e431e83cb0cca195460f8ac58caa0b2454cc4850d8527ae33e90530f02412a244ca9700aa171c32d803115325214301848928291efe4f4831d13d512260e082d505a60a24330865505920a8c150863d0b960dec37c84890f7e2e5c5cd832917491efe15182a10f7e2e6418e8b9e8f7f0a8c150833306462e52244c489051e269a244c2d30cc21c6c15182a109122f045f28329179912265628a2505460a842448bbd06522f22244c66d09121c943df885d23652b1615182a116362cac1948b3e94ab29545628b711756180c2d38ba6958b16a42d68b750c062ec252acba916e62ecc30185b3175d171e32d8a97041a295416482d50452171c9c28ac494ab196c64c865b0b8e176452a839f007208345068c2a94ab083452a4ac5993229566158a5518f9171e2e390fc95871814392892c953300c4a0f4a97a9ea3202193c2a305420c8454d8757064e2a64194832d152d2a6615182a116320cec54c4aa98cfa448414a432185460a84554832129cd2aa615182a1152e0c7454c4a55807e2836137853a864f1c8c16982c905460a843a487530eb20de45b68b2f164e2da45ad832725022aa442881932192291457249b9967e2d8c5b387570b4e2da24d3c2a3054244b415182a106460ccc58c49a58cb60b54169822d04da19f41418af7162e1f0c30287cd162a1ca414a465b8cca195416a82c9134e196c52a85f30c5e18b4a6b8c33141a41b411486c118e632b45038c63134a167c650938f0ede1ecc95485631429269652a865b134e0b2416a82291372295431785f31866196c8368c63134e281c656862d0592195436082d504522834a6b89a5009e2b1404849a5805231cc16a82d3185a26941408ac294ab29546494ac58c3e2852561d307161e16cc5894a5594aa2a961f28c8094ab196c4d38635154a295255ec6e718f22f2c1938bbe955b15944e44aa58592195416a82290cc20b4c150837b0df2267c10a89bf13860ccc4e74a55934e3232509ca071429267e4cf8c248cb72b044d3865b01062a9450985f3186632b465089a514aa2a9e01f853a942732bc560802d05aa0b241518aad142617ac8b98225154e00e401f8fe718c221da553c3e5154d284e04182d505a60a044e98aab1426099a556c2a5054609a4135910718e12aae43d853b00723f9a553c083195a269463182110a752a9631786350caa198416982c906f61be44cf8c9c95430b24169837b133e330232dc9a729ea320461582c90caa18d436087770c5e00b4884914b0cb6010ca118621198e3f9c44088930e5a223a54fc3e7196d2a560189414951f00ec29d4a558be630cc15282a1041a0844631803129e128564e689cb0b4e2722509c20d2829196e31a8ac105a60b5c884865b235645ec0b7465b8caa1ddc16494230cb60b5c16982a7005a010c8a592eb0d82198437b8a13188e327450a8c88949316b44b04a158dca0dcc4964a138eee195433382d720e221149078195032210743888c84941b30cc60b862f1841281ea8f82d505a60b2416b8c1d0422304a4dcc6650caa53cc2c149af806a507a4d3c62b0c6632bc1f286331901269615282a304d2441c616826b18e5268e4cf8cb49343281c18e8a12933f0db4a70499d84d6538c8f3434b8696034c163450d8a1a144475647419492292c3928a4c8cef28d452a838d148512ae1e58122894b0f5c4e243ff86ae1c720cbc031032d0f5e56b8ac286570d541a994fe856b1cc43938b9283bb2cc41178b16832f0864605410795760a0a060c5e5050502fe1ee860880cb0bf403282d906f2067405f906f2752075c0ee8078817f0bf403280bf05b21d4c1bd40bf85fa019416c837b0eae0ad408380c114260ad450880bf056a065c4e041e58d9613341a7932a832f0bf403282d906f2068c15a8a0f056a0bf403282d906f60de40bb8197095626bc3918453158a216c411851d099a0bf403282d906f60ad43a48a14818302fc19682fd00ca0b641bc81a314960bf403282d906f2065c4dc80bf056a0bf403282d906f206740d180c1098a079408484a483cb0bf403282d906f20674a2f4107818228f405f82b50182041a0eac4cd069e4182083c32d141902fe17e806505b20de40ce80c1133a0bf403282d906f206740d18107155602fc1bd8197056a1d244cf89a30dc619dc06083fe820f2aac05f8065056a0bf416c8379032e0dec0ce81a3018226943a0899f134e2ab205fc2fd00ca0b641bc85a5017e1a144278109056d02fe05f82fd00ca0b641bc819d134102fe2d282fd00ca0b641bd872306f206740cb81a302ee0b8415a80c10d1e4f3c0ea928f03ca0adc05a81070212213c8c487490ea62a3c05f8209154a0f5c1f48a95153e0cac5538aa1158a455428f49a7933a19c44d143ff87fe26644d3899c955b26641ff899d1346269e15889a6951f131ca548a8e8563114c39582b095570bf434282b70eae0dfc08486c286572af456d832b155919de338867715b5074e86486cc80cb2b540608aab15ba06745fb90e1017a))))) (q (q (q (ReplayFast.packedGroup 6 0x79a11fc06704920b541648229047d07761b88066823f169415a811f00ce092416a82c926ea08a411f8c5c823f0ad408f806704924bfc8368c5a823f0ad408f85a50592195431d86c105a61984317871b00ce092497f82d505060a8c9ba822920da31b46378a0704da077458987050d4e1cac6348c650a562c3208fc5f31866047a15ac25700cd08fe3328655054215f40f441998a52058c889411fa0da318a060c7272321019e06080670cb63262060c65b152e047c31c90fd047e4e148e283ef064e4b72033c2c905a62a5c08f863b01820e0431c86550d82196c87e823f05aa0a8c0cc800f01220a0c55d92ff044a180c3028aa11526284c01786550cce0b5c1f783c900ce10d420d869b1345066616482d3152e047c31d80c1070218e432a86c10cc2196c38d823f05aa06648a5804305063f9c97f86050b8d066616482d3152e047c31d80c1070218e432a86c10cc2196c38d90fd05aa08a420b8a0703320fbc15a8a15059219543608c5319820dcc59e4199952e047c31c82c905aa08a4169863b01820e0432a86c105460a840cc86030c0212c20ccc66505aa0e4a060ca97023e08fc32d832105920b5431c81990452297c81b86550c761b043308667093e030420b86650caa0b542c1839393263232060c2d505a6003c00a809101820f820ccc3f105aa0b2488494e5033228fa190c23f023e196c16a82d307260c848a5439389122a5c08f863907a90ad616482d5152e047c31c822907de0e9432a863b0d820b4c330865b0e36180c30092ff15fe2c1c15a83928913196c54b823f023e0fbc1d286390592195431d86c121fa199416a90ad04520c9ca3d8091001e0e4c20b8a070b06285416986610cb62a5c08f863b0e3618e463a89a51e09105e244941e872731ec6608cab21ca3092193c2c905aa2a5c08f86390452195431d86c105a6198432d871b05460a0c55d92ff140e18141bd8c9d167a464439487330e6a301a190d4d70505047e54b823f0cb6199433082d505a60b5c4308321050617c4048809322ba003c193811f220a15fa08fc23f05a6196c16a828301261984333849f02c6138426c8393023e306a1c9c3e718a1047e54b823f07e20b4c32d82d505060244007807b01260b24a11811f04522a7c10a9308823f1954164866705ae0f1c2ea8417023e2a0a193c23f152e0b4c32d82d506420a0c048800f00f6024c16494230cc219942f8915d026205449da88610caa0b5c6108cc3188631dc654826d25261fb442090eb0c2632f431e8cc7236232ec0b1849509b2315437b83f127720dcc2ea8ba28643196c54b823f10c2449c190807d00660b54164822318ba0c9c1078c14864f0a8457c82a9186d0c8689383930146196c54b823f10c2199432a858505aa0b24111866105a60a8c1508321140e18f437c837b064e0db455e432793ea3092190c2d305920a8c150832115360dec31e83270ea643f498c89b915660cec59143938cb62a5c11f88610592449c33082d30cce01dc912886d003600e43df809304d208f41f0899f06ca0de41bd8549029618f43a4849f07e213b450383a508420a543e687eb072631f24cfc9af29c226bc16a865b152e08fc43082c904460db44d38a070c7a267c4fac20f18dd26be3308655096a1bfa3dfc65b152e08fc893886d05aa218416482230cc219540469423135e18f437c94e1134e0a8c150828f0f7d26be50389c3140e0a8c15094e890db01dc16a88610592088c0478fe7284621b431e8a0710ed21b64368c9d182a0db410788cc90db195433086f918d631bc1b686e712592186332865505aa0b4c16491092296010c9ba802d0eee508c1418fe704be1614445886101464c6464648618cc21954169863d07964dcc38d86f907e22b142e3cc9d06da24ac4968725125d15fe24a816e8913180ca42423f85aa0b4c32d8289152e198432a82c905ae122411f85a5185621842bf85c718ae18ec38d86c1135e33222e3c57f0cb62a5c2e38489047e21b49c28c2b10c20b54169828918fa169432a82c90b162c445b9821113ea18ec30186c1175e16d45d949f58b4a2a54635457f8cb62a5c2e38489047e21b49c28c2b10c2169416a82d3051217cc2bf802d13ea2aaca0a8c6093eb162c4fa457f8be6169416a82d305122a542f985a50cca19542bf8c6d04221594587486d891208fc2d285c705aa0b4c32d8289152e198432a82c910da27dc6188c0f0c7651ec10a871b0d8230d46148b1714aa2c4c1f7872b161927de4368489047e171c16a82d30cb60a2416482d713ee085401d8a0d18ae51ec61489bc93ef21b4244823f0b4a0b54169865b05122a5c33086550592308c610826f0c761c6c3608c25135f29541f789f313ee1cac4fd486d891208fc2d2865b0be6171c16a82d30512199432a886d0afa26ba436c5a50cb6281c615886d0aca31b46138a0c90db196c61585f30b4a1954332857f140e2c3c430c26f19311226615865b05aa19942d18ac1182a0b4c32d8a9721fa18f431c85c705aa0a244308c98847f171c54b865b05aa0b4c16482d709122b5c31e863b197e30bc60e8cbd04de46e401d853b0ef61e0450390d30a260a644d7823f0ac631d42fb83232375218601d826f141a218414c820f10d92b5e61582d30cc2196c24485c705aa0a2432a82c905ae2b74614826f28f6315c664836d047e) (ReplayFast.packedGroup 6 0x16362d290c70d0649848448227002a007c0348b6910e221f444282eb814a53146fc40f9981616940108015070a23a4302858d0b5616bc2d8896312c224dc844865b03da24444a282eb0cf21f6c1e783d3087611bc2438055129603e445447db8b5625142d8893712c60f6c1f78955097a08443ed458d8b4a008400a801b11ae16a42d388cf11b6196c84481ed119623442c6954a91a3234446e83db002a007c2408487097a23545b48897094602946fe48e99816169405f88e91826235c2d388db2112420c4658305065e2332609c5a50b5616bc4b09083060a0a4449348e991d216ac46340f9814a03e2607c93b127a1c9449f4c0b8c062a7a204c40911ed2f265e488dc975f2ebc43b4c0787a6120c0354bf58712008400a92f10d02160a5efc5a7127508be117860d1e792f367d68f3904e236aa5e0cbc112d12f26466873311b52f064b3873312512ef648f893b0e6624f2286c50d1f02146475841a9835234a469683a71a552ece3cc904f29052ec621d8387070a223c22f844710e24cc44434baf8b5e223a5d5c01b0121029e00a801b014d13be1ed84eb09de11b42684ba784de5492548ca3f10f9107e20f8ebb083e2a42140c6a105ba0b8434f82810c512a461bf94d8883f107c5488f8a97470834075806a952300548828a90973f06cc3aec20f0eb92a461f18fa0940b0e14485c3d727c511662c5888c883f107c00a9071220a01f47038e5f1f42425404c8bab0c5e3ecc3758890883f107c5488ba8883f2a445cf8a05004200541c28f7d1a723e5c1d7845912622e8c1ea9217083e174448588d103da2ebc4a24459870a3df47cb8a051a720ebc5488b9f002a007c5d383d517622ecc22a845901e22564703921701952ece7cb8021002a229c22988ad242e107c2e8889b03da225c5d788a8976328141c28a911f2e3df469c83af174e0f541c39331176210f422085d512b12ec67cb8021002a2524229894f242e107c2e8890d03da234c4a58baf838e3c2a5d3c935087a115449984d111412a462a28533070e0e142188f7d1f2e2a447d44b9f974e15145cf8a05071200541c383851a723e5c838910500fa0fc420e8e071cbe3e8484a83c708f61a3404c8faf042a2eac3178fb30dd6258c4b688dd0b4e42d44b44bab802a3ed431f8a39207a3cfa5d4c3c707e12e9e7cb8b9f88762e6600a9071220a08aa502cb99173e28125ccc8451f2d28161c38845070a281429984310a7e3df47d08fa920e2108c70384031281281642283f107962e645028f97173e2e8e4a18b9b128d2e7e4229071235608aa502c015003628125cdc387070a117c22388a326622502343c6870af92e66200884507b63e5c97090711f42100c70345e9893a17a25cbd18f06b92e5606a82f7089e42443564abf8092523255bcab7101b0c741998abe88c7118ca3e880c810b00fc0ab8085172748dc8a2474f859a0adc9b246618e9e19825c4c49d26c52dd6a698b739a560ee47bf4b718b8236ba5b4c7f101952d9e302874b0df90bfe18382fe858b1324864907d20c20b1497a4a718602433a3c7ca7108aa117c5c4440992061ccc48043f38e7a0a1a1a2c35506a6024a163c0d3068a0b1a07cc3f301f21e3c2044b5f8cda1cc43564b3d89722caa598c61b25b92cae3a890948c0f181c8d34b1b8976161a58bc30106f52c560ce912a96270be41bc4b1184760c4a176c68105d92c3624a84c0960f48cc1d14aff804e421a34cd52925a90d761ae809486971a640fb834a95f30fbc2e683ce95cb432c8664add81b6321a56bcf9d27f23c0202fc03d01e2017a562c36d049a5112560c26b1e712af60ab92a483a7074c40f4a89a29607ec9db45c184d609bc79e44c381322a2217fc1fb05fd105620a84c28b431c843ad42098b421704104809095671a8c350839a9557301c604873317bd29d62f58a74934b097c0db89a521ed2a8617c830103d92a7e00a807c95334ddc8cf424384c6179413d933d04860064010809523a643c2430c24b10c12a5610780290ccd2a2e368910a95070b64165822894ab13849414a4183ee18342c74a3f817a4ea206fc0df271105f622a817c945b110c1a74a1386da095c14c4a078132515a4fdc25913ef083c42b46918d2247724facb7d02b2026493e49b98f3204aa4d7c49b07c1269ea488282934b47bc0f7441587be105492a49a38bca2aec83d857706b24a64304499f8e5e0a6a4c5c21510ad21b6a48816e90d7162c430c26d2715202e131933c900f162c119c26d04651efe13292c28d83329433e467184c64dd2333c03b26461de48244665a68204720f2c849236105f6251817d0e4e079207ec671088203f440386ac8cc30c1436042ff86be503a067c2ff0d0a033c3f8465b88f64d1a07dc0d501f50d3e267834f01fa4184405886a8cab0c2c54c45c78d0a28b215cc68505fe0ae22bfc66f08c21aba074c0e91515122622a80d302fa2fd207cc0d5088603e220bc03327250e4e1dd839e864f2b046504321a05e2df215aca531482113c4c542a58e0a135211fc2d5059208a4a0a411f8336023a033c11f00ce092415285f325fe30cc11f824b18ea18e4639423f854a17cc619823f023e3c1431c8c62854b08fc03382a504b23172152c23f00ce095c635423fa0da077411f806704920a9415082b50b9e00d40f742b580ce092415282a1006a)) (q (ReplayFast.packedGroup 6 0xe342258f7085b30bdc2bf42bf8cde10ec35782bf05ee164444f838d08da248a105c0950222041c07c85f3083e0e241c282d90416175c31585cf0bb242d45de8bc105d624ac2dc8927125a155c85c86750aaa1cc445e84c70ace249441484db20fa248c1c680d70896109a175c36d083d0b6604a8111020e03e42f9841f07120e1446688dd17920bac39a862711aa236431585d517ce172c26f90b9119e193c46b88b7098e136c32a86750aaa234c44b8567071a035c226882920fa109a04ac111020e107c00d82d9119a23242e9869311ba0bac39a88d50c56137c04a4693883e041c08882d9119a174c34980210c0a180446380cf065e232a349c8c9119a006c5e488db0e6e1cb446a88df0e7e18ac04ac0950b19174e1ee80210482091c302841f203e0baa204c69d07ba0e2436a919929250b6608385d708120f7401082470482044420f82d9203e16e64958ac3125d0b6620483dd0042090420f82d90b7225bc394860512d916e6399872d0c0a25c2143c363050d155e20f892d12561c94398892f09be2492204c111020e107c2ab862b0bae10245d5858d96e217041368d98845f3cd41358da68223041c43b83010222082c1bd837f06a2176411781d7112221fc194887c845f006c9bb8777033a4c2a105c5cf017d044643b8301020e0dec00d835306ae0d541a8809507ba00841238389070a18ac30290b5022223ac47888e10c1a2dc2088c3dd0042091c43d887f111a08bc4494107883e082c08386050c0204441b688e4820f082c2c680bf020e174c5fa4107883e041c4488bc905f616e4483833911c916e6399888e8b1b082c20f858d020e082c2dc8309083e1a4c350892b0e622492350c7330e6a2562349c41f0416041c30185b906120bec07c8389070e0db4374892b120e3e6c392833b065224bc4588917096e1a4c84045b9883e0db4466420b820e0c0443b4107841603e420f810706da18143008111118e2394475856d274e42847d688e10c1a23c2088c0f9191a323c1c483dd2332008400a8257049a3c1479c81ef15761b548464107841621dc083856d022116c6951829a822321dc08381110c4203e41c28f77083e0b645d58dab007e2b0429d84090492174c05f42d987ba008480f8246822303e443b810704163234647841f0f56513c0fd822905b2044475a837311010b6613483851eee36ac01f80870f02144c1b6829a820f03e420f86451f5a041c2d885b906da0b622d8c64501f23eb408385b1083e513c1138845229645946d5826f0cb7240c4828725120116e607c93a706f641a483d835506a244245e6954911e916c607c841f1d6a0dcc1bf82d9883e24bc49687250e4e1c1449589251f4614ac86a410781f23eb420f810705b23ad4538837311ee09b41378f391b5641ec8a5822685b3041c07c8fad0c8a107c85082d90b1b0db4496410797ce0d84a2781fb0db6041a16cc01b0b1a09bc16c458d883e23dc204873521aa151447e42d9812236aa105c589083e0b641b6820a81f303e42abc605153d0df630e859a85b30e241c2859f05570b34833428b87120e144b590b111bd082e1c48385125242c446640f9855603e42d2841f07120e141be820d0aae166c2cf861f0c3a18bc145858d181e0f4c10585b512c61c944b2420b85b20b3420f8021002a006c4b6896f0e52082c495458d8b6e16e44b0428b870a16941c480f905560df42ab859b0c3e180c2c68901051623b22c6c3850b4a0e2407c82ab06fa155c2cd861f0b3e0b64166862f0c3a1a841068067083e00542dc8c0f079e0f4c2c685b1090601122d8d3b9155625c439a892e8b1b0e141e982d9059a008400a801b0417082c1c04557841a169420f801500360e144b389690b6a16e4398895f1272255c1f78c0715f10df615580f90b4a107c4468389070a166c1c483852162187446d88dd0e4a237a155c5a5083e0e241c282ab0b3642c42cf8bb90c3a155c16682d9210643541be837b125a2334493892f0b6e1c9c48f848112490df620f82eb06fa0a3c481437d883e1cd4394895d12ca12042db8a3685d7237439488de8557223407cca9f01f2302c2c485a5083e181415586a50b4e16341be896307de1ccc322856d124d0aae44782ab01f20bac0eb8605181616c44b18333122116c607c82ab05d6075c3028c0b083e008400a801b003e16a42d890d911221cd41f545b18cb616be19989088557162407c82eb0b4a16bc322856d03ae0704605892b124e16a42aa82aa8adb4e9c85087aa855717cc1ee90c722ca19ac341856d105e1da41558395274e18a2155c907123e24841558487113d16be30280f91816169420f836d0b620df48b285af06fe2114834465b92c616a449e45b18b6225b44969165079241a22d8c3ef083e196c2d889588cb745941e49069110116c64958727214225ba2c6c5a712aa1cc44b142eb98160bac44585a7111d0df61be8a49126d0df62d48bde85d7169407c82271816107c8b28309044a0bac317884507920df42c683730b5f249c2d4891e8b1b0e14755858b1d710bae2d28309044a0b6416f944f22ca431c341864f214642241138589083e005400f86450f561c74930858d0b5e16c4488865b16d20bac454465b82260434a44850d12a916c62d489090b622284089810d2912143449a45b1802a007c0758b6905d516be49885a91289) (ReplayFast.packedGroup 6 0xb642c2818391020fac0c188708b0b161449183231231161607d8569913e0c8c44e42d980e21c8c3ca885d230a24ac191891a83ef0f741c48387210251bc16c417f82fe07dc22dc07106931d2444941f782fe224403886310e4607dc1a885cf0b4a0e241c290b50d960d24855888d111621ec520860d22364ba21a4c17f03ee0d441808067003602440fd837923ca195c96f41f78bb205fc18085cf0bae16941c48385216a019c03887230eb21d2444981f712d224f44b68963123a256c22d92ef10a220c48648a410d9a291448184c9118654344a841f78b4a17642eb85cf02fe0c0403887590e92224c39186cb07120e1485a80670042005400d801f111a220c447888b10fe0fac22d834925de214441890c914821a5c0ea887b099221d4a86888682ff005403e80710c62006c440817f012207eca378661112105fe440856900e218c431b87230b9e175c2ec85a507120e1485a8021002a006c00f8891111a220c447888b0b0a0bcc355885110621a0443d81f71482163c2c8889304de0e343a3888707d6139443a817f1b0a0ccc0d58a9103591a060fd828906b21986191887e8beb07eca8744e580e20e1c1c280e7086a10e429684e48ad315a40eb888111220ccc43e45698382173c2eb85a507120e1485a82c380e21c8c448888d111e222c44088790cda0bcc2fa85550d5648fc2b441f5890e01a4aa541f380e21c8c1c48385058607cc0fa862710f62234449901b0c164b6a313c389070a07cc0fa887b0c4e2232203c43b08fa11c44428887094648f42038875014252022c2c3890cd619d4336858512c1196e00a801b20fd195645d8329117110a624b84288c030f7c96445dd8aee51ca2edc3612aad114e2298b9a8ba70cc440642c58e4e0b122e1c24d25c916e61c389ae8b47097c4d1459f84e62b3a2bfc3b121c915de60083f08aeb0cd43f941d58e4e075206cc0d915a915be0fd954e8adb148ca4f45578cfe198227ac3f914a90d5e1ab945089bf1ed490e447984a2476a23ac195294510a632f8428872b149c387437d8052450a1a5c133229d0c0e0a193ea85d7095c80841db83b6048a16cc68d0c110b1e26e816e82f30e1c0bc42ab870a0fbc23a424785e20e241c282c7069607cc44690b510ed070e047828482f311e43f441258d3e1b3c0339134823f0e2434085cb0af901c6175807082230d8431090aa80e301c444041078bb607b207cd4bd1c05025609281791c6101c61bf809500e2005407c83050baa170c03d8395289a430c3d583f10c8503e654f807101f21bf400a910481f302540388015022203e431982ab083e0f7401080150036041c1ab871b0e3e0dec1f886db257617341448aa115710446033809500e2107c1ee8021002a0e1c3218111020e1a7c1ab90a10c420dec84b82cf060641c4882901f048e099c0f685cd0af244d420e87150e22124c27a8bb512b5044600a80f9834201ea05fc389070a0df204ac0710c7e0254310944d060a0dfc20f801500f6441486186fd020d02561c483850556167c038863f012a0f743148395017e033e5d7888c817f01c404a801500360f7431f8389070a0aac2cf862906ae0dec181806b0146107c0108d330dce21dc448951f0d9e1f5c550409587120e14858856d0c7d01c605f807103860254106837f0c5e005400d83852756242a05fc071017e03e47d680cf1b5609bc43d40cf8036024405fc1c306a602fc1558282817f01c40e18095041a03e400a801b017e2aeca26951f060601ac69940bf87ba008411d92cd047604440e1841f017e0bb41bf80cf203e041a088c1c306a60aac1444107820e04444ae872512b50446395873112e1041e4b6896f0e4e2562067c01b023d01c608880cf0c56070c20f83dd004201c417c837b289a0d5c1a88bab048e163432d407183860aac088862b00ce0f7401084df0c06173416c8107051201c4120858d11f1041e1ee83db070e0b741ab83510dc215ba038c2d909be17343018095041a041c0e182ab0c7218ac1ee8021002a006c1bd828906060904038858d0aae095c47042d989be15d42e68603012a083408381c305560dfc08880cf0c7218ac033841f07ba0e24010838717560d4ca268283059e0b4412282d92102303c2ab825711de23b439288f08aaf0e1477d8efd0756342a26fc095041a041c3158389070a070c15585a30222033c31c841f0bba0e9426f85571756159e1a982828aaf0e14142858d11fe23cc4818901038e1cc477d8efd1e12364c01f94f889bf04441ee840984c6182216cc015003640b2088c63900ce070c04a820d07b6181430082d9223a044462f8efd0bf6082e1f18f00819f18ac03381c3012a08341ee8021060a0bb4105860508120b64067944d048a04445d58ef30b1a0934470420b83860c1404a820d002a0084033869d09be44d435a94870d0a0bb431583dd06f651341a88bab048e163447f88f3041623d226fc1c3060a0f741ed839529ee0dea26dc2dd06f511b69ba8d0a884f093477942d9804200549d742bf87120e1430f901a8417071caa341c5a99e39420e1c2eb1101044647181c3038a2442083c021002a15dc0f64095883e0db410580950222041c07c841f119a175c96b892b0be60e241c38385125e1cac30085d9216a2494493891f125219bc2aa8567105220ac4188853057e0b6444f93311246))) (q (q (ReplayFast.packedGroup 6 0x22b422388a481af0f6c1c383850862035621a80e709d5029e0348071014a18ec0bf80d501ae01c403480fb02221d2418080a7014a0fc41ed801b07920de41aa949109d61b1c43a40fb814e02941f880fb07923aba07dc0d500d20294038863b02fe035e038872307120e1485a888d110221c418087570e9208a40fb888f112607ec17b86ad0d96060c43d40d580d2029c05283f100e218d40bf8389070a42d41ed8021002a006c00f83650222035c1e48a8301aa2a143a1846f21c6139c16f81fb012205cc449887107d622140be887481af0e1476b8ed908b23afa06ac36502fe0e241c290b5044e0704199888d10fa223c0ef81d71116169c1614069814e02941f880710c7605fc1c2830703ea01a40fb822707aa41cc0e0843b05be046405080d508fa01c43918021002a006c00f83eb110a035c44782f317f1035e428885320fa427420340d580e21c8c44780d510fa019444040d585de1dac33940a7814a0fc403886350c760fa40bf8385014e0c1c0fa806903ee2a0c1ea843b08e211f4084828d0eb605dc00a80d5032201ea06ac3db09d247a4390864f056e19541ad80710e46035c06884cb0a3e035441089471242215417986ac81ab01c4391870b1012208428f80d181a22492053c17f014a0fc4053830107b601c43a4821909d60e3431a83750036023c855863b0eae0e241c290b500ce109406a82f103b6239a06ac1f700e20c040bb83e90e4603ec0ba80d51731109600a824900f90e361c383850719086610c80a687bb0e1c1c280e70871060e4328182871b10e421882df21510bc64a689531292253c47d894b117e18342d384cd200d08661808015284601ea0fbc3890cd619b433a857d12c105d61ed84bd091a1a6c7f486eb1fe903ee07d88af0992229a07dc0fb00e21c8c06f817510a2216c864882303ee255c4ae88fd0d96060a0fbc0710e4613242658521118a12a4a1188b481f725bc264895881ab10ec44780d5115622bc0fb88a681ab035407d817585ee1ab207dc85110b6432483e8823084a147c325895712ba060c47e40a782ee01c405283e90712019c1c381ad014e1d6c272869f110e03ec263870d0cd219ac18b80710e4615a406f8175111e1ab442d88230a3e222207dc0a500e218d4053875b035a139444383f10c7605fc1c491e92596193c2be856902ea03ec336867512c105d617b82f1125503ee2b480df00e21c8c07d86ad111d03ee06f80d5035a13940bb8015070e0e1442d876701f603dc02a80a107aa1234882841c81eb19e4336891281bf113c224895881a30ccc48740a7814a0fc4038817f00ce0f741ed8389070e0e1434e8309150a1d0c25e80a70dc219a4359868501a20b6c13a843506b6221401080150036007c145889302ea0faa068c3f12a9606b41f4806701be01540d6817700e21c8c10c94132796034407a435b92460d26199890c8517110c21e88a682eb13242518fe881eb008400a801b003e2204449887107d6221444382f108aa132441340df87b60e1c00d8385044a513c16f8091086a139c0ba40a7835a0d6c18b830907e20f6c32786c5079211bc11484e705be0d22052c0710e4605fc1c28021002a006c00f80a70e060a2c06f83cf087602940bb85470eb62a1423783eb110a221c26480f48693006c3c98175055707ec04840f589460b1440f851c814b05fc06f80f5070a0f3c14580a70e0601c41ed8021002a006c00f80a50eb60fac0888a8508de12f4442888709ce128c2648edc814b029c1458881068e05fc06f80f510e20e141e98055079e01c439183dd0eaa11ac155888f110e22143368af1172a214405080a5219221f496d941d148e182c304864081bf029c0bf8389070a42d403380de85b30a141ac8aba81bf1c0c1ee801500360e144468883140a01b416c80df05fe18a443d860d1f5a3dec1d48f8881bf2234381838700360e1443a84ef01be221c1c690ae85b30e14351869d110e223c1c685ad194d0a2e05386cb0e0601c4391817f07120e1485a806707b6008400a801b003e0c043ab875905162814036888d1106223c1f5866d0b5a2ec43548851219207540c1887510f6543417f888709ce132465c428d802a2c5403d428b80e21d643ab8301014e1b2c391817f07120e1485a80670042005400d801f07a60f3c07a80550876223444783eb10e20bdc5af885110b643243b381d5030621d443d83552a1a221c07d817706f107de33680710e460e240fb886910aa1aa433985a7113622a40ef868f0b0507de36580710e46075444a8183113217d4a86860b114a132438341838c1a4ba2053c0710692536405340f5870a03d2088c021002a006c00f818281eb01a41e940a7814e224c038817f070a1d0c3a3811107a601a41e780550876008400a801b003e223c44083eb10e20bcc5af83350666216c43c887d0ece075c17d82b3014203d2088c111002a006c0fb806d110221ec1468337066621e4439887d03ae28fa0fbc17f1409029e0bf8067002a006c048808f03ee029c145869f05fe01b4502428b8036023c048820d002a0e14145893f07ae40e4036821d05fe54345668953214a0e3462440a7912605dc00d809100ce1a7c0538a0483ef05fc22d801b012207ec04780710042005400f83850ade0f4c1e780550876224c3a187470c42176c272848d0c8207dc55d822505ce) (ReplayFast.packedGroup 6 0xa366c585011b1d0a2e0788dcc848f49441ae4219892a4b120fac1f51059085e1278eb683fb0db414e41f5802a3aaca6481f502e6435c3fd83ab07da07f475a93511d7253bc3168eb30a023aea0fec01502e61dbc827862b1d7219f474f840b1d6614040fbc6371d7507d68368e9483e743cc8b385c283bf17dc00283330539076e329849e83ab095ca7541c384da083c12586c083070ebc2798423080603c4231417f907e1f4a0bec01521e105e6346917081631ca43968a56815b02c400180ac82eb00548c995290e3905ce1d5904482930edc1f64117802a14941f0915121fe49ea089c3e31f3d04461f18f3481fb19f474f40fb87c63e6207ac3e31f19033e1f18f72817f140c7d140a787ca34d2038c3e31f3501a6167915a80cb0b4426d4021826a372a00fd0cb26f1006e9e6863728f1005603880150ea2019200ac0691102008400a801b003e0fac053806501f61cdc05f40a7814e019407a84bb110a0e241c3841f0de21bb4067887d05d20c7443f82a324224204334887511261a8c34e888701fa223a07ac0a700ca0f6c43984bf0d12044c20f80cf01e9037e351944a819f019405386ed0de201a41c48387054219a435182d10d3a2044067811101be045c25d8413035e313a08bc69d0d46037c5b2848d0292313a067c3db17ee427a053c065002a01f403d806907b600841c3801b003e0e1444083eb0c0a2d9c84a888f17621c8c39e8695019e21f4053829f0ce61b5490887e710a22c6c43a84eb10f641f4442923d048e221c4389017108d033e032801500f601f484a873d112601a44408b67111e1c8c3028021003e006c1f5868b17ee033c37f8871110a1b2408b8af0814f008400a801b003e0fac4478bb1112621fc053887d03fa19ca092c66f0b4e0ac208fc3f10c7a0f52067c0c3019d045e1a388512192029c34b411381f62222082c25b1d6d03ee034888100ca1cbc092889281eb0cc443e40d78c7a18e437e40d18ea60dfa067c3870976107205fc67f111d029e0ba80d680d301943a9807080cb01a443b8069014e034400a801b00de01ac23e888500d2029c068865b002a006c035806f0906121c03880650eb602fc23e83db248a224408f84a3019e3e6a032c069002a006c053806b00de03442388105022e044c24384830876224403887230e92019407a817301f60f6c27382f50d5a21440be8179121a0b1448a417d929225741a790cd118105e619d832902f224644598351162905e683e923d058a2b74462417380d2005400d80a700d601bc068847d1109047e03480a701a2005400d806b00de120c44440fb80d2005400d80a700d601bc0688487111d0346448807100d2005400d80a700d601bc268811f01f61d543ab85d5109e05cc068843d110d05ce03480150036029c035806f01f6175423f888481f703ec447411f81f601a400a801b014e01bc08f85d5111d047e7c8817300e201a400a801b014e01bc08f817882e701a400a801b014e01bc038888d07120e142e293290b3503ee03480150036029c0378071023e03ec43b411f870a18dc31d83ce81f70bd40be811f0d4a01c41b2875b0c4e01a4147887b057e033c05380550042007c00a801b07d6224403584d1110e111c5af88590f7a085c0e0806f07b60e1c9cc80fb0fd2221425e817282fb1a94440817d0b4a224403881df03b621ea0bec069002a006c05380710d4a01bc1c48385079e18d42cd80cf00e2029c17a88910cda1c8c02a91b310a2216486487bd02fa07cc10b417d80e201a400a801b014e01bc1c283cf0c76047c03581c109563e4444484d1070e111c229894b0fd2071c486417389463e3208fc069002a006c053807100de0e143ac83ef15f20f3c2d285c502e622040388723112219b48d988590f7a0bd403480150036029c03580551116223419b833325e621cc43e81c1147d029e038817d00d2008400a801b003e21dc44881db10f60afc44680a70eaa1d0c3ab811f07d6224c440888b052221e40bf88691066070c412417f83aa060c83140a780d221dc0bf889103b621ec0ef8881052221e4391888f0cda0bd435588512192006c05388890e8e224c36583470e12070e305832310fe2c4411d81c2814f01a443b817f1122076c43d81df11020a4443c84f10eb60c8c053887e83bf1c8c44788910cda01a443b82f50d5621448648021002a006c00f87490eb2224c1f581d510ea05d4366887f162221e419e833910e6508c17c887c83b71c8c01080150036007c14788810e921d643ab889307d6223c1a68bb105ea19b4356885121920754830818382ea21d20bfc17d07120e142d28179140a223431a859a82fb01c431b863b140905e603488770b562ebc08f888a82eb131c26483dd110d05ce034887681f721dc43e81c71115035e2668874814f08ec18d40a584de09b46cd4069912205fc1c48385216a0e1c03880a500d20fbc3aa85430a6210c4053888f111a220c2d68f90814f01c43aa80a701ae223c038875901f6247c4998441126205e42d740fb8896115c491894102f20d2206bc01500360e1403688ab115a22842d69084814f029c49d844d129d029e2278461126501a603880a507e201a4053843b01f6035c3a18bb1111103ee06f8a8501f6229414588a281f703ec1458449128503ee4a484551281037e07d80df1292117c4a740fb914e)) (q (ReplayFast.packedGroup 6 0x163c9ba8d328c4b0dac9fe458f8756151e9a1817288db145428183891fe50e3e00683e9071e11b428a83a704c64b0c338811b19ae0f441c480ef0aa629f2236c6711a590e3e13192c3001a0fa402a83ab007a046c1c7851501e60f4453e83890aa50e3e0068f970a32164210dd2c31e0a18dc2368eff074e00f410d41f1817e00341c7854703e216b42c783eb09a917d67d18f3927ba39622d5c26d1b7107c600683ab005207c47ca81730ede413c2d545e98a064f722d6c6371a6516ae33e8f328a8f00341f4837f0a8e163c1f5855306d6287428a94948b1f36941d38daf04421fe4827867d1b31151e2a3858e87d700b494590650086452c1419223059a08041f5806a8b3716346cc93f51af5163e69b856f9a72346c0d98ac48a8f166c006438f9e0a18dc1c744d5a212452c946942102dd0e3e006838f08da17f41af858e882b17fc20a438f817e00341d5803d0ade003424a838f08af17f41a8438fa586086e77f8f0b1bba16ac9df40bf801a086c1c784570c6e02fc3388d32817f18dc1d5838902e6435c3fd80bf07d9115e00684570712151c1c4867108ae098c961800d1a6e34c469c8cd70e0a13546754457801a0eac01e838908ae16422a3c5190a0619c46b4438f84c64b0c78286371bba3c2c3388d0b075600f42d6421b801a151c2f4838f0c4a086c28186371f45086e608800d043614e431b8dab0bea0e9479c8d3304da00b4021903913e517d62fa83ec8c4b00341d5803d0c4a164428181c31e6d1896a8a90d70ff60fb42818fa68c1b0cac8cf438f8bd200342cd838f08af14642818fa8871f304410d85f507da0e9422b8f3f20ca21847038e5f071e11e6015847888af0dcc30684570f86413c3e688410c4a36a42c691b08c4b45249ba820d04920a7222bc67d08ae36643d6914904ae3f6a306cd311a3609b433e884b236117d63fc8801209e1ebc33e84579a363ce46cc83cd08ad086e6d78fad043634da2cdc3ab007a166a2f4c5e9001916be2ed85ae8bd317a431b8f391f5a50b472c45e98bb630442d745db8dea54ca2d7c523092a43fc1a884298852481a2d6d2c10b574abca2e459b8b22146479f81c31f6916469a195148a8f00342a3858f9e123bcc71c93fb1e05161672094251c6d15be7848ef31e163c0ca2e87050ffe212441e45478a463c1431b916d06fe3c14608856f0b0a151c1b98519143916166bc8ce718760f349ab456f875638e42a3851907da1fe47848ef30ad3413c2e145479df250b4796444d889a4daa28ec2f9056513be1b591b71746063a272c02d1b5a325ca3944db8be20d42268c6e91495133682584bf84de536a25dc2211f1911361f1844d0c563e6a254c0292379113e9de87dc889b113c00683e30899114e1079348889b11347c683a708a60882227c44f0c5601c223fd1cd1cb111ae01680432072452a22dc5030109113e038844f001a30441f1845a8437326c01683cd0086468c8a4937500da086c702445b9f3e3c0422d8da708c7412c137845f8f02144c234445b991600b41e68043234645249ba806d1bfa086e10d941d24b60dac154832b13fd116612b82a90dd20d0a22bc02d00861ddc036813101d611561b5818e88a71fe48278f9f1e0219f43388f34889f00341f1844d9e0234bc0b9820f0eea112628991b6888700b4514443d827238c200ac0150bd1109600a8698883f0054545440b802a4742203c015292d03a600a80e887d7005433241f9802a07e21f0c01524950f7600a9050873300541cc41e3802a078a1edc01529dd0e3600a8624871300542054387802a44c21c2c0151fcd0dd600a86d086bf0054969435d802a4baa1adc01525290d5600a90e686a300541f040bb802a02ea0ecc01503b1008e00a8022869f0d8c2718174821b04348c54233849a08ca1a6c5c31c610d1e12891b484f74da45c841f584e252b2006ceab07ca53240fa8e31005a09ec0068d85068e3ada1a4d13d23e90d1e00a803f00fa0924832906d29de40f474f834703660d2401580990ec61df48f34349867e37521a3ce9b067f09ac005400da99200340fa4301a7e6469437690a7097d002e188815924261dec3cc904f001604ba006c82d060209ec0068e9f04d6479c126877b209e5004718433ba3ce1dec827826b2995003601683e904c617949c992c3001a4ecc83d8abb23f60d642bd874f0511003613185e502624b0c74a833f1c6200fc1d38eb91b9a3abc825826f013200ac154877b262200343b88eb3036202bc24a852306750cfe2f28e31026200fc75c8dcd209609bca7c809900560aa43bd84f1262200343b88eb3036202bc24a833ba59a426218dc24d0ff21fdc827902f20860024824430184f63612005c00b04610bde1af90bf05110bd6a6a8244846f529411b42bf862206cca9841df8aca08440ef427b857e07d4884914b02a209a413d94c920ca4dd43bb8e31049204c474f8dcd2a760bce04c87c885e300549468043005a44248d4906d29de05bc16780dd0c5653b2177c6df06310afe1f282be85d300549ba849521a2452a15fc2bf03ea19c475b41f583ea33ea168c5c305870c44a5942bf83ea532474f8cfb05621ddc0989375049238c4021802d20ca3ae413685c30f8a1f0c3c487cd052e3a546e6820d00560aa404c916f00d50a3e147833e856341b475b429fa07e202a148c13913e9) (q (ReplayFast.packedGroup 6 0x2fc006839105e20904784858b04650e461208d0a86870e2c05f800d0266026468d937505e209247798f3d005608441b582a90b164d743e787cd0a261dc43cc87df0fd6204c3ff91cb0c1e52ac057834307225174516458f9b32364c120c21102f507ce0b98149025a07cc1d3906d1c0507ce1d38cd7005a35d40f9903d1c0507ce9ba8249071602fc1d38de904ce0bc46ee886b1c0905ce0a4838b001a41640a9877b0f32472c1c58149001a41643be87ef260210843bf91230ef61e640a9812d074e05cc05f81f306d604d4a03866d030a13c428c8515048203ac2c785a31c01163e7158e1f264a38ba120c3a71bd107ce8368ce082e700fc1d38c950cd638146ff83db1c0505261f281731cb605cc09691ab048207cc675803d042a009c82e805d1cba435c31683db0ff6397c72b850102910906096814b04820a7e131807e84830904096814b243605cc14f8e390cb6390a14fc12d0296486c0b991ab074e37046e4862b0d0909060968173235633aa0b9c0a302e607cc096814b07d246ac2d2838b048107ce09691ab0b4a052c90d822707d20e2c1e983a719ae08544e24173825a470c051829f025a052c8d583e9071605cc9d68af504c60904315856f0b1e3bcc7849547027207ca2c7c03d0cb63cdc31b85910a023cfa2b7cd371a1618dc2b7424187a604e44cd4173853e04b40a591ab0b1e4e4c2f2826300260904134864b1b26333c6d5820f007a05cc31586370eea36bc6d885131092184c4cf85908c9704b4131814b2726004c2f28245061e090413490330ef61e64a1a458f853e026409691ab0b1e36643398d928b1f192c14f8099025a46ac01f858f23ce1dec827868d0b863c222c7cef31e7a163c68d464b853e04b48d5864b1b32364c04c91ab0ce700ac5cf8cce8c970f6c3258f051de6479c8178f030fee18dc3398f0a8c9700fc04c802b0cea00ac79b86951a350a7e096814b074e0a7c90d8e02853f0e9c701812d0c962bd48d583a707d20e2c131829f1bba1a166f48cd702e61dbc827867d1c090a7e57a8263235618ac88b8df107a60c4c14f464b874e35d409691ab074e1a1434b864b19c2379454a8e2c8c9717943254697874e17ac3258e028d2b083c377464b825a052c8d583a72726098c009824104d2192c8194685825a46ac1d38de923ce192e3be90d70d0905ee125802b26ba0aa4188817b0f9d0a3e82c81530ec908c68ff877483631ff41f6412d87c639541d38dfd03620f9401680991f3a41b481e807d0eee3c0479a824902620aa4188802b036604b43cf87b920a61f8c0e4828f046106c61f18d2f07ca0f8c7ce83a707c637f40138e55013206c479a8b9f0c9506c672a83a71bfa026432583a71bfa009c3ae820f02e606c43ba880b0a26203a349cd0b0aca34d2347c2cb05651a3601592b28d0b37740b98cd68d0300b40a7807a8cf30f4c4e24349807e0d2233ad1e703664f0a339c50107d919be28985030ffe0fb2336c153062204d4095466ba456140c9584665829a486c01993931de519860a680332726346a1d3d065074d196e01381b3049605cc107876f0f6650c2314c2630bca40fc93843a7a6d60f8c325838b0c52369c838800d074e084412b91b70f9a1f4486b938f1a5e19c43bb8f35026239540d9831126b118a6314936a889311243ff465782a6084c32c4655842246da314c3a707c618a4325d06d1e0118a601f80830066084412b853b045e4e4c0a394c91caa46dc9519058874f0f8c1d38f9a8c4f0f8c6d345f5893a0d422edcad11f41163e54a81c31b310e9e1c585a520e20e9a254c37f06d6285a093c799024d118e006906d224e0f9479d8fb104da4fd472d444d86d628721d3c3a7017d10a60a1836b232d0e9e836936a86cf41b47d5429985c60b740b5910083e350f40c2418b8a46125487f83510bb618dc21440bf889a02fc1f283a7031600340f882992a12163c7d142999f1e140ca45877f2246503472941f1874e062c006829908c614540f88dab1f4612a41b341f188c6163c254862b03e236b22c7c62b1f49118e7c9862b1f210e9e1f2818b08c600342c7835f0bd60f6c1d38547a83634d21d3c3a70a2a151a2c7c3db1f25118e1ed8f0683170f940c543679a66010ca0885f4831700341b390650316380c78384631f4a522c3bd879924ee396a236c13f0109118e0158495070e3cec0d991c91cb5062e1ed846308da18ac7d1948b0f021dfc28991230c5a062a272ccd724ee33aa0c5c1570a0613941b5813f031513960ab8cd71c0e00b49ff81312726284c1358de888db0f6c1d580290c563e8c86f80ed1c01118e7818ddd29160e3e3bd879924ee38e21b3cc1106ce0e3c69a8a0109c90e3e3158dab05e234ca1b3c2990146003431583db1f46140c2c7429f8622282a14ccf050c563c1a05fc3e5017d086e1b5834a817f113400680bf04363ec42318f068437113405f800d04360a6400684631f5a34dc016829f272618dc0988e5d1f6a41640a9851917250a7e1b582570106163498942999e0a342c784826f20961e041b58513053209249e081311c7218dc93285191e15086e05f800d04360eac01f80832a2a1db4817903304d20a7c2c6421b87563c2401f904b20ca1df49538ddc83e30d9c1338f931a6a41941748e031cb645347d240bf8146003405f81f104c6086c1c7863708da) (ReplayFast.packedGroup 6 0xe941ce84210976054c2c78f0306d6095c044826b207a3cda2c7c5030cb620743d7940c8977395c32a865b0ebe1f320f9c3db03e6054c25d87f90fee1e64817922f000e04d409444bba8ba0fb4281862d1f5107ce72b866f0ca906ee74a8eb51d66084412b860f254a09a41358e9f04c64f540e78ae1037642dc8be40f5867a4b8c038813d067a5324024955f03e64a1425d83b301e912ee25d87f90ffe1fdc3cc8513205e19540a9858f0251195632a8e3889770f8c25d41f38cd607cc07d88010f5e055c28191448cd70e941ce842101f6196c40c851307c61954780465b82ae140c26941f387c607ca2c7c007245d160e0248a3a879f080c1d1433d8c56160c0868da1021a3bec086813d079e098c006833d04ae0dac1f18fc307b618b4a9f816d06fe2baa19ec10d005a4e4c098800d0422095c9ae87cd07c63dcc1ed833d1ee90f3e1e78583821a3dba1e7c13d001a04341e78d951dea09ac9fa8e3a879f04346d0810d0b0604f400683cf1e9209ac1b5858f1f860f6c2778fc48b1f0dac2878e7b1cd116161668378879f04f40868583001a3cbc06783db079e3dd20a4c3b30291160e12b824d1de913be0ab8088879f08441358abc827b18ac09e955b005a01f41249469235604343168efb1ee63ddc6fb83cf1ef904f6016807d049240f48d584ef25c618b42c18da3038a3cc47c58f811ca209ac09e458384160f8c72a8f9b1f4208bc79a821103fa48343e644ef8eee04c4016903d28d246ac08684ef1e1a39847dc8e091e823edc15480990056100c2c744efa356129608680ce867b21bc72740dda41a3992022c04329220b3c06e822500890b5e188813d849a04f497e920d0fb902be01582a905d6497c05741f983f20892164c13d21890a9e04c82eb17e64312086d06d02190a861bf8a08821b0cf408640c5854e0a8416b82c901890e2e1eb83d316590cf619e80a7071618ac2c2433d867a029c6d182f1a3560bc2236c24b067d116e282846c867b177c1af80a70c5612942a3822701060cf40b689a90c1e160c7f0433d8716129431580a70a8e089c2ef814b07ae0f4c54e845b049201e4009824909de0cf49668b4c88b70e2c0538547044e00fc22d865784c60f5c1e98afc894b177c1af80a72356195c7388ecb094a1dec3cc866d0ce23d3a32bc0a72356183c82b877b0f3219c47568e51286e3cc2325c37f1361183e0ab90b28beb18b47c545e386fe270a26fc20f243e4a743be84df00b1168e00993928af3500c2bc83dc8b1f02bc90c936e821b18ac0864583814e352c7388f171d9600a41d88656894b00fc053922b20b239c2235c3ad2521043683680a707161614016906d021a40f40538f3106763bf2120c241243d04362f9810c883b197c327841c88b714ec1358f3088934f34224404785be0b34023809f06b91126aa0849f0ca6160a0bfc36d0dd2142435381fd02fe1cea1e7c211028a07f41b6912f08b104360868dad021a18bc22d41db86ea076c37d410d821a028a181d21923a90436224858f0c5e029c836810d0a8e089c1c583d30949043612183dd20e2452c2359109251a09a48e98151014e0e2c1e7810d041a467c31682970fa6448c7c08ead06d60c0c7a98a088b370daca24458f8c5e163a2c8c591139d0cde19b8b268b2326fc19489c08b1f090c1ee80a7071641b42bc858587a60f5c2a391ae8af3010c8a59109005a1ddc13e814f241e05742afc55f004615be1fe809e8a8f547c69544ef849a095c77b4463849a3cc222dc0a71b45112622180a70892116c317810088b70154113838b07a60f5ca8f89c4889311241249375199d1126124844926ea01f400794110c5e34541258d22889309249ba8d2a8887092483543ab8dce45d21d4c9a701210e9e289942e87234ce44f7401180222fb21b3c5e30be90d0e1fc8430829311241f6412d8a72423a093c099027202ba08ac0990691040e08a8103172d02fe28e81ae814f05241d483a5025a0e9c1c58343014e46ac00680bf07ca049c1d5804320620d9a093c3e5025a05241d4838b014e46ac05f800d06860e9c04184430262049c2c683910f02144c8d5800d08b6118ca178f3888c746ac006845b06d650bc79d8e430c6e499428c8f3e88b73cf49fa8e5c824f020c15b8fad1f56380472c904b1576054c04c877b061e049a221d21b01450eae2cd8dab056f06dc12f802d043e07ac8928579056e1d3c165828928c245f49a640a7868605241d5812d0716110c231814b2436029a221c14907560d0c1c583a91a6604b405f83e51a6a2bd4131856e868705241d483a5025a0e2c1a191ab001a304405f8443296a0f6c315921b1b563e8c098845a8887010c2219031191d0e4682c91e71c850d0e0a483a9075634cc31581490756029a120c78104d654120f9cf990a060fb20b9c26315e905261f2823302e6052402a83e9071602fc10a85a5044e19e20d8c36b06fe2cca0b9c1b102e641b472d41b182e633ac72d802d02920e2c05f8c11001a04b40d88d7b26ea010c3bb867105e204c40f984f10a06395c24a835f07d6178c2f085ff21fe429c93041f387da1ffc40085130f5e0dac2778584836300fc64a866b1cae0f6c72e4173829204b40b981f3036208ce83680a283630e2c00682330362028c33883891a6106c628181b124ed08ce1c580bf001a163c2a383430716)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3941c345fbaa9a1c642fac6d906a117a6280870526c1033e05380ce8b07160c33e45df84de00ec9c84599a93a1f32089c0450225163e01d84788b07212c30941cfa3d242e40e7408b82b24c145ed808a8af32f6c982432d8f1e0cb22bad07b0abf0b64855452d8a5a50aa1d5c25b0755045e24a81168963093c40343df849621aa197c3c109610a8e151832e82f31a8c0bc42f587be0bd202fc3af00bd0d3e1aa86350c420d3c04944df80ce17ea258ca6b1c65129602291fa890700d44d2405f804e017a236c6492a5d0e2e0cf8072867f004405b85c686730f8c7b74335801a3af2197c6df07fa19a2074c0e908710cb65398b8b170d0ca61948da91d66054c72b43298c1e36140aa8d7a864f126c5c44325a3221c9c3988b6a864345fca3f94fb0e6e2962022d06d008906961bd81a4863f075c0b2430d941e28741918a4a85e301a456542ed87f6008a157ca1114ae0c8c51140b1a79202c4a7e8a22850346445a48b5884ff0d8c0ba427d95a62b7c56d42438d464f7a0edd47f279106fe0df9545179d06fe0df833306522f1a0dfcbb706462eea0b2d4df13420c8c19989fc821b2adc5588ab506462aba07fc095096215d45df83251795037606e80ff178a0cbc5ee40ff86720cd45dd40dd96f62e341998b82812b0d9418f84b0808b02540868f6f0c56011404a8d2b012a3bf491d85df01ba098c81f82f481bb03fc04a816501b903fe91d8045273a098c177809501fd059691d824305de025402280ff8a8e089c0e289c081bb00a46d18f3104fa37e204ac62b01ba043477d80dd008a0434694810d01ba02541ed8165008a06fc10983b71eea043412b80ff0c5a3df20dfc029044e36cc12b803b041e195c8328f4909be38320b2c045021a037411383dd04860bbc0b28213076e06fc1e98f2f06222cb20dfc0dd021a393a0b2c3dd04860bbc022810d01ba089c7a48e690622083c1c540dd8c56177c0228095247605940ed80dd07b606fc6898ce71a123334123c24d067d06fe91d85df012a05940ed80dd07b63c0caa38e391de6364c5be824d1501059606e809524760f6c022824305de06fc6898ce71a120c442f48cf720e2052c0b28cd4837f037491d824305de0114113951f2a8e27020b2c1391331037691d85df012a011406e816503b60f6c12b8ccf1a6233ac19f8d1a82cb089c91d83db04860bbc0df923b04860bbc1088ceb02ca346a0dfcd6319e6348418885e91a0241c40a589990272337a06ec1bf01ba0edc109923b0bbe02540ed802907b6095c316824726464ccc3b68e4306423cda123cda901fe36c206ec5df012a06fc91d81db01ba36ac72c846d1e71076e24c810e837f48ec12182ef008a089c0df83a5048d06fe0278045044e06fc1098257012226ec4e286030c3e0f6450a846f074506fe316809507b63e8ca8f8faf04ae03fa0b2c3111381025604a820a827b03b46fb4095894a0114a6385df03b6005404a810f84c6540a04ac0450c56089c0df809529a60f644e24095808a48ec087862d0c5606fc11385df05020abc0ed80150be630cc2158c83012a0bc409e86fb212619fc246830d029e01fa09ec10f03b60abc316862b008a48ec0df82f1044e02542158c8305de177c140849b0be630cc13f8609238e059495f848d05da1fc47ec409585de14bc26c814f027a27044d48995090602544bb430da57e05960b2871709d90abe022810f0c5606fc178939c84ff0dfc4e089cf0646270a097c12f1671076e087923b008a18b431581db08924f4c0df82f0848f547c09ec9c1138a0edcaa4410fa47614343168045247618ac113824303b6043ca8f813d25ce273c5a8832d1381043e2ef923b009e18ac224862d03b618240878045044e090c9f085f3186606fc09e951d2352265416780770abd043e3168045247618ac11393e10be630cc838837f064e09fc00a849b0aa216642cb861f048e19a45aa82af09c24cd41ec810f0d720c322a8c04f284e4712286c04f25ba218c30f93e6864f18b483880450c56089c09e42f18492098c1f18da7045e2a3a09ec55106fe547c09e8b3906d60db475d42bf9f360514700427d8076137a0dfc3e3288d04f69ed850d1d7504be5ad872916b903fe1b6850122060a7207ac12f000e022a06ec3db1f45011608680f501ba0bc43bb93750ce20f742bc82490c563bf4946914b04fa09a48848151028e04c4193802d008604f49f0947101fe011427a82ff044a0c2426c8bef037e008c1fb869b1efd04f673082bf1e81011602191a9008a05fa06ec0f50086043406e82f10eee44248a586710c560f742bc814704d2163c2c1813c8b1f003471d93f51de9037607a810d0c560bc42bc907126ea092433894c900e2452c134802d04220a5c3e685130ffe0cf41f180dd28e23e3206ec0dd1e890cf61d9822082ff21b4047413d89ea2fbc97683a281eb04f41ed80f51f063bf46d18e5104ae19c419f8f30827b04f407a833d1dfa368c7c08e5125c63e14108825709763e0c9428f7f02fe17d225dc13702a613e425d413d81ea04f475641f38f4e1e943cc902f217506ee1e1839c81eb0cf4971813d01ea189c1ed8d7b1b5236ac6c28d9304ae140c0aa821126ba50f4a0340f5867a177c99f92e3027a03d41ed849902da06ec0f98e591f4654fc09a8503097721bc3d2940683e70f6c016804903e6) (ReplayFast.packedGroup 6 0x3dec0ea8071014e15e48368efa8af3029c0e18f2f0bca098c9618df706be3dd457a800d2482393a0eac0cf00e301c40ea8d348a03188c1a841d58b5a01c438c906d07d2011469b8ccf1a161c7469885011a6608440ea87111a35075668585011a66084411383e9045a17941318661094a335c685920303a914061f480451a6e09bc31b8d390a0215e4675471d87d2011469b8ccf04de0e2424a82851a360d4412585fd13a516b603885ad1a691c460d9824b238116b6038906d07d2011469b81e31a3609b43888d311a1619f412585830f861c143e68d39052e08442d6471980e2531a388c3e9008a34dc3248cfb07c634bc1c48d1b04da4fd46754673a84205fa1dbc215076d17a6137826b1ed117862f080f301e237622f0ce2101da3b622a8cda709f73cd47cc82471ca9114e1888b6e80e3028c8368070876b3e3c2818eae80e301c46198453076a3cec7838dad04d615421e0c20f151d0ed61f480450b1a13ec6c98f090076021c3be90d7076a547c7828a0d228209249ce86fa876b13ec6c983e9008a3c24937858900761634043902f0fee0ed431b8718876b0ed477f83c1237d0ed61f48045076a088410585291d2913ee27d83e9008a16346d78f3d0aa300ec61e44fb841e070c3868d9888a701c422980a3044e547c02784fb2a8e023c18989c089f70fa402282270aa213ec7d6455187d2011411381c31e7213ee27d83e9008a547c027852d04ae516c4dd83a30c0611bc50a44fb87d20f64a2d445380e230cc05183e9008a114ca2c924e88a7114c1f480450aa23bcc7848eff1e060ed427d83ed0ff2413c2e18e388aa3114c1f48045041e17841da855107d201142f083b503863cdc27d83ed0c6e17a479f45e19e66070c7ca455183f64cdc07880f31c0a41c475c445387d201149f080830c9249e422985e11dfe3a541da80f307c614541108f0110020d7c2a887af082a3c2c6ee8373031e04cc71c45e1841e070c2f093491d710b6696183fa80e3028c1f4804504c6078c9ce8071006a06dc83d855f05b219cc90040718e2201c41f482630bca12949e6950280e31c4403843b7804e199a038c3e904c64e740228071076d1c468368263273a1c441f480450712098c2f286370e321c746d787259f4e38141488e5c8e3b083c3868d751b5236c4154825706da1c14280829d0f9e1f4c3d9883f000a4a6c39c47199b263c0c78487159e161c142ef471187d20114105820f07c6369c3868f9e876f1bec105820f07c6369c3338f9e80e30edc038470f84ae3a52386c25710ad1c2e02280a28bc336bc93c8f948a330e1c0db825f05e90a36146870d0a3236f2029c2630bca0064029824524424cf2204c5e5081114a624a83510bc20d9c0a585292416180487f870a8aa3011431b94590aa1078e0f18862846f0c440a989b90ef648bc0048007046d14b643181e328b110560a6841525850e5607689888433052c86d92b70d1214a424a835f21fe107c8a382190a5a0e52386c503051910be3f692f6879f013c431817f01ce0f3c205421986be179c0a592b70a52436c93d841f085e0862385c42f24f5115609884548e1344dc0a58298871b05340404199892a4f441c681988adb0944648452381da03cc6f0432f826a054c9178bb30ef50a662158495053215b4291832f06a2432c1b18b0702d60b7ca66470782a648e493346fb8052009c6ee46f582a2055c2b68fa68a47148c9d246f1a1ae489a377c6890e011a3634687ec8dbf183c80a46dd813204e415487868db709c48d8460d8dba1b7c1a8432b80861834195806a89f3050c27c86da8ddb010c338928b22961ddc34082832446462c10080ba8dc308442b293f68db7055c5c99550808f0b8402346d984221594015938c85a304e416846cb81324c0c93190c4815f026405746c98aca0baa32ec3fb10bd1686018941300d503668d580d881eb056407a42f987ea12f2161c2bb0fe20acc17c864f0b4107ee7d384fb1f29036616186c9005a197406c86d9008a1ddc0fd86ca81b31974338936a8023036400842c3805a197436c804520da40f43bb94690262189c10583e31f3e3cd46fe8e5505860d1a36cd36b0cb91b261f1865c83f707ec96e465d805a3e1c022903d28d21b22323c751100518ae12d82a90422159431544838c9e19742be84828af315e490946458c8e011432246d596a6485c5ab905f17851b46135826f1ebd1b3e0538da08d933e046fc86c91f110bb61ce838305d902be1d6856505d6084405787b10f661fac41a9301088216fa366c3ad17fd07ee024828510c64ed40c881fb00d51b2e0538f728d93394479886c5813228e22bac57524a51b0604c8139272d1ae63fa878326591ad60169470837701240dd46b387624bda357c0ed0d5d0c0629c83008d5f03cc6fd46ad9df636844fb8f7a8d574f8463f46a1826a1a82354c13509fe1a860f994068d334ec49b594c088a73a7c77984531e651a5e30492e31b5d1a16249868509211a5609993108d0b0fd407446798076083c12b8a0c8ceb013c9da945927ae46220efc25b03bd19ce1668288839b08442b281cc8cdf497421b466b81da0d2a181c303140d08c610a823116ed0cae1958b148cb71de48d64657a52e0c443d087f48cab03bca208d468c5b3e8c2b28f028c57514c3dd80048c2711a4a1e86248c1300b41e2884c81cb)) (q (ReplayFast.packedGroup 6 0x45464a8da6822b0e84118831b022a3ad467d83b91d5d04561d2877720ca4d3c0988e3121de0cf47628d8d1bae0454772433da0ca43bc71883a5269e0cf46c383ad1b110cf6137833d075a374c98a8ed4867b373c98a8ec286370c6c1e78d8d1a020cf46c68d0100763b5c1d98dd6879f0c6c1e792c31b0a09244c58cfa879f361467d83b71b990cf696191b9152a1dec782904f04be0d34752431b9d6a41948778eab192a3612118c3a126f6052c98691ab04623c146d58a951a6508c60a5930d2356089c57a8249220a004c838860b0636262c10a8da51aea08c407882690b1a202c19e431b99ae342c10885790636098c68d43c380760ece32d91b8874300347c0828d20e200348d583a11c2e36dc7e98d4d237200ec3be90d715b246b21d0c14b0c160e840068da3001a46ac5b983b2876b003469543b3801a46ac2a3817b0cce2a540138dde839b283414b8009039a1f3a1d0d21b0c810e7e3058640867b00d498d87d514da1c749d48b22863700d4113931b0d262a8c09c8cea85db00b402483bf05d90b660068f80851b00347564243801a3e1210dc00d1e61062e14384e682f700348d58d2a82bf03c436e41498a4a12548f584e702be044ea1f843526fe493207dd1ab1d5d033e0068f8a814f00347b7407184e21b32006c0a7001a052407d83e9296a011403886971ef50036038800d019e05243048242819f01c4a5a8149001a1824089817b019e0fa41da80fb008a36646d8858d0b3250ba0bdc0cf05b201c400692850292182407d83e9296a03641da828d04c64b0c08980fb1aea35ec1528db0822701c41f48149001a182406c80fb1b09033e16c8071001a4a140a4860901f636a2006c0cf07d201c4a5a80d9001a00b40a482d9079a17cc61980450636010c0898671234645240c5806d041a03ac053820302f6086c136820a8437391410d8dea82f7029c7058f4702f6399a18dc0fb0d9d0b6619e807105b20524a5a86710c12029c18d433d87d201c416c80d90e9e052216cc0fb0c4e052407d807107d203646c282d900e2052407d80a71b420f1402483e901b23614a5a804507120e7c6cc858d0b124fbca174149867a05241f494b5008a3eb219ec14901f60fa4a5a804500e236bc089867101b23c2479e8eb90422092c9ae80a70a263dec3ff86b5067a3e52101cef5285a38ea0a4c149296a01c41d08243029252d403882030743029c08986710d6a1d1c77d85791e5d080e0a4875301f6361410182219b3250b46bd420380e203ec0538da1250a52d41f485e504c6129496182210e3a05b41948d932406095c574414982921d7c10183e900e20364a5a8045005a090c37687770a9a0cac226424381f6189a0a4c1130486029c1f4807101b252d4022802d02920fac33883cf0637082c1368f2e829303ec6d58d931b4a0844312814884870fa403880d901f652d40228d8507d619c426a422180e201241e194b500620fa402282ec84173cbc9fa8e4e840705dc28790fa83f73ccc9fa8e5281f703ec089d06d2969044613d89e881f7044407d83e9022652d2088c1fb022203ec3ac80a707d252d40228f7b1f4e1bd4281820283f71d6407d811107d252d40228fa703f6055c101c6a11cb9044607d80a7296a0fa4022807102224a147bd41118eb203ec24a94b5010601c408880490712090ca5a85f318660fa40228f951e12163428a8351082a184c7024111814e0fa4a5a80451ef503ee10181110eb201c4067928507860e8407d420382221d640bb8083040609bc105836b04ae0ca4044420b80e2029c942836b04ae02240a98e4e840704443ac80a7010652d42f98c3307d201140388c5f1df61c241e183a11e050446101820b0442033c038804906360f141cf858910c2044218dc3e31f3615e479a422180e219c4a5a42038eb2020c110831b0766080c16c43b58c6e52d216cc2d9296a05dc1f48637065205b41bf836b0aa62bba16cc1770a2a0ed2101c07100920f14a5a849507122afc1cf8203005a0d4401185fd05b10ece29383b31f4609bc22f95508767149c18d862507660fb40bb8083065219921d9c3a507660e847c746658fee40bc94445278c4a020c1f494b5008a0e24142858d07d2191429389f28c4b05dca5a8515076a3e441c485791e650c6e0538f710a2a09bc30990651bed08863ac80a7296a01c477d8eff063608841d283a11e060e247799383285e16243e6881327e10c6ea5a87590a2a200418d87af0cca18946ee47598ea653243ac87531d661d7474f82471c611d761f494b5008a3ae41378071005a098c9c992c3026238c498b8dcc8eb31d4ca6487590eba1d4c0388049078a0e7c2c494b507120fa4a5a80451d723a544308e9e8ebb1d743afc75329911d763a994b507120fa4a5a80451d723a5475a85791d3d1d663a9800c8eaf0aa4093475380e20fa406c475182a64a22297c52f25f107363d981cc8e9f01c4304800c8e8f029c7bb47399e921ce4a17473fa2ee1ce694387cc8e673dec01f8dae8e3b34f46c943eb85d20faa38cc043011e05a40489223295e0a0a388c1532549188e7de8f430af23c3a2d6cf110af23d121d0c50300e255440ab826f0f021dfc42488170c220e84269457984221c421fdc1f326cd0f961fd918880e30f9403841d582960202038c0a700e234a403880a71ef2029c03883e9008a) (ReplayFast.packedGroup 6 0x8841cf43c582ee054c4d68ae513d90e7e1f5821b04960734360438d84420fac10d8861133a162405383c5270508860168221046301049c9814d0d821e4c077820a8443096c137836b0d5a02220fdc1570c4d018e031808b8116449c110408b83f6022c1188d5523721dec3cc8e7d085a19b470e838d1eb108c669980f31cb2082e1b58153026a1982045c1fb011634b48dc821504de0dac2d8408b8416486c098814d011633ac66b815306d603bc330420b84de022c67586231a6907ee01a860b073e41b4893823103f63eac266873883f709bc0fd826f2a46082a35cc60b0b190e7e836839e8cc3300c944462384b616ee0a9950a840713fca68406380c636ac6d28203044e364c108906502ee046c4bb80f301de332a101cdab005a182c3ca937520ca08c41248da51b2636841d683df04061f5481e8d988407162c10885bb106a1ecc38e800480c7080c0318f050c46355401d820f13f600a48dc8ffb0ef61df482790d70cfa01647ac80ed04c64b0c70e4623822a34ca031c0630c463bfc10885791a5a3ccc01d80292372098c3be92c321ae1abc02c46239dfe00047c94063844e1ae4311821100c615e40bb8d1b0cc20e2408d8cd71a6203bc0ab816d14c11ae6311800100c634d2311cd0b00c703cca8f91b90772018a222cb7515b1080e305802d088a1ae49ba8231207a09241018f050c461dec825928902a639a2311d04f0cfa3ce2101c2030d9609bc1088aa70c451b2e1379523042215e495281531c89080e77f952304051ae6121826f07d6084412b92a50d5b054c3604445805a182c35693750462092422286b91ff613347de46b99dfe09bc0008fbf06d64c4a222c4451f5613347bb44458d7209bc00082112a46111235cd5231df51ab612183eb00020102344c26f0a53083c8dc836b04ae4cea261c3b924d511163888e6a87d309bca3a95508733536caa8423784de412c93694a6839b04d411b4001842209640e6800114190736108826f04b207321c8c52516190e2ea8890188463526c9c283bf07064d3c1cc4173875a4e7a08ac03b237203cc014820f23ed022e1dc91b901e6549a031c0630ef900960128eb1022a009416c8da70c16022c8369127050a0e2c0b98d531fda3d541188e7882e741c41c8855114be0e940b9439199ba389c6f78dc7046300ec118438b806a4c34838863d2a420f2c10f913b278a297c5fe838b033a52a4a438f8d04562d3c2228be90721022e780808b0c7234bc4fd8f9c82e70f0c697408ba0e21ddca9083cb0262297c0b983cb14be548431e8f991ee600fc72a808b1f4105ce70d8fbb1fd2130c73c408b84de13f40454025822a00941f48172882b14948ca841f16190fa66c2828d0c7a548431c81ab84de33ec75d91b906da0414517417382e636120d4d195161a1a24380818a82e706ac7578173035106ae14681ab269e41943bb81311c623aac6e684c31d6501d603a8eaa83570f2c1d28eaf035341940d3cdcd078633ea0b9ceab075e33ea03acdcd0d963aca012c115004a0e9481b80750f2a46ac0d4817304de46e43c088490c162a5c31b8529019e46c43d041738296486c8d5860b182a0fa431b852904de10540b987aa80eb46ac9a2879502f6016e0a591b90ef6413c4fd83eb0102086c2e186c0804b04548d581ab15ea0924305814b02920a1c9869071004a333c6c9820f0c1635d46d486ad1b4a01d494b402595ea09240a5807b004a14fc13786b9007646e43be90d700b603ac0d381af02a20d9404446b984de182c0a58149050e34a46968d3119d64c0c0ac86b8835741c40d546558b86196a2c1c1b3158a10520d5c1ab0f2913a635a85c30f0d06ae0bd814b261a06aa1abc3eb0d824dc410d41ab952a0ecc1e1845e82e71c142c181730a29062e0c584e882930a1c24a863d0c7206ac0a440758fea01d402f4287877a40da0d5c53f28ee0a1c1ab81aa801b003432a4463801a118a2a3c00d0a8d166e006859a8ff700345b040a5801a02923fcc00d22d1071600681c48fef0034a2047f3801a4c9a3f8c00d18811fb60068e6c8fd3003476747e7801a3132290c00d0a41146e006851a8a3f003428f47df801a3f8a3edc00d1fa91f5e0068fce8f7b00347ef47bb801a3b2a3d7c00d1fa11eae0068d4a8f4300347c14795801a368a3c9c00d1bf11e3e0068f7e8f0f00346f64779801a38523b5c00d1c311da60068e128ecf003466c4765801a37423afc00d1c211d760068f888eb300347eb4753801a3f923a7c00d1a9d1d1e0068fdc8deb003473946cf801a3b42366c00d1d911b060068e508d6b00346e24697801a391a332c00d1ce9196e0068e3c8c4f00347384625801a39ba309c00d1ced18260068cec8b3300347304553801a3b32293c00d1e9514560068d1c8a1f00347a64503801a3d3a26ac00d1d4112960068f5088bf0034789444d801a352220ac00d1aa10fb60068d4687d7003477e43e9801a34321f1c00d1d2d0f3e0068f14876700346ef43a1801a3c62118c27104aa0c448234115822a08c4758431b80da0e0c05d4231822a3e6c08a8231063634bc1dc8f8c867b0ec4697431b84620e9408a83a120e2297c18d8dbb1c4a3a0c3608ffe8637182c83882ed1ee60eb47c64231822a08c47cd90711b4e34bc4c583b7152a09248358de2846304547cd83a10c1641c417681151ee6))) (q (q (ReplayFast.packedGroup 6 0x10ec11580710c16020c01b8285000209bc9cd8dcc806f00dc338822083f70004038826f03f608c411082939c623a7c16b82898c763aea01bc001006e01c467d4231806640f411040498eee00cca9083bf00920c6a110c00100e215ca0fdc07100020a320f7c36b07890476019903c822b275c11089d281f354841c540018876020c07c8001094241b408a400180e200dc00081fb01f20a24077826f0c16020c11890ef0c7204740f7428999ae43bc9ba8df704ca098c6ee89eb1bd103e60fd843b010603e4031839f00e200dc00081fb0e0e335c70190ef099a37da07cc26f03f6000401b80710c16020c07c80ef046243bc9ba8249023a07bc7b9863d26260dcc7d0423181de182c08e8d2e81f3000407c41fb806e0ed4144802d03f60b64118821b049a19b208ec43b0942100c11589f1023a260a144c43b01060f9c16c806307ce0b640008037076a182c041838d056e07fe12d866c823b526414482db05960472000c03700e210ec0418293069a0f8400080631a5e07bc72a955f077e526c97d84dd08b90006000829307c209bc01b80710c16020c250850b2abe15049ba8263050a27cc298836b03fd1506675836b24c90f86000803700e20f84041854126ea1ddc131814d0aa115068328d2e87c309bc305808307c24dd4131828506520fee0b689ac87c313e4698434d852618e400042ed86e639ea149c0010876020c0fd82d90f7e04520fdc36b04de142c0a192650d81000601b80011a6a1ddc098814d1cb63e740a9850b07f50006137803707ce00040fd93750eee097c0a68f3527ea39520fdc26f1a5e05348bb80810f9a4a1c68d400187ce07ec01b85751e0234bc0008f9b2a4213347b941fb84de10ec041804107ce0b6408a814d01021cfc10d41f7a0ca11320d3c15303f5022e0a68776806f015403883e10116150401b81a707720bb201bc54100e2022c8dc877b209e182c04181f7069a00dc74f41f78a8201c404591b90f02144c1378e950e1e083c4c582931d6a0db40fb454180e2022c041843b0ae600921e1c3af07723b12151c3e71dd5022e079808b23720f0c3bf91230e3a150490d84290ffa082c6e1408b87c2020c1dc871d0a8215ec151843b0c72022a3fec14d041639522a0d1b90efe448c07985410aea10a4780471d81e646e43c0851304de082c388d1771cb516c68bb8f9c8af746e43bf9123085115d621d8083094204521f0c07107c20a322b9c3e71d6d0f8607983e10a820f0c1f5879320da419434c455f87ce0b621f0c0f300aa10ec13791b90a821e041f5851320da45dc9a243598c723c12176c6391d690a8e31c8f9a839b0734675426188061e4a102c98107de261a038c71120da01c201bc0370bca098455d907b036e15d41ac855f0ae615ec14481e705c20b3410283e105460d42038c60b01061c442d88807050a01c402a8639044e03d6137876680e31c44836807105da182c04187110b62201c14290711a3603d468542ed8c16020c38885b1100e0a1483882ed0e3a1ff440480f58cfa414c3c087c70f3a09bc38e84a1087608ac4068dc3062203d2406c67d0f8e1f84279840326e205145d685491cbd202677d8e392a6a3772403c5e504c640fc99e82450c72544c8be8803a79a18a2038c71100e2200c305808300e241c438e84a1087608ac1428dff0b1a4e6a401c26326ea34c22d8c71120da188c83885b0900319f410d47ff9e0619f428147fd9e5e37a4a9a8e4286af0d5c3c942edaa420bb23fbc25b13150e2e1df804929364e149d1838b00d91c760bb808308760092038c1770106182c21d8071004a1c4438e907114be0d9c836863b170218e4137810f050a1ce43b3d51f13791ce668d8ceb14720b5c04c8ce4821f179408745b18f2616c41f5471d8e221c748dc877b209e1ce4019814720da4e4c10d86558cfa195239cc71d010610ec0bb80250d8246e43bd877102e51c7603883b48e23028c041843b02ee0f9c012462f86b618ba0b9ca070f2501c60bb808308760094038906d2ac101c60bb808301b2297c1e583a5005a46ac21d9071045614cc97d826f004a182c1f380a3207a0d9c31d8285063201c4700954908062e72038c17300e215e477d41739de63cbc0b98f3e8e030f9c02046e184b21b8236ac0310da905161b681448c5f09849ec44598c5e01120a2c14508b106c60bb81b08d97483c9ab41ef9f36548c7b941eb83d647b40f745698ad21dea333d55507e116f62c585bc881f18e47ce4173842205cc2c586a70b79045e8ca840f022d188e06c83b48b77183c3dd45b181e215022c2d51f0ccd0d4e012811506a50f061b5825705250d4e1a985851dfe09bc9618249078216ea2c2c5850b621a2466d45b18b6203b42a045b184de33bc1b582570c45161671f8de1085a343a1a9c063073e1e3a08ac115004908869e383530b09045611086cb022a08842d885bb84de4b0c12485bb19d51b2e68580f30d95114609984508b6316c408a87008a8300a401d820f23f11146079926b08a21502380c7010e0f03bc1058cea8e03334c330c2570cc116c62d886cb841638e2356c32912e919b636081cd043511462288706801b1fdc00687668cc30dac137862382a602222d8c0f301de3352110c06304420e7e1e59375269e09241cf445d86d609bc0a9820b24ca11744d9439f84de05dc194950a8443) (ReplayFast.packedGroup 6 0xfe42199013059e0b6c0d2417b9cbe111479f40af87ce0c6c0bd8635095218cc37e8123015e089ca238ad70bb62d8a057c00320e21ddc098819f1e0237f47cd8f73015e39520cfc02d0eee08840cf92fa89530c6c0bd80030c6a41c40a591ab0a7e10543198123044e11ac23c951f138e2724316856509fa3eba23cc227024634cc3498ceb19ae084498f446b9c72342c6ee82911e050f1618883c50fba0eaa18dc3e7000605ec8938035220a0c6c79a84fb14be0e943198021042a3e6a18dc17b000611ac893803505de441431a86fd0bb618cc21d8f9b06361b54697446b800600d48828e5485df50ec177835086373cd47d0831106351116375911882f705ec001839b954a0e6a1e2c26b24190e6e10c855e82f7157c1e2817b0c6200ec001808302961e8436087f3019e2df427e877d0efe478486b8817014e134c2c9842107360e94a8a83eb0102091c10d43d98dce1bac3de43c58abe05ec001843b00aa11141ec91c30246089c2a38b4704860eb62b283ea82f7157c0bd80028043093c01042b781b21eaa010c26b056d000e000800300423ae21c6c5652a2a20e4a2943559dc20f9c777434d869a3b0214bd38117f5085e01d821504d6085c14b87cd0fa240bc86b951700b90d361f38ec685e315cc758402188b2008215bc2970f9a1f4481790d72a2e4c8a010c0031d6e008496742a385463b7a0e6cd0701e2376a03ac2b7077e07ea010c00100063ae483280031b9a10ec03a80210006015424a838701e212b474f402180ea000c010843b19f606a629283db092a43bc066c63506aa0f84273937f07ea493203ac07500060a343198eb480eb419403a83b90006020c1948aff1b9901d60018021019a007c67d80210eee053409880031c6201d4066ccfb018b1ddc0a690ee8043000c146401f875a3aaa001c021003e06a4066834d0c7203140008d371f3e3eb4079850b000506a6010801f00024dd4131836b05e100de1b58036819b0004010801f019a020c1c48e5d1e7a16349fa40cd8042000472e838d1f4d03160008e5c80e3125431d81a88043116400fc00100e2007ca5b80011f3d007e0668071000210ec00f81cd06d60084019814d018a045c178c083050a39742c683c4806f09ac1e2402180e2000401b813f004100de038801f06d6000401b82f108d6372c0a98c0324cd11ae038801f00020bc4225c42d1cb90bc60008d36839b41940388001039a020c0b6801f087600dc08d8974803f020c06682f100e24d3c1e5863f08960e943bb8131029a43bc1b58001087639740a989b1003e11ac4bf87a501de4c3c707446b86d606140778e0488972b943a491ea85e301c40668777029a0dac000843b010605b40e689b108960bc427f897501de38a2225c9b50a7a094e1b5864a84430efc8eb420388063e7a0d4c525035107360a981571d190336000875d00e303341298071019a080c0e68635073e005437e836b01e6015421d906f12fe02f4990917d02c9080e066825304060334038863504410e7e0a6841484430dac83286fd04422892101c0cd00e21ddc0a686350dfa0dac1bf8a250406287428585da840703340e682b70c6a0dfc1b5863308760fbc2548a330406288c0a9844b1362137450d42b7a5f64e14a4d84d708f1094e31a837e84432b4469c41cd86d60734041816d0652015421d89b1231a094a102c6e30dc107360e682051a62055c27f81cd040a1a846754205819a01c421d80830eee18cc110814d03f6048c0b682050c5a0ca44db420589fe055c10241cd839a34d4110c0cd00e210ec3bb8633029a07ec1df8221071a3e920e6c071056e14641cf824f03990e7e6748d1f071b054c35442b78eee053489383e709f5000e1dc800283f707ec1f842219d1639ac2358e8e840b0fbc4da42039cb20eb472740cd84061a62063c0cd018e1d12101d06500e1061e127876080e3061c70194bd030e01c41cf820280e3080c0c38dff09fe055c0388cd701e64e1c3bf912306d60632038c63321de01c2101c793030f080c0778403040a061c21d822b056e046c4c142038406061c7ce42058082080e101818701de10ec11582b7023652e40778d2f040a145c1104205840a0ee43198f9a856f061c21d822b0c6643bc31a837f056e100c1b58a18856f3e6c7b98fa1075a0dcc28b91631439080e0c380ef05b2142c0a084030719061e101863301de061c21d811b056e12541c384ad1c863ce42618d1a895b0d7c08d826b0c3625ea22ed1950dde0e4215bc0ef010605b43564203856e061e0518083030e0e941018635269e0dfc0b6832906d626c21f0c525092a455c8f54203830e0e941f0835f040612541c380a70436071499742038c2e4e0a0c3c0ef0876020c22e877721de04c40c3835f0c6a18641bf836b23d6007c4bf418781060ca41019291030e145c31a8fa884073dd41018e4e88f3185c99f445d87c212541c381fe88a3093c36c43e181de1e8427f95590d810e7e24a852506be18d41c3837f06d6186c50e89ed0a2e37d2120c24f04810e361b586eb09590e2e72e84791e790d36000875c86371a9c5e842b7876a1e4c22886c084a703cc4ba42318aca094c95442218c6a3e820c3d23920ad000e0a981372486061c00186f10f5107ee31a854e80e338046ff846b1bed00de21d85e101de338a000c001010610ec01281fb0942)) (q (ReplayFast.packedGroup 6 0x2ac01786ed0eee15341958a1c81570a341da836b08521eb428980ab04ae41b41f540aba0da0fac107829c803709b400d40058d3241b4002401b8ee2413c055400581b21e3c00d874f0e8e0e8412b820f20e219943b580990552281c3c687850f7240a4002936f0ac618a4252401b8f1e0fac0f180d9003611347b99071041e0ebc01e862502be1da200dc1e320e2006c31140dd841e1b7200dc0d907a2006c10d86c127421f143c4817280371794131903f0c52043c81e807f259a480c32f93cd0036003c2e592bb0862152c2838a87033a03720f1c1e3079e41c432d83b30d8a085a0f1c21920e2078c312876926e2143a10cc219045a41c41ab4219a0e2085e02786490a5a078c34b850310c60e8c3c384f302a247ca102c0011fd24e1c769415780021b343d7852702ae0954135950a83ff13dc7b641d38a2a499c34b400388b2000c00081d31f2507f6a8f8d550422343a0efc0011ca5074e0ef94be82f701d4697416b88b2028a082c84501b103963078ee4818f33ec1d88eb480a30cf47cd401d83a6147a001c00320e21164001808301ca00740198a2b22da18cc0638eb719f63ac475a803b020a014428c8eab1d2a0ec41c641059d6e096caaf8e310c6a3a7c1e28eba818f028c00e80e5145618cc001916d018e14641f38f9b02d63c041b58204818f000c8b6863505de1bf41bf836b144a176c568817a803b0394041832903fa3acc718810505e2000c0198413029a14dc3198cc5098a3ad467d8247042a00ec5be8e9f0a761dec28c82690f32007406341fd810605b4194825283bf4194001418786d61bac370416b844e048c78093f9288e2d8c31a85da81cb000c02080e502830a3402080830f42055c1f3836b05b2104c0a686c102da1a8409a8a8d09e2034426240e5a2da157a028c52b077610ac1ce91bf003218742768279081605aa010c50506e62bba001c4590146000c01080e50f2618cc70082150076061c6f485eb06be52f2010c003000200843c7863303bd00860108003004e0394028951b0c66019c10c83e70c6a3e6c7b98fa1042a45ac3ba851304b607f2028c39b01c9008600080211d5e000c000842d1ca5008600180e500aa020c0ff863300a200849678027007603b410b81411c9e3dcc10a815323aa40ac02c414181da0ec4564926b0c6a1dcc72a8e5f224605043e542179f3611fc7bb402183fe18cc24a8387004210b475a8eab1d3e0ec410b40219cb2390c7278215076200820ffc03b051a157c24a83870d820cbc10d40e581ca07fc70080030076015410a81871bd2449c6ee82270483048c55640e583fe000c07281df80023e4401d8055042a061c7999127044e048c87c89c881cb0bac001802703fe03947d187a10076546c7ba821522d6061c3b787751e6e434c3d98513224e077c78140e585d603942a28003004e07fc02a824107e20e9419b9127044e048c18d94b0866f52c401d8215030e19640ac8e4284830bac00181ff00aa470c113812304820c6e02a8215155a11aa120c2911cb103960ff824305d6000c01d8215030e086c07282d9030e086c12d862b048214ea072c0e50c890bae00181ff004e00ec1758eb31f4603b410a80590eda40bc9178e5685d7000c0ff82eb0c6a0a4471880851cbd0bae013803b0f420a3412180ed270e1df486b821500b107fe0ff86330f2507fe00186330f420a443604051877620dc02891bf0b2e2acc215852b002a019c30e861709da16e486586690232122c34184908353096c914408581da055c9c3923728c9000e0428d35108602141da863319ae000c6948ceb051e33ec0a5930d01f711e468540858146000c04281ff000203eca5f800101f6211496740fb998a03ea042c1ff00020214a5f81770002020c0d486c7063502160ff8cc5079205dc9ba8a2b07e218d41bf909509e202147be919b1ee502161f38777026202147cc41ff81b20a34053804103fe157a120ca7507d507fe01f879300820cdc06786310486090410d85eb03fe0d7c1f583ad0f4248d41754241807e0dac1204337807e0dcc120821b0bd60d7c22d87a0863705b40bb82538c6a094a153c36b0dd60d02110c6fd06fe0f645124203813204cc69d41ff8bd644cc8b9848323c505260ab93fe8007000c0008149037634b469a8cd71a16546c3198cfb1a6618d42b2836f1a7106ee0cf90ee8293000c1da800125c61e3c020879304860fac94285652ab61e843608149054d069e0d385ba829304fc21e407587ce34d2001c00300ea34d466b85190c6a096c68d8d3919d604e41e240758292128496c819f00e9052600092d91f1a067c0624003876a036400181bb0cba0a340ff8040815f000469640038f1e000619b84a1044205240578003000210ec041907120da38141158203100e0c6a19bc337044205240578003000210ec7cf814b20e201c43924337800641c40578001066e34dc05780011c0a000c1108149015e0004041819f0ce21ccc1c58f08866f41b40a44221800202bc3ae4149815e00047d8814904410c6e142858d13e10526057800100061d748388e051f620c6c69b802701e200ec21d814b261a3c2410780590ede1ecc3648fad050e05247bd91d91f4d0c6e0578001000646ac110c3e71f3d02be22c80ae80173a0c7ae800b1ffd043608685d3066d041e90b8106815f02bc05141a589ea) (q (ReplayFast.packedGroup 6 0x33a2126c0870c7655820f1c0872ac2025c12687cd205e46e431d80ab06d6021c0248a2b2ac2025c137800302ee020c1bf829304c618bc0f1822704ae084457d429382ee0dfc1b58255850a27b2126c0ab06d6021c0248a2b0a56025cab0826f000605dc041942f08d20a6c10a863b06fe078c14281471a4d078e0438049145655843178d1903c6339a0ffd35b078e18fa0fec0ab09f2025e001808707ce025c31d8fb0812f000c72e80ab012e000c7da41f38c02067c27341e3812e02aa09bc5f302ee128437e837f06d6460a04bc13702a6025a024c173009202ac0a9813703e6078c043800127d607f40ff863b1e4107fe0558661009107f60ff83e7000207f46ab41ff809202ac0a983e703c6000413792890f02144c0ff84691e3907fe055804904de182c0418671050a07ba024c00100920f9c73f41fda3721e04289826f0156078c00083e71e3a083c1e04049809200040fe8cef0ce239220fec1fd04de14a405541fd83c6000471f404983c6000402491b90ef6413c33e8efe8093182c0008d2d0156078c0bb80870942000471f86810676012473141e38002394c1f380011f2607f405581e302a64a243bd8799223e0c3c0008abb1e6507f605581e302a64a243bd87990622447a0f1c003015600040418e8109763fdc0f1826506ce18bc18c82851eb60934135845283c7000400183e71ff9035632f849d033e0354273419f893a1b5c1a840fd8cc617c42dc40ab81fa0f9c055800105263e4a07ec0fd015600047c840fd87ce03f4055817281fb02ac00080fd1f26182c05580870002020c83688071e66162c00088611dfd03f607e85a5033d073e02481ba833f02ac04380011d5e3dc4836819f1dfe07f43868d2c81fb078c055c08704aa03f4a8d80ab039e07fc15883e71ef243ac3fa878323710ac60ff8003296d07fe0e785a5010e000c041906d100e089c04182850b1a1d9a0e7c0872a36000c041807520da201c69b8d291a360f7c68540ab810e03f41c68255039e02ac6b1863907ce3592055c087015618e469940ab87ce021c2a2838d000612840558d6b0c7a035c6b7870509ee0db43748c090e3e2f720e7c08701fa09541f381cf20da18e4a8f82ec839f073c8dc878110361dec043838d03fe449c7d5863d0cf23c94795870509ee280a0ffd04f04de021c2a2838d00061284041828513e607fc2e184a713f21bf431e8e8e83ff3d9c7b1863d03fd073e043951b071a000c15881cf041e0b24176c0870006020c31c8807044e0a142f489bc85931514250900d201618f406b900f056f13dc26842b1a0e241b47168fcd2016409c74941cf86b23ca207ec3e701f9014e13185e51016014ca89832e81fb0ac474a82b705d6095404380fd074a2a541648d0081fb03f412a82b7044e0bac33c82eb04de0adc12a8003010e020c6818d0104220bb41318257098e18ec68381cf0e0a2c22176c21119f20a14430824b16162bdc2d48603161d03f612a80fd19f50b261d283bb192a33f207eceb305d646e43bd904f056e00a42c282550006020c75b83a501fa031c7558053106d0ade2b982938c72021a07ec0fd1d2909561f3808726ea211400180831d6e098c2c6829282b3144417641478a220dcc5d0409783e64faa043c001012e051c1f3815904aa021c3f685272aba1b3212ac097028e0f9c0ac808300060a14129826f034e0fea0acc253000203640ac80870fda149c1b783ec82b31f7c15b906d237240943ff414787ce09540008147010e04743ed4147812e095408e87de812f1c0412981090ef6413c12a8033000213e404b86cd0fda051c2e193930a4d042613791b92512484c30480d90c1d025e129825509f2131c137800301061dec3cc904f073605641648097051a00cc0a3810920da4e4c902828521ba26b21cdc0331c62051c83693930cb60d1c34b4255873617cc12a83a120da094c00083e308be13e40438f028743094c137839b0be6095400180830382095c14684f906d60e8408a82a904c60a144f6851d13d10e86000875f010e1de21cdc25504a600041f385730fb613e404387de86731f0411a40878082021c10d838d09420a7c08e814e84c309842cc4087871a094c043928506721dec3e7904b285e0cd219cc339051a413c93f87811092505c1388083000608b414285c306d627b41bf83938c6e1bd2043c3b504a609c401d808720da1dec8278654871b0e3442290710006297c1e3956114be020c836863b100e2e04142858d0ece1ce469b438da0e209563c9862304aa009c3bd87990e021b0404c910d061e0e341f58abb03890e36827803b04a619f410d82630bca4af4122438b877646fa1b7c569237101460288f7286833ad41b98fae867b0004001875882e7000c0b9433784de542a197d12907250cae31d8d388637000c69b42a58a0a0a92175c0031d7105260a49237245509e631c8e6884c31824942862684ab46e4129c0030eb908668df883723fa0d7a10bc0031f3d078e0008f92831f40141e38fee82e700047ca40ab800635b200dc0d90e9d0036533833314dd00163ca82d90f1e0014380828d0a160dac055800d005a1bb43bb832b0a9a08ac1308bd8801b0a340558173028600341b5850b031e1e9c1da87930eba086c23180270806006a0b9c17d04c6053c2d182f482bf1e8410d93fb0d8102ae146836b0a16) (ReplayFast.packedGroup 6 0x74c0f18845261a449c69f813119e21b4492c41e3807e04b475841d3aa364b6467f41a78fee006a0c5c159000600fc7918e99108a546c6888f1107620eda0acc003007e000404180251fdd054e12e92ac825b03d408ac03f042d029608a801b04a6029414641158036188c6bf811185220142084c03f0106009419e40f58036029613783988113026434a40518112000c05280f51bb2470c0288de681eb029407a80890212470c6e64109803627ec6ee40f5811203d40bb91ab2386014466a40f59b9a02961b5803f1bfa03d48e180a481eb006c0018ddd1c0a096413784ef00a1029600d80031c0a373412d80a4811300fc6fe40518006381400d89fb19ae46ac6e6404984de022200dc0490382006c05186390222000c028817701060a1431d836b06fe17044f640e58c062bd2038d3ed0bfe4662028c071009201442bc8071045a006c04180490382014430580e5014618e4142822701ea34ca038c0a30036020c02481c100a218e4088860b01ca0a1411381c101ea346a028c0e500a2028c00d8049038201c4084800320ca18e40888ea71a4a37cc0438e4d05223d92088c2630bca40fc40582451006478a084c00300e2028c00d80490382000404181091eb501c602880a300360004088906500063b640a580711d02091c7fb411180a2006c00180e5014601240e0906526aa18e40888087025a04541238e28825b089c041822d050a33d41358766822b04e404c858f1a8a0d246b341119a0a37642c78e3081cb0144051801b00920704000808308b219c48d59065050a039476c8ea71bb20f2413582a902210396028801b235603149ba8249014619c402481c1007e020c1a98a2b0c723aac74f91b520a61e0413881f501ca4cb2028c0a30036012401f812d00a2054c9ba86711456211496c82491d463b7408a8ec1236a0f7c8278edf108218f40ac405182ee000c051801b007e020c31d80510ce20dfc142836b045e27b2028c0a3003618e431d800300a201240e0803f1abe3584a23826f06e60a6c3e68cf1205e1d420a9c051007e34ba096c0510146012401f80010106354c9ba8671000609247aa8fef0cfa00943e1836b0f9a541a028c003025a01443448048825b00fc7cf405180aa028c00d8049038200fc04180510212000c7af8639050a09ac1138766822b00fc0018ee0821311644034051810600fc01280550146006c0248a9523721dec827867d02123a8ca8d863900a1042602480830c16028c00d81c1100d029613784ee80370124020801b006f00fc16c401b822a0a7c01b8003014a006c252906504ae00ec014820f03661dac15481c924ea1ec2052c03720ca46ac08a8257014a27dc2c18514814b00fc04181c106a61bcc09692a1080204243bd80a482131dc4827867d09d21a5c0158756814b46e408487aa806f00dc00187e909aa15e40d98ac50aa618dc3674037800600dc052866503662b142bc83930c2504560e9814d0296000c0008115014a00dc33287ed0d6a15b40c5833b0c1e01541304037806e02960418003050a129405281ef0d2d04560e9814d0296000c041826302a61dac137825706d604520a9c1c1029a078ca6b826303a6052c001800101060aa40a986650fda1fc412b836b03fa2e9c0d387090b31054e15481c1029a078c13181d30296020c0a981fd84ae0dac5748ae516f1078e90191f10811074e0a6814b0262000c00080830fd2312c3b287e70d9a38c401582a904de095c04c93110f761254384833520961dec3b88127174e1004955859a8317074c3bd8771209e0d1c0c541d383a609c41a3904d0f8e18243fd879d0405062e28a837d0d2d00de0418003050a00da024c2330091056636d8ee2828f00fc04180ab80c60092029c3bb0431012602983eb00923c1a043c4950a56297c0a592b70722119c23e86470315012601f80490a56021c0338f01092a052c87f9136809300fc0008f1b07b60122043c03f1e0228ac001808322da0e2414280871d3a345c6f3842d1c81021e041808719ee339c13781ee810f3a546ee842d1c71014e1f58f07007e3c040018f0900a6021c001804920ca4d5431c8f051a16025e37d946b1df5021e8d58e9480a73c0c0298ddd0066053471c9393048e3bca029c38f2aa1012601f800101063c6c1a98f1e807f558404386392ac2021c31d803f012e02ac13781fd0092402428883731cf63a22024c097046e014a01fc0970156014c825877d0fde1e04424803f04de01240018177010e020c2958a2b049a0564875858b072e1854210870309da0bdc865909b028e34e20acc24d012e09bc05581771f5e0d0472c85111cf5014eab080870c76021c02482551456078c02982931a85014e0f19561012e09bc055808723721e0442480531f9614441b98e7b04f1014e043804904aa078cab0809704de02ac001808307760e2c1c1858900a64fc47b581591c9509560f19561012e02ac0fe80490006021c0418fc525b20eec6b183832372014c3c083a71ec1078eab080870c76078c04b826f015607f412a91b9042a1e04289829b06e63ea212ac1e32ac2025c13780ab03fa012400180870106095496c83bb0706014c68f857920da344a12ac1771a823f24338837306fe0952149c087009228acab0809704de02ac001808307760e2c1c188370b12014c01c90490f0221249f88d2702b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4c3cb86c080a300046c24049800236a2023c0011b4900fe0008da0807700046d6401b82c611b42998a5f27a21654a9682830ace11c4297401187de2fc2001cd2f0022000c0058043003600c42f9860b2296524401d8a8928420a0c03582e1059a0d7401f80b300f500fe021949122960b84166835d008e197c33183fd09b500ee893801b8be6506c00d800b005a010c1c282d922960f2c9ba9491047617742bb806f0c7a42548cf864d2412059200dcf9b003617cc0918ad713bd006e0008da7005a0b6402183850be6182c884914b1e0209cc11c8565042240ec205802307920efc2558c8b1ee6463c0718f8d28c627242c5830706120ad2008cd2f0006006c7ce82d90ce2002c021860b22962a24a4894210506081c9c28011007627847cd858b0b5900ee301860b2296010ca488283040e4e141668a890c763e6c2d6858b1396293c2da85b714a628c41e490d48023452c10082d505c2010ca48910900621684011803b08ae16841fe8011013e0c9c810946c807700c40f381970bf202d401bc56f06a1006e20782d8801700046d3400386e234ba000c01b04b6020c01f8051007600dc000805b078e002c6ad8a5f19fe18f46b083730a56000c6af826f2a0e012498987cd02a234fc4099022810700ec01f80031f3e46e43c0851304de000401b805b078e00ec005801b0be600fc7cc8a5f0109016e028803b007e34bc01d8003007e3e7c0d3803f00763e6a01bc03b006d014601f803b05b20004082803b0016000c01f8a2b25b24dd48008edd1f820924137823726263ffc1b9863d200500ee02d80830c46020c02d80510076000400d83b5051a4a1426680a68107016c028803b0002006c00180831456021c60a8cfb05321334694405b80a209bc00d803b0002000c2f9805523721fdc3c0851322ee016c04381ab011318f475a405b8036014413791b90f02144c8bb828d00a2016c00d4051807600048b6800304a628ac0438e051d72112c69b403b8002002c001805100761d4c6b3810525b23b9c8328fc71d1a0a3c714403b80760144000800b003634c408292d91d6613347ba405180161e84044826f0036002c8dc87810a2606a48bb87f713f6022c838814b23860144793408b80163b9431e8ee88113002c0018fa68077002c3d0402183e60d42000c03f00023e34000878f010600fc0b9802506a6051c01083cb278a077c075820a804305cc041803f004a09bc00d80af29b646e2005c003000200ec7ca800b00424b0c12490710106183c01d803f066e0092010c03b001641c401084c70036000c01f80011fde3b4c25f82048077000c01f803b1f3e00848dc87810a26006c137803b001641c42f9803f010b16c4758403b8016021483880210142131c00d8003007e0004041814d2586104c29b860f04921b7c0b684c50ef61b8c869803b04de27ec937898b0bee1554044828515da101433d856b10090226005808520e2008436f877b21a6104c0a68537098a1b8c00d92c3049200ec2fb856324de16244fd803302e202040de815918be0c0201dc00b010a41c401086df0efa435c29b8413029a00ec00180891e12083ca8a802900b20e94075948f01910226005814d0102000c72e82471e7902160059065006d008600584c7003600fc00080830042021419e87d702120d4c0a681770102055a042c00b004200cc263801b000600fc0009071010a1ddc07c814d1f763fbc2668ed2810b02bc010c00b007e00840fb800b098e006c2f9810502810086044800b20e2183c04184c702da02140a6853708261ddc262863d01a233ec0108d38810b002c042826f20e2183c01f8d2f26ea4e54124820d2549022600590710c1e00fc04280891f3634bc96c82371ee50226005808520e20534961877704920cdc67d4085800600fc7cf808b1a6d014600d89fb007e020c0bb91c3004a4d5404b863d261a3c12005c0a500161ddc098805101ea2114042863d011206ec5bf879d0efe000c07d82eb051e3dea07dd55104de04b2044c1bb0006396472e82371c9d002e052800b010a022407d8af5238618f41248ceb0006547c42b8e5c81f702247188ceb0036000c2f993870f02144c72e826f0e21022602880a50016021408880fb022a09bc0448cfa822b044418d40fb803617cc8e1814b0c7a03ea07ac0a5001602140b9863d028d021608a801b0be6021407a81ab0eee096c098814882b33c2c1f48e948293045430780a500a2006c2f9826f066e06ac0dd812d9c6249647554085822a02940018083010a1ddc0dd81311d721ccc0a48fb4810b045402880031d7234dc0428fb4822b002c0528003000204547ca81590036000c2f9863e822b006c08a800b238627ec38a4115814a002c8d5811502ee04b46998159878e40da096c003007e000404180251ab1045600d80030be604b2005c01b000617cc0058115025b169431f4115822a000c01f8f9f0016014401f826f0bbe1c1498a8e86822b0294096815903c621142a2803f17523572005c12d014a131c08a81d3031600fc001863d224e41ac36882490015074e001803f0c7a40120c5c159007e062c31e801b13f63c120c5c18b108a18f46ae418b8c7a3b7a08ac12d02b20294028803f03a6062c08a86791d6200fc4228d2e83a70144001803f03a6449c74286d12629074e052812d02b20144001803f034e) (ReplayFast.packedGroup 6 0x38e019941880c71c6c0b4806281b30eec8e240c987ce00ea029c053007502d6838808a8167554c81b40afa3864682056c08b015741c4002408ba0da0d5c83682630ce218a41da808b07d6083c12b89ba81430b341d4408da84202340bf409786c205d2045c5cf044d0216339809081034b2c390806386c2024a014c04f0051016e1d4804b02de0a0c0494059a4c643aa014d4590745001e0038459029100965a08727167d001e0039375028e021c305906d100e001c9ba906d0052169411382150c160a142c681ab004a06a2014c0870c7203d2012c24b15ed001e043805920e205dc132826300b6009431c88452a3602040d5867d0f8a1ed403180fb02b200a410782a9000d02060d381971e0a15fc05a405b80b205dc131826500b6021c31d805904c641c40d5867d0f8e05c40ab87e10289016e0d3805b0d8a074a031c3df007d0166028805900aa018c00180870c16073c13182650c7218ec302837f06d602043748084810302040884085850a16345d24081819203e41ef811480c7021c31c808700b2419430581cf04ca098c03183c904f618ec1bf808101b2050407183df02390206305828501160dac4f6826d034e0aa40964063894202aa02cc2650352021c02c8211041e18e407d405980b2098c35c40598c16098c1428265137a2a644f6836b00a1014e043804587ce0026005804500a60f1c004814d029601640ef805102e20dac335935b0091014e004814d02960164022860b01ea077c028817106d649cc335803f00a60122004c009261a06a2022c085028e00940058063008a00240d44045808a079ca16912702110116079863d06d605dc04285f306fe219c0a6839f0102077c04b8048801301140044059810a051a022c085028e16940e08085044e084c2d281c10be60902004c009001614dc5d480f48013021401280450016051c02381c3041e096401480850c7a03cc0bb81e30356055c28b8373053a1f443e990d72246457c02c8455031a0e940048039073a0ca408b845c801300240a34097a7f606aa045c36b13fd02160438085079201541f393bb0005021602a8079010e1ddc30581cf09420534012806307964d3c023803f009205c493481de80f30f9c001405b81b241c40c54045815605ca004c3af007d001e12887d8800b001c1f580a5000e0fac004875d051a001412f821b285a1b02002c28d000e0fac1b58035000a100454b92c300f24dd43c98131096e12cc360805b076a03b4013922d06be061c3c491510bde06dc3d481eb030a05e40a890e88013001c1f58097001200ae05982d88013002410d828d008a0dac0028401005602148328792810b1b041da870b014203b402d92b501150116146836b0e16011400280cf06fe1b9c20f8a24805704d43604009800e0fac8878086800f001c3c9800920ca0b62004c00700120214380400984ae0a340a1821b038a06cc0048041089e0a9a004c21b0d820a3402281f2800f0a340028401001203ac077878f010e100400383b500860aa4015802d00da0f3412180ad0f1a049c36040ad8f72414c36480ae8013001c1da82a9027e02b43c487a9001102be38580410eba19c44004009810e010c1b5936d0309001e154813f0056095c10780ed000e02b40e4878b00121dcc02c4005851a00140aa80af0f25001e07687b70f721e2c3ba94ab000e072a057c0af076a03b43d0836b06961b020aac28d000a07d43d086c1015e0ed4019825b06d60f9c16c814d2586055414e820f042a0fac121825f0436057c9ee875d0a0a18c40674155826a05543e787d30f32448c094913f288507d6146800501421c2c020875d010a057a002c005051a1b0409a80af076a061c0fa80410e02096c16c814d0f2607dc89383ea83ef0dac107837d053a144c3c641f58712053c0508084830f0a34360821b030e07cea16875c830f0a341b5870b0abe1c2c0e2821b0d820a340a682ef0f2603b4045815122220a82045cbb30f4e0612002c28d0d820dac0f9870b0116086c0c383e70009061e1bf82ef2851022e3858045051a0dac043808b221e0b64110863107d6061c12141f3851a0dac05783b50eba50b410d808107d6083c12b829d0f9e1dc41be8793082e1c043218005a8660b62000c001000907be00087d483cf00046be415b8002056a0f1c0011855077e0008d7a83a700046bc41ab800236620d4c0011b25069e0008d90832f0004666418b800235c20b9c0011b7505c60008d7482b300046bb4157800236c20a4c0011b5d051e0008cce828300046c1412d800235ca08ec0011b0d04560008db4822300046cf41098002367207dc00119a103e60008dbe81eb00046d540e38002363206cc0011b0103260008d96816b00046ca40af816a02bc016808701b2010c14683eb0eba0dc4064877720ca04c43c986c1055202641b585ab043619c417487a124ee1e6c320878926e603aca5540c9810e02d43ae80d9051a157c02086ed0ce2057a05ac0af010e0114a01941a8167011438040af810e41b402080d9051a00b404b875d04b60dac052877720ca04c49ba825f0436057c0e2871904da530c19c40a5a0da1a6204bc08720da0104a01821b049e452c134910902a20364146809705b2419436087f9038a0bcc3c94097a0da1c02045c5eb06bd021e0008794810b04743c94083802e0ab202dc3b50f42)) (q (ReplayFast.packedGroup 6 0x12341ba92b9087103161ba84b50df2047c1a840b5a7ca156c052d54106a102860788eae810f0c4411a87c70f3a04ac09c931c80a70b3c924405190c6001a024c973130e06044bf4047860e0c24246404594f629fc2208a7880231c141d784230022301200ac0452ac20052022c007008e000431d802b0092053c1bf82ef00f605940078050802b0054022805326b63e32029c3c71f1900560038047008a000402980152a3201d408d8ed31c363fb409190f90729014e003804500a60e949ad8cb119663eec7f586cb076201d2023c0472619014e04380751ee6014c7cd4087808a28ac7c64053800e014c7cf91790c6a000401e8f9d1d6237f47d08f3525820dcc10a824f22b1014e00080031d6249cc6fe405188b2028415940498002053c302807e808b01140008680808b0114000807501e60a2a022c047008a0004aaf40478002053a022c001087648c201fc1670869006e0038167269e149424a83bd0c7a008400d84348077197c07e400b86be149406a80a50be203f409a83e1249a1c4c1f94009877e01d2003c03f07ce002c83280070012002a003c007019100260b88009010e014400391ab0296470c01d80750352011410781490c6607bc0918227154604e40ef4009801200fe003803a801300fc07a8087094218cc0048148807f021c0228149007e011c6628074808f014c0248171010e077c93b90290f4a04cc0bb8329008e141431a8156808f40d40b8403f82e2014c0248177008e13fc077803f00ea046c09f8027009205dc0ef816d0652026493b8a5d14c61e6c81484b90f121e9453280a90666062201fc177010e1ddc06281df0262205401f405380a6001c24a808706a204b429283870286179c03a81e3007605c40d5824f01da18d4319861902ae03d48f584e706e608540a880b5053a04c40f8412d898e04b20a1c1bb1456033629284950199050609185f908920d4209ac6630ca2106a096c05100020122029c149000e014a093d49106ba024208fc64f294104761de945a822f149431e80a4822b1a3c161411386ea4152069d3b507ca00a2015c17d04c640fc17a4015877e5402000c001000e000401d83e7002a034c29a802b000212540a584c1000e470c57a835100ce1cf413385ed016a139a069c00100160004003814b082a0052052c4950042035407e80a4816b125487f919507ea49ea052c43507c20b6c38d402b8002002a00dd37f05f10056043800180564aec0078001002a01f423681ff04c6006a015c001002a02d4321400180ce058c00a80a50056445c000402b822a058c29a9455085600ac369934a80570454215843b014a00ac29a8723241e058c0bb84c701a6044c2a3822707a60f5c5a58ae3168a2d0c28f8821103e21543d18bf9057a0b040ad411382c614d4a2a8115022611c49a54113814a044c24a86370d31044e06985350926058ca2a82750225034e08a842b0876029401581630a6a1c8c9078177098e11bc35d84730a8e089c1eb8ae314d22d145a180d30a3e208440f87910f4612240ad8b1d057a422c15c411582c614d4a2a934b002a02940b18535258e0004276871328aa044e95f804d257502960b1853528aa19240b393d1269602945c28361022613b2052c53502c651542ca934b257e0292088cb2f164e0c7459f40a58a6a1924907811e8057058c29a945500560294324816700ce4d2c08982750221044e24d83f108e210d2088d3d102c6165400a9127050502969d680a480574aec29a816309da1c4c026800f002a01f49e8825f050500560cc802b0332483c0b186350a6611b41f893d108b2515403386212a5a18cc237951d08321bf400a80a307ce176c7d08f9b042a4642087c67f0ded042625184c9058a207c28d40fb80aa03ec07680f31c4503ee0e68eda81f3180c9cc40e7a24e00d482d8674804b009439a872f16d902ce0278863266a524407382c680f3137c25e407580f2051c0598cfb00ea34dc22c9179015d02ce03a8d37076a02cc1f786351a720054698850506e605dc1bf8a1c81670ed403c903719f602cc3cf80151a62419427240b3876a01d469b86351a7200546988079206e33ec282837f06da05ac12d86e70c6634cc41d881b0bee1cec2d986a701f22f4a03ccd2f00ea34dc1f3816a802b01e40bd83b500ea34dc31a8d3906da051c1af81990a4a125400a91790c320dfc27583171a364604675407980ea116469b4075876a02cc001807519d601e469a8367021e346c13682d7065501e6059807880eb02cc0018075076a41b468582571a6202cc001860b0c7218ec69982271a7217ec10886e909ee1c145848b6d16562d72059cceb076a051c8328cd701f634c40598cfb02664d3c24a852501320dac0848d0b20da449c69a8d1b04b609b418887c9067205443719153249904260a383b501f634c40598cfb06d633ac8328cd702664d3c0b384950a4a182c0e0825705522e042d58d1b071234d49cc81091a6618f483a83bd02260082084c1c10aca084459d851d164503ee1da906519ae33ac04c813901f6346c8938d0b021233ec15292471a721e7c31d863d0f7234d43648d3282130ed40a380fb1a36449c6858ceb20ca335c09c8099220a2bd488b814b001e098c0a88479012204a431e82690f3e079469c40fb99d6419466b822d27f64dc467d8d0b20da02ba07cc5371a59) (ReplayFast.packedGroup 6 0x6fe0218090808f010c0178047012106e6021802f011e0244036c06f05fe01b20dac00901dd015602a83d48233015408c412180aa048208dc0550235069602a8228833f0154111407580aa089a036c06d00e901be037807480d701ac03a407380e601d2085c10b00e9065e10e8074831f087c03a4181879201d20b8c3cb00e904160828074805b00b403a402f805e01d2018c03100e9010e021807482b341d400d40cd88b20332083c5d1020d055e00081a4821b043454d4115a3e204520aac21102ad052622c85ae80c7018c2fd414783ba08fa08ec633023901b6021806c80df010c037406b808601aa097c623000904960da80aa822302ac3c94109809e0e8a07ec23d04cd03a602783a309ea4cfa06fc1cf038a4cfa04ec5590af9020604085ef0be9005e00b809d02fd018e0cf8062818f213c9a38b532182459419f80ca814b0f1c9be40718ac201c2041c35107ba17940e940478472008a006c083038641ac31a837f00aa41b401a9127001a419402382ef014a0c7c0638ebb004a085415140c786d60c345138a0903be289439382150ab90296041906b0c6a0dfc02a906d006a449c0069065008e0bbc18f800d20ca020c29580a507de41ac986863506fe05d402a906d006a449c02382ef030205941bf80552112078405e899302d23bb40638a34810741b431f805520d641b401a9127001a419402382ef0876150c1f88083233a078406f82150b21037e1518e912ac2063ca168f5c8107150c1f8803500aa41ac8369127001a419402382ef261a019c04d8083018611ec0a3814903c5026e025809103a6066491182e1059a051c05b84068107150c1f883a5224e012c02a906b20da00d40069065008e0bbc0c0930d00ce10ec00b804d055a08a40f38147017a037c17281490d4a1d0c2378083069a0d54151821502b1020e391836b061a28945138a190212286a023c3750b0e1bf430386ff0c6a1a2c0a3813f0452020c0e9400d806a0604986912720da01540f2853705de003404d8375096a2c6c068804706a207cc074863f0e961cf40ad84c706d603de5138a1d1412286450f8a21024a288a074c35103e60dd417786350386185c37c836b0cfe0c845048a1f1442288c2d3855c8137003489381e505de14dc835809b0c6a070c1bf80c986d605941868a090b8e507407e91870ab9026e0f293bb224e0bbc01a8537094241ac8368067087618fc0258723013606e4263835f092a498487f803b02e2119c04f84e70dae1d242f8855928ce01340cb82e702ca507418682af0a36208442a86b116be294204dd12705de171c0f8400d83ca4eec1d2912705de00d40c080550a6e1284986813120da10ec71880c901d207d424c8497096604bc31f804b010a06e404087230872006402686a50b8e438c0f78487037e07b4290856310421e4475a82150b7e044441a81550f320da4006832321e6026c07b412f8c6a070c1bf8ebb03b6171c0b24025804a04ba0fac5372776019c1a884bd0822103423d81b90c6a070c8a3837f03b631620dcc63f010a0524026800681d314dc033835f092a498487f8411081a3ad47558e9f228e15fc75c40c983ca38c49dd83a50a6e00d40c08055261a04c4893906d096a011c75a8eab01463a7c2bf8eb9038605cc273815108422ecc217404786ea4c348368b1b096a14dc01a8181224e011c2e38bf710220b3c02981730191011e836930d096a0d440f98375163614dc89380470be205d40b9861b00a6024411491ce808f00d40c08663037203a40f6813f008e08a20f9c5590d0d07c60b281ef83820c141bc40d5946e2f5406a41eb8c360d420f3d127006a07041bf8b130c6a051a0f2c14f2619078e8cf816483bf05dc1b585e280b712541a1400780b6001a059c0b3000d02360468006810b021400340818102001a014c029000d018e0318006823b047400341d38752001a0e7cb31000d036606c800681a7034c00340e781ce001a0e6c66f000d072ea2c800683931aac00341c58a1a001a0e1c34f000d05fe0bf80068207040c00341c1868a001a0ddc59f000d06de21b8006836b54dc00341aba2f2001a0d4d51d000d069e8e2800683335244003416782ce001a0cbd251000d063692b80068317328c0034189a7c2001a0c3d1e5000d06169f480068303416c003417da22a001a0bdd2dd000d05e69af800682eb46a40034173a272001a0b8d153000d05b68768006809b0134003416b84ee001a021c043000d024e0498006811f023c00340918122001a0aec15d000d05860b08006809f013c003416986d6058e4bf8a1700ae270a0afc21502bd0076264801c82bf4b44875403f800e00fc337415b8412001a0acc5bd21d5055e2b282591601055659b8b3502122d020a6c32d1f2208545c78b050b4e2c0a0a4c007068a50143ad83630125049e0938006828f001c0f691cf036a0ea20a2c007028a524434891ce8097001c16f804b0751051600382e5009a165483c83f706b9050e3068316827f001c02682aa8267001c13f8097012504b64c68987088e2612095c0f301e2375a052c5e7014903f607e87310e561cdc5f240fd81fa1cbc39a8c0c81fb2f843938be2803f007c75740c7818e3aaa07ace551f32195c7b940ef800e4cd48e292dd10c613d428040218a4a125401040ed87ce3e8206ac2970e5a2f5a064c351097a))) (q (q (ReplayFast.packedGroup 6 0xb4047807d02ba08e411e803700450136021808f033206fc016802b03c601ea003d127000d010627a81b6807705ac0b08092806b449c836800a804f07041bb8186803704fc0d2400b83a2001c0058005003600d4882855e80371b0410d80ab07d6006c053817b00a209a40a88086803706cc08880050d8202640978027007a1d8c1f387c505b2502c8828269001e0242005c041000f001c3198007001601dc025801b001e00cc01a8091033207149118119007601340318381011a41d41e38ebb1d2a083c0b189d10e521cb44e789cd06ea043a046c04b023202341078e94811b27444bb89c301f61cb439489cd2082273a026c63d000d00ee003863d000e002c00d8033006a003c0488199244601dc02581c502320e041b589c312fe058c10783c70a45006e0518007001600ec00d8077009601ec03e83e70c7a018c08e826706fe0dac026809f011a026c08b8f54813f002c0ef8f348137289c0468f570e0a3d6a046c0f30a2e25fc50e812106162cf4058404d800e00ec31e8f3e807701dc003800b0076006c04695610099023683290750c7a046c1bf836b12fe27b413685e0809b001c00d803b00ee0bbc31e837f06d628244f6826d06223a1200dc0a1000e047403b8eab0076024c03b804b000e047483a801b02de0b4c16e805300fa01ec133863d02660dfc0e690650016046c06280910032007c02681070135013603b803b0126001c83a801b00a618f4099807b06fe4194005811b018a0fc44c084f1095e03ec1a880d5023e1b0a01dc07d00f6012c003800b023a01dc0e2803b009a50242b3828306c202341f8863d09e22cf404f80af20ca41d4257811906a2047c3618eab003e035407d8e3514ed02be04f80a180ee0bc204fc07d00f602341f88b3d000e00ec026856728120714025800b00ee027c08c80bd02c9027e003808d001601ec01d804d0ace0fc403e8b3d281205a40708164811b00ec026828306c20b4c16e85670032071403e807b0096001c0058077078e048404690650c7a006c0628267020e027c1b580b101f625fa04fc3c7023a073403d863d0096002c090809b878e0fbc2e285cd0bb2076c0a2869b1db502360258077000e002c0e283c7024200ec026828306c2159c05183ef0c7a175406b81db1d76078409b80f31fe100ee0e2807b00fa012c0038077011e074c1c28b11011a508c170803b024e027c071809b016e15c40898164803f0ebc757400b808606fc0168171033218cc911806e800f01dc0039065003e010c0df802d011e066403d807d01b605fc23a80af06be067c063861b0015007e0038077015e4c340ef80a1018e033402a83f109e214f425c84af218618fc0998ebb02e6014c86a80d5003e0f0c7c840c7806a419406340a180ee001c83280af03be4c3401a80a1018f036406940a1a0ca046c066805507e214f425790c30c7e0dac0b9817502c6014c0d2404581423732006c0752a3e1abc4bb4007815e003403b80a3006a4c340768007008a005431a80df00aa0fc40e184f1018e1bf41bf80e7026e02c47d040e780aa3aec06a801f1d6901160fd80d900a9001e076800d00ee03d40738055039a0fc431f8755000e011408d805502162604579812b87623dc2085c6af0bc23aac2bf8e9e808b08ac08d80551f2204ac5798044800f03b400680f501ce015431f83f10eaa056c025906b006a01dc00b817f009a001c1658121034a042c5498f91054603cc579898082174a3c5f580ca81eb03b401a8147261a003400a8667030a0154047809b0396075a076d30d006a01dc02181bf011e0664076808d03a6488c0cb801481db003403b863502ea41ac01a8043011e036c0df8147261a0dfc37e817f029e042c0c690d501da136404140ed8d3e076c64f400d80ee019c057800d00860604018808f03324d6c171816e815f0744133807d03ba00b203bc0a320e203d4052807701da5064007809104d202bc1f38f011bfa11447cd40ed80ee03d49be83a5014a546c83880a3261a470c09883e71caa37f47b98f9b062212c4a1a8f9f0f3e18d43f183ab01d901de0518077238652ea03bc0af283203d408280a500ea547c091907101463cd46f48ef31c863ce409d81550aca01dc55140f5814602bca5d80af0002028c0e881ed03de4c34098818f07ce03d20ecc54907e218f402a40f581ea3e320c7d30d006a010c0df818f011e06640ec81e283df028c05781ed20e200040f7802d283107be0f78efb1bba3bfc78181831e0107be1f38f8d1f3239546fe8f73252e026401e868c83db41c408e817b00a206d4134815103ca079ca0587c50f6a08c47008f9b1f220c0c72c41e79bba38e477f83031e01079600080d901cd078e911819100d5076631a817520d64c3401a9071008606fc047815d032201ac0ec856f010507861b5897e83bf41d400641ddaa3e01d44dd41d7800200343338055021213848ef8350832f080405d806a8217042c0cb806a83a3092483581d104b2093c77941d1849241ac79d824b1e0d00c602181bf030200c4036808e833f06041f840e185f6075c0cf40db859e038406d840b00d607440fc408386a2020c30d863e839f09b41078aa881b305ec028861f0c36036407440ff86f20c5407f41598086023c0df91e306b60c4a066d34f019a015431c8158838b0b341658282831f00c40c7817100dd) (ReplayFast.packedGroup 6 0x1c8c0e0801306f60c14028800f0d0a0f1c1678049162e0414008848d083a0ffc3a040118e46070484b843907f2194c32f83ff0502547c1a891cf0bfa0272001c00500261c8c00f800100060704008822b0052064c0ce81a106f606dc02483050d363e3c15b8f8c80530044001801f002600140e080010e464c340be807b06f62c5c09981510336003c0168305009202440f3820f00ae2b448c84011a0e2007a001c029003e000439181330162007c014802f000a1a0c32786530e461a74000800d0266019c00d803f008e06a486a859d0c72069c05181cd00a61b947c68f991ee63e7c008800280a7069c33b8a43147a28d421f8f70808f0c2c35b807301de027c51a8a370e52285a01fc005000217540c290d501220b3424f8082805f1c8c014801f00261b0c35f82cd0e46485c00686330baa0fc4017809301220654007807a805f51bc0b24029800a1c8c84a8012803f00140098723009e4254002800d00aa0054391802900a600cc0b3802f01620234058800d0e460fbc00d801f06e6058a017c00d0e46010c0df802f011e136401f804680af0b2c166826308b20a0a00fc00d07de02cc00f87232182003400d8a3500ae18e43738eb680af1c8c90b9347146e3064394951f1665014e391805280ab0014391854f0266014e0208049800a425201fc1db09b207aa017c02f00ce1a7401f81710371011e0218199037e0fbc1a8806f047a488a011c043005e011c011820103a501060208a27144a1c9c50e40418082296c39a8a4c80831ca43978a4a80630654047401b827e019c34e85d722ca0c2400d80310449004e006804913ce004c4eb87290e5e1cb44f289dd13c6428c3a683ef0081004e009804f8e460dfa024c723008b00a4099404192f226ec4ec805700e500a60318717084a1884271809280271c8c00080130266279a009c005001a0004381802913ba01040098f990c661c147cf4029801a00042a283ef13b200a44f1872d13ae068c0cd8979036e26ac23089db099e3e3a014c00d0a8a0fbc4ec80010e46485c8b290c113aa07a44dd89df038e54e478186330e0a3c22009c703001a0004278850909ee01040528f8e801b02ac0458699000b00a40028723001a004c02290750c7d011601480050e46004c321404193ba279c395872f0e4e278c4eb855713c900a6009803c803b072464d8c8f0fca317a002d065001a010429c801d002600a400281110d82002c0a581d500ee265c1f54029801a18f403380290026002c00381ab26a6547c091807502b627240de953d02960c044ca8c39027230fa020c00d0026033c83a863f007b06ac005401d805205dc0069065003a010400293bb20ea077c1d286fb04b6547c01e84650ee900f602e8061007a04f2020c00d26aa001200ec01301450036020801d0052419408d804500b6004c0278041005200748328007023618f40064041802600740278eb71d5e00a4020813120ca001c0228dcd0df63a547188099041e0aa4054878d0f161ee43b9815300be54f475583bd01660fc2022c6af0089010600e80290082419408d40418082012483286af005101260208029003a4194022404180fe013c00e802900260124020837500a625f4a95868b12ee1be410a808880a701044b9801d066203444bf40418092013c00e8029131e0e44032853d0c7a18d41f88987098213140c280550932010404781092596014c4c285c9132213240968ed480cb0074099899100ca0dfc4bf4065803a1ca475d4049803a016c027801d0a7a18f41f88049030a03440e0808f161a01a40b7405b86fe0782027c005003b004c00e81d50015007601480010026002c8328af5029644140d5800f02fa02440a88269047a0d44020801d1e06377477f8e391e1204e404c81290f3e1e6c42487ef0c224a5c2c481091df5007601480010026002c83286fb009e2bd4882800f012208f41a880410476052c29f80770356020481b8177041e01940ec80550bb2175400e805b055237fc7028df70022381a032c02902ee083c00080130016419437d804f15ea44140078091047a0d44020823b029605f40ae853f00ee00ec0d58081037640dc0338189050e03a417280750c7e4f941bb8651026a06bc2c08b4f003a016e1548dfa809f1e841f5878f02221b04078813905520264054878520521fac094929702a201440534029810e00a201fcb5322ca01aa014c013001600b403e8043037e023c11e823906be0096205817e804300bc035401388b202b431d86390056004c0128043009a06d40478085007e0082012c013015a00ac17786390c7641b403a951f004a0dfc0148055013e06c45968b3306da38d2014c013005641948368459009e06240bd80510052072c0cc8085038a13d407483670566137c2fe80fe804b004c056802b0c7218ec22c8af5029640dc302947702ae00a402a4013815a00ac177863b08b2018c31c906520da019c0a4853726aa067c0ad80752a3e00940728af5029644143028077002604340328070804b02b431c906d2a3e01d4015863b08b20dfc042800f00fa181406480251bb638c477882d11d5100fe351954300b600fc1fa807881432d742658ae6813f2bcc0958f90803f007c755409b8e9642f2046c30b0241021e016910480ef0acc17e80be803b2c8458f8b2516322ca43958447003900de8388043037e)) (q (ReplayFast.packedGroup 5 0x40e7400980120032029c1710019005600080f6800b001400a800c80a3001456b404fa6a60032026c0050315012e1f8800c8093000459d4047800a3e7a001c0031ef901160028f9a808300147c6403f8006327a01dc0031f6900e60018fae8067000c79f403180020a52017c0051ee500a60028f00803f000c785401d8c7a003200dc5310019006631d800c802f000c7d9400186d60002007c003000a3e82000c017001a019c1b29071001e00641f883a5003600a400081ad011e03ac01c8035003e18ec0ec863d0146002c00e803b0205007e0018e071cbe03747854001800641c400c80290036054400f80a50002397c0028003005e3e82000c0a502c200a400d907100ce000431d80a30016001c00e81bb00ea05b495f81150d7900be0018e071efa3ebc7da805923a900a622c803c803f00140019071003607647038f971f420c0c72f401b806e002c22c804c8033000c00280010a9215147038f971f523e8472f8f7d039a08ac09d81830846100c0218031158d003e0028003002e0034838951b00a20544007854902f2381c7cb8fa11cbe01ec181802c801f001400b800d00a205740f2801120e2546c115817b00020fc406c8009077a02d40a08075001e03a4329801900fe06440a182bb029a026c04a40198bfa03f200bc0170ae6004a00bc0ad00060a22009c0051d61003e1dd84330211000e001800f00230044015825b0201004612b8426801f110c001c00320e2003a001c01300221814027800280231c8c1bf80050e461bf4001c0110e46000c00b8481008a010200bc723008a02c2008c00f0006004c0068723024a4d6c8378011017a030c00b863908b217f4131908906a2012c24783f90871005e002800f001a41bc00880c3017a1c8c001935b0266005c009909506fe00cc0038b6901610046002800d07e21c8c001935b0266003c00b8013212a0dfc01980b1090a11dc065400f80261c8c0248005001a1c8c00780150265003e391800f06fe000c058800d06da1c8c1bf801b002201041f7848502c50046016818100dd003e0018013001a1c8c2a2800f00920044020400f801e004c391800d0382000c2a2837b162e012418280110e820014082854504fa0c9410a80a5057d00460008132801f001400681c106ca000c08285450002004c3918193033a0dec58b804900a2023c0498305001e00641348685078e00447cc8f731f36085414a87cd0fd61acc09980a101820a02008c00d000615140008193011e00640ce87230382004c1bd830500a2003c34283c70126012458b8105002213dc7d186e9042a025c8c84011800a003400185450002064c0478019033a) (q (ReplayFast.packedGroup 3 0x7407c800906a202ec05c815b09c6008490a82250612005200bc00f00220004009800d005a01f40058239006e0092007c0190007003c001802b07ce005a001c0110002004c0168035003e00fc02a805300720024001800b00660f7c22c803a802700340474011800206fa006c043000300041f3800d009a00042f9800f005e002c003817b009e06ec01482690082096410780310fa2435c00e80450246014403a83b922c201240138012801b0034022801d001d003600085f30b4a0ec40058007035601440af80468003028c8368019005600cc00f801108b2000401d4007800e003202ac06700d9009e03380268003) (ReplayFast.packedGroup 1 0x11000600340098001001e005c263801b005a01ec03e800b000e00f4002804b02b208f411c80230376)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32216 : (runProg 6 (evenMask 217) (s32216,get4 s32216 0) p32216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h30 h34 h38 h70 h72 h77 h88 h94 h98 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s32216 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3696,Z7835,(R u1 Z3 1)⟩,⟨(R u91 Z973 91),(R (R Z4828 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2117,Z5799,Z2117,Z2117⟩,⟨(R u120 Z2790 120),(R (R Z7253 u34 34) u98 98),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R Z4008 u8 8) u72 72),(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨(R Z1195 u88 88),Z5021,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2266,(R (R Z6538 u34 34) u98 98),Z2266,Z2266⟩,⟨(R u121 Z2974 121),(R Z7381 u77 77),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z596,Z4412,Z596,Z596⟩,⟨(R u91 Z1425 91),Z5321,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2443,Z6789,Z2443,Z2443⟩,⟨(R Z3210 u94 94),(R (R Z7525 u34 34) u98 98),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z793,(R (R Z4741 u8 8) u72 72),Z793,Z793⟩,⟨(R Z1657 u88 88),Z5452,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2590 u98 98),Z7068,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3388,(R (R Z7742 u34 34) u98 98),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1035,(R (R Z4854 u8 8) u72 72),Z1035,Z1035⟩,⟨Z2170,Z6018,Z2170,Z2170⟩,⟨(R u120 Z2841 120),Z7276,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z459,Z4084,Z459,Z459⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5081,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2329,Z6570,Z2329,Z2329⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7415,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z616,Z4520,Z616,Z616⟩,⟨(R u30 Z1503 30),Z5345,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2461,Z6814,Z2461,Z2461⟩,⟨Z3263,Z7551,Z3263,Z3263⟩⟩,⟨⟨Z819,(R (R Z4762 u8 8) u72 72),Z819,Z819⟩,⟨Z1815,Z5535,Z1815,Z1815⟩,⟨Z2645,(R (R Z7128 u34 34) u98 98),Z2645,Z2645⟩,⟨Z3449,(R (R Z7758 u34 34) u98 98),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3820,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1091 u69 69),(R (R Z4878 u8 8) u72 72),(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨Z2226,(R Z6264 u77 77),Z2226,Z2226⟩,⟨(R u120 (R Z2908 u88 88) 120),(R Z7318 u77 77),(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩⟩,⟨⟨Z501,Z4228,Z501,Z501⟩,⟨(R u27 Z1365 27),Z5146,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2379 u102 102),Z6698,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3100,Z7455,Z3100,Z3100⟩⟩,⟨⟨Z684,Z4592,Z684,Z684⟩,⟨(R u30 Z1524 30),Z5372,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2477,Z6851,Z2477,Z2477⟩,⟨Z3294,Z7597,Z3294,Z3294⟩⟩,⟨⟨Z883,(R (R Z4787 u8 8) u72 72),Z883,Z883⟩,⟨Z1852,Z5607,Z1852,Z1852⟩,⟨Z2675,(R Z7174 u77 77),Z2675,Z2675⟩,⟨Z3517,Z7782,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3868,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1128,Z4921,Z1128,Z1128⟩,⟨Z2243,Z6366,Z2243,Z2243⟩,⟨(R u121 Z2941 121),(R Z7362 u77 77),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4316,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1391 91),Z5193,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2421,Z6761,Z2421,Z2421⟩,⟨Z3155,Z7477,Z3155,Z3155⟩⟩,⟨⟨Z758,Z4684,Z758,Z758⟩,⟨(R u91 Z1597 91),Z5405,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2537,Z6873,Z2537,Z2537⟩,⟨Z3320,Z7623,Z3320,Z3320⟩⟩,⟨⟨Z927,(R (R Z4808 u8 8) u72 72),Z927,Z927⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z5750,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R u101 Z2732 101),Z7208,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3602,Z7808,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3719,Z7845,(R u1 Z10 1)⟩,⟨(R u91 Z982 91),(R (R Z4838 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z2141 u34 34),Z5852,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨(R Z2804 u102 102),Z7257,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z4024 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R Z1199 u88 88),Z5033,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2270,(R (R Z6546 u34 34) u98 98),Z2270,Z2270⟩,⟨(R u121 Z2978 121),(R Z7388 u77 77),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z604,Z4432,Z604,Z604⟩,⟨(R u91 Z1429 91),Z5326,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2447,Z6793,Z2447,Z2447⟩,⟨Z3233,(R (R Z7529 u34 34) u98 98),Z3233,Z3233⟩⟩,⟨⟨Z800,(R (R Z4745 u8 8) u72 72),Z800,Z800⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5478,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2594,Z7075,Z2594,Z2594⟩,⟨Z3415,(R (R Z7746 u34 34) u98 98),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3775,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1040 u88 88),(R (R Z4859 u8 8) u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2197,Z6118,Z2197,Z2197⟩,⟨(R Z2858 u103 103),Z7285,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z480,Z4100,Z480,Z480⟩,⟨(R u30 Z1324 30),Z5086,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2345,Z6590,Z2345,Z2345⟩,⟨Z3073,Z7422,Z3073,Z3073⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4536,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u30 Z1507 30),Z5351,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2465,(R (R Z6839 u34 34) u98 98),Z2465,Z2465⟩,⟨Z3268,Z7564,Z3268,Z3268⟩⟩,⟨⟨Z826,(R (R Z4768 u8 8) u72 72),Z826,Z826⟩,⟨Z1824,Z5546,Z1824,Z1824⟩,⟨Z2650,(R (R Z7132 u34 34) u98 98),Z2650,Z2650⟩,⟨Z3471,(R (R Z7762 u34 34) u98 98),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3824,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,(R (R Z4886 u8 8) u72 72),Z1095,Z1095⟩,⟨Z2230,Z6316,Z2230,Z2230⟩,⟨(R u57 Z2917 57),(R Z7325 u77 77),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z508,Z4260,Z508,Z508⟩,⟨(R u91 Z1378 91),Z5160,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2388,Z6710,Z2388,Z2388⟩,⟨Z3105,Z7461,Z3105,Z3105⟩⟩,⟨⟨Z710,Z4624,Z710,Z710⟩,⟨(R u27 Z1566 27),Z5377,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2481,Z6857,Z2481,Z2481⟩,⟨(R u120 Z3299 120),Z7601,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z904,(R (R Z4793 u8 8) u72 72),Z904,Z904⟩,⟨Z1862,Z5660,Z1862,Z1862⟩,⟨Z2681,(R Z7184 u77 77),Z2681,Z2681⟩,⟨Z3524,Z7790,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z187,Z3883,Z187,Z187⟩,⟨Z1148,Z4942,Z1148,Z1148⟩,⟨Z2253,Z6382,Z2253,Z2253⟩,⟨(R u121 Z2945 121),(R Z7366 u77 77),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4348,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1395 27),Z5209,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2430 u103 103),(R Z6766 u77 77),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u30 Z3174 30),Z7482,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z770,Z4704,Z770,Z770⟩,⟨(R u30 (R u24 Z1617 24) 30),Z5415,(R u30 (R u24 Z1617 24) 30),(R u30 (R u24 Z1617 24) 30)⟩,⟨Z2563,Z6877,Z2563,Z2563⟩,⟨Z3339,Z7628,Z3339,Z3339⟩⟩,⟨⟨Z931,(R (R Z4813 u8 8) u72 72),Z931,Z931⟩,⟨Z2011,Z5754,Z2011,Z2011⟩,⟨(R u101 Z2740 101),(R (R Z7217 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3620,Z7818,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3743,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1002 24),(R (R Z4846 u8 8) u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2155,Z5970,Z2155,Z2155⟩,⟨(R (R (R Z2829 u39 39) u53 53) u56 56),Z7265,(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R (R Z2829 u39 39) u53 53) u56 56)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R (R Z4044 u8 8) u72 72),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u24 Z1212 24),Z5066,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2274,(R (R Z6557 u34 34) u98 98),Z2274,Z2274⟩,⟨(R u121 Z2982 121),(R Z7394 u77 77),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z608,Z4448,Z608,Z608⟩,⟨(R u30 Z1455 30),Z5335,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2451,Z6800,Z2451,Z2451⟩,⟨Z3246,Z7533,Z3246,Z3246⟩⟩,⟨⟨Z804,(R (R Z4750 u8 8) u72 72),Z804,Z804⟩,⟨(R (R Z1786 u33 33) u39 39),Z5496,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2618,Z7082,Z2618,Z2618⟩,⟨Z3434,(R (R Z7750 u34 34) u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1063 u5 5),(R (R Z4863 u8 8) u72 72),(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z2217,Z6158,Z2217,Z2217⟩,⟨(R u120 Z2890 120),(R (R (R Z7297 u34 34) u77 77) u98 98),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z485,Z4148,Z485,Z485⟩,⟨Z1353,Z5116,Z1353,Z1353⟩,⟨Z2361,Z6630,Z2361,Z2361⟩,⟨Z3077,(R (R Z7447 u34 34) u98 98),Z3077,Z3077⟩⟩,⟨⟨Z671,Z4556,Z671,Z671⟩,⟨(R u30 Z1512 30),Z5362,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2469,(R (R Z6843 u34 34) u98 98),Z2469,Z2469⟩,⟨Z3276,(R (R Z7589 u34 34) u98 98),Z3276,Z3276⟩⟩,⟨⟨Z830,(R (R Z4773 u8 8) u72 72),Z830,Z830⟩,⟨Z1828,Z5574,Z1828,Z1828⟩,⟨Z2657,(R (R Z7136 u34 34) u98 98),Z2657,Z2657⟩,⟨Z3488,(R (R Z7766 u34 34) u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u30 Z1100 30),(R (R Z4892 u8 8) u72 72),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2234,Z6326,Z2234,Z2234⟩,⟨(R u121 Z2932 121),(R (R (R Z7354 u34 34) u77 77) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z512,Z4280,Z512,Z512⟩,⟨(R u91 Z1382 91),Z5173,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2403 u39 39) u45 45),Z6744,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨(R u121 Z3136 121),Z7467,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z724,Z4644,Z724,Z724⟩,⟨(R u91 Z1580 91),Z5383,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2485,Z6862,Z2485,Z2485⟩,⟨(R u120 Z3304 120),Z7610,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z910,(R (R Z4798 u8 8) u72 72),Z910,Z910⟩,⟨(R Z1866 u98 98),Z5705,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2687,Z7194,Z2687,Z2687⟩,⟨Z3547,Z7798,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z191,(R (R Z3976 u8 8) u72 72),Z191,Z191⟩,⟨Z1164,Z4957,Z1164,Z1164⟩,⟨Z2258,(R (R Z6410 u34 34) u98 98),Z2258,Z2258⟩,⟨(R u57 Z2949 57),(R Z7372 u77 77),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z580,Z4368,Z580,Z580⟩,⟨(R u27 Z1400 27),Z5269,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2435,(R Z6773 u77 77),Z2435,Z2435⟩,⟨Z3196,Z7488,Z3196,Z3196⟩⟩,⟨⟨(R Z774 u77 77),Z4732,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u24 Z1623 24),Z5421,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2571,Z7039,Z2571,Z2571⟩,⟨Z3353,(R (R Z7734 u34 34) u98 98),Z3353,Z3353⟩⟩,⟨⟨Z935,(R (R Z4817 u8 8) u72 72),Z935,Z935⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z5767,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2748,Z7223,Z2748,Z2748⟩,⟨Z3647,Z7822,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3755,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1018,(R (R Z4850 u8 8) u72 72),Z1018,Z1018⟩,⟨(R Z2165 u98 98),Z6000,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R u120 Z2834 120),Z7270,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u1 Z411 1),Z4068,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z5076,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R u101 Z2310 101),(R (R Z6562 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7405,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z612,Z4484,Z612,Z612⟩,⟨(R (R Z1498 u77 77) u94 94),Z5340,(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨Z2455,Z6805,Z2455,Z2455⟩,⟨Z3258,Z7544,Z3258,Z3258⟩⟩,⟨⟨Z810,(R (R Z4756 u8 8) u72 72),Z810,Z810⟩,⟨Z1811,Z5519,Z1811,Z1811⟩,⟨Z2639,(R (R Z7097 u34 34) u98 98),Z2639,Z2639⟩,⟨Z3443,(R (R Z7754 u34 34) u98 98),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z88,Z3811,Z88,Z88⟩,⟨Z1069,(R (R Z4868 u8 8) u72 72),Z1069,Z1069⟩,⟨Z2222,(R (R Z6196 u34 34) u98 98),Z2222,Z2222⟩,⟨(R u120 Z2897 120),(R (R (R Z7310 u34 34) u77 77) u98 98),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z492,Z4204,Z492,Z492⟩,⟨Z1357,Z5131,Z1357,Z1357⟩,⟨Z2371,Z6676,Z2371,Z2371⟩,⟨Z3094,(R (R Z7451 u34 34) u98 98),Z3094,Z3094⟩⟩,⟨⟨(R u30 Z677 30),Z4572,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u30 Z1518 30),Z5366,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2473,(R (R Z6847 u34 34) u98 98),Z2473,Z2473⟩,⟨(R Z3288 u56 56),(R (R Z7593 u34 34) u98 98),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4782 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1838,Z5596,Z1838,Z1838⟩,⟨Z2667,Z7153,Z2667,Z2667⟩,⟨Z3495,Z7770,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3862,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u24 Z1108 24),(R (R Z4902 u8 8) u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2239,Z6348,Z2239,Z2239⟩,⟨(R u121 Z2936 121),(R (R (R Z7358 u34 34) u77 77) u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4296,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1387 91),Z5184,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2412,Z6756,Z2412,Z2412⟩,⟨(R u121 Z3143 121),Z7472,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z739,Z4664,Z739,Z739⟩,⟨(R u91 Z1590 91),Z5400,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2519 121),Z6867,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u120 Z3310 120),Z7614,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z921,(R (R Z4803 u8 8) u72 72),Z921,Z921⟩,⟨(R Z1870 u98 98),Z5718,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u120 Z2692 120),Z7200,(R u120 Z2692 120),(R u120 Z2692 120)⟩,⟨Z3570,Z7802,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),(R (R Z3992 u8 8) u72 72),(R (R u70 (R Z294 u69 69) 70) u72 72),(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨Z1189,Z5012,Z1189,Z1189⟩,⟨Z2262,Z6442,Z2262,Z2262⟩,⟨(R u57 Z2953 57),(R Z7377 u77 77),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z589,Z4384,Z589,Z589⟩,⟨(R u91 Z1421 91),Z5314,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2439,Z6780,Z2439,Z2439⟩,⟨(R Z3206 u94 94),Z7500,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z778,(R (R Z4736 u8 8) u72 72),Z778,Z778⟩,⟨(R (R Z1653 u88 88) u94 94),Z5432,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2582,(R Z7054 u77 77),Z2582,Z2582⟩,⟨Z3382,(R (R Z7738 u34 34) u98 98),Z3382,Z3382⟩⟩,⟨⟨(R u91 Z964 91),(R (R Z4824 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u121 Z2102 121),Z5780,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2780 120),(R (R Z7249 u34 34) u98 98),(R u120 Z2780 120),(R u120 Z2780 120)⟩,⟨Z3690,Z7826,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,Z7836,(R u1 Z5 1)⟩,⟨(R u91 Z977 91),(R (R Z4831 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2130,Z5820,Z2130,Z2130⟩,⟨(R u120 Z2792 120),(R (R Z7254 u34 34) u98 98),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z300,(R (R Z4012 u8 8) u72 72),Z300,Z300⟩,⟨(R Z1196 u88 88),Z5022,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2267,(R (R Z6540 u34 34) u98 98),Z2267,Z2267⟩,⟨(R u121 Z2975 121),(R Z7384 u77 77),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z598,Z4416,Z598,Z598⟩,⟨(R u91 Z1426 91),Z5322,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2444,Z6790,Z2444,Z2444⟩,⟨Z3211,(R (R Z7526 u34 34) u98 98),Z3211,Z3211⟩⟩,⟨⟨Z796,(R (R Z4742 u8 8) u72 72),Z796,Z796⟩,⟨(R (R Z1658 u88 88) u94 94),Z5457,(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨(R Z2591 u98 98),Z7069,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3390,(R (R Z7743 u34 34) u98 98),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3762,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1036 u88 88),(R (R Z4856 u8 8) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2175,Z6022,Z2175,Z2175⟩,⟨Z2845,Z7277,Z2845,Z2845⟩⟩,⟨⟨Z462,Z4088,Z462,Z462⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5082,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2341,Z6580,Z2341,Z2341⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7417,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z617,Z4524,Z617,Z617⟩,⟨(R u30 Z1504 30),Z5346,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2462,Z6815,Z2462,Z2462⟩,⟨Z3264,Z7555,Z3264,Z3264⟩⟩,⟨⟨Z822,(R (R Z4765 u8 8) u72 72),Z822,Z822⟩,⟨(R Z1817 u103 103),Z5539,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2646,(R (R Z7129 u34 34) u98 98),Z2646,Z2646⟩,⟨Z3460,(R (R Z7759 u34 34) u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3821,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1092 u69 69),(R (R Z4881 u8 8) u72 72),(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨Z2227,(R Z6282 u77 77),Z2227,Z2227⟩,⟨(R u120 (R Z2909 u88 88) 120),(R (R (R Z7322 u34 34) u77 77) u98 98),(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨Z504,Z4248,Z504,Z504⟩,⟨(R u27 Z1371 27),Z5152,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2380 u102 102),Z6702,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3101,Z7456,Z3101,Z3101⟩⟩,⟨⟨(R u30 Z687 30),Z4596,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 Z1526 30),Z5373,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2478,Z6852,Z2478,Z2478⟩,⟨(R u120 Z3295 120),Z7598,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z894,(R (R Z4788 u8 8) u72 72),Z894,Z894⟩,⟨Z1853,Z5609,Z1853,Z1853⟩,⟨(R u120 Z2678 120),(R (R (R Z7178 u34 34) u77 77) u98 98),(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3519,Z7783,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3875,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u70 Z1131 70),Z4930,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2245,Z6370,Z2245,Z2245⟩,⟨(R u121 Z2942 121),(R Z7363 u77 77),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4320,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1392 91),Z5198,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2424,Z6762,Z2424,Z2424⟩,⟨Z3158,Z7478,Z3158,Z3158⟩⟩,⟨⟨Z759,Z4688,Z759,Z759⟩,⟨(R u91 Z1598 91),Z5406,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2541,Z6874,Z2541,Z2541⟩,⟨Z3321,Z7624,Z3321,Z3321⟩⟩,⟨⟨Z928,(R (R Z4810 u8 8) u72 72),Z928,Z928⟩,⟨(R u38 (R u37 Z1907 37) 38),Z5751,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨(R u101 Z2734 101),Z7209,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3603,Z7809,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3722,Z7846,(R u1 Z15 1)⟩,⟨Z985,(R (R Z4839 u8 8) u72 72),Z985,Z985⟩,⟨(R Z2143 u34 34),Z5854,(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨Z2806,Z7260,Z2806,Z2806⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z4028 u8 8) u72 72),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u24 Z1202 24),Z5039,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2271,(R (R Z6548 u34 34) u98 98),Z2271,Z2271⟩,⟨(R u121 Z2979 121),(R Z7389 u77 77),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z605,Z4436,Z605,Z605⟩,⟨(R u91 Z1430 91),Z5330,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2448,(R (R Z6796 u34 34) u98 98),Z2448,Z2448⟩,⟨Z3234,(R (R Z7530 u34 34) u98 98),Z3234,Z3234⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4746 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1765,Z5491,Z1765,Z1765⟩,⟨Z2600,Z7077,Z2600,Z2600⟩,⟨Z3417,(R (R Z7747 u34 34) u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1041 u88 88),(R (R Z4860 u8 8) u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2201,(R (R Z6130 u34 34) u98 98),Z2201,Z2201⟩,⟨(R u120 Z2886 120),Z7287,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z481,Z4104,Z481,Z481⟩,⟨Z1331,Z5095,Z1331,Z1331⟩,⟨Z2348,Z6598,Z2348,Z2348⟩,⟨Z3074,(R (R Z7444 u34 34) u98 98),Z3074,Z3074⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4544,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u30 Z1509 30),Z5352,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2466,(R (R Z6840 u34 34) u98 98),Z2466,Z2466⟩,⟨Z3270,Z7565,Z3270,Z3270⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4769 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1825,Z5548,Z1825,Z1825⟩,⟨Z2651,(R (R Z7133 u34 34) u98 98),Z2651,Z2651⟩,⟨Z3472,(R (R Z7763 u34 34) u98 98),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3825,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1096 24),(R (R Z4887 u8 8) u72 72),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2231,Z6318,Z2231,Z2231⟩,⟨(R u57 Z2924 57),(R Z7328 u77 77),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z509,Z4264,Z509,Z509⟩,⟨(R u91 Z1379 91),Z5162,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2389,Z6731,Z2389,Z2389⟩,⟨(R u57 Z3106 57),Z7463,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u70 Z712 70),Z4628,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u27 Z1570 27),Z5379,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2482,Z6858,Z2482,Z2482⟩,⟨(R u120 Z3301 120),Z7605,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z905,(R (R Z4794 u8 8) u72 72),Z905,Z905⟩,⟨Z1863,Z5661,Z1863,Z1863⟩,⟨(R u120 Z2684 120),(R Z7186 u77 77),(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3525,Z7793,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3885,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u24 Z1151 24),Z4943,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2254,Z6390,Z2254,Z2254⟩,⟨Z2946,(R Z7367 u77 77),Z2946,Z2946⟩⟩,⟨⟨Z565,Z4352,Z565,Z565⟩,⟨(R u27 Z1396 27),Z5211,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2432 u103 103),(R (R (R Z6769 u34 34) u77 77) u98 98),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u30 Z3178 30),Z7483,(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨(R Z771 u77 77),Z4708,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u30 (R u24 Z1620 24) 30),Z5416,(R u30 (R u24 Z1620 24) 30),(R u30 (R u24 Z1620 24) 30)⟩,⟨(R Z2565 u34 34),Z6878,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3341,Z7629,Z3341,Z3341⟩⟩,⟨⟨Z932,(R (R Z4814 u8 8) u72 72),Z932,Z932⟩,⟨(R u38 Z2022 38),Z5758,(R u38 Z2022 38),(R u38 Z2022 38)⟩,⟨(R u101 Z2742 101),Z7218,(R u101 Z2742 101),(R u101 Z2742 101)⟩,⟨Z3642,Z7819,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3750,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1005,(R (R Z4847 u8 8) u72 72),Z1005,Z1005⟩,⟨Z2156,Z5974,Z2156,Z2156⟩,⟨(R (R (R Z2830 u39 39) u53 53) u56 56),Z7266,(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R (R Z2830 u39 39) u53 53) u56 56)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z4048 u8 8) u72 72),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5072,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2275,(R (R Z6558 u34 34) u98 98),Z2275,Z2275⟩,⟨Z2998,(R Z7395 u77 77),Z2998,Z2998⟩⟩,⟨⟨Z609,Z4460,Z609,Z609⟩,⟨(R (R Z1494 u77 77) u94 94),Z5337,(R (R Z1494 u77 77) u94 94),(R (R Z1494 u77 77) u94 94)⟩,⟨Z2452,Z6801,Z2452,Z2452⟩,⟨Z3247,Z7539,Z3247,Z3247⟩⟩,⟨⟨Z806,(R (R Z4751 u8 8) u72 72),Z806,Z806⟩,⟨(R (R Z1787 u33 33) u39 39),Z5507,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2626,(R (R Z7085 u34 34) u98 98),Z2626,Z2626⟩,⟨Z3437,(R (R Z7751 u34 34) u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3787,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z1065 u5 5) u53 53),(R (R Z4865 u8 8) u72 72),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z2219,Z6162,Z2219,Z2219⟩,⟨(R u120 Z2891 120),(R Z7300 u77 77),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z486,Z4160,Z486,Z486⟩,⟨(R Z1354 u94 94),Z5121,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2362,Z6632,Z2362,Z2362⟩,⟨Z3090,(R (R Z7448 u34 34) u98 98),Z3090,Z3090⟩⟩,⟨⟨Z672,Z4560,Z672,Z672⟩,⟨(R u30 Z1513 30),Z5363,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2470,(R (R Z6844 u34 34) u98 98),Z2470,Z2470⟩,⟨Z3277,(R (R Z7590 u34 34) u98 98),Z3277,Z3277⟩⟩,⟨⟨(R u1 Z836 1),(R (R Z4774 u8 8) u72 72),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1835,Z5578,Z1835,Z1835⟩,⟨Z2661,Z7141,Z2661,Z2661⟩,⟨Z3489,(R (R Z7767 u34 34) u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1102,(R (R Z4895 u8 8) u72 72),Z1102,Z1102⟩,⟨Z2235,Z6334,Z2235,Z2235⟩,⟨(R u121 Z2933 121),(R (R (R Z7355 u34 34) u77 77) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4284,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1383 91),Z5176,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z6748 u77 77),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨(R u121 Z3137 121),Z7468,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z726,Z4648,Z726,Z726⟩,⟨(R u91 Z1584 91),Z5387,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2486,Z6863,Z2486,Z2486⟩,⟨(R u120 Z3305 120),Z7611,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z914,(R (R Z4799 u8 8) u72 72),Z914,Z914⟩,⟨(R Z1867 u98 98),Z5710,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2688,Z7195,Z2688,Z2688⟩,⟨Z3548,Z7799,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z3980 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1186,Z4959,Z1186,Z1186⟩,⟨Z2259,Z6418,Z2259,Z2259⟩,⟨(R u57 Z2950 57),(R Z7373 u77 77),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z583,Z4372,Z583,Z583⟩,⟨(R u27 Z1401 27),Z5270,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2436,(R Z6775 u77 77),Z2436,Z2436⟩,⟨Z3198,(R (R Z7491 u34 34) u98 98),Z3198,Z3198⟩⟩,⟨⟨Z775,(R (R Z4733 u8 8) u72 72),Z775,Z775⟩,⟨(R u24 Z1626 24),Z5426,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2574,Z7040,Z2574,Z2574⟩,⟨Z3355,(R (R Z7735 u34 34) u98 98),Z3355,Z3355⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4819 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u57 Z2067 57),Z5771,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2753,Z7225,Z2753,Z2753⟩,⟨Z3649,Z7823,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,(R (R Z4851 u8 8) u72 72),Z1025,Z1025⟩,⟨(R Z2167 u98 98),Z6006,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u120 Z2836 120),Z7272,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R u1 Z417 1),Z4072,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z5077,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R u101 Z2313 101),(R (R Z6564 u34 34) u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7406,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z613,Z4504,Z613,Z613⟩,⟨(R Z1499 u77 77),Z5341,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2456,(R (R Z6808 u34 34) u98 98),Z2456,Z2456⟩,⟨Z3259,Z7546,Z3259,Z3259⟩⟩,⟨⟨Z813,(R (R Z4758 u8 8) u72 72),Z813,Z813⟩,⟨(R Z1812 u103 103),Z5521,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2641,Z7099,Z2641,Z2641⟩,⟨Z3445,(R (R Z7755 u34 34) u98 98),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3816,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1070,(R (R Z4870 u8 8) u72 72),Z1070,Z1070⟩,⟨Z2223,(R Z6240 u77 77),Z2223,Z2223⟩,⟨(R u120 Z2899 120),(R Z7311 u77 77),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z496,Z4208,Z496,Z496⟩,⟨(R Z1358 u94 94),Z5132,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2374,Z6678,Z2374,Z2374⟩,⟨Z3095,(R (R Z7452 u34 34) u98 98),Z3095,Z3095⟩⟩,⟨⟨Z678,Z4580,Z678,Z678⟩,⟨(R u30 Z1519 30),Z5367,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2474,Z6848,Z2474,Z2474⟩,⟨(R Z3290 u56 56),(R (R Z7594 u34 34) u98 98),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u65 Z868 65),(R (R Z4784 u8 8) u72 72),(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1849,Z5601,Z1849,Z1849⟩,⟨(R Z2670 u56 56),Z7159,(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3496,Z7776,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3863,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u30 (R u24 Z1110 24) 30),(R (R Z4903 u8 8) u72 72),(R u30 (R u24 Z1110 24) 30),(R u30 (R u24 Z1110 24) 30)⟩,⟨Z2240,Z6350,Z2240,Z2240⟩,⟨(R u121 Z2938 121),(R (R (R Z7359 u34 34) u77 77) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4304,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1388 91),Z5190,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2414,Z6757,Z2414,Z2414⟩,⟨(R u121 Z3144 121),Z7473,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z749,Z4668,Z749,Z749⟩,⟨(R u91 Z1591 91),Z5401,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2525 121),Z6869,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3313,Z7616,Z3313,Z3313⟩⟩,⟨⟨Z922,(R (R Z4805 u8 8) u72 72),Z922,Z922⟩,⟨(R u101 Z1898 101),Z5735,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2693,Z7201,Z2693,Z2693⟩,⟨Z3572,Z7803,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),(R (R Z3996 u8 8) u72 72),(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102)⟩,⟨Z1190,Z5013,Z1190,Z1190⟩,⟨Z2263,Z6446,Z2263,Z2263⟩,⟨(R u57 Z2954 57),(R Z7378 u77 77),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z590,Z4392,Z590,Z590⟩,⟨(R u91 Z1422 91),Z5316,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2440,(R (R Z6783 u34 34) u98 98),Z2440,Z2440⟩,⟨(R Z3207 u94 94),(R (R Z7522 u34 34) u98 98),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z783,(R (R Z4737 u8 8) u72 72),Z783,Z783⟩,⟨(R (R Z1654 u88 88) u94 94),Z5436,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2585,(R (R (R Z7058 u34 34) u77 77) u98 98),Z2585,Z2585⟩,⟨Z3384,(R (R Z7739 u34 34) u98 98),Z3384,Z3384⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z4825 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2106 121),Z5786,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2781 120),(R (R Z7250 u34 34) u98 98),(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3691,Z7827,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3712,Z7838,(R u1 Z6 1)⟩,⟨(R u91 Z979 91),(R (R Z4833 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z2139 u34 34),Z5822,(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨(R u120 Z2794 120),(R (R Z7255 u34 34) u98 98),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z4016 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R Z1197 u88 88),Z5026,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2268,(R (R Z6542 u34 34) u98 98),Z2268,Z2268⟩,⟨(R u121 Z2976 121),(R Z7386 u77 77),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z600,Z4420,Z600,Z600⟩,⟨(R u91 Z1427 91),Z5324,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2445,Z6791,Z2445,Z2445⟩,⟨Z3219,(R (R Z7527 u34 34) u98 98),Z3219,Z3219⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4743 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5462,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2592 u98 98),(R (R Z7072 u34 34) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3412,(R (R Z7744 u34 34) u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨(R Z1037 u88 88),(R (R Z4857 u8 8) u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2193,Z6026,Z2193,Z2193⟩,⟨Z2847,Z7279,Z2847,Z2847⟩⟩,⟨⟨Z475,Z4092,Z475,Z475⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5083,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2342,Z6586,Z2342,Z2342⟩,⟨Z3052,Z7419,Z3052,Z3052⟩⟩,⟨⟨Z621,Z4528,Z621,Z621⟩,⟨(R u30 Z1505 30),Z5349,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2463,Z6816,Z2463,Z2463⟩,⟨Z3265,Z7558,Z3265,Z3265⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4766 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1818,Z5540,Z1818,Z1818⟩,⟨Z2647,(R (R Z7130 u34 34) u98 98),Z2647,Z2647⟩,⟨Z3469,(R (R Z7760 u34 34) u98 98),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3822,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1093 u69 69),(R (R Z4883 u8 8) u72 72),(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨Z2228,Z6294,Z2228,Z2228⟩,⟨(R u120 (R Z2910 u88 88) 120),(R Z7323 u77 77),(R u120 (R Z2910 u88 88) 120),(R u120 (R Z2910 u88 88) 120)⟩⟩,⟨⟨Z506,Z4252,Z506,Z506⟩,⟨(R u27 Z1372 27),Z5154,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2381 u102 102),Z6704,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3102,Z7457,Z3102,Z3102⟩⟩,⟨⟨(R u30 Z690 30),Z4600,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u27 Z1559 27),Z5375,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2479,Z6854,Z2479,Z2479⟩,⟨Z3297,Z7599,Z3297,Z3297⟩⟩,⟨⟨Z896,(R (R Z4789 u8 8) u72 72),Z896,Z896⟩,⟨Z1854,Z5636,Z1854,Z1854⟩,⟨(R u120 Z2679 120),(R Z7180 u77 77),(R u120 Z2679 120),(R u120 Z2679 120)⟩,⟨Z3521,Z7787,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z176,Z3880,Z176,Z176⟩,⟨(R u70 Z1140 70),Z4935,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2248,Z6374,Z2248,Z2248⟩,⟨(R u121 Z2943 121),(R Z7364 u77 77),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4328,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1393 91),Z5206,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2427,Z6763,Z2427,Z2427⟩,⟨Z3172,Z7479,Z3172,Z3172⟩⟩,⟨⟨Z760,Z4692,Z760,Z760⟩,⟨Z1606,Z5409,Z1606,Z1606⟩,⟨Z2554,Z6875,Z2554,Z2554⟩,⟨Z3326,Z7625,Z3326,Z3326⟩⟩,⟨⟨Z929,(R (R Z4811 u8 8) u72 72),Z929,Z929⟩,⟨(R u38 (R u37 Z1908 37) 38),Z5752,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨(R u101 Z2736 101),Z7212,(R u101 Z2736 101),(R u101 Z2736 101)⟩,⟨Z3604,Z7810,Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3725,Z7849,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z989,(R (R Z4840 u8 8) u72 72),Z989,Z989⟩,⟨Z2144,Z5872,Z2144,Z2144⟩,⟨Z2824,Z7261,Z2824,Z2824⟩⟩,⟨⟨Z343,(R (R Z4032 u8 8) u72 72),Z343,Z343⟩,⟨(R u24 Z1203 24),Z5062,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2272,(R (R Z6554 u34 34) u98 98),Z2272,Z2272⟩,⟨(R u121 Z2980 121),(R Z7390 u77 77),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z606,Z4440,Z606,Z606⟩,⟨Z1446,Z5333,Z1446,Z1446⟩,⟨Z2449,Z6798,Z2449,Z2449⟩,⟨Z3240,Z7531,Z3240,Z3240⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4748 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1773,Z5492,Z1773,Z1773⟩,⟨Z2613,Z7078,Z2613,Z2613⟩,⟨Z3418,(R (R Z7748 u34 34) u98 98),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3780,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1042,(R (R Z4861 u8 8) u72 72),Z1042,Z1042⟩,⟨Z2205,Z6138,Z2205,Z2205⟩,⟨(R u120 Z2887 120),Z7290,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z482,Z4112,Z482,Z482⟩,⟨Z1347,Z5099,Z1347,Z1347⟩,⟨(R Z2352 u45 45),Z6614,(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨Z3075,(R (R Z7445 u34 34) u98 98),Z3075,Z3075⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4548,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u30 Z1510 30),Z5353,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2467,(R (R Z6841 u34 34) u98 98),Z2467,Z2467⟩,⟨Z3271,Z7566,Z3271,Z3271⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4770 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1826,Z5552,Z1826,Z1826⟩,⟨Z2655,(R (R Z7134 u34 34) u98 98),Z2655,Z2655⟩,⟨Z3473,(R (R Z7764 u34 34) u98 98),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 (R u24 Z1097 24) 30),(R (R Z4888 u8 8) u72 72),(R u30 (R u24 Z1097 24) 30),(R u30 (R u24 Z1097 24) 30)⟩,⟨Z2232,Z6320,Z2232,Z2232⟩,⟨(R u121 Z2930 121),(R Z7330 u77 77),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z510,Z4272,Z510,Z510⟩,⟨(R u91 Z1380 91),Z5165,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2392,Z6734,Z2392,Z2392⟩,⟨(R u57 Z3118 57),Z7464,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u70 Z715 70),Z4632,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u27 Z1571 27),Z5380,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2483,Z6859,Z2483,Z2483⟩,⟨Z3302,Z7606,Z3302,Z3302⟩⟩,⟨⟨Z906,(R (R Z4796 u8 8) u72 72),Z906,Z906⟩,⟨Z1864,Z5662,Z1864,Z1864⟩,⟨(R u120 Z2685 120),(R (R Z7192 u34 34) u98 98),(R u120 Z2685 120),(R u120 Z2685 120)⟩,⟨Z3545,Z7794,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3890,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u24 Z1152 24),Z4946,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2256,Z6394,Z2256,Z2256⟩,⟨(R u57 Z2947 57),(R Z7370 u77 77),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z576,Z4360,Z576,Z576⟩,⟨(R u27 Z1397 27),Z5226,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2433 u103 103),(R Z6771 u77 77),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3187,Z7485,Z3187,Z3187⟩⟩,⟨⟨(R Z772 u77 77),Z4724,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u30 (R u24 Z1621 24) 30),Z5417,(R u30 (R u24 Z1621 24) 30),(R u30 (R u24 Z1621 24) 30)⟩,⟨(R Z2566 u34 34),Z6881,(R Z2566 u34 34),(R Z2566 u34 34)⟩,⟨Z3351,Z7631,Z3351,Z3351⟩⟩,⟨⟨Z933,(R (R Z4815 u8 8) u72 72),Z933,Z933⟩,⟨(R (R (R Z2036 u8 8) u39 39) u56 56),Z5761,(R (R (R Z2036 u8 8) u39 39) u56 56),(R (R (R Z2036 u8 8) u39 39) u56 56)⟩,⟨(R u101 Z2745 101),Z7219,(R u101 Z2745 101),(R u101 Z2745 101)⟩,⟨Z3644,Z7820,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3752,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1008 24),(R (R Z4848 u8 8) u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2162,(R (R Z5990 u34 34) u98 98),Z2162,Z2162⟩,⟨(R (R Z2831 u39 39) u56 56),Z7267,(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z4056,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5073,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u101 Z2304 101),(R (R Z6559 u34 34) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7401 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z610,Z4468,Z610,Z610⟩,⟨(R Z1495 u94 94),Z5338,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2453,Z6803,Z2453,Z2453⟩,⟨Z3251,Z7540,Z3251,Z3251⟩⟩,⟨⟨Z807,(R (R Z4752 u8 8) u72 72),Z807,Z807⟩,⟨(R (R Z1788 u33 33) u39 39),Z5509,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2627,Z7086,Z2627,Z2627⟩,⟨Z3439,(R (R Z7752 u34 34) u98 98),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3794,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z1066 u5 5) u53 53),(R (R Z4866 u8 8) u72 72),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z2220,Z6166,Z2220,Z2220⟩,⟨(R u120 Z2893 120),(R Z7306 u77 77),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z488,Z4188,Z488,Z488⟩,⟨(R Z1355 u94 94),Z5125,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2365,Z6650,Z2365,Z2365⟩,⟨Z3092,(R (R Z7449 u34 34) u98 98),Z3092,Z3092⟩⟩,⟨⟨(R u30 Z674 30),Z4564,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u30 Z1515 30),Z5364,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2471,(R (R Z6845 u34 34) u98 98),Z2471,Z2471⟩,⟨Z3280,(R (R Z7591 u34 34) u98 98),Z3280,Z3280⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4777 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1836,Z5587,Z1836,Z1836⟩,⟨Z2662,Z7144,Z2662,Z2662⟩,⟨Z3491,(R (R Z7768 u34 34) u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨(R u30 Z1104 30),(R (R Z4896 u8 8) u72 72),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2236,Z6338,Z2236,Z2236⟩,⟨(R u121 Z2934 121),(R (R (R Z7356 u34 34) u77 77) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4288,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1384 91),Z5177,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2406 u39 39) u45 45),Z6750,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨(R u121 Z3138 121),Z7469,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z728,Z4652,Z728,Z728⟩,⟨(R u91 Z1585 91),Z5390,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2490 57),Z6865,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u120 Z3307 120),Z7612,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z918,(R (R Z4800 u8 8) u72 72),Z918,Z918⟩,⟨(R Z1868 u98 98),Z5714,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u120 Z2690 120),Z7197,(R u120 Z2690 120),(R u120 Z2690 120)⟩,⟨Z3550,Z7800,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z3984 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1187,Z4963,Z1187,Z1187⟩,⟨Z2260,Z6434,Z2260,Z2260⟩,⟨(R u57 Z2951 57),(R Z7375 u77 77),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z587,Z4376,Z587,Z587⟩,⟨(R u27 Z1403 27),Z5274,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2437,(R Z6777 u77 77),Z2437,Z2437⟩,⟨Z3201,Z7492,Z3201,Z3201⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4734 u8 8) u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1642,Z5428,Z1642,Z1642⟩,⟨Z2578,(R (R Z7043 u34 34) u98 98),Z2578,Z2578⟩,⟨Z3357,(R (R Z7736 u34 34) u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4821 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2093 121),Z5774,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2771,Z7226,Z2771,Z2771⟩,⟨Z3651,Z7824,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3757,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1029,(R (R Z4852 u8 8) u72 72),Z1029,Z1029⟩,⟨(R Z2168 u98 98),Z6014,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u120 Z2837 120),Z7274,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4076,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z5078,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨(R u101 Z2316 101),(R (R Z6566 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7409,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z614,Z4508,Z614,Z614⟩,⟨(R u30 Z1501 30),Z5342,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2458,Z6810,Z2458,Z2458⟩,⟨Z3260,Z7549,Z3260,Z3260⟩⟩,⟨⟨Z815,(R (R Z4759 u8 8) u72 72),Z815,Z815⟩,⟨(R Z1813 u103 103),Z5523,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2642,Z7100,Z2642,Z2642⟩,⟨Z3446,(R (R Z7756 u34 34) u98 98),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3817,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1072,(R (R Z4874 u8 8) u72 72),Z1072,Z1072⟩,⟨Z2224,(R (R (R Z6254 u34 34) u77 77) u98 98),Z2224,Z2224⟩,⟨(R u120 Z2902 120),(R Z7312 u77 77),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z497,Z4212,Z497,Z497⟩,⟨(R u27 Z1363 27),Z5135,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2376 u102 102),Z6690,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3097,Z7453,Z3097,Z3097⟩⟩,⟨⟨(R u30 Z681 30),Z4584,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u30 Z1520 30),Z5370,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2475,Z6849,Z2475,Z2475⟩,⟨(R u120 Z3292 120),(R (R Z7595 u34 34) u98 98),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u65 Z875 65),(R (R Z4785 u8 8) u72 72),(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1850,Z5605,Z1850,Z1850⟩,⟨(R Z2672 u56 56),Z7166,(R Z2672 u56 56),(R Z2672 u56 56)⟩,⟨Z3512,Z7778,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3864,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u30 Z1113 30),Z4904,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2241,(R (R Z6362 u34 34) u98 98),Z2241,Z2241⟩,⟨(R u121 Z2939 121),(R (R (R Z7360 u34 34) u77 77) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4308,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1389 91),Z5191,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2415,Z6758,Z2415,Z2415⟩,⟨(R u121 Z3149 121),Z7474,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z755,Z4672,Z755,Z755⟩,⟨(R u91 Z1592 91),Z5402,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2529 121),Z6870,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3317,Z7619,Z3317,Z3317⟩⟩,⟨⟨Z923,(R (R Z4806 u8 8) u72 72),Z923,Z923⟩,⟨(R u101 Z1899 101),Z5736,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2697,(R (R Z7205 u34 34) u98 98),Z2697,Z2697⟩,⟨Z3598,Z7806,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),(R (R Z4000 u8 8) u72 72),(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102)⟩,⟨Z1193,Z5014,Z1193,Z1193⟩,⟨Z2264,(R (R Z6534 u34 34) u98 98),Z2264,Z2264⟩,⟨(R u57 Z2956 57),(R Z7379 u77 77),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z591,Z4396,Z591,Z591⟩,⟨(R u91 Z1423 91),Z5317,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2441,Z6784,Z2441,Z2441⟩,⟨(R Z3208 u94 94),(R (R Z7523 u34 34) u98 98),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z784,(R (R Z4738 u8 8) u72 72),Z784,Z784⟩,⟨(R Z1655 u94 94),Z5441,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2588 u98 98),(R Z7061 u77 77),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3385,(R (R Z7740 u34 34) u98 98),Z3385,Z3385⟩⟩,⟨⟨(R u91 Z970 91),(R (R Z4826 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u121 Z2109 121),Z5789,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 Z2783 120),(R (R Z7251 u34 34) u98 98),(R u120 Z2783 120),(R u120 Z2783 120)⟩,⟨Z3692,Z7830,Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3716,Z7844,(R u1 Z9 1)⟩,⟨(R u91 Z980 91),(R (R Z4836 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2140,Z5851,Z2140,Z2140⟩,⟨Z2797,(R (R Z7256 u34 34) u98 98),Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z4020 u8 8) u72 72),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R Z1198 u88 88),Z5029,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2269,(R (R Z6544 u34 34) u98 98),Z2269,Z2269⟩,⟨(R u121 Z2977 121),(R Z7387 u77 77),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z602,Z4428,Z602,Z602⟩,⟨(R u91 Z1428 91),Z5325,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2446,Z6792,Z2446,Z2446⟩,⟨Z3232,(R (R Z7528 u34 34) u98 98),Z3232,Z3232⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4744 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5474,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2593 u98 98),Z7073,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3413,(R (R Z7745 u34 34) u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1038 u88 88),(R (R Z4858 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2195,Z6114,Z2195,Z2195⟩,⟨Z2850,Z7280,Z2850,Z2850⟩⟩,⟨⟨Z478,Z4096,Z478,Z478⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5085,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u38 Z2343 38),Z6588,(R u38 Z2343 38),(R u38 Z2343 38)⟩,⟨Z3069,Z7421,Z3069,Z3069⟩⟩,⟨⟨(R Z639 u5 5),Z4532,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u30 Z1506 30),Z5350,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2464,Z6817,Z2464,Z2464⟩,⟨Z3267,Z7560,Z3267,Z3267⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4767 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1823,Z5545,Z1823,Z1823⟩,⟨Z2649,(R (R Z7131 u34 34) u98 98),Z2649,Z2649⟩,⟨Z3470,(R (R Z7761 u34 34) u98 98),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1094 u69 69),(R (R Z4884 u8 8) u72 72),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z2229,(R (R Z6310 u34 34) u98 98),Z2229,Z2229⟩,⟨(R u120 (R Z2911 u88 88) 120),(R Z7324 u77 77),(R u120 (R Z2911 u88 88) 120),(R u120 (R Z2911 u88 88) 120)⟩⟩,⟨⟨Z507,Z4256,Z507,Z507⟩,⟨(R u27 Z1377 27),Z5157,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2382,Z6706,Z2382,Z2382⟩,⟨Z3103,Z7458,Z3103,Z3103⟩⟩,⟨⟨(R u70 Z708 70),Z4612,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u27 Z1560 27),Z5376,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2480,Z6856,Z2480,Z2480⟩,⟨(R u120 Z3298 120),Z7600,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z898,(R (R Z4792 u8 8) u72 72),Z898,Z898⟩,⟨Z1861,Z5656,Z1861,Z1861⟩,⟨(R u120 Z2680 120),(R Z7182 u77 77),(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3522,Z7789,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z182,Z3881,Z182,Z182⟩,⟨(R (R Z1143 u88 88) u94 94),Z4939,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2251,Z6378,Z2251,Z2251⟩,⟨(R u121 Z2944 121),(R Z7365 u77 77),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4340,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1394,Z5207,Z1394,Z1394⟩,⟨(R Z2429 u103 103),(R Z6765 u77 77),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u30 Z3173 30),Z7481,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z768,Z4700,Z768,Z768⟩,⟨(R u24 Z1614 24),Z5410,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R Z2562 u34 34),Z6876,(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3337,Z7627,Z3337,Z3337⟩⟩,⟨⟨Z930,(R (R Z4812 u8 8) u72 72),Z930,Z930⟩,⟨(R u38 (R u37 Z1913 37) 38),Z5753,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u101 Z2738 101),Z7213,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3613,Z7811,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3727,Z7852,(R u65 Z19 65)⟩,⟨(R u24 Z1001 24),(R (R Z4842 u8 8) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2150,Z5958,Z2150,Z2150⟩,⟨(R (R (R Z2827 u39 39) u53 53) u56 56),Z7263,(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R (R Z2827 u39 39) u53 53) u56 56)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R Z4040 u8 8) u72 72),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u24 Z1206 24),Z5065,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2273,(R (R Z6556 u34 34) u98 98),Z2273,Z2273⟩,⟨(R u121 Z2981 121),(R Z7392 u77 77),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z607,Z4444,Z607,Z607⟩,⟨Z1447,Z5334,Z1447,Z1447⟩,⟨Z2450,Z6799,Z2450,Z2450⟩,⟨Z3245,Z7532,Z3245,Z3245⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4749 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1775,Z5494,Z1775,Z1775⟩,⟨Z2616,Z7081,Z2616,Z2616⟩,⟨Z3433,(R (R Z7749 u34 34) u98 98),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3783,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1044,(R (R Z4862 u8 8) u72 72),Z1044,Z1044⟩,⟨Z2207,Z6154,Z2207,Z2207⟩,⟨(R u120 Z2888 120),Z7291,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z484,Z4120,Z484,Z484⟩,⟨Z1349,Z5115,Z1349,Z1349⟩,⟨Z2359,Z6618,Z2359,Z2359⟩,⟨Z3076,(R (R Z7446 u34 34) u98 98),Z3076,Z3076⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4552,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u30 Z1511 30),Z5361,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2468,(R (R Z6842 u34 34) u98 98),Z2468,Z2468⟩,⟨Z3274,(R (R Z7588 u34 34) u98 98),Z3274,Z3274⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4772 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1827,Z5572,Z1827,Z1827⟩,⟨Z2656,(R (R Z7135 u34 34) u98 98),Z2656,Z2656⟩,⟨Z3475,(R (R Z7765 u34 34) u98 98),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1099 24),(R (R Z4889 u8 8) u72 72),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2233,Z6324,Z2233,Z2233⟩,⟨(R u121 Z2931 121),(R (R (R Z7353 u34 34) u77 77) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z511,Z4276,Z511,Z511⟩,⟨(R u91 Z1381 91),Z5171,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2401,(R (R Z6738 u34 34) u98 98),Z2401,Z2401⟩,⟨(R u121 Z3132 121),Z7466,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z720 u77 77) u94 94),Z4640,(R (R Z720 u77 77) u94 94),(R (R Z720 u77 77) u94 94)⟩,⟨(R u27 Z1572 27),Z5382,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2484,Z6861,Z2484,Z2484⟩,⟨Z3303,Z7607,Z3303,Z3303⟩⟩,⟨⟨Z909,(R (R Z4797 u8 8) u72 72),Z909,Z909⟩,⟨(R Z1865 u98 98),Z5691,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u120 Z2686 120),Z7193,(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3546,Z7797,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3891,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 Z1158 24),Z4950,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2257,Z6398,Z2257,Z2257⟩,⟨(R u57 Z2948 57),(R Z7371 u77 77),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z578,Z4364,Z578,Z578⟩,⟨(R u27 Z1398 27),Z5261,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2434 u103 103),(R Z6772 u77 77),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3192,Z7486,Z3192,Z3192⟩⟩,⟨⟨(R Z773 u77 77),Z4728,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u30 Z1622 30),Z5419,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2568,Z6882,Z2568,Z2568⟩,⟨Z3352,(R (R Z7733 u34 34) u98 98),Z3352,Z3352⟩⟩,⟨⟨Z934,(R (R Z4816 u8 8) u72 72),Z934,Z934⟩,⟨(R u120 Z2054 120),Z5765,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u101 Z2746 101),Z7221,(R u101 Z2746 101),(R u101 Z2746 101)⟩,⟨Z3645,Z7821,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3754,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1013,(R (R Z4849 u8 8) u72 72),Z1013,Z1013⟩,⟨(R Z2164 u98 98),Z5998,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R u120 Z2833 120),Z7268,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z406,Z4060,Z406,Z406⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z5075,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R u101 Z2307 101),(R (R Z6560 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7403,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z611,Z4472,Z611,Z611⟩,⟨(R (R Z1496 u77 77) u94 94),Z5339,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2454,Z6804,Z2454,Z2454⟩,⟨Z3257,Z7541,Z3257,Z3257⟩⟩,⟨⟨Z809,(R (R Z4755 u8 8) u72 72),Z809,Z809⟩,⟨(R (R Z1791 u33 33) u39 39),Z5510,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2632,Z7094,Z2632,Z2632⟩,⟨Z3441,(R (R Z7753 u34 34) u98 98),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1067 u5 5) u53 53),(R (R Z4867 u8 8) u72 72),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z2221,(R (R Z6194 u34 34) u98 98),Z2221,Z2221⟩,⟨(R u120 Z2896 120),(R Z7307 u77 77),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z491,Z4192,Z491,Z491⟩,⟨(R Z1356 u94 94),Z5127,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2368,Z6658,Z2368,Z2368⟩,⟨Z3093,(R (R Z7450 u34 34) u98 98),Z3093,Z3093⟩⟩,⟨⟨Z675,Z4568,Z675,Z675⟩,⟨(R u30 Z1516 30),Z5365,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2472,(R (R Z6846 u34 34) u98 98),Z2472,Z2472⟩,⟨Z3283,(R (R Z7592 u34 34) u98 98),Z3283,Z3283⟩⟩,⟨⟨(R u65 Z862 65),(R (R Z4778 u8 8) u72 72),(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1837,Z5591,Z1837,Z1837⟩,⟨Z2663,Z7148,Z2663,Z2663⟩,⟨Z3493,Z7769,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z161,Z3861,Z161,Z161⟩,⟨(R u30 (R u24 Z1106 24) 30),(R (R Z4901 u8 8) u72 72),(R u30 (R u24 Z1106 24) 30),(R u30 (R u24 Z1106 24) 30)⟩,⟨Z2237,Z6340,Z2237,Z2237⟩,⟨(R u121 Z2935 121),(R (R (R Z7357 u34 34) u77 77) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4292,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1385 91),Z5181,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2409,(R (R Z6754 u34 34) u98 98),Z2409,Z2409⟩,⟨(R u121 Z3142 121),Z7470,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z733,Z4656,Z733,Z733⟩,⟨(R u91 Z1586 91),Z5394,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2516 121),Z6866,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u120 Z3308 120),Z7613,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z920,(R (R Z4802 u8 8) u72 72),Z920,Z920⟩,⟨Z1869,Z5715,Z1869,Z1869⟩,⟨(R u120 Z2691 120),Z7198,(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3564,Z7801,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u70 Z290 70),(R (R Z3988 u8 8) u72 72),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1188,Z4992,Z1188,Z1188⟩,⟨Z2261,Z6438,Z2261,Z2261⟩,⟨(R u57 Z2952 57),(R Z7376 u77 77),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z588,Z4380,Z588,Z588⟩,⟨(R u27 Z1404 27),Z5313,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2438,Z6779,Z2438,Z2438⟩,⟨Z3205,Z7493,Z3205,Z3205⟩⟩,⟨⟨Z777,(R (R Z4735 u8 8) u72 72),Z777,Z777⟩,⟨Z1651,Z5431,Z1651,Z1651⟩,⟨Z2580,Z7049,Z2580,Z2580⟩,⟨Z3359,(R (R Z7737 u34 34) u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u27 Z954 27),(R (R Z4823 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u121 Z2100 121),Z5776,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z2775 u53 53) u56 56),(R (R Z7248 u34 34) u98 98),(R (R Z2775 u53 53) u56 56),(R (R Z2775 u53 53) u56 56)⟩,⟨Z3689,Z7825,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1031,(R (R Z4853 u8 8) u72 72),Z1031,Z1031⟩,⟨(R Z2169 u98 98),Z6016,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R u120 Z2839 120),Z7275,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R Z455 u77 77),Z4080,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5079,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2325 u77 77),(R (R Z6568 u34 34) u98 98),(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7413 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z615,Z4516,Z615,Z615⟩,⟨(R u30 Z1502 30),Z5344,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2460,Z6813,Z2460,Z2460⟩,⟨Z3262,Z7550,Z3262,Z3262⟩⟩,⟨⟨Z816,(R (R Z4761 u8 8) u72 72),Z816,Z816⟩,⟨(R Z1814 u103 103),Z5530,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2644,Z7106,Z2644,Z2644⟩,⟨Z3447,(R (R Z7757 u34 34) u98 98),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3818,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1089 u69 69),(R (R Z4876 u8 8) u72 72),(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨Z2225,(R (R (R Z6256 u34 34) u77 77) u98 98),Z2225,Z2225⟩,⟨(R u120 (R Z2907 u88 88) 120),(R Z7313 u77 77),(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨Z499,Z4224,Z499,Z499⟩,⟨(R u27 Z1364 27),Z5136,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2377 u102 102),Z6694,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3099,Z7454,Z3099,Z3099⟩⟩,⟨⟨(R u30 Z683 30),Z4588,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u30 Z1521 30),Z5371,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2476,Z6850,Z2476,Z2476⟩,⟨Z3293,(R (R Z7596 u34 34) u98 98),Z3293,Z3293⟩⟩,⟨⟨Z878,(R (R Z4786 u8 8) u72 72),Z878,Z878⟩,⟨Z1851,Z5606,Z1851,Z1851⟩,⟨(R Z2673 u56 56),Z7169,(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3515,Z7779,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z165,Z3866,Z165,Z165⟩,⟨(R u70 Z1127 70),Z4905,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2242,(R (R Z6364 u34 34) u98 98),Z2242,Z2242⟩,⟨(R u121 Z2940 121),(R (R (R Z7361 u34 34) u77 77) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4312,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1390 91),Z5192,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2418,Z6760,Z2418,Z2418⟩,⟨(R u121 Z3150 121),Z7475,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z757,Z4676,Z757,Z757⟩,⟨(R u91 Z1596 91),Z5403,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2532 121),Z6872,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3319,Z7621,Z3319,Z3319⟩⟩,⟨⟨Z924,(R (R Z4807 u8 8) u72 72),Z924,Z924⟩,⟨(R u101 Z1901 101),Z5737,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2729 101),Z7207,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3599,Z7807,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),(R (R Z4004 u8 8) u72 72),(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102)⟩,⟨Z1194,Z5018,Z1194,Z1194⟩,⟨Z2265,(R (R Z6536 u34 34) u98 98),Z2265,Z2265⟩,⟨(R u121 Z2973 121),(R Z7380 u77 77),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z593,Z4400,Z593,Z593⟩,⟨(R u91 Z1424 91),Z5320,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2442,Z6787,Z2442,Z2442⟩,⟨(R Z3209 u94 94),(R (R Z7524 u34 34) u98 98),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z787,(R (R Z4740 u8 8) u72 72),Z787,Z787⟩,⟨(R (R Z1656 u88 88) u94 94),Z5443,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2589,(R Z7065 u77 77),Z2589,Z2589⟩,⟨Z3386,(R (R Z7741 u34 34) u98 98),Z3386,Z3386⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z4827 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2112,Z5793,Z2112,Z2112⟩,⟨Z2788,(R (R Z7252 u34 34) u98 98),Z2788,Z2788⟩,⟨Z3694,Z7833,Z3694,Z3694⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32216 ok32216)
