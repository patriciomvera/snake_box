import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s26602 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539313) (lf 57349) (lf 57349)) (node (lf 106113677893785) (lf 1134999473396514856) (lf 106113677893785) (lf 106113677893785)) (node (lf 8412670170696942895236) (lf 1062958375723958342) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1639378441399517284) (lf 7674737355146901635140) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 92919001325701) (lf 1135014319756378152) (lf 92919001325701) (lf 92919001325701)) (node (lf 1384585) (lf 9150539929242110165056) (lf 1384585) (lf 1384585)) (node (lf 123709085524113) (lf 8191201120230085984264) (lf 123709085524113) (lf 123709085524113)) (lf 2040053)) (node (node (lf 46732801187861) (lf 136352529055856) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515671) (lf 1062924286836965384) (lf 1515671) (lf 1515671)) (node (lf 1117015867118911640) (lf 1062926486464200716) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3514795)) (node (node (lf 33537319477275) (lf 9298275989428408090648) (lf 33537319477275) (lf 33537319477275)) (node (lf 106115557138605) (lf 1062947928685772826) (lf 106115557138605) (lf 106115557138605)) (node (lf 6913024035) (lf 8191291202118238208026) (lf 6913024035) (lf 6913024035)) (lf 3178813))) (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 811043) (lf 136350985551984) (lf 811043) (lf 811043)) (node (lf 44535120453641) (lf 135805524770924) (lf 44535120453641) (lf 44535120453641)) (node (lf 958563) (lf 999913475076243536) (lf 958563) (lf 958563))) (node (node (lf 95118293082253) (lf 954870335466537012) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062952877763625100) (lf 9371900862525073948744) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1744981) (lf 999873892657643528) (lf 1744981) (lf 1744981)) (lf 9372081034554964132026)) (node (node (lf 5838675991) (lf 900805697045331996) (lf 5838675991) (lf 5838675991)) (node (lf 3825541145) (lf 846753699786547212) (lf 3825541145) (lf 3825541145)) (node (lf 15101288661) (lf 8707601874500905631764) (lf 15101288661) (lf 15101288661)) (lf 3195157)) (node (node (lf 10537361549) (lf 1144008873822109724) (lf 10537361549) (lf 10537361549)) (node (lf 4362592303) (lf 1062937480237834272) (lf 4362592303) (lf 4362592303)) (node (lf 15369789605) (lf 846764699466301472) (lf 15369789605) (lf 15369789605)) (lf 3162439))) (node (node (node (lf 9463472261) (lf 138551552508028) (lf 9463472261) (lf 9463472261)) (node (lf 6641602578041397330052) (lf 138546787516462) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646729) (lf 7231790284410349322248) (lf 1646729) (lf 1646729)) (lf 8389599349)) (node (node (lf 10805715081) (lf 963877535526600768) (lf 10805715081) (lf 10805715081)) (node (lf 1482931) (lf 9298276029010826690656) (lf 1482931) (lf 1482931)) (node (lf 14295802005) (lf 6936696424625011425292) (lf 14295802005) (lf 14295802005)) (lf 17114816703)) (node (node (lf 18143619751945) (lf 954873081829687368) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228341787) (lf 1062947927746248716) (lf 4228341787) (lf 4228341787)) (node (lf 1135030266031079580) (lf 891794098670321684) (lf 1135030266031079580) (lf 1135030266031079580)) (lf 3178785)) (node (node (lf 52229017165847) (lf 9150449837458353291292) (lf 52229017165847) (lf 52229017165847)) (node (lf 11806208975238779568160) (lf 1062947929356861476) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892551) (lf 7674692301558441803812) (lf 1892551) (lf 1892551)) (lf 3391829))) (node (node (node (lf 4765048839) (lf 954870333855924252) (lf 4765048839) (lf 4765048839)) (node (lf 22542605918217) (lf 9150449853951027707962) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027432077) (lf 6936696422425988169736) (lf 14027432077) (lf 14027432077)) (lf 16443547861)) (node (node (lf 5570256915) (lf 1135023667417153620) (lf 5570256915) (lf 5570256915)) (node (lf 103915996881045) (lf 806232303356608520) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711950551) (lf 8707709956493916209164) (lf 16711950551) (lf 16711950551)) (lf 70926889525345)) (node (node (lf 32437673631771) (lf 9371648634557661675544) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860061) (lf 999897533499818004) (lf 68723570860061) (lf 68723570860061)) (node (lf 1144036915530088606) (lf 7674584209669826576410) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3244331)) (node (node (lf 53330676293663) (lf 9298275991627431346204) (lf 53330676293663) (lf 53330676293663)) (node (lf 1614019) (lf 891820490371940420) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 1062939680603734052) (lf 1925227) (lf 1925227)) (lf 3457381)))) (node (node (node (node (lf 155655) (lf 3506547) (lf 155655) (lf 155655)) (node (lf 123708011454621) (lf 1116991675178090548) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768226848834) (lf 999913472794427443) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1135037413930598572) (lf 8191291225207982391364) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 6198790635083801870468) (lf 109964250415176) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 163834346553390) (lf 8412724209487914467392) (lf 163834346553390) (lf 163834346553390)) (node (lf 123159329734800) (lf 7674728314962298044424) (lf 123159329734800) (lf 123159329734800)) (lf 8523833451)) (node (node (lf 83418980840616371656237074) (lf 1144050657881211000) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1564823) (lf 135798813884424) (lf 1564823) (lf 1564823)) (node (lf 6376087579) (lf 8707556838504631844884) (lf 6376087579) (lf 6376087579)) (lf 3211529)) (node (node (lf 18143888187405) (lf 7822176177757792567324) (lf 18143888187405) (lf 18143888187405)) (node (lf 139101174472877) (lf 1112479278651703328) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876069) (lf 1062934183045595162) (lf 1876069) (lf 1876069)) (lf 3350935))) (node (node (node (lf 873787397950718084) (lf 83572547936280) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29139809902627) (lf 1144050656337707128) (lf 29139809902627) (lf 29139809902627)) (node (lf 14027399367) (lf 6051162634893771505672) (lf 14027399367) (lf 14027399367)) (lf 111830139851395718072385586)) (node (node (lf 918828891648401540) (lf 1116999922052169780) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12953428113) (lf 1117002666804641864) (lf 12953428113) (lf 12953428113)) (node (lf 1531287650685304852) (lf 7231790286609372577804) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 14020102025499227619388)) (node (node (lf 84023517438318590189256710) (lf 1116978479159509020) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416622761) (lf 882782497342382092) (lf 12416622761) (lf 12416622761)) (node (lf 16980386005) (lf 7674692292762348781588) (lf 16980386005) (lf 16980386005)) (lf 3227927)) (node (node (lf 103914654638221) (lf 7822230220953321111580) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575611) (lf 98417029152800) (lf 12953575611) (lf 12953575611)) (node (lf 15906676933) (lf 882793496485330976) (lf 15906676933) (lf 15906676933)) (lf 3162443))) (node (node (node (lf 10000375941) (lf 878300893584719896) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 7379562419573154644020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 876635) (lf 8707529810309797806088) (lf 876635) (lf 876635)) (lf 8389566565)) (node (node (lf 14027071633) (lf 107215269527616) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 1144052852273938544) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 8707583855704349605900) (lf 1761367) (lf 1761367)) (lf 70927023841393)) (node (node (lf 10330428900450345598996) (lf 1026943870007279712) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 105016045559963) (lf 806229005626982420) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690034775) (lf 8707863083279293595668) (lf 53332690034775) (lf 53332690034775)) (lf 3326241)) (node (node (lf 12819112095) (lf 9150539909450900865052) (lf 12819112095) (lf 12819112095)) (node (lf 11806492703664705568800) (lf 1112497972228702268) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15504023721) (lf 7305793448880598712356) (lf 15504023721) (lf 15504023721)) (lf 3408215))) (node (node (node (lf 1368199) (lf 1135014318951071772) (lf 1368199) (lf 1368199)) (node (lf 10920724715757726105608) (lf 1116994970223247418) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1941709) (lf 8707583853505326350344) (lf 1941709) (lf 1941709)) (lf 991351)) (node (node (lf 14161191059) (lf 1026943873429831776) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 1112492471180820488) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950549) (lf 8191237151226128269324) (lf 16711950549) (lf 16711950549)) (lf 70926621089857)) (node (node (lf 10404368998033204142098) (lf 810742501127651352) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570810909) (lf 806232304564568090) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010329633) (lf 7674692296060883664922) (lf 70925010329633) (lf 70925010329633)) (lf 3457327)) (node (node (lf 10625612834976808796184) (lf 9371846796239801221150) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1613893) (lf 936856486645727300) (lf 1613893) (lf 1613893)) (node (lf 876643) (lf 8707746011679214305340) (lf 876643) (lf 876643)) (lf 3424615)))) (node (node (node (node (lf 548899) (lf 3408249) (lf 548899) (lf 548899)) (node (lf 8265006124671624773784) (lf 1144016571477246010) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 127008023060679) (lf 1062963873282097232) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114685671) (lf 1062957272789778500) (lf 17114685671) (lf 17114685671))) (node (node (lf 7379454317793767399558) (lf 13087637616) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15906218149) (lf 9371954901322555981888) (lf 15906218149) (lf 15906218149)) (node (lf 5704933395) (lf 7674737322161552801800) (lf 5704933395) (lf 5704933395)) (lf 16980599019)) (node (node (lf 6641530511650192507012) (lf 810731505474502680) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515577) (lf 806229005090111500) (lf 1515577) (lf 1515577)) (node (lf 1794259) (lf 7305631310497920057364) (lf 1794259) (lf 1794259)) (lf 3178765)) (node (node (lf 10478020867438799962132) (lf 837764099160358940) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 139100905971869) (lf 891800691847618592) (lf 139100905971869) (lf 139100905971869)) (node (lf 64328745918501) (lf 7674584212968361459744) (lf 64328745918501) (lf 64328745918501)) (lf 3522881))) (node (node (node (lf 2483101701) (lf 105562780491840) (lf 2483101701) (lf 2483101701)) (node (lf 10773132748219717271556) (lf 954868679756480558) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14027399365) (lf 7674476113383164837896) (lf 14027399365) (lf 14027399365)) (lf 2023603)) (node (node (lf 10604380294) (lf 954870335869190202) (lf 10604380294) (lf 10604380294)) (node (lf 11544101008) (lf 9372062992111659581512) (lf 11544101008) (lf 11544101008)) (node (lf 14295916741) (lf 5903651734897633214476) (lf 14295916741) (lf 14295916741)) (lf 16980549869)) (node (node (lf 14429659287) (lf 864790094165835828) (lf 14429659287) (lf 14429659287)) (node (lf 12953526425) (lf 891789696731340812) (lf 12953526425) (lf 12953526425)) (node (lf 16980385949) (lf 7305793440084505690132) (lf 16980385949) (lf 16980385949)) (lf 3490073)) (node (node (lf 10537312397) (lf 9150395794262824747036) (lf 10537312397) (lf 10537312397)) (node (lf 17114325179) (lf 1112496871106445348) (lf 17114325179) (lf 17114325179)) (node (lf 15369543845) (lf 891800695740088352) (lf 15369543845) (lf 15369543845)) (lf 3293515))) (node (node (node (lf 13221666949) (lf 107212585173016) (lf 13221666949) (lf 13221666949)) (node (lf 3154452519) (lf 9371810779537410097204) (lf 3154452519) (lf 3154452519)) (node (lf 1925325) (lf 6936669400828223897608) (lf 1925325) (lf 1925325)) (lf 7852564533)) (node (node (lf 14026940557) (lf 1008916280780783688) (lf 14026940557) (lf 14026940557)) (node (lf 33538661720085) (lf 129754385539180) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967038163) (lf 7305649320498383061004) (lf 14967038163) (lf 14967038163)) (lf 70927023808609)) (node (node (lf 10805780629) (lf 702645107840745496) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150620029082) (lf 846775146168942612) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105784551419033653416149022) (lf 7231844337501482516506) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326245)) (node (node (lf 14966579355) (lf 8412724189696705167388) (lf 14966579355) (lf 14966579355)) (node (lf 12953559225) (lf 1112503469786923068) (lf 12953559225) (lf 12953559225)) (node (lf 16711983305) (lf 882795695508586532) (lf 16711983305) (lf 16711983305)) (lf 3162463))) (node (node (node (lf 1122313) (lf 1008913529518686238) (lf 1122313) (lf 1122313)) (node (lf 11342766245) (lf 7822320312737077985344) (lf 11342766245) (lf 11342766245)) (node (lf 6376005711) (lf 7305649318299359805448) (lf 6376005711) (lf 6376005711)) (lf 2040055)) (node (node (lf 1220629) (lf 1135030264486920288) (lf 1220629) (lf 1220629)) (node (lf 516153) (lf 1112497968739041288) (lf 516153) (lf 516153)) (node (lf 16711950537) (lf 8191246158425383026700) (lf 16711950537) (lf 16711950537)) (lf 3195139)) (node (node (lf 837756402579759250) (lf 7379508360984463310872) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11658900736126696718364) (lf 1112492472388780058) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15101321377) (lf 7674728324857902694426) (lf 15101321377) (lf 15101321377)) (lf 3522869)) (node (node (lf 10625756967207516225560) (lf 8265006128515753967656) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 11953940559313576148996) (lf 1062957276212330564) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846266603) (lf 8707755018878469062716) (lf 16846266603) (lf 16846266603)) (lf 3195245)))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 1026943871886327904) (lf 1335331) (lf 1335331)) (node (lf 1035945575395639430) (lf 122057804218462) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2080998) (lf 8707863110767084290118) (lf 2080998) (lf 2080998))) (node (node (lf 17985282052) (lf 837768491234181172) (lf 17985282052) (lf 17985282052)) (node (lf 103915460010125) (lf 1144019866925006912) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916691) (lf 8191291192222633558024) (lf 14295916691) (lf 14295916691)) (lf 17114816731)) (node (node (lf 7822230220957683957892) (lf 94568470151196) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120639541) (lf 720652914179440652) (lf 8120639541) (lf 8120639541)) (node (lf 16846151899) (lf 7231862348601457147924) (lf 16846151899) (lf 16846151899)) (lf 3293453)) (node (node (lf 10805813403) (lf 1026915283510263836) (lf 10805813403) (lf 10805813403)) (node (lf 9298010295745849426076) (lf 936836688792412192) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13134604253569890156580) (lf 7305757417884556427296) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3227973))) (node (node (node (lf 4630618117) (lf 123158389719136) (lf 4630618117) (lf 4630618117)) (node (lf 99517413531813) (lf 1135012667535654958) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490495625) (lf 5682263782215928414216) (lf 13490495625) (lf 13490495625)) (lf 1859763)) (node (node (lf 9731940489) (lf 1135014320964337722) (lf 9731940489) (lf 9731940489)) (node (lf 434227) (lf 9150593984532266614870) (lf 434227) (lf 434227)) (node (lf 1745093) (lf 7674539165976971395084) (lf 1745093) (lf 1745093)) (lf 1139548161054703804)) (node (node (lf 1253401) (lf 1116991673299042356) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 936847138179645452) (lf 1531963) (lf 1531963)) (node (lf 16980222109) (lf 882786899415564308) (lf 16980222109) (lf 16980222109)) (lf 3277083)) (node (node (lf 1302559) (lf 7822284264148849655836) (lf 1302559) (lf 1302559)) (node (lf 70922862583869) (lf 936838890433151012) (lf 70922862583869) (lf 70922862583869)) (node (lf 1892455) (lf 8707863089876363362336) (lf 1892455) (lf 1892455)) (lf 3244369))) (node (node (node (lf 1543577607) (lf 878300893853155356) (lf 1543577607) (lf 1543577607)) (node (lf 6912598055) (lf 1116991671688364084) (lf 6912598055) (lf 6912598055)) (node (lf 128657491853506) (lf 8191047997842755108872) (lf 128657491853506) (lf 128657491853506)) (lf 16712114357)) (node (node (lf 1204243) (lf 1144024269602144328) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 1112466082901360648) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430036119) (lf 7231970430594467725324) (lf 14430036119) (lf 14430036119)) (lf 70927023611969)) (node (node (lf 12416458905) (lf 7379400274593406222360) (lf 12416458905) (lf 12416458905)) (node (lf 35738222026781) (lf 891811142442729492) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202699579551) (lf 720660611364814874) (lf 140202699579551) (lf 140202699579551)) (lf 3506473)) (node (node (lf 1318945) (lf 1026906484464451612) (lf 1318945) (lf 1318945)) (node (lf 565315) (lf 103366106546236) (lf 565315) (lf 565315)) (node (lf 136354878750888) (lf 8191291207615796346916) (lf 136354878750888) (lf 136354878750888)) (lf 3490145))) (node (node (node (lf 9740205143286557491204) (lf 107213927809064) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1384613) (lf 9150485886046581620800) (lf 1384613) (lf 1384613)) (node (lf 1513262256791076936) (lf 738665114269679624) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2039929)) (node (node (lf 46732801122323) (lf 1135032463510175844) (lf 46732801122323) (lf 46732801122323)) (node (lf 93696104730989123072213014) (lf 1112503466297262088) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1008923978503880856) (lf 8707800028486463782924) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3318163)) (node (node (lf 981886983952621714) (lf 8265006119719660945432) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103916399665325) (lf 1112497969947000858) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101206689) (lf 7674737332057157451802) (lf 15101206689) (lf 15101206689)) (lf 3522871)) (node (node (lf 123705863954585) (lf 9371846801737359360040) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377182341) (lf 1112503470458011718) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129722712165) (lf 936852085176664124) (lf 62129722712165) (lf 62129722712165)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 155653) (lf 155653)) (node (lf 123705863938201) (lf 123156845821998) (lf 123705863938201) (lf 123705863938201)) (node (lf 8412670172895966150788) (lf 1062958371697426502) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1639378441600868452) (lf 8191246189211708604484) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 92919001391241) (lf 107214464712756) (lf 92919001391241) (lf 92919001391241)) (node (lf 3959808035) (lf 9298113881832055013440) (lf 3959808035) (lf 3959808035)) (node (lf 123159329734856) (lf 8707709954294892953608) (lf 123159329734856) (lf 123159329734856)) (lf 2039993)) (node (node (lf 46732801122309) (lf 138551552344176) (lf 46732801122309) (lf 46732801122309)) (node (lf 1564851) (lf 1112518859460280328) (lf 1564851) (lf 1564851)) (node (lf 1794139) (lf 6936669407425293664276) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 15944730714125) (lf 6641539521041959993372) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557138589) (lf 1112518860668239898) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504023779) (lf 8707800036183045177370) (lf 15504023779) (lf 15504023779)) (lf 3195197))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 138550008840304) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 5460866824533992112136) (lf 44535120437257) (lf 44535120437257)) (node (lf 958515) (lf 1062963869859545168) (lf 958515) (lf 958515))) (node (node (lf 112711552966797) (lf 1008913530995081268) (lf 112711552966797) (lf 112711552966797)) (node (lf 166030416928806) (lf 9150593976835685220424) (lf 166030416928806) (lf 166030416928806)) (node (lf 46734814781461) (lf 1062924287440945160) (lf 46734814781461) (lf 46734814781461)) (lf 2072701)) (node (node (lf 5838659603) (lf 954848892573876252) (lf 5838659603) (lf 5838659603)) (node (lf 8120639529) (lf 846775145632071692) (lf 8120639529) (lf 8120639529)) (node (lf 16980386011) (lf 738671711339446292) (lf 16980386011) (lf 16980386011)) (lf 3227925)) (node (node (lf 12684861595) (lf 6862999529118679597084) (lf 12684861595) (lf 12684861595)) (node (lf 4362592287) (lf 1062947929088426016) (lf 4362592287) (lf 4362592287)) (node (lf 130307497681093) (lf 7305793446681575456800) (lf 130307497681093) (lf 130307497681093)) (lf 3211591))) (node (node (node (lf 10000343173) (lf 702645109250031640) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113757855906) (lf 7084387492795500675124) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 745551) (lf 7305577260705321746440) (lf 745551) (lf 745551)) (lf 8121131109)) (node (node (lf 1187977) (lf 1008913531800387648) (lf 1187977) (lf 1187977)) (node (lf 1532083) (lf 9372063005305799114848) (lf 1532083) (lf 1532083)) (node (lf 16443416773) (lf 7231844329804901122060) (lf 16443416773) (lf 16443416773)) (lf 17114587327)) (node (node (lf 31338296188949) (lf 1008916277358231624) (lf 31338296188949) (lf 31338296188949)) (node (lf 67624193450011) (lf 1112518859728715788) (lf 67624193450011) (lf 67624193450011)) (node (lf 1135026967093543068) (lf 8191291198819703324692) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 3211553)) (node (node (lf 10551960982613844549654) (lf 8265042150715703230492) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 11806492703664705601592) (lf 882808893070671932) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892519) (lf 8191201135623248773156) (lf 1892519) (lf 1892519)) (lf 3490133))) (node (node (node (lf 1122439) (lf 1008913529384468508) (lf 1122439) (lf 1122439)) (node (lf 31338833158153) (lf 9298023806540972556346) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679557) (lf 7231844327605877866504) (lf 1679557) (lf 1679557)) (lf 16443547829)) (node (node (lf 82814444134824463330082835) (lf 1144030866671910996) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702859460757) (lf 806234502379896840) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101255833) (lf 846753704350023692) (lf 15101255833) (lf 15101255833)) (lf 70926889525313)) (node (node (lf 50031738724379) (lf 6641539518842936737816) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738221977629) (lf 1062947928283119636) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843297) (lf 8191093043734633545754) (lf 1843297) (lf 1843297)) (lf 3309867)) (node (node (lf 35736342732825) (lf 7084360459103108497438) (lf 35736342732825) (lf 35736342732825)) (node (lf 1630403) (lf 891820486345408580) (lf 1630403) (lf 1630403)) (node (lf 7315742819) (lf 7305793462074738245692) (lf 7315742819) (lf 7315742819)) (lf 3506533)))) (node (node (node (node (lf 286727) (lf 3539315) (lf 286727) (lf 286727)) (node (lf 123705863905425) (lf 1144013272942362676) (lf 123705863905425) (lf 123705863905425)) (node (lf 98530627489893313900199942) (lf 999913478498795600) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1067481769849749676) (lf 8707800059272789360708) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7379382255801213173892) (lf 116561320181844) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 163834346553378) (lf 1008911877164236864) (lf 163834346553378) (lf 163834346553378)) (node (lf 123159329702032) (lf 8191237149027105013768) (lf 123159329702032) (lf 123159329702032)) (lf 8255266875)) (node (node (lf 83418980840616371656237060) (lf 1144052856904466556) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 2023615) (lf 666609714087493644) (lf 2023615) (lf 2023615)) (node (lf 6107586587) (lf 693635715065659412) (lf 6107586587) (lf 6107586587)) (lf 3227913)) (node (node (lf 33537319477269) (lf 9150341751067296202780) (lf 33537319477269) (lf 33537319477269)) (node (lf 139101174472861) (lf 846775146974248992) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930162520133) (lf 6936714450018637217824) (lf 59930162520133) (lf 59930162520133)) (lf 3375425))) (node (node (node (lf 1089541) (lf 13087637648) (lf 1089541) (lf 1089541)) (node (lf 55528088969251) (lf 1144052855360962684) (lf 55528088969251) (lf 55528088969251)) (node (lf 1646791) (lf 6936606350433440595976) (lf 1646791) (lf 1646791)) (lf 2056437)) (node (node (lf 918828892453732493) (lf 1135014320561684532) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12953395345) (lf 1135017065582559304) (lf 12953395345) (lf 12953395345)) (node (lf 12544308434414017740820) (lf 7674512144379207122956) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16980599021)) (node (node (lf 10268893331) (lf 109962706681928) (lf 10268893331) (lf 10268893331)) (node (lf 12416622745) (lf 882803942651101196) (lf 12416622745) (lf 12416622745)) (node (lf 15101239453) (lf 8191201126827155750932) (lf 15101239453) (lf 15101239453)) (lf 3375385)) (node (node (lf 10805813389) (lf 8264952078723155656732) (lf 10805813389) (lf 10805813389)) (node (lf 12953575583) (lf 846775147242684452) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 7674737335355692335136) (lf 15906676901) (lf 15906676901)) (lf 3195211))) (node (node (node (lf 11074117765) (lf 878307490654584856) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113757855876) (lf 8265006135112823734324) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1486246157188972610) (lf 666607520231620616) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 8389566549)) (node (node (lf 1712273) (lf 1116999922857476160) (lf 1712273) (lf 1712273)) (node (lf 33538930286629) (lf 9372081032898448162936) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232641372183) (lf 720652914783420428) (lf 52232641372183) (lf 52232641372183)) (lf 70927023841377)) (node (node (lf 10330428896601853558792) (lf 123154966904928) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001394393243) (lf 806232304161914900) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332690001951) (lf 1062930884510711828) (lf 53332690001951) (lf 53332690001951)) (lf 3195173)) (node (node (lf 14966595743) (lf 9371900838335818137628) (lf 14966595743) (lf 14966595743)) (node (lf 11806492703664571351072) (lf 936852081955274803) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 16711999689) (lf 7674728330355460833316) (lf 16711999689) (lf 16711999689)) (lf 3424599))) (node (node (node (lf 1630343) (lf 878300893987373086) (lf 1630343) (lf 1630343)) (node (lf 1333096278779019272) (lf 1135009369001164858) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1679501) (lf 720650715760164872) (lf 1679501) (lf 1679501)) (lf 1040503)) (node (node (lf 10403111059) (lf 123152819290179) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 882803942382665736) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101239449) (lf 8707745985290935238668) (lf 15101239449) (lf 15101239449)) (lf 70926620958785)) (node (node (lf 10404369013426501156891) (lf 1008900884732313624) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11658630518499585720348) (lf 1112477079225761818) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 70925010214945) (lf 8707709964190497603610) (lf 70925010214945) (lf 70925010214945)) (lf 3391797)) (node (node (lf 10625756950164884652056) (lf 1008900885806055464) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 55531042054213) (lf 936856482619195460) (lf 55531042054213) (lf 55531042054213)) (node (lf 1007723) (lf 882808889648119868) (lf 1007723) (lf 1007723)) (lf 3457383)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424633) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8265006124671624773776) (lf 1008911881190768704) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1035945575462789314) (lf 114361222824016) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 17047568614) (lf 8191291226307494019142) (lf 17047568614) (lf 17047568614))) (node (node (lf 7379454317793767399556) (lf 136352529481848) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12684992653) (lf 9371972915721065496640) (lf 12684992653) (lf 12684992653)) (node (lf 6107619411) (lf 8191246156226359771144) (lf 6107619411) (lf 6107619411)) (lf 16980599003)) (node (node (lf 7822122132367603810436) (lf 837753103238774808) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362543157) (lf 1112473779751305228) (lf 4362543157) (lf 4362543157)) (node (lf 2056411) (lf 7674566191972782178324) (lf 2056411) (lf 2056411)) (lf 3195149)) (node (node (lf 10478020867438799962124) (lf 900814493943660572) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 139100905906333) (lf 891811143248035872) (lf 139100905906333) (lf 139100905906333)) (node (lf 59930162274341) (lf 8707601881097975398432) (lf 59930162274341) (lf 59930162274341)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 107215269789760) (lf 4630585349) (lf 4630585349)) (node (lf 10773348921001831055364) (lf 1008911876090232878) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027399365) (lf 8190984947447971807240) (lf 14027399365) (lf 14027399365)) (lf 2056403)) (node (node (lf 1179782) (lf 1008913531397734458) (lf 1179782) (lf 1179782)) (node (lf 12886311056) (lf 9372081006510169096264) (lf 12886311056) (lf 12886311056)) (node (lf 14295916693) (lf 6936669403027247153164) (lf 14295916693) (lf 14295916693)) (lf 139104664527037)) (node (node (lf 14429642899) (lf 900818891184865332) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 891811141905858572) (lf 16711688377) (lf 16711688377)) (node (lf 16980287693) (lf 7674728321559367811092) (lf 16980287693) (lf 16980287693)) (lf 3162395)) (node (node (lf 12684861589) (lf 9371756723147742019612) (lf 12684861589) (lf 12684861589)) (node (lf 17114325151) (lf 891811143516471332) (lf 17114325151) (lf 17114325151)) (node (lf 134706081079493) (lf 8191291205416773091360) (lf 134706081079493) (lf 134706081079493)) (lf 3342667))) (node (node (node (lf 13221798021) (lf 1116999920173121560) (lf 13221798021) (lf 13221798021)) (node (lf 6912548903) (lf 9371846808334429126708) (lf 6912548903) (lf 6912548903)) (node (lf 1794243) (lf 7231817306008113594376) (lf 1794243) (lf 1794243)) (lf 7852433461)) (node (node (lf 10805715081) (lf 109964249923656) (lf 10805715081) (lf 10805715081)) (node (lf 93091568025198314593337380) (lf 12013535351) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134471) (lf 7674584201973245181964) (lf 14430134471) (lf 14430134471)) (lf 70927023808577)) (node (node (lf 10268876937) (lf 6641530511643681980440) (lf 10268876937) (lf 10268876937)) (node (lf 1126003273486450842) (lf 846758101792555028) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 105785658228184424664121374) (lf 7305631313796454940698) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3375401)) (node (node (lf 14966579351) (lf 1008892085954936860) (lf 14966579351) (lf 14966579351)) (node (lf 12953559201) (lf 1062952878165819452) (lf 12953559201) (lf 12953559201)) (node (lf 16711983273) (lf 7674737337554715590692) (lf 16711983273) (lf 16711983273)) (lf 3211615))) (node (node (node (lf 22541666164743) (lf 107212987826206) (lf 22541666164743) (lf 22541666164743)) (node (lf 1384615) (lf 7896107289032050409536) (lf 1384615) (lf 1384615)) (node (lf 6375989319) (lf 7674584199774221926408) (lf 6375989319) (lf 6375989319)) (lf 2089207)) (node (node (lf 29138736029715) (lf 1144037463741677664) (lf 29138736029715) (lf 29138736029715)) (node (lf 466983) (lf 936823494652878856) (lf 466983) (lf 466983)) (node (lf 15101141145) (lf 8707754992490189996044) (lf 15101141145) (lf 15101141145)) (lf 3227907)) (node (node (lf 981871590655615122) (lf 8264952076524132401176) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115557187765) (lf 882803943590625306) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101321425) (lf 8191237158922709663770) (lf 15101321425) (lf 15101321425)) (lf 3359031)) (node (node (lf 10625756967207516209176) (lf 9150449844055423057960) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 11953940565910645915652) (lf 107764153057348) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925347) (lf 891816088902877244) (lf 1925347) (lf 1925347)) (lf 3244397)))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 123156845953120) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 129750962896947) (lf 1646665) (lf 1646665)) (node (lf 70926084186193) (lf 999907977518104646) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 17985404941) (lf 878304193998700596) (lf 17985404941) (lf 17985404941)) (node (lf 130304812884133) (lf 9298276011418640646208) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698602707) (lf 8707800026287440527368) (lf 14698602707) (lf 14698602707)) (lf 17114816699)) (node (node (lf 7822230220957885309060) (lf 810733704497758236) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362543145) (lf 1112477078286237708) (lf 4362543145) (lf 4362543145)) (node (lf 14967070875) (lf 7305649324896429572116) (lf 14967070875) (lf 14967070875)) (lf 3326221)) (node (node (lf 86322065875085) (lf 94568469889052) (lf 86322065875085) (lf 86322065875085)) (node (lf 9298023808193998979228) (lf 936847139521822752) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13134604257418382180388) (lf 7674692299359418548256) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3260741))) (node (node (node (lf 2483200005) (lf 125357412974692) (lf 2483200005) (lf 2483200005)) (node (lf 125906229469349) (lf 1144024264971190318) (lf 125906229469349) (lf 125906229469349)) (node (lf 1712329) (lf 5903624711100845686792) (lf 1712329) (lf 1712329)) (lf 1728691)) (node (node (lf 10805715085) (lf 1144021520219095098) (lf 10805715085) (lf 10805715085)) (node (lf 483379) (lf 1117015860944175200) (lf 483379) (lf 483379)) (node (lf 2007253) (lf 8707556834106585333772) (lf 2007253) (lf 2007253)) (lf 2089087)) (node (node (lf 18143619768341) (lf 1008908580776837178) (lf 18143619768341) (lf 18143619768341)) (node (lf 4228358203) (lf 1112503466565697548) (lf 4228358203) (lf 4228358203)) (node (lf 1135030266031145164) (lf 7674737328758622568468) (lf 1135030266031145164) (lf 1135030266031145164)) (lf 3293467)) (node (node (lf 18144022454295) (lf 8265006121918684200988) (lf 18144022454295) (lf 18144022454295)) (node (lf 70922862567481) (lf 1112503468176310308) (lf 70922862567481) (lf 70922862567481)) (node (lf 1612353544697692198) (lf 1062937481580478496) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3260753))) (node (node (node (lf 2617319431) (lf 878304192388087836) (lf 2617319431) (lf 2617319431)) (node (lf 15503532199) (lf 1144013269855240244) (lf 15503532199) (lf 15503532199)) (node (lf 14027432133) (lf 8707556831907562078216) (lf 14027432133) (lf 14027432133)) (lf 16980549861)) (node (node (lf 1543675923) (lf 1008922877850550356) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 806225706286743560) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 7305757406889440149516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926889590897)) (node (node (lf 12416393353) (lf 7822122132363240767512) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311931) (lf 936847138716516372) (lf 68723839311931) (lf 68723839311931)) (node (lf 1144037465621479638) (lf 6936714446720102334490) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3522857)) (node (node (lf 53328528793629) (lf 9150611967044938924060) (lf 53328528793629) (lf 53328528793629)) (node (lf 581699) (lf 103362683920444) (lf 581699) (lf 581699)) (node (lf 126459139653800) (lf 8707800041680603316260) (lf 126459139653800) (lf 126459139653800)) (lf 3514795))) (node (node (node (lf 9740205152082650513412) (lf 878307491728326696) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12416524453) (lf 9371846814931498893376) (lf 12416524453) (lf 12416524453)) (node (lf 1513271052884099144) (lf 7231970428395444469768) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 13872528070710259515448)) (node (node (lf 29139004497941) (lf 1144039662764933220) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515699) (lf 999897532694511624) (lf 1515699) (lf 1515699)) (node (lf 1117015867253227672) (lf 936825696897597452) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3326211)) (node (node (lf 1286173) (lf 9371846792941266337816) (lf 1286173) (lf 1286173)) (node (lf 139100906021045) (lf 936847139119169562) (lf 139100906021045) (lf 139100906021045)) (node (lf 6913040483) (lf 8191246166121964421146) (lf 6913040483) (lf 6913040483)) (lf 3359035)) (node (node (lf 106113677910161) (lf 1008898683024703528) (lf 106113677910161) (lf 106113677910161)) (node (lf 8412670172896167502018) (lf 999907980940656710) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 68727060930661) (lf 8707863105269526151228) (lf 68727060930661) (lf 68727060930661)) (lf 3375473))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 286725) (lf 286725)) (node (lf 106113677893777) (lf 837768498280611892) (lf 106113677893777) (lf 106113677893777)) (node (lf 1630279) (lf 108863664685126) (lf 1630279) (lf 1630279)) (node (lf 139104127639781) (lf 8707755023276515573828) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 110511187435657) (lf 102266124656698) (lf 110511187435657) (lf 110511187435657)) (node (lf 163831125229602) (lf 8265105220901695832128) (lf 163831125229602) (lf 163831125229602)) (node (lf 1008921229187940496) (lf 846751505326768136) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2056315)) (node (node (lf 83417800140907063963435012) (lf 139651063988336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466535) (lf 98415418540040) (lf 1466535) (lf 1466535)) (node (lf 6376087635) (lf 7231817312605183361044) (lf 6376087635) (lf 6376087635)) (lf 3383707)) (node (node (lf 33537051025429) (lf 8264852999531353325596) (lf 33537051025429) (lf 33537051025429)) (node (lf 139101174472885) (lf 135800021843994) (lf 139101174472885) (lf 139101174472885)) (node (lf 15772475619) (lf 936833393478991898) (lf 15772475619) (lf 15772475619)) (lf 3277117))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 139649520484464) (lf 15235063971) (lf 15235063971)) (node (lf 13490512069) (lf 5682227753418909384712) (lf 13490512069) (lf 13490512069)) (node (lf 811091) (lf 1062971566440939614) (lf 811091) (lf 811091))) (node (node (lf 774704907479523460) (lf 1026927929504596020) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12953428137) (lf 9371954905720602493000) (lf 12953428137) (lf 12953428137)) (node (lf 64327135043605) (lf 6051198665889813790732) (lf 64327135043605) (lf 64327135043605)) (lf 68727732019261)) (node (node (lf 5838725143) (lf 1026906486611935260) (lf 5838725143) (lf 5838725143)) (node (lf 8120639513) (lf 846753703746043916) (lf 8120639513) (lf 8120639513)) (node (lf 16980336797) (lf 7231970434992514236436) (lf 16980336797) (lf 16980336797)) (lf 3277077)) (node (node (lf 88521223348365) (lf 7084360458003596869660) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228341807) (lf 1062937480976498720) (lf 4228341807) (lf 4228341807)) (node (lf 125909316706469) (lf 7674728328156437577760) (lf 125909316706469) (lf 125909316706469)) (lf 3227975))) (node (node (node (lf 11074084997) (lf 878287699444989976) (lf 11074084997) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 8412553066105004310580) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 876623) (lf 7674512142180183867400) (lf 876623) (lf 876623)) (lf 8121131093)) (node (node (lf 14026940553) (lf 1026927930309902400) (lf 14026940553) (lf 14026940553)) (node (lf 1466531) (lf 1135043453861691504) (lf 1466531) (lf 1466531)) (node (lf 14295802005) (lf 7305631306099873546252) (lf 14295802005) (lf 14295802005)) (lf 1148555360443547838)) (node (node (lf 31337759285257) (lf 109960827371592) (lf 31337759285257) (lf 31337759285257)) (node (lf 8254873627) (lf 98415686975500) (lf 8254873627) (lf 8254873627)) (node (lf 1135030265628426396) (lf 8707800032884510294036) (lf 1135030265628426396) (lf 1135030265628426396)) (lf 3244321)) (node (node (lf 10805829787) (lf 9371846795140289593372) (lf 10805829787) (lf 10805829787)) (node (lf 96718788228421268288241696) (lf 1112496872717058108) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16711999717) (lf 8707709969688055742500) (lf 16711999717) (lf 16711999717)) (lf 3539285))) (node (node (node (lf 13355786375) (lf 107212853608476) (lf 13355786375) (lf 13355786375)) (node (lf 1333096278779019300) (lf 9371846811632964010042) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 15906480325) (lf 7305631303900850290696) (lf 15906480325) (lf 15906480325)) (lf 16443416757)) (node (node (lf 10134659219) (lf 117660831318102) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 1112479277041090568) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430052505) (lf 7305793435686459179020) (lf 14430052505) (lf 14430052505)) (lf 70926889394241)) (node (node (lf 50031738707987) (lf 6641584554839210524696) (lf 50031738707987) (lf 50031738707987)) (node (lf 68723839311925) (lf 1112518860265586708) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010329681) (lf 738675009874329626) (lf 70925010329681) (lf 70925010329681)) (lf 3359023)) (node (node (lf 53328528777241) (lf 8265006123018195828766) (lf 53328528777241) (lf 53328528777241)) (node (lf 1728707) (lf 1112497972765573188) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 7674728343549600366652) (lf 8255283307) (lf 8255283307)) (lf 3359079)))) (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (node (lf 123708011454609) (lf 1008908582655885370) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217785703672605851654) (lf 999913474472263760) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135037413930401964) (lf 936856483223175236) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7379454313395251101828) (lf 123158389948512) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12684992677) (lf 9150593972437638709312) (lf 12684992677) (lf 12684992677)) (node (lf 5839167571) (lf 8707745983091911983112) (lf 5839167571) (lf 5839167571)) (lf 8255135803)) (node (node (lf 99516339658901) (lf 702645114417414168) (lf 99516339658901) (lf 99516339658901)) (node (lf 1368215) (lf 806225706555179020) (lf 1368215) (lf 1368215)) (node (lf 8255135771) (lf 6936696429023057936404) (lf 8255135771) (lf 8255135771)) (lf 3260681)) (node (node (lf 33537319477261) (lf 94568469348380) (lf 33537319477261) (lf 33537319477261)) (node (lf 103915996946589) (lf 1112492472791433248) (lf 103915996946589) (lf 103915996946589)) (node (lf 55531981545509) (lf 7231862355198526914592) (lf 55531981545509) (lf 55531981545509)) (lf 3408193))) (node (node (node (lf 872488965) (lf 98965710725172) (lf 872488965) (lf 872488965)) (node (lf 55528894275619) (lf 1008905279020367918) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490512009) (lf 7231754255613330292744) (lf 13490512009) (lf 13490512009)) (lf 2007251)) (node (node (lf 918828892453707908) (lf 1144021519816441908) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105564660367504) (lf 1144024264971518024) (lf 105564660367504) (lf 105564660367504)) (node (lf 1531287650685190164) (lf 8707529812508821061644) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 139105067180221)) (node (node (lf 10671562903) (lf 9664593966) (lf 10671562903) (lf 10671562903)) (node (lf 16711622837) (lf 882782500765073420) (lf 16711622837) (lf 16711622837)) (node (lf 16980385997) (lf 8707709960891962720276) (lf 16980385997) (lf 16980385997)) (lf 3408153)) (node (node (lf 12684894365) (lf 8412526031313100505116) (lf 12684894365) (lf 12684894365)) (node (lf 17114341567) (lf 1112492473059868708) (lf 17114341567) (lf 17114341567)) (node (lf 16443547845) (lf 8191246169420499304480) (lf 16443547845) (lf 16443547845)) (lf 3244363))) (node (node (node (lf 13221601413) (lf 954870333587488792) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 864790092018352180) (lf 1368103) (lf 1368103)) (node (lf 1679555) (lf 5903651732698609958920) (lf 1679555) (lf 1679555)) (lf 8389566517)) (node (node (lf 9731940489) (lf 1135014321366990912) (lf 9731940489) (lf 9731940489)) (node (lf 33538930286613) (lf 98417029079072) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104422856248672278) (lf 6936714439023520940044) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 70927023841345)) (node (node (lf 10268893333) (lf 6198808653873847435288) (lf 10268893333) (lf 10268893333)) (node (lf 855787295844221082) (lf 806234503185203220) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701855) (lf 6051252716781923729434) (lf 69825498701855) (lf 69825498701855)) (lf 3227941)) (node (node (lf 10671579287) (lf 8265105201110486532124) (lf 10671579287) (lf 10671579287)) (node (lf 12953575613) (lf 936852088599216188) (lf 12953575613) (lf 12953575613)) (node (lf 16711999657) (lf 8191237164420267802660) (lf 16711999657) (lf 16711999657)) (lf 3473751))) (node (node (node (lf 13355901063) (lf 878307491057238046) (lf 13355901063) (lf 13355901063)) (node (lf 1333096278779002888) (lf 1144016568390123578) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 15906480269) (lf 6936714436824497684488) (lf 15906480269) (lf 15906480269)) (lf 974951)) (node (node (lf 14161240211) (lf 123158389456992) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 1112496869227397128) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711852233) (lf 882782501369053196) (lf 16711852233) (lf 16711852233)) (lf 70926084087873)) (node (node (lf 10404369013426366930962) (lf 1026915283241828376) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 11658900736126696767516) (lf 806234503587856410) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1585337444088922144) (lf 846761400931418138) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3473717)) (node (node (lf 87046201075363972919820312) (lf 8264952085320225423400) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 11953940565910847266882) (lf 1112503470323793988) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1941739) (lf 7674737350748855124028) (lf 1941739) (lf 1941739)) (lf 3506535)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624741008) (lf 1144019870012129344) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 963880284776317062) (lf 135803645722704) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1917158) (lf 8707800060372300988486) (lf 1917158) (lf 1917158))) (node (node (lf 1155085) (lf 138551552737404) (lf 1155085) (lf 1155085)) (node (lf 15906349229) (lf 1116998268758130752) (lf 15906349229) (lf 15906349229)) (node (lf 5839151123) (lf 8707754990291166740488) (lf 5839151123) (lf 5839151123)) (lf 16980598971)) (node (node (lf 7822230220957885309074) (lf 900803498022076440) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3825639465) (lf 720652909616037900) (lf 3825639465) (lf 3825639465)) (node (lf 1794203) (lf 8707583860102396117012) (lf 1794203) (lf 1794203)) (lf 3244301)) (node (node (lf 88521223397525) (lf 954857689472204828) (lf 88521223397525) (lf 88521223397525)) (node (lf 7084401006900703232156) (lf 891800695136108576) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 64328208785445) (lf 738678308409212960) (lf 64328208785445) (lf 64328208785445)) (lf 3178821))) (node (node (node (lf 1409392645) (lf 109964250185800) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927598900822020) (lf 105560632983598) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1646789) (lf 8707493781512778776584) (lf 1646789) (lf 1646789)) (lf 2056371)) (node (node (lf 1294480) (lf 107214866874426) (lf 1294480) (lf 1294480)) (node (lf 12886278288) (lf 1135023662652325972) (lf 12886278288) (lf 12886278288)) (node (lf 14295916741) (lf 7231817308207136849932) (lf 14295916741) (lf 14295916741)) (lf 16980549821)) (node (node (lf 14429708439) (lf 954862086713409588) (lf 14429708439) (lf 14429708439)) (node (lf 12416524441) (lf 891789700019830796) (lf 12416524441) (lf 12416524441)) (node (lf 14295867549) (lf 8191237155624174780436) (lf 14295867549) (lf 14295867549)) (lf 3195163)) (node (node (lf 12684861581) (lf 7822257242551085383708) (lf 12684861581) (lf 12684861581)) (node (lf 1581121) (lf 936838887815667748) (lf 1581121) (lf 1581121)) (node (lf 134705543946405) (lf 8707800039481580060704) (lf 134705543946405) (lf 134705543946405)) (lf 3178833))) (node (node (node (lf 7231862348606289805445) (lf 1135014318682636312) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3154436131) (lf 1008905280094470196) (lf 3154436131) (lf 3154436131)) (node (lf 1925315) (lf 7305604282303086018568) (lf 1925315) (lf 1925315)) (lf 16980582645)) (node (node (lf 14026940553) (lf 1117002671837872200) (lf 14026940553) (lf 14026940553)) (node (lf 93091568025198314593337364) (lf 630578718045208584) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967038151) (lf 8707601870102859120652) (lf 14967038151) (lf 14967038151)) (lf 70927023743073)) (node (node (lf 12416393365) (lf 6862891440528599253016) (lf 12416393365) (lf 12416393365)) (node (lf 1548349) (lf 882803943187972116) (lf 1548349) (lf 1548349)) (node (lf 140202833862871) (lf 7674566195271317061658) (lf 140202833862871) (lf 140202833862871)) (lf 3408169)) (node (node (lf 14966841503) (lf 9150593952646429409308) (lf 14966841503) (lf 14966841503)) (node (lf 12953526433) (lf 1112518862949941308) (lf 12953526433) (lf 12953526433)) (node (lf 16711753897) (lf 8707755005684329529380) (lf 16711753897) (lf 16711753897)) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 1116999920575774750) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416524453) (lf 8265042170506912530496) (lf 12416524453) (lf 12416524453)) (node (lf 1712209) (lf 8191093033839028895752) (lf 1712209) (lf 1712209)) (lf 2023655)) (node (node (lf 46730922074131) (lf 125357412712548) (lf 46730922074131) (lf 46730922074131)) (node (lf 466967) (lf 936847137911209992) (lf 466967) (lf 466967)) (node (lf 16711950489) (lf 891789700623810572) (lf 16711950489) (lf 16711950489)) (lf 3252619)) (node (node (lf 981886983952629915) (lf 9150395792063801491480) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115557187741) (lf 1112496870435356698) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843409) (lf 8707745992987516633114) (lf 1843409) (lf 1843409)) (lf 3408183)) (node (node (lf 106113677910173) (lf 9298023796645367906344) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377215173) (lf 135802840416324) (lf 125908377215173) (lf 125908377215173)) (node (lf 2056427) (lf 8191291220809935880252) (lf 2056427) (lf 2056427)) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 6644080675) (lf 1117015864433901664) (lf 6644080675) (lf 6644080675)) (node (lf 44535120453701) (lf 129754385612908) (lf 44535120453701) (lf 44535120453701)) (node (lf 202318730371180) (lf 1062958372301406278) (lf 202318730371180) (lf 202318730371180))) (node (node (lf 147336437276676) (lf 878307492533633076) (lf 147336437276676) (lf 147336437276676)) (node (lf 130303739076749) (lf 9372062987713613070400) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 936823497874341896) (lf 14430134419) (lf 14430134419)) (lf 16846250171)) (node (node (lf 1677910035) (lf 837755302262030364) (lf 1677910035) (lf 1677910035)) (node (lf 4362543129) (lf 806234502648332300) (lf 4362543129) (lf 4362543129)) (node (lf 14698569883) (lf 7674584206371291693076) (lf 14698569883) (lf 14698569883)) (lf 3358995)) (node (node (lf 103914386186389) (lf 1116987276057837596) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564735) (lf 936836691409895456) (lf 1564735) (lf 1564735)) (node (lf 15906676963) (lf 8191201133424225517600) (lf 15906676963) (lf 15906676963)) (lf 3293509))) (node (node (node (lf 4630683653) (lf 13087408240) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499013) (lf 123152819290158) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027399305) (lf 6051198663690790535176) (lf 14027399305) (lf 14027399305)) (lf 9224480056518695862450)) (node (node (lf 1187981) (lf 900827140743299136) (lf 1187981) (lf 1187981)) (node (lf 417827) (lf 1135030259722092640) (lf 417827) (lf 417827)) (node (lf 1745045) (lf 693631317019148300) (lf 1745045) (lf 1745045)) (lf 14093889002893577470014)) (node (node (lf 13745439023113) (lf 1026922979286351930) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638710399003) (lf 999897532962947084) (lf 34638710399003) (lf 34638710399003)) (node (lf 1008926177527169180) (lf 8191246162823429537812) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3490077)) (node (node (lf 34636831121435) (lf 8412580074508629049372) (lf 34636831121435) (lf 34636831121435)) (node (lf 70922862567457) (lf 999897534573559844) (lf 70922862567457) (lf 70922862567457)) (node (lf 1612353544697462822) (lf 7231970443788607258660) (lf 1612353544697462822) (lf 1612353544697462822)) (lf 3342673))) (node (node (node (lf 4764803079) (lf 878307490923020316) (lf 4764803079) (lf 4764803079)) (node (lf 1035920284480454790) (lf 8265006138411358617658) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1712333) (lf 693629117995892744) (lf 1712333) (lf 1712333)) (lf 16980549845)) (node (node (lf 1812111379) (lf 116561319690324) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 806229004821676040) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711868629) (lf 7674692288364302270476) (lf 16711868629) (lf 16711868629)) (lf 70926889590881)) (node (node (lf 6789122479188201341064) (lf 8412417942723020161048) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33539064504349) (lf 1112503467102568468) (lf 33539064504349) (lf 33539064504349)) (node (lf 1008928926708973726) (lf 7231862351899992031258) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3162411)) (node (node (lf 35736342749209) (lf 1116978477548830748) (lf 35736342749209) (lf 35736342749209)) (node (lf 680003) (lf 135802303545404) (lf 680003) (lf 680003)) (node (lf 136354878521512) (lf 936838891037130788) (lf 136354878521512) (lf 136354878521512)) (lf 3375461))) (node (node (node (lf 9740205152083657170950) (lf 1008913530189774888) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11342749833) (lf 8265096213702441074752) (lf 11342749833) (lf 11342749833)) (node (lf 1513271053890756686) (lf 7305757404690416893960) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1693419988264583224)) (node (node (lf 46731190542357) (lf 126456924340326) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564857) (lf 1112511162878771208) (lf 1564857) (lf 1564857)) (node (lf 1117010369560772760) (lf 8707863078881247084556) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 3350935)) (node (node (lf 18143888236565) (lf 1008889886931681304) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399599773) (lf 1112503467505221658) (lf 103916399599773) (lf 103916399599773)) (node (lf 7181475939) (lf 8707755000186771390490) (lf 7181475939) (lf 7181475939)) (lf 3473723)) (node (node (lf 123705863954577) (lf 9150593959243499175976) (lf 123705863954577) (lf 123705863954577)) (node (lf 7822338331541218279556) (lf 999907976914124870) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1639371844329750628) (lf 999902479959965756) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3441009))))) (node (node (node (node (node (lf 548869) (lf 3424627) (lf 548869) (lf 548869)) (node (lf 123705863938193) (lf 1008905284121002036) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687899719) (lf 135802974634054) (lf 56630687899719) (lf 56630687899719)) (node (lf 1135037413930598604) (lf 891820486949388356) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 110512261243017) (lf 107215270019136) (lf 110512261243017) (lf 110512261243017)) (node (lf 163834346455074) (lf 963875880890449984) (lf 163834346455074) (lf 163834346455074)) (node (lf 114912656949392) (lf 7305793433487435923464) (lf 114912656949392) (lf 114912656949392)) (lf 8389615675)) (node (node (lf 83418980732527781374738436) (lf 1135043458626453624) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466519) (lf 74775381598216) (lf 1466519) (lf 1466519)) (node (lf 8255168603) (lf 7674539170375017906196) (lf 8255168603) (lf 8255168603)) (lf 3178761)) (node (node (lf 33537051025421) (lf 774711505353768988) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557073053) (lf 806234503990509600) (lf 106115557073053) (lf 106115557073053)) (node (lf 8634112179769926238370) (lf 8707863086577828479002) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309885))) (node (node (node (lf 1597603) (lf 3441023) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 1135043457082949752) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 5903588682303826657288) (lf 13490512069) (lf 13490512069)) (lf 679987)) (node (node (lf 918820095555379332) (lf 107214464221236) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11611218065) (lf 9371972920119112007752) (lf 11611218065) (lf 11611218065)) (node (lf 1531287650685304900) (lf 6936642381429482881036) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 70926889492541)) (node (node (lf 5838659591) (lf 85771571560476) (lf 5838659591) (lf 5838659591)) (node (lf 12953526453) (lf 1112492471449255948) (lf 12953526453) (lf 12953526453)) (node (lf 15101239501) (lf 7305757411287486660628) (lf 15101239501) (lf 15101239501)) (lf 3293461)) (node (node (lf 10805813397) (lf 7379508363183486566428) (lf 10805813397) (lf 10805813397)) (node (lf 4228341791) (lf 1112518861070893088) (lf 4228341791) (lf 4228341791)) (node (lf 16443613413) (lf 8707745996286051516448) (lf 16443613413) (lf 16443613413)) (lf 3342663))) (node (node (node (lf 13221568645) (lf 107213927677976) (lf 13221568645) (lf 13221568645)) (node (lf 8412526037914533249156) (lf 837768494254080052) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 745539) (lf 8191020976244990836744) (lf 745539) (lf 745539)) (lf 8121131061)) (node (node (lf 1319057) (lf 1035935129564659776) (lf 1319057) (lf 1319057)) (node (lf 1466515) (lf 1144050653250650224) (lf 1466515) (lf 1466515)) (node (lf 16443416725) (lf 7674566187574735667212) (lf 16443416725) (lf 16443416725)) (lf 70927023841401)) (node (node (lf 31338296188937) (lf 1008922874427998292) (lf 31338296188937) (lf 31338296188937)) (node (lf 94905178124558541550665754) (lf 135799082319884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 936830094944108564) (lf 1826911) (lf 1826911)) (lf 3277089)) (node (node (lf 10805829783) (lf 8265096193911231774748) (lf 10805829783) (lf 10805829783)) (node (lf 11806492703664705601568) (lf 891816092325429308) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15504023753) (lf 846766898489557028) (lf 15504023753) (lf 15504023753)) (lf 3359063))) (node (node (node (lf 1237127) (lf 1116999920441557020) (lf 1237127) (lf 1237127)) (node (lf 1333088032240467976) (lf 1008908578629353530) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 13758931085) (lf 7674566185375712411656) (lf 13758931085) (lf 13758931085)) (lf 9298276040562678857908)) (node (node (lf 10403094675) (lf 1135024766928781398) (lf 10403094675) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 846775145363636232) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101239497) (lf 7674728317161321299980) (lf 15101239497) (lf 15101239497)) (lf 70926621089889)) (node (node (lf 10404224882845128286226) (lf 756688307798474776) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723839311901) (lf 98416223846420) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332689952801) (lf 7231970438291049119770) (lf 53332689952801) (lf 53332689952801)) (lf 3440943)) (node (node (lf 53330676293657) (lf 9150449838557864919070) (lf 53330676293657) (lf 53330676293657)) (node (lf 1859779) (lf 936856480001851443) (lf 1859779) (lf 1859779)) (node (lf 893035) (lf 8191237177614407335996) (lf 893035) (lf 893035)) (lf 3408231)))) (node (node (node (node (lf 548883) (lf 3375481) (lf 548883) (lf 548883)) (node (lf 8264866511433774596240) (lf 1116994973712973882) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 98531217821732469624815622) (lf 1112511167710609488) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1135037413527748780) (lf 8707863109667572662340) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7379454317793297612932) (lf 125357413204068) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11611185293) (lf 9298167925027583557696) (lf 11611185293) (lf 11611185293)) (node (lf 6107603027) (lf 882780302345797640) (lf 6107603027) (lf 6107603027)) (lf 17114833147)) (node (node (lf 117110136348821) (lf 83572547764248) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361316282518) (lf 1112470481216372748) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1827035) (lf 7231844334202947633172) (lf 1827035) (lf 1827035)) (lf 3326217)) (node (node (lf 33537050976269) (lf 810742501396086812) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100905971885) (lf 882803943993278496) (lf 139100905971885) (lf 139100905971885)) (node (lf 64328745918533) (lf 7305649331493499338784) (lf 64328745918533) (lf 64328745918533)) (lf 3440961))) (node (node (node (lf 1409359877) (lf 102264245608506) (lf 1409359877) (lf 1409359877)) (node (lf 55528894308389) (lf 1116994970222805038) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512009) (lf 7305541231908302716936) (lf 13490512009) (lf 13490512009)) (lf 2007219)) (node (node (lf 10671497351) (lf 878307492936286266) (lf 10671497351) (lf 10671497351)) (node (lf 12886311080) (lf 9298276015816687157320) (lf 12886311080) (lf 12886311080)) (node (lf 1745107) (lf 666609719254876172) (lf 1745107) (lf 1745107)) (lf 16980598973)) (node (node (lf 10268893319) (lf 837768496401563700) (lf 10268893319) (lf 10268893319)) (node (lf 12953526441) (lf 1112496869495832588) (lf 12953526441) (lf 12953526441)) (node (lf 15101173917) (lf 846758102396534804) (lf 15101173917) (lf 15101173917)) (lf 3473689)) (node (node (lf 103914386137229) (lf 810733702350274588) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325087) (lf 882803944261713956) (lf 12819325087) (lf 12819325087)) (node (lf 16443547813) (lf 8707755003485306273824) (lf 16443547813) (lf 16443547813)) (lf 3260747))) (node (node (node (lf 11074183301) (lf 1008913529116033048) (lf 11074183301) (lf 11074183301)) (node (lf 2751782947) (lf 9150449850652492824628) (lf 2751782947) (lf 2751782947)) (node (lf 1794253) (lf 6051225685288554807304) (lf 1794253) (lf 1794253)) (lf 7852564565)) (node (node (lf 10805715085) (lf 1144021520621748288) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 108863664611398) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419007622332438) (lf 7231862344203410636812) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 70927023808625)) (node (node (lf 10268893321) (lf 774704908015468568) (lf 10268893321) (lf 10268893321)) (node (lf 1126004373065261234) (lf 846758097833058324) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825364418591) (lf 6936696432321592819738) (lf 69825364418591) (lf 69825364418591)) (lf 3309861)) (node (node (lf 12819095707) (lf 963856089681149980) (lf 12819095707) (lf 12819095707)) (node (lf 12953575585) (lf 936852084572684348) (lf 12953575585) (lf 12953575585)) (node (lf 15503794345) (lf 8707745998485074772004) (lf 15503794345) (lf 15503794345)) (lf 3490135))) (node (node (node (lf 13356032135) (lf 954870333990141982) (lf 13356032135) (lf 13356032135)) (node (lf 11342766245) (lf 9298276008120105762874) (lf 11342766245) (lf 11342766245)) (node (lf 5436465223) (lf 7231862342004387381256) (lf 5436465223) (lf 5436465223)) (lf 974935)) (node (node (lf 7748434236364146507923) (lf 1117015865977405536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 891811141637423112) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711852185) (lf 7674737324360576057356) (lf 16711852185) (lf 16711852185)) (lf 3162371)) (node (node (lf 102815008792731) (lf 810731499300438040) (lf 102815008792731) (lf 102815008792731)) (node (lf 11658900734477227950108) (lf 846775146571595802) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1843423) (lf 7305793443383040573466) (lf 1843423) (lf 1843423)) (lf 3506485)) (node (node (lf 10625756967207516225564) (lf 7822284270745919422504) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 11953868501719538221060) (lf 999906881429028932) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906726115) (lf 8191246184813662093372) (lf 15906726115) (lf 15906726115)) (lf 3178861)))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 1204357) (lf 1204357)) (node (lf 8265006124671490523280) (lf 1144024268058640456) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1035937878814244998) (lf 1062971569863491678) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2081002) (lf 936857582734803014) (lf 2081002) (lf 2081002))) (node (node (lf 147336437276676) (lf 139651064365182) (lf 147336437276676) (lf 147336437276676)) (node (lf 15906218125) (lf 1135012667536048192) (lf 15906218125) (lf 15906218125)) (node (lf 14430150867) (lf 891787501600555016) (lf 14430150867) (lf 14430150867)) (lf 17114816747)) (node (node (lf 7822230218758660702340) (lf 756690508969213980) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825639449) (lf 806232303625043980) (lf 3825639449) (lf 3825639449)) (node (lf 14967070931) (lf 6936714443421567451156) (lf 14967070931) (lf 14967070931)) (lf 3260685)) (node (node (lf 88521223397517) (lf 1008900885000749084) (lf 88521223397517) (lf 88521223397517)) (node (lf 9298023808194401697948) (lf 1112497970349654048) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13134604257418382426148) (lf 7231970441589584003104) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3195205))) (node (node (node (lf 2483134469) (lf 116561319952468) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499043) (lf 1116998268757737518) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490495625) (lf 630578723212591112) (lf 13490495625) (lf 13490495625)) (lf 1859795)) (node (node (lf 1294470) (lf 1116999922454822970) (lf 1294470) (lf 1294470)) (node (lf 1466419) (lf 9298276022413756923988) (lf 1466419) (lf 1466419)) (node (lf 14295916693) (lf 7305604284502109274124) (lf 14295916693) (lf 14295916693)) (lf 16980484285)) (node (node (lf 7895918115861830975622) (lf 1008905282241953844) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9150449853405299277976) (lf 1112497969007476748) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16980287645) (lf 8707745989688981749780) (lf 16980287645) (lf 16980287645)) (lf 3244315)) (node (node (lf 6936696433977169445004) (lf 7379562406379015110684) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738356260897) (lf 936847139790258212) (lf 35738356260897) (lf 35738356260897)) (node (lf 9003074083391570215076) (lf 936836692013875232) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211601))) (node (node (node (lf 1105927) (lf 107213927710748) (lf 1105927) (lf 1105927)) (node (lf 3154436103) (lf 9150593965840568942644) (lf 3154436103) (lf 3154436103)) (node (lf 1925339) (lf 7674539163777948139528) (lf 1925339) (lf 1925339)) (lf 16712114405)) (node (node (lf 14027071633) (lf 1135017070347386952) (lf 14027071633) (lf 14027071633)) (node (lf 93091568007182266614972436) (lf 806221308240166920) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967038103) (lf 738667313292935180) (lf 14967038103) (lf 14967038103)) (lf 70927023743041)) (node (node (lf 10805780617) (lf 7084252369413516525592) (lf 10805780617) (lf 10805780617)) (node (lf 35738222026805) (lf 1112496870032703508) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862815) (lf 8707583863400931000346) (lf 140202833862815) (lf 140202833862815)) (lf 3457321)) (node (node (lf 8191210140627843104918) (lf 9298167905236374257692) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 869299194305118368) (lf 103362683437107) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 136354878750920) (lf 891802894763343908) (lf 136354878750920) (lf 136354878750920)) (lf 3440993))) (node (node (node (lf 9740061028098481635332) (lf 1144021518340046878) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11342749833) (lf 900825486107148352) (lf 11342749833) (lf 11342749833)) (node (lf 62128917192777) (lf 8707601867903835865096) (lf 62128917192777) (lf 62128917192777)) (lf 2023639)) (node (node (lf 29139004465171) (lf 1117018065000661092) (lf 29139004465171) (lf 29139004465171)) (node (lf 319511) (lf 936823497270362120) (lf 319511) (lf 319511)) (node (lf 1117015867253227720) (lf 8191291194421656813580) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3293443)) (node (node (lf 981886983818403986) (lf 9297969744653746339864) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139101174472891) (lf 891811142845382682) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843361) (lf 882790197950447642) (lf 1843361) (lf 1843361)) (lf 3424567)) (node (node (lf 88521357598865) (lf 900812291967615016) (lf 88521357598865) (lf 88521357598865)) (node (lf 125908377247941) (lf 936857586157355078) (lf 125908377247941) (lf 125908377247941)) (node (lf 1941613) (lf 8707800054874742849596) (lf 1941613) (lf 1941613)) (lf 3342701)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 1144037462198173792) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 129750962987116) (lf 40136939708425) (lf 40136939708425)) (node (lf 202318730371152) (lf 8707863116264642429008) (lf 202318730371152) (lf 202318730371152))) (node (node (lf 86321394720901) (lf 900827139937992756) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304812884109) (lf 9372081002112122585152) (lf 130304812884109) (lf 130304812884109)) (node (lf 8043744303020015894674) (lf 8707863076682223829000) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16846119099)) (node (node (lf 2080579607) (lf 864776900026302492) (lf 2080579607) (lf 2080579607)) (node (lf 8120705081) (lf 1112479277309526028) (lf 8120705081) (lf 8120705081)) (node (lf 16846119067) (lf 8191093040436098662420) (lf 16846119067) (lf 16846119067)) (lf 3178773)) (node (node (lf 10537361557) (lf 1135001674567352348) (lf 10537361557) (lf 10537361557)) (node (lf 4362592315) (lf 1112503467907874848) (lf 4362592315) (lf 4362592315)) (node (lf 15369789637) (lf 8707709967489032486944) (lf 15369789637) (lf 15369789637)) (lf 3342661))) (node (node (node (lf 4630814725) (lf 136352529252472) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 136347495825454) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399305) (lf 6936642379230459625480) (lf 14027399305) (lf 14027399305)) (lf 2007157)) (node (node (lf 14026940557) (lf 954870336271843392) (lf 14026940557) (lf 14026940557)) (node (lf 417811) (lf 1144037459111051360) (lf 417811) (lf 417811)) (node (lf 16443416773) (lf 6051252709085342334988) (lf 16443416773) (lf 16443416773)) (lf 17114816735)) (node (node (lf 18143619768329) (lf 102264245977146) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094124059) (lf 1112511163147206668) (lf 4094124059) (lf 4094124059)) (node (lf 1135030266031145116) (lf 8707754996888236507156) (lf 1135030266031145116) (lf 1135030266031145116)) (lf 3440927)) (node (node (lf 52229017165851) (lf 864776897878818844) (lf 52229017165851) (lf 52229017165851)) (node (lf 70922862534689) (lf 1112511164757819428) (lf 70922862534689) (lf 70922862534689)) (node (lf 1892579) (lf 7305757420083579682852) (lf 1892579) (lf 1892579)) (lf 3375445))) (node (node (node (lf 4764917767) (lf 900827138327379996) (lf 4764917767) (lf 4764917767)) (node (lf 1384489) (lf 864793390553235514) (lf 1384489) (lf 1384489)) (node (lf 15906513101) (lf 6051252706886319079432) (lf 15906513101) (lf 15906513101)) (lf 16980549813)) (node (node (lf 1812127763) (lf 1117009268907638868) (lf 1812127763) (lf 1812127763)) (node (lf 134702591025317) (lf 1112473779482869768) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101255881) (lf 8191201122429109239820) (lf 15101255881) (lf 15101255881)) (lf 70926889590849)) (node (node (lf 1269787) (lf 9150287705672744402968) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 999880487445356564) (lf 68723570860085) (lf 68723570860085)) (node (lf 1144037465621479582) (lf 7305649328194964455450) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3195179)) (node (node (lf 53328528793625) (lf 1134992876326748188) (lf 53328528793625) (lf 53328528793625)) (node (lf 811075) (lf 891820483057057843) (lf 811075) (lf 811075)) (node (lf 136354744303784) (lf 999889285820432420) (lf 136354744303784) (lf 136354744303784)) (lf 3391845))) (node (node (node (lf 9740205152083657170948) (lf 107213658914856) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1515689) (lf 954868681635692608) (lf 1515689) (lf 1515689)) (node (lf 1513271053890756680) (lf 7674692286165279014920) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 1693423836756623416)) (node (node (lf 46732801155093) (lf 1135033563021803622) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515687) (lf 1062947927477813256) (lf 1515687) (lf 1515687)) (node (lf 1117015867253129368) (lf 999876091680899084) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3416479)) (node (node (lf 18143888236557) (lf 9150593950447406153752) (lf 18143888236557) (lf 18143888236557)) (node (lf 139100906021037) (lf 999897533902471194) (lf 139100906021037) (lf 139100906021037)) (node (lf 6778806307) (lf 891797397205205018) (lf 6778806307) (lf 6778806307)) (lf 3506491)) (node (node (lf 123708011454623) (lf 1116985074618597416) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412634141899923931268) (lf 1062958370958917683) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1639378441600868458) (lf 1062952874743267388) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p26602 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9927cbc3f11f2b1fcc2fe4f8f805a3e3a387c7890e1d3e3e7c780929f27118c7354f91899204e427c4f8f8f6e3df404b4093884211ea048c1570502024400a80929f1b1a447c5c65b0d713e261f084630972014c1fe4e4b80ba3c3a125c2f90c52392c3ba4243849600641214f8780d202ca7c2c1cd061d3e0e288863c9f0300340b6408b8882022a7afcf81031a3d7a7c0ccc7030e355249dc6f90e751de617c87930ef11fe619f893a8e6b207c39a47478ff21d1a744c023022d096e28085df04b6175a21cc6550d71011e1f084630872011c7444f7f8e123df640f87129ef70f9422c4e37858638da7bcc6a71e493dde00e80b09eeb071479347d78d321b123aec7d70eb90d4616183af06a13dce16183509ee318f440183e708b13dbe2d882468fd320543f44f61802a3d82767c56f1d9d201640286289edb05b4006828a9ed701240cd8f6981ce04627b3c33f18ad3d9619f8d849ec7007c1224f61803e09027afc18119713d760c08f349eb706040c58d068ff31fe438647f18fe2207c3db47218e121c2e40f872080ff2034385807d80fe000403e4f59887614027abc4c3096a200a7aac41b09051c8e40687229ea703740b647d7903a1e523e5c7d70e8320543e5434f85860d3a399c733103a1d027a8c063017202ca7a7c1f30f7a1d263c487489e9b1164401c5f50be618f23e0c8030f813d2e06e8104890b11742bc84849e93009422c4f478272044a7a2c6c30abd3d0e34a834e9e830f9c31e4783903e1e0a79fc2dd022d3cf672c87ee9daf110c76b4f3b81923ce622e85791dc13cde0e88f268f0b1fe43c24f35867e0db238dc7890e353cce0c3809a9e6312e429e4f2f82f611ac0534f2d8ff21d1a795c50f0abd3ca61f08467009a16c41ff4f2781ce39da060c063018202c2792c02d1e313c8e05d80b1002a3c72790c18d01353c7e28d81729e3b11ac05d81ab014d3c6e01680989e33111478345618cee19cc2b04f178cee19cc2ad4f1588a23c4e2e08614842f06b410b4f1183063b5a787c02d00f51cfe0bf8efd01ba3b4239cc7f90e71070e39f81c29e1b10ac7304f079e0e0262785c4c102253c2616382c500513c1e71f85fe9e0b170421384169e07072c2ae4ecd80723b32780c01708da02b277fc05108c613141fe4efd806a062404b4efb838e07241874ef984a638a277bc035013a38fc2fe47f58faa1fd277ac05308013a4633983b11d211b1633986c49de70dfc34a86b8886f011c21b84009de30b04086832b05d50d36161834c9ddf170c12e47b38f66112a776c7970f6d3bae01c8ee981323b9e23c8ee58e361e243de4ee38aee15021a6c3af06993b8621d84849dbf20343854edd903e1fc23c6c78d05a93b6e25e81b6868f0aec0b083469db30aec1a34ed781ba05a276acecb01311e5e40f87969da71c4404b4ed182d239043884ecd9d9a025a767c4bd0a793b361f78ecb8e361e243cf4ec981fe0b523bdc8250ef519fe334867e9d8f0c240ae4ec59a1e32a40bf8d049d87167431e47018e021f0c2534ec18b9a184a75fc43b09053af615c8ea58c8e3a9275dc4d50ab93ac6257863c9d4b19a418c8ea49c93054408847c78cd2191471d867d1d621f1a3bbc26505f239243a9473f85f21ddc39f477184a23aaa381c7030ee10b5615c82d48dff1bfc3e084a89d7312a475bc8111d6b208c3e04eb385820e14193865f05d53ac6412880e9d570c8c3348eaa8eaf1ffc3ab4813902a204a757c73110310bbe16082ee9d2f0b0c74b4ead8d1e1ae2755c26b0cfa3aa63ab87ff102d3a9e0bf8d029d4b19f4169876b10213a8e25e81189d43123438087c309513a7e0f58e9d8e26207c3a147918e061e4274dc5750a793a662ba853a9d2f0ea41a64e9581e205223f5c7ff0fd5200e411872c8e0b1c1440186289d273a0c395478d8f1a1dae411876a9d231a6c36247738e0a1dcc17c47e5904a1f92747c5c3061d3a3620e8aee9d1715d424147318e021cc2744c4b907f93a1e16186730d3618f2174c2c105d10bb616082ec9d0b1f9441287529d0720943e34e81986230b420e8c2e9cff15dc0a881a7042d39f673c81069cf7088c12e4e798f361c963fc87249cef14540b942e785820b9a73ac2c30d2a0d4a739c2c3069939c61d083c905f239243c54abf95222afc3748ac29cdf2a5456286cd158d39b607381729cd706ac02680a69cd3284c3698a1e9ccf0eb43624e65834a398e02480a69cc3135420a47f38fe61e6640687989cbf11ac02481b1014d38d60268e348ecf0a8c17c87670eef20543bb441787c6105a72ec04d08ce02a272dc28f01511da63ff876884b70cd412d4e59903a1d7237ec6fd0f4d1bd604c87150dea1e641f84e57864e0f5a72ac3d90b260fc2729c3d90b2600fc1f847638cb618f237cc6f90ec539462f684589c9f00fc1ec83f1046a39363ce874f8faa1d3a3afc81f0ebd38f601b8e3d0131392e41188048f4320743d04e49904a1dca723c277011939163ae881d0e21390e1d9868f1c71390640e87329c7f1fd43ea87189c7b08cc3a6c715101a1d323ecc7db0fb138ee24684cc9c7319cc2ab86c484b719d412d830e9c6f0ec434d83509c6b119c1ff4e33874607841e44e3189b604c42804e2f8af6165a716c27f04e60c3a517c39f074228ba715c31306ae0f0a714c57b0b75389e189831d12e9) (q (ReplayFast.packedGroup 6 0xa41f283e7089a18f434a85428f6701741ed802d1fde366c766809709421c5476f900300f234a409c804f1c51179666e805d07b600b47f78d9b17962f3c0bf8ecd012e1c4438a871b0f423b7c3cc8e4b200601e41f88321027e193c7f68df7204e162c24690210a1612a423987bf0f661794382502f99ba00b47f78d9b1dfe34a4816c1891fc6400a79fc1551e7d401e0338069061d3e160e78f8486870d0c803502b81ce402c736450b8a161434814c4a90f571f0c3d5434398fe33747f78d9b205211a41a1849182f605fc0c48d691a5214540738e6d097a402a1a1cc7f205201741ed841b19ba00b47f78d9b17962f3c21a8de51d9a025c38887151c823b7c3cc90031c9601e41f88321027e193c7f6858d04c208ac377849109521efc38280e30ee614340de834302d540a620d8fef1b3633745e68bd11bee40a40bd817f031235a4694851501ce39b425e81cf039a40ac6f287e11b82013c089815509e60c3c29e806904461134014502b897a014479884f3022540a666e8df700ba0f6c20d802d1fde366c5e58bcf012e1c4438a871b0f423b7c3cc90031c9601e4190813f086a37943f08ecd07e2193c2c59027091a408425484730f7e1c142f285070f65409e207902584a6408e74287dea043123426684a91d6a1f2280fc6590d060ba280ec4c107f91cce39981eaa037007c12350198ee61d4c135501782aa05341874e458bce0a2c722809aa02b050c0f48313020938a60cf8e2880df01bc187501381ba041a808c3af069d403e1f38fe8a01b134424f500b8a8605dc804c3af0f25401e2158dec9d973b2c04b500580720262801c14100f140062a18fc98b123f227ffc6f90ded092e1a0834504953ff623680cf052e02aa7fdc7250e2d3fe62d582910bb2090c32c82ea8183072c0604ff781323b2e76583f08bdf17bc31e4ff58b7218527f9c0ff136117c67c1863d0be211627f5c5ed1fd53c2e0288f0a9fe317b478945b38046091208dc469083e37942d484b907f5045608d80170229168e78d8f7f1e1d0fd623285a30b660fd47c185430c0a11627f7cbcd17a2071e06388091f0e07240e38efb1c5a0f5415a4fed8bda2f345e88dc11fd716ac1128fe988d2181c7f3c6b11ef71aac7c18f7b0c793f9623485a70b3a3e0c2a0853d0d563ac27eecfdd012d3f8e7bf80969fc317b4148860a9fbf3df478d4fdd8e2a3b7c03c4fdb8dde3b4a7ecc42707fd3b0e2d38ec29faf1ce422546fb87b2017420f86fb0f3e0fba25fc5ed0c1512c625884bf0c793f563cf871b012d3f4e379873702cd3f462d5860a9f9f00547684fcd8d3e0d427e5c5c10bad3f2635186009f8f086c14346378c6e16da7e2c5c108253f0e2f3821b0df61eca7dbc5e70e51161e7db83f0844b08942c34fc1888214020cac1951cd93e8634088028b6b170c30a45a58b4a16d431e4f8f886a0fea13bc04504ee02227bac33905153d0e01680969df3118c02884c508053b4606380b29c7738b415a4e318bce1bc22d0c5091009161e2d085bf0b0d38ae03580b69c53039c089469b8abe0ec634d83b1069d20960118110904701ac410c5c10856105a40fc5c1082d20760358f04902b01ac058480d80160a1a405c1b91013031c05a4777805a1dda37ac0390de9201e33b8e30900b00d476847ff88de3e3a049c46f01251f861ec8fa08fbf19b477c46bd8cda38a22dec66d0b7916ee33685ba87df0f641f743f387b20fca1f6c3d907d90fc61ec83f0899b19bc266467b8cde38ea334c6690cf519f6334867c899f19bc267466b8cd61af2204c3db0811103e1ed840e881b0f6c20642d385720b4a16bc2b905ad102e1ed840a8fb70e7c71547a9832a3dd23c9c2c31e851d6e3c9875a8f1320543d446fb8f121bea3a8c7890ea11ca640f87288027207c009474b903e1d2a3e7c7db0f9d1f0e3ed87c28e7b1f6c39e47d58ffe1f823e8c82310091ec641188208f5f208c3ef40e3904a038a3b2c8250ec91e1e3ea87868253203409446f3901a1bca3d2c80d0f491bc640e86f08ddf207437747ad903a1f42314c80b0c511eae40486288f53201c314444b8f5e112a3bac7ad08951ca63d5844a8e3b1ec422546f18f52112a17cc77505f104a6394812881c71c7407140138de2004a37dc6fb00251bde37b80128de71bcc00946ef8dde004a7dfc197014e113c0b9443787c210da77ac3e11de9399e3398e6688330f8c20c441387c6104a713c31f1c4d0d4e1618352893f0f9424f43fd87c20ff2077c2c701dd0bae16082ea882b0f8c20a458787ce161a1fdc3e107f5100e1f0840288030f8420043ff87c20ffa26dc67709b53ec61f08fb09dff0f8477f4e3587c238d27dec4a10a793eee0638fb980d602ca768c18301ba3b4404e4fb78f2e1c227d1c3d91f460fba7dac27904893ece28a8fae9f63014c23184c30b6a100a7d7c5771e613e0e2898f829e63118c798420f818e15dc73f815107aa083c7d6cf871df53eae0638fa9838a3ddc73b4fa78b3e16b431e4fa587c212e42014f038a1e15c478142298452041237ec01308161bf437d4ef78bce3bda389c81f0e253e8e07e80788123034c22080909f3f207c7cf4fa18072164c37a4f9f80721c4e38980989f3b0f6c2058079099204e42bb8f9b897213e27ccc81f0e26026a3bbcf0f00f20c843bb4e6b88c6033c7354e859d0a) (ReplayFast.packedGroup 6 0x99459285968c4f01746f2803307b21c243d187b700f2102c23c813f0ace079404b8ecd0e2a40843cc864f07e1038e69480e31b322f1c5e481c6892b186c6f940e3883612540718b2716463304311c1a7041d038e07880330e26017401983d90e121e8c03c807b081a102c0908321029219b439680e31d6a0af431182bf0c4e12a437d472b83323eaa2f4c50f0ab9125601983d908362c845a98ca7169e1c4c071c05d0e121e8c03c807b081a102c09083210292094c395872f0eae099410d80990e2217a4377849501c52c8602e803307b22c8465987b70f6a1ee47d187970f423b7c67083f107de103403c807b0b1216e407a825f0bb2004c341821b1ff23332659cb2100ba00cc1ec84790ac641f43cb83f107de128483f8cc1210632cc0cc90858a2a14f2841cce10b120374009821b1fc2333283fcf7d18fd41f602e80330e121e8c03c807b081a051483f907d01fa0fbc3cf871b18fd41fe6608b23164e071a83ec25307b2025c7668715094a03d43cc8fdb07e209947178b258f5e1d52590c05d00660f642f3907d0f6e1ed43dc8fa30f2e1ca43d08edf16422c946608e5507e20fbc281840d00f201ec2bb858b0b1e1284251814504a614f413281990ea632cc2868704a0fb00cc049861b20fa3df404c8ce2a0fb017401987090f4601e403d840d028a338c12983d90fc2408c37a4fef88ae14f27d1c0330f6e1ee47be87971dbe3e8c04b4bc59fde2f1420d80f720fa10d46f1805d20fe42048358d24a10300bc801507f88de3b7c3dc907e8337066c736507d81ee2f1420d84351bc63364237907d20ff11e42b58deaa0fb00b46b4507b9cc611e283cc1ab1ff941de19c90758a2a05da839c6a30a813dd63af8f7d0bce1ca404c8503000a3dd40bb50718ebe3df42f38729013602640b18005051517a6016805d0e321c4438a86f90f423b7c205840d1c9617a403c506f8ce2176282cc219002517be307860b0d2217ba826c5b11df117a6090825306420524395872f0fca1dcc3ab834104ca086c14585e90b7540b62d48ef89fdf10d463d4fdb84363f6a798c6f30e292f1621a8bc51786071c6cb4efb819e39923fbc0bd1cb51d463a887f69cc71c3c3de4ded80ba3796016902c8467086c1194dc180ae3b426cdc7a50f7135a677280989a5311bc2388d991bde0f560e58808855b031c4048efb07aa09d41564c7f806a02623aec3e31e99046e01f875d1ca903de07b904d18fd03de08d846b01ed160620d85e487eb17b430b40f7823616040bd80f7017a398a07bc8231fde366c2c08d2902fa35a40bd8f31002e39dc0e7811b009614540bb83f51bca37b420f805d028200cc1ec90030e1237047f78d9b0b0234a40be8d690a2a05ec1a78793043618ac2a1854100260bbc27384eb01ee25c2798c58102f6412408d4bd18cc641621fac11b009a0fd480e8d28979b13cc79843f5823601342c0817b1fde366c5e68bd102fa35a428a83f4a0db0fc43ce879f0e9e1c3c119800b00f5092e125816c8b03046c2c0906b817a397a834c11b03621602045c1530115419e09c8116a0cb130408b4e4d9c9a08ca831c3a50ecd41860e980b0a0bf007408b505d8ef2206a82dc03f0b260fca26cc4d908293d1e01983ef00f212847a34ecf8a1e06c47675059847e0ba280ec4352039415e21a8efea0ab179c143505382ee40240b9442d80ca0f8c2168e60885f0194217504f88d6413a828c3190cd1413e0d080a68b031604826cf5102353fb67f68e768b03046c2c0904b802a3b5a81fc21b002540562a0853d0cba1a4431e458190461602786c50f08b2184628784d50ade1064308855a9daf02f40594df580d62f3e1f18f0c8b0337b408d904b1bea16040d081d11cee2f2e00e80b68b0337b48258df50a1e3fbc6cd903f1bca31fc20f8d2900ba00f4801870d1e5a1c1c3d087090e6a1c2c08d814107b235a406e8013020e041425284a30ade160476b81b91f1916066948d6901ba40fc6f2803d1fde366c5e58bcf081a102c2c084c90aba06e40b490150a1a18a410d870305a5412e7f78d9b207e379463f841f1a52017401e90030e121cd408d846b208e35a40d09049817a029a823c0dd081d0ebe1d78176a08b0a5c05447478e8e07aa821c58904693e3605e80b487eb0f8422c84b907fa100c2a183f51f19410625c842507f940fe08d903d809a119c25c843507f940ee03b82c904be0902217c42f103d40e62df8fe8a06f15bc29d411b8236056e03180c30165053e0ad814f061d40d619582ea9cf339e41f7503387d62312818c063018609da817c1d303aa0c3a723c04500c6030c7235027833e039c0bb4fed839e38a622c81770d3a0d3a66ecf7d1e851ece1fe83ff0b3e12c21a1c30f0d06177a08dcc7f0686046c6f685e580d6207a248c2fd03ad103e0df82238a1205a208dccdd005a3fbc6cd805d0446107c6f28eff08c612e47c4811b1a520ff40c48141002a025c38a87171dbe3cb403b825f016e06e40f482a1076a0aba114c2290ddd088e02e8fef1b3633748178de504461f846fb8469092201741ed802d1d9a025c38887150f423b7c3cc8e4b200601e41f8825f027e162432785db0b72103420784732041088e66e8fef1b362f345e88dc10bca35a428a87b302f6062469484bd009e039c736811302ee04640e781cd02aa0b9418780690446))) (q (q (ReplayFast.packedGroup 6 0x2046518087032a3844231894707f61c5420d807e832b37fc84a909b1a02063c0c681871a9636ec6c481f70a2a065284dd097213302ec6dd5097831606046a58f6b1b11425609c8ca321261c247be8033012e02f4680509384be01f420d84231c46424622e8e8a810f1ac40408ca30272097c35a8dff0cbe197432d8655010e106c03e87091efa1c2c4a38e110066424c6a5909108d62502849c6b10102328c32d865d0d6a37fc12f81390caa197c043841b00fa1c247be89471c2200cc72f80991a01424609c8dff211e05ec0c2818b031e36246dd8d010a2a029c5c6801703f239da847cdff012e34044a4908d85a208846f04949923604140d080dd1b11251e2318ef90806352c015804d12833404490c18f0139021e043842d9c22100623183fa810f021c8458e22810f328c01983350272097c2118933128201f43848edf1efa1ee404384f7026210046dd815d1cbe34040c6860e880305446a581011242025c0d58d00810f158c2b7847908e23892040c6b50d6237fc32f865d0cb6021c04181571b76422c7118081010e1004708808302a6352c0c58949085a38942b389470a62248449183eb1249252670e841d12660b4413e8de0928f250c4a383eb1291422e22e8486a11306cc08a50878c8a19a2841c0530805201e16082c71d45084640384db09ca04d410845878066161c83e412f988a201462b412b825e04ac014507f834e13140288118a0fb108c01980789d9700e476550798e721c5c04e50739dda11ea82cc03d07dd414623d803d1a19340e1288d02a04b266c4cc900f8bf6267a323c64720a13ff601c8ed507dd3fe6237847a9f57115c7d1c6750ce6184a37ac3d90de9104626d84110a01151638a8f7d0f321edc1f784790942158c29fc53f089e15127cbc461017e029a7b9c69506a102ae0da829301553bee0cc8e769cb73b9423e4e558bce0a2a693c05d0815343677683ee8c1f00e404b46098c1211443074d0380ea3aaa660c5551ccd1a4e348869308b107260e480b49793107423c4bc587c2118c22c4b8d88d606ac29e4b8b87b2108c37a4b4f8c8e19f2593c3a91ee5192e104838307ad0f16325831d06ca3b221d1c3a307891fde1c88ef086a305bc1a847e98bda18323e5c68f0d891cbe38a8f7d0f32395439783f08f93143c22c4755806e026224ac4450bf908766cd809281c7106c07b8bc501c631f424a821d005600f401f8c3f18da06c4310c28f015908763aa87990f7211bc310821d18c11d561f885890eea31b472a8cc1190518861ec80cf0aee06ac78e82211ffa00ac63686211905125663e8c2b01ee1d54630803908de106c24a475595ce2ba40e3449581323df43db821d88f215ac64240e387b2106c01980e3043a111423780bd0166088400a8dbf01520a5c24a8df0843b00cc20d821d0eaa00cc3ba8dbf0f9237c4660858907e21e643dc8b2708f11f261ec85e7092b164c24a8f968eeb012c3fb47559b32033c1108dbf07b206ac2bb8ffd1be218862f38e550b261e743ca87f50de21804281907285eb068405542218096396a10ec41b04420bd402e80330f2a1e7c3cc87a10e1e1ee4206840b210201e403d8479012604fc0a382530ace15ac10e84938c3a1ff43f4874105ab16ec31284cc843b094c1ec85e70eea124c26687cd0f921fac3ab876b0fbe16ec1328621043a0b5472742f580ba00cc1f883ef0b12193c17a87550f6a1ee43d08edf081a102c8408ccd00f51d5623c856b198237fa17ac03307e20fbc02e8e550b161f2c17a87b70f6a1ee43d08edf081a102c03c807b0cda094c3aa42f58a06179c250864f00ba11e42b185670a7a1cbc0bd81b103421c2c3af8b4f0282400c38387a1081a102c5a986bd0fce1fb43b587cf0cf60bd409182d302092d4e10f8259050d2d3e5a98b4f0a16340a3e5c03307e20f642f38e550e521cba110c03307b2106c3e5822100923bec0d880ad052e0a3c6cf8e551b151f2e02e841b0f2a1e7c3cc87a10e1e1ee4205807908f2024c26481210272158c3e58d270ba213ec5e48cb31ffa2e345c58fe4979306ac29b8d9f0bda0a5c30647cb8bce186c37884930a9215b43e584cc8443017401983d907e20fbc5e487b70f6a1ee43d08edf081a102c03c807b0cda15ec1298755044234323aac32102420fbc24683f10c9e0f642f38e550e5209943a987551d063ad433d84a90a0e03d43e882bd00252f2601983f10b122f246934d0d9a1a41e46964d279966330614b84be9967367c5eacbd517a6071a110c64f00f201ec19080f50026086c110821f0df52f2623c856300660fbc25083f10b1201741ec85e71caa1cbc39485030a7a06ac0d08d0d1b16353c025828f04f2037482c82448e5f017438487a300f201ec20683212049038e20d80e30e5e11bc66d8b251a4e11bc2388def178e2f24019850f0ade12f429d853d0d4605ec04b87150f320fc42c48ca71be212547924ca78bda403c22c472f88361cbc66d805d006632cc840807b19821e5c1f883ef0c9e329c3da87a1081a102c666c48d09521efc3f287de99831edc6534cb39dbe1ee4653c4790ad6338a397c03308361cbc7748b278ad637ca592c03307b2050477e81891bca1c54766800900b63b7c3918799094a041403e83f116430c5411782d304ca1db63ab876c875f0ebc736472f8066106c38986268df7) (ReplayFast.packedGroup 6 0x397c0d58b8d1a96029c28a804b1b1237840c282d11235104600a901a876f1ac432a86b50cb6197403f8043008207ec108c43b211507ee09c80bd018e37fc6808dbb031a328c016809d0e2a3b7c0fd82110196388a108cd011946084420d8423067b0fec7084211805a065403c41fb994611742318e231c2241f40cac05d1c3a040e21585de818341f403c8e1108361002046c3311d8e0f5a020c0430d6201040a98d4a80831104020408788c6100a020c6b10cba196c21686550d6a196c358865f00fe010c04281391bfe00f40208d01031e027438c87150e9e1c8c031808d008a378416881050216003411a83eb1265010602080630119021604285de80871ad43588dff0cba195404380c102f614c40d381ab0332352c6808d890086140408184351c21040e20d8035013a1c643c386a31ffa03fc19f836e808703040bd80430d62021c0d38d4b0356340401a809d0e2a3b7c298865d0caa140408180d31945040e20d819500f1030604386b50d6237fc32f865d022a352c060818f030a34046c485150aee2e32060c6b10cba197c08a8d4b010e01fc32d86b50caa18ac31f80c1129a254c4ad895d12be210c191822f067a040c07c86691bc2328c40b8fb10faa38442cb83eb0afe25642bb842b087613ec70e8e230992017423786fc81831ac432e865f022a352c043807f0d6a37fc32d862b03f60b4419e80ff1bc2328c4c48fb100ea38447fe8d010aee2e3428a80c083f7021c0ec80430cbe197432a862b0c5a26a44d88325210e20642bb87d9135613ec280856d0856151c10884db03f60c244c186c50a9a26ca043c6b50d6237fc32f865d0cb636ec04381151a96062c1db89a912a626b40a08ca3086e110470883eb134d0ede35a86b11bfe36ec32e865f010e04546a5818b00fe196c32a862b0c7e0b44166833d194605044a6895f0cd2205c3ab826504a2254219ecdff022a352c1688de1008a091c01180c10a2a05dc8088172818337fc6c48353067e26d407f8954810f1ac4021807f0d6a197c32e865b0caa1a8c316817b0a6203046f0833d1a963be40d88e111a0200fc04e87111c821e840618086867b36ec6ff803b05a20cf40bd8dff06e21e1c38c80971a0202844b48141019a328a19ecdbb067a05047e08ca2867b36ec6ff82d101e225cc0f0896912c613ec05085d9026a06dc0e88410818314e4292853102f61ac46dd804300fe306c60f86b51bfe197c32e865b0caa1a8c31f8fb1048638440508d010072027438c87150f0e1c8c13b8d4b01820dc471383b7067a25944ba810512de094433480db20b90cf60f3814113da295c3b88a2c84ef013c08b82158046091a060c17b048602846808039013a1c5c79687151dbe1c643c386f91b7637fc07881b701820db419c8215048e008c1548179037207a407f8ffd150227bc6818a30842b005c0228179194606e40a081e881830b3401c8c1b183e0d5c1db80c1048e011465185010836400c005805900b61d9c14240c18432009c14585e108b1010e35a86b11bfe197c32e8655008634042358e5f1a96423472f8d4b126a244407e89230a6206ac2808dbb08820504651408b88d60882021c07f0d6a1ac46ff865f0cba196c35189470086352c01a8923013a14c438c87110f0e39040458ca3018236ec10a827706e1085610a827785a23784022901b04ed085648881e7126d030665181991b12037479a83b5042a06e40b48509018238920fbc05d1c3a20540dc81cb02d21424712408b8cba1ac432f86b51bfe251c0218d4b006a027438887a1124614c432a85010856022c02e8e1c80871974358865f0d6a37fc4a3807f0cb6195408a8ef90a62384401c80970e2239043d08043010f328c043808b8a0213ec215841b0876132470e8e2308de102a044c33f02cd020622181688087010c82f808880ff1ad4358865f0cba196c32a807f03ee022c23580810082426c053408183ee397c6a5846b04be37fc65180811c220cf46dd81ab014e248c0258de105a224d407e8910867b397c6a5802f08d637fc84b814121261c247be870b211d022e32a86b50cb61974358865f00fe07dc6ff862b1a02022c65190991c220f640168dff128e097c60d8c1f012e1c4438a8e411dbe424c84a841b1e1e3b34725805900b6021c70e8d4b102a0504491814501fe0d446dd8199127224bc6c49087067a417284cc25f0101022e32e86b10cbe1ad403f86550cb607dc84c8d4b0086045c00e808aa133197403f86552132426e2988fc0a1331974358865f0d6a37fc03f89470caa196c0fb8923921a246c07f892283ef07dc1408ca2928f05ec0c781151a95250607f89b883ef097c6ff80811c220f6401989470e121c1c7be870b0e6a25046a581f71242340484c909b0a6206ac050809f034236ec6c480dd208e041471282d11bc213ec12484d50432387402e86eea13711ac6ff895305a2378402582a7015942660c59098928f097c8498947212b42546a581411b7615dc2805095822a14c428049478066106c0ca807a928304540bd81b1012e34020fbc033028236ec05d8940832b01742158e1c810f017470e8009022a05ec29881a7033e36ec6c4840f1c4a135427d408188c6420c77c8403128e0fec6f08d4b0056013438c871508360b44680874f1dbe3c3c005823080ff097c35a86b11bfe197c32e865b0272)) (q (ReplayFast.packedGroup 6 0x7ee0fd81f7075a296a0fdca510f963a441d98a4313c605840ed8d5683e3197c32a820b03e226c437389ae83e3197432d865503f607c437686eb13b907c632a863f03e22704154899c83e30c6416b876b03e107ee256822f0596149420d83eb0dd6113c0fd44ad93b61b9c4ec42cb859618fc11785250dd61dc427284ac8ee326dc15489928a4b2674153898a895b1bac373867d10223ad44e783b71372113e1548994876f1234254420b8cbe197432d86550c7e27544e889c713560c641f589c309ca2734246820a83e320445a741579bd2369c7078d750a4a0ef42b481bf137626141d581f681131ad432e86b10cbe010403f845d08c612b40448de91b4e382c29283bd0ad6055a044c6b50cb61974358865f008201fc32a86fd095a11ac22e844f027218ac31f8153011207c43d787710e861d147be8edf0c1e30d467c907d0ad6108c02d89d1076e01f23b8c3bd027207cc0f485690ad606e470f85e91cda157c2728771075a07da3d7cc691b6a3324211860f1d961c5476f807d20fa015c02e805b1b5e0edc2b28bcf1b710ede4ea89ab063208bc132876d05ad07c60f88cc9030e355c73680e70f5d07c61de8181031a30d467c8cbb0ad6108c7368f37037233f40f884711e5a1eec23c40899b3e320c07b8ce108460edc0bf80891ad6005c73687af82ee073c1a743b78ad6183c4ea87171efa3cb43db83b703e51dc61de81fb0302063465d46fd822a15b4256853c8adb345469683bd0a1e14546a48d090ad206040df89bb130a14b61d581d706020f5a256cd151a5a0ef422e846b1a8a32b42b5818d02af26ec154899680ff030c32e865f00fe0104358865b0d6a195431f857702ad1206773809682af14c408a85230a5a158c351815721060fec201841b09020054015804d095a34546968d45195a063404b8f7d0f6e11e42b784711a9112b62b186a3095a15b40c4818b19c115b63b8856d12be3fcc4e4456d8ac61bf42b647719bee326c6ed81410e930b444a946fd8f6e1ef47be8749012e338461a83bd028207ca2b6c56308fe1b3c2b6854f12c203fc4e5456d9366153e72180b6895b367c6c98db519920b440c7809713621c647be87870f6e0dc41dbc6e908fd055e08a856302ae12b41db8c691b4e00cc1ec854f028a15d42b78db51b72108c23884790f6e1ed43dc87971dbe41641f880ff01ea269c4d887a10cfa10ac40b8daf0faa0174206807b0dde15ec11585968a9f00cc2b1895b12ba0fac4ac85750ade36d46dc847108f21ee476f807900ba10ac6d743b78ac60edc4a9895b12ba257c15c854f1bd2320c1f585750ade03dc6fd847108f21ee476f807d045e3a922a7c95306320ef41688957055625444a68251169e3aa413243b78ac605046418c8d077a15d42b78c9b193e11c41db87b70a9e1e0c154894106e10ede23c841b076e07ea2a7c7b70f7a3df439a87490c1e411c0f78c3518b606e405680171ced12b62b18d151a5a34dc62483bd0aea15bc6a28d49084611c423c87b70f7a1e0c3a481ef037206fc684817506720db20abc11502ae3454696818d017a32b20abc1571b3e063c19ec0bd1991055e0c4818b018302f467040859bd2369c0c58d3680ff14b429880410cbe1ac432e865b0d6a195431f808502ae030419e8de9077a13cc1db807f0316149469b407f895a26944e089bd05a20b345a7807f0b3512b64d289c113720c645a78eb7095914960c6818119d63dac6ba433d89e60cf2216c17f0c1d0cf632a86b50cb61ac432f80410a6214b432e808502ae030409c85630aea15bc271833d077a03dc6418dfb0bbe108c238825f08f2398c03e433d82720cf46fb8c9b1c3e00cc21685250e8a3b7c03c841f1f8a3852292c1f103e606fc0c5818d1b0635147b58cf8885b015c02e84151c290cf609c833d190637ec211847108f21ee476f907d00ae017420a8df0824b153c0929020867b18fc19e8423083a3f2c64a433d867a0ede15585de867b07ec5398a79149229c40c5848d0632082e75c8b4e83f726dc4dc83eb137907de19883d68183082c6d380c10aea36d20abc4f307f503061058c6909e6108c10581390ac6177c12f807d1dbe1ee423c846f1f9636ba042c083010902260c4817f1a5a3da46b5407f8f5e2042021c22f06e10106358865b0caa01fc021808919460214358808919460104298804300fe1ad46ff865f0cba196c32a81571b76030449489251236245c18c8647045e205c3ab826c832b3d240bb40c1831a425c68040898082010c03f86b50d62197c32e865b0caa022468080c10aea388a060c1f70272026438a8edf032a0302044c531011107de0158033010e3842044c0890aee36ea044cdff212e02f404441e1884611e2044c08b124a246c48b822f1bc10106021813900fe1ad43588dff0cbe197432d86550082328c0fd83b71c4607dc6dd833d1a02397c84b808b1a9602346f0802f05a2246c4988949126e06840f0871f1b12390406e8088867b1ac40208ca3076e388c32d865d0cbe1ad46ff807f008604e432a81fb03ee36ec016818d013a1c5438b8edf1e5a030402b805d1c3a20540dc81eb0ace2f3c71241f7867a11ac2318d011c2200b404c87110e2a390476f81f720f90cf62168d01005a026438887151c823b7c0fb807920fa106c19e41f78012017470e8815038a36240c381f6885b) (ReplayFast.packedGroup 6 0x3c432f865b0d6a07c427d808d024d04c601e87431efa2484098412789ee062c1de80f10ad2049c3738a4f13820b4421d8e1f1bb609e412180a1036e07442f4412789ee062c5268a7f137e0b341688a9508762a1c6ed8279048602843e38cf9024e37920f8c14103160ef401e81311242379438b805d1e5a07cc2b480cb1c3e135470a4131819602f467c4103819636d2021c0d300ca00f41ec808500fe0104358865d0cb6195435180c700860cf40c789211d9a1c6438a8f7d0f0e3b7c3db8103027203fc27d813108f211ec3768370826311c42378db909aa36ba081c07900fa017412f81031b5d010e01e83bd031605042b581f31e5a1d0c3dd879b0e1a1c2c3c1847907e20fbc840807d08e2128c004805900b6010c08282cd04ca1d4c3ad8e83103613345a78ab9154613944bf40d789aa10ac27b40d3810a019435886b501a6031c6cf40d3817a2c94670408580ca03c403f80410d62197432d86b50caa18bc20d8401010a034c0618c83084603dc06b813081a7019432a86b50cb61974358804100fe106c20080850416096c1de80d3083a031c634842f1b5d034e1658c9b01a607c2165c47501ae07c212dc07f0596195435a865b0cba1ac432f804100fe019420d8401010a082c20d85df055609e414083bb193631dc23b82d1149904c628084f70262096c2ef82fd01060572105c41b01e201c4211841f018e082c1de82cb1c2a140427b808d09aa387c2b483bb95120fac53e42cb883607ea105cdb503f7117424140858836140427b8131018e04e4042841b01e2057419a85de810b37a407880cd01aa034c6758e0b010a369c1de856b03e63a7477e41f19b6a035463441db831e06246cf41c38a1e156a032c0c700c902e62318f8e811301342014081a0f601e2032c07f00821ac40448065010202e468a8cad0ad602fc0ed40b98a7206c4664856b1d7e076a040c6550cb61974358804100fe022429c8065010207c42b4856b0172070c69b843107f5070e29c8ef91c1e070c0fd81391eb107ee1058c8d005a05ec7f181fa841710f40a9850083f73814646802d00ba3d5403c41c38852070a0f8cd151df2369a05cce0b1df23512040c6b50d62010403f80890a720194040817b0072183c38a87171dbe3cb405c8139019607c41de85690ad607a470f8d450372054c64d85e909aa055c70a41f1827234546da81530aca31a46dc907d00ae01745e78dae82af017420f8078824b016c3b940b98112195435a865b0cba1ac432f804100fe0194351817b0a7202047ac860f0e2a3b7c38887a10e321e1c01c850102ae106c27d84c9017236d4220842b18d236bc2378d268173106c1de85690ad6387c6a284d50172110470a8ddb19360174021807a817307ec1538276810305ec6cf856b1d7e41a2032c0890a7201fc02086b10cba196c35a865500ca02046968ef9036237a4670817b0c1e3df43db8501083610ec21590691be211bc23c40818caa1ad432d865d0d62197c020807f011214e403280b90c7e02040f882a9054e292c5468a8913e228cc18b812483e3195435a865b0cba1ac432f804100fe022429c8065017218fc0f8808083f7013c744824883e3284c5038a1d14320aac18b8a0313d60496128822f04ca3aa433e40b982f60ef468a8ef90362067c6d38cc9024a0a9c05c85df02af106c7654125876a281c50e8e6906ae38dc50640b9854e09dc6c980b9045e0b2c52b40b993fa1ba44fd408192fe02044bc86e912f90206154896a80cb05ec09c812500ca06840cf8d15195a0ef40f987431efa183c69b840300560272032c139024a05ec040806502ae02540d88d151a1235241de81f30e861d1439a8edf081e002405f80b903b641f462441578102019409c812502f6055c1de8db91992183c7be87b703e1055e0bd81570c1e1c5c7be8f2d0f6e07cc6dc81f18196030c6da8c6908e207820abc17b199233f465d81f30e861d1439a8edf081e002406580c303b641f461a4081827202040db8ef919d605ec0928da7077a07cc7cc87428103027c0d880871a6d019609c812502f602040ab81f30e863cb47be87bb0c1e019406581da8387135427b40658386106c211841d03e233cc61a83e300ca39820f8c1b1019a31220edcd45036233e20e1c47908de02f46fa8cf282af04e40bd8d151aae06c4664860f0e221c547be8e411dbe1edc0658db5018631a483e842300ae002423c844302d206e405b40818a8e05ec1dd83bd077234546ab81b1019633243078f7d0f6e1c5476f87111c8204e46da80c302ae31a483e84230012020423c415797422e940618c6920fa016402d81c2824b05ec6cf8d2d1df206c46f48ce10c1e1c5438b8edf1e5a07ac0dc80c30196320c834907d0183015c05b408980fe010432f86b10cba196c35a86fd011214f428785150ada3be40ab81251b3e37ec6b58569041605fc06041258cbe197432d865503e2076c0fd81250596292c1548a0685971ba452a41258c5618fc1b1835d059629f45448a5d07d63f347488a7513ca2a44272812515090b2e1548b27141907ee52b8363151a0aa450e41db8cbe195431581fb03b60b2c52786ed14b10b2e1548a0883b70d8c1ae81db05522c9c50741db94c23f3474889e7153a076c2a68db883f7197c31586eb0da21b9c0fd835d05962a647488a5e859707dc59383ad14d9)))) (q (q (ReplayFast.packedGroup 6 0x368420d848483cb05146fc809f1e7636820a2c9250d1235b424384331bd6027c6d0803307b22f5c5ed820f1a5e060c06e860f1d9a1c4438a864f094639043d086ef1dbe15fc83e807b028a04f412781e509aa37f4284824a89ab3c0c26484d5081637ca0f2c47108de0792107c09f1b42069c5ee8bd9041d1a2628a809f1b4206640e28bcb02e5121e2198deb00663fda0f2cdfd1be61354781409f83ca10cc6f5809f19c600cc6b441e58d1210cc6f584e301ee108c2438479086637ac27180f70846027c67180330e1a41f40f2860f1efa0eec4118df28e1b1c2476f8f7d0f72025c77e817b02fe34bc6b68f371bfa1a4623889208d1301746f98057086637ac27180f708461c347be87b70d22159c344470d886637ac04f8ce300660262348c47908e21a265e78dfc8b0b403c4cd44e38876424220bc3e51e81027e04f8df90aea027c6fc80bf08c23b82116c01700363fb204fc4331bd6108c23584170ac6159c6fe850f1d9e34bc04f8d6d034214f4250820b0f3e1c3c840805d1be6074475d409f88d6105c2b38dfd1d9e34bc0a084331bd600cc06e817d013e128473e820a813f10cc6f5842308d6105c2b38dfd1d9e34bc0be80dd0282143c2b1803307b214f427190810e0e1c342c386ef0e121c942c28105013e08b4054804b1b8d16162198deb084600cc1ec870b0f2e04141f88013045a0a3c6e344e380ae01744a38df2882f11ac2198deb129207843db87970416128420b8d2f033635b42718ecf1bf9066e23581b101ce1454805819a89c710cc6f5894903c2105c3db87970416108c01983f10c9e1ed43d683d917ae2f6c28481bf0e5215442a9857d091a1a248144417886637ac4a481e10f6e1e5c10587b91dbe1cd423584230282420402b805d1be6251c6fe84170a2a35b4269c17d208d105e1f184331bd6128423583d917ba2f6422c85e10e5214246b681a10a8614f4348842b082a105c26984e30b0a18f44ac865f020225c24a4c46b08e211bc6fe8df300d6251e1f18f0c9283015c7a3469988f2121e238846f1bfa37d46f94433886602f4243468d828214860be901289073c746d04433886603dc24384830a4237cc02e84210d32371c018868d0e0e01e477f8f931a5e05046d0468d925237fc21980f70a4237cc2f386991b8e086c018842108de01741ed8e590f421bc437782870516049c346816504b20e943beced90ed31df43b482a28ebb096c049469989063ca42434521890e120c71a804d011a19842338bdd17b2167c7e285c1092e200c31e875d0d32184a241c425090e10cc233807101c510ce243804d0866023471a85ad08ce2f745ec848307c212d42908f4c890f121c40e8df2890f338c016805d090e03dc49cc42108de24de04c87110e2a3df43d08edf0f6e349c03c8479099204e421a85631f35121e0658435090e3ee46f94487890e03dc21089291f120a84495448788b610c4243493588620ff2499c6150c320ecc2fa8e3887f716241fd4931884e038a494c5a9038508662319040813f16240bd809f034235b406e86ef020a0864164822d0492371a492c05700ba20846f9407f88d601fa491ce4d07e124862b384788af3013425c808c83f715e40fd46a98d0e1aa2321c64310870c8c3344813864a421a33fc78f102619fa41cc31f0cfd205625e82ea8fe313bc08847d9864e1f1e32f82e8851339647208289050a11247c0474d8e9a08d23dec41b1ff908ee194866304760bb23d7c3ab07ad1e1619682ea8f071e1438b47718fe217fa3b5c6b70c191d6e41c80288e8b07147bb8fbe8e8706d414c471d9ad2024a37ec6b50c79049602c81248c7f01ac014429980960a62313c1411e9d18460e780e71c510a6614c80ac895b017421084ad012517a60e58f228adb0cac173455b867e0a2a2a6c0bd1f710dae06e870b0e6a1e0c082816703ba0daa29cc6591de1149600a8f62895b398c03d447787421d9a10bc3d3042d117639d844f8df20a2a21ec1a90526029221bc32905cd10a61708240880711c423e43bb88de189a19ec5891fca05ec76541958a3e0d2c0ca429d8b5611b414e84be82db179c19f844b0e3a1ce437c816d001a395219ac46101a20882165c18d0139096e3f885fc841700cc21183ee83e300e41f741c3886a12e4200413196a61af2093c05d0819040e0bd8fbc81af16ac30440d381da127a061c3e31cc102e6831828a80df01b4037408d88ce0ff2042c035012e3b947fc4083876605e203fc1a121090196041833502b9010e0e881788083019403f80410d62197432d86b50caa0214021808d018602e406980bd19d5034e6f4802f031e025c7be87b701a638141f180d708e2383c28784d50386031c03586c30c2213ec6d381f708b215ac1de85391375035e23c856501ae383a069c7151dbe1c443d0846f00ba102c03c84c9027213ea061c0b90196382a046c08d0186323464d84310801030e06a84371c1502360618c83191a118c2018089080210940158c35192a063c04b846f0205010e042806500821ac435a8043011a034c0618127088611c42378c9f192a02f4063806b186a31a405b81b903a21cfc62d4127807a040c49080bd1869040e7be87b708f215ac0638c6881a7030c641408d8196030c64d4043818e195432e86b100fe019404280d30086040c0c5814100820ef409881f300e2) (q (ReplayFast.packedGroup 6 0x31c2fb803907d20f540e489ad0bc217cc2fa86c50c3219d40e3862f0b6e2efc2c98a7d129a1a9c37186c90c3603dc1e98a92977f391c5df8e618c36391272dc59314f926b6063896b03923e8c4d686169c9b031c4b58c0f1816071a4d6c9ad038d391e5dd8bb7038d2efe063896b177a2efc0e34e4588e226a2713c28d055d38963cd8725021537fe339861896a715dc5a943b9831e04f407f80f506e2087c1dc87769bfb31745c68d7e9bf300e40c7809d0e2a1e641f78edf0e321e1c38883d91bf237da3c1c78306d937e607a813d01fe0dbc10f8371073e1dda4adc28d12b537de0c7803901321c543918edf0e321be42f380790016002402c805b101a0a2c08283a5059a1d9a6f9c18f01fe0d5c03c800b1c893436686847a8b07160c32d85de9bd716bc32f82428b07177c2ee85830b6d2e3601c8b8c9bc311cc39741039efa1e5c0814a4389763ac2207c40f037e290a4f1c19f13c5371e0c18096949f00e41f881f10b12293a4a0c01d128136862178d789adb127c40149b78a3626da6a4c1b30a7d34be0c3817f1b3d347612f82c90485045625e81148e5b15dc25e853e86ef0ea41bb87928dff052437f872c9513054425e8a889a07107c7254ce39a4e132427d40f581ea01e2666c0390fc201e46c881411a3932160278f3e983f11cc4c545978af6193c2cb8ea10fc5306e0bf9079081d2f76160811697b706240bf8d4303a2341a5ecc51502f1103e0bf840e97af196c2db4bcb80720f6437a80991ffa3bac2c7858b0bf21c4437887a1091e141c2a487d1081610243f380610b752c962388b24971b11bc3974b53835a14fa5a7c327061d2c9e2c486f488ff15ac23f4b258ace3baa578cd691ff11d16250905a816302c43a2469b82a2069408840bb8d3605e2058c015017607140584ab9867e2472551cfb70f452a260d38112950f1a0c1874a8587b23eda540c1c51df52946019814105a2062c5288e4e94ff06040a082d11e9529f61f887f38fe6180253ac6a30a7d29ce4118d7894e3208c6e94a6d904634ea528c00d020927be64c8c5713de269213bc07900f604e412f8276896712cc5284a5da0e6394a52dc7df04a6051c742469d8d3a0d4a52cc07b0b2a333252bc18114ab0cfc4c24a5181d2145a527c4a104ed1eae4108df0876f12343d583b6949b1afc3504a4b8232008c12440f581ea1bba524c2dd04ed1af671786bd0fca1f72521c1eb01b2419a08dc11b141d28ce2c9892294630b041628246835f08e4194838d05cd02960d780a489970e9476c412981b6017c09d84cb025128b640186169433131c31e419d833a05da509c56b0ace33fa0a7c441029d283e2f38fc687db12841f64a0d80460902504c423083a2bc2503c1d11eee05e2501c6a70bfd1d463a8860093fb007423581a11cee02bc05349f19f0a10ba4f6cf850b8627b20cdc4bd033503ae09680eb1ced27be2848fd693db39ec7c249eb8ade11ac28781b50a79279e23589e58342278e28a854293b7170c73d4551837e14242a849d98a123f5c26949d1830205b24e7c51502e9259628d896484b7096c20149cb939214f435a8f829393150429f84bb1f05184628a8610938f145481349bd831a063c68942b3816a0eac15945b3802e16ca4ddc18d03123a9a4dcc06720c126de0e889b5816e00740bc439b87a60e6a20cc6750cee01ac20c49b3830e063c61c49b187a6027a4d7c46f08e2324a4d6c6350d8926ae14a8946935300e426bcd6908f505362ab855909f5039603381d309ae03940a68136934f19d420c45f188d217c2490c9210d2126966228c5709a632624cdc47113171424378498982824204004810485b309d416c49858a1206fc0b5498385820b0c1cc497f858e0b0c0bb497d883a3fe24bcc1d1016d25d62a2809892e706647d4497181ce067402782e10231100e2b384028187106c0614611885e067c308496f9cb6025a4b5c1cb016925a600d802704810b6616c824292cb039c0bc4963895e150a4b0c677026a0c3a4afc67520dd257676a83f292b70b841214923807e248a4acc0371fb51ece21a87b28b0f108c2c342cb805a0b2a325c3270c95255e1488fd08e8b02ec3a2443d819e10f2055c46b01552556028901c92a70c645a745178a2e40324a8c46b1d9d25367ca83f09293075405b474388d61d0a3ecc3850fb10236026808c8113119c04447f78cbe1fda112c5f30449251e35b86088ed70a543b54925924211ea3b5c4690ed5248677683f08e1b11a42d58fe08d33162430546898df239522bfc6c50c2d135615f82bd00723cc43074429809e10a215cc2bd057200dc11a410383e2040c307448787b23b32242c4670441120e0a08104885f067c793433d80ba41f2127c46f0842049a107c50f206d079628a81a30a85027e04f8c8503ca37e406ac43f01aa422a0a7c14f011d0796107809f190a079404f842f1909083e1078da1013e0244642424b82a640c2107c20f19c6093c6ff824b1bd61f846e3809f190a1104723424f849e1edc34c820f19c6092c6f58bdd17b2158c19e86911bfa143c2348bdd17b2329a219c19f1e6d093e1078ce304963e7c6f5424b813e011c642420f813e3d4464241e59be610740238dea81931074729409f8192338c04f8da11f9e120a064c09f1b4210cc6f581e5084637e406484331bd607942118df9013e) (ReplayFast.packedGroup 6 0x74c0ea81d118ae05fc04e87190e221c5437c8e410e461e641f883ef0b12163c2c58a0901ee0a344d4895b04860c3c622812f0592093406e84a30a1a059c08287d1068204ec0a182f881cb007c00a80390482091c146858901ee0fc40c68fd48183017c09880e505c60b7417280c11bc90b9601c809905c609e437a85890e2a3b7c3cc87111c821c6437c87e105ca0174681837100f230346048c0b181e350c09f89db016e0dbc033830f073a1a92172ce2b1a76384c05b804f12b6250407b817b14aa368216ec05f0262039417182790072026438c87870dea162405b8015003e015c03480670a4a28c41238de5051a0b2407b895f031a11fc16e8d4685c709e401c80990e2e3cb438a87231dbe3ff425086f50b1206e417182e501ee276c4af84d50772142c1b88a6d009e039c5188c188a17302c5698d428773063401c80990e22390438c86f9141236041b88a7285cb09e438a87231dbe00e4146895b04860b245df8d4306e229b2171c1b904f200e404c87150f321c8c76f87111c821c6437c86f50b1207444ed895f05c603dc0c682e500ba37945048d0716f60dbc81742e5941237d46bc42e38a8e0a344ad89a904862f6c16082c9205e26245ae40e580be04c43f08bbb176e00e404c87150f323b7c38c87871ffa12840e482e51c56374c02e8ccd00f204e41dc8dd901ca02dc00e801500d2250408b817b05920b6c07b847f1bb90b6e17182db0bf10b9609887e100be0b946ec83b9807202643f0805f14e20dc601c8de085cb06e43f08bb9176a00e404c87151dbe1c4472087190df21bd42c5858f1ffa07446b0817f1bea374c02e8d031bca01e4285813f02d605a41a0800d0b0a1dda09ec683205d04c602f81c9027a09e4098413d8392017c5ce8b9900720f644118dab00ba04f411389db0dea16241b880b7002a007c0338525048e0a347fe809901ee1c6438887150e5e1e1c76f847300f236cc1728d131b6e1a9c1dc42e597362e7c16ec2dd05ca17e6723830e86e307242fc8d1306e206e44ed8b9b173e0a344d4852513da40bc6aa85a11b6517e60a2837181ee06e40e4803901321c64388872f0df239042398bcb1b6607446aa413d80be0724098c7e11b21017e01c813d06e21f8404c8f7d0f6e0fa402f827918f1017e09e882306e200e404c8f7d0f6e0fa402f846f192d017e09e882306e21f8437a8589007202647be87b707d231e402f80b7002a28c402b801d12be1c443d08ffd09420f6426b85f9192e1bc4206840b0a0616e426486150bb2127c7d0405f80be1f8437a8589007202647be87b707d21a4463c87111c821c6437c8b0513b6257c0988ca1037207444dd8c5d1412027a098c9a9205e328202fc1b90fc200e404c8f7d0f6e0fa463c87111c821c6437c814500be11bc4d78c7d03a22f2c62a405f8dea00e404c8f7d0f6e0fa434880f10e221e8438c86f90b1e3ff41ec84d70bf21bc424784a90f7e1f9464b81310812103402f902086e304f441181c918ca072401c8af105b3186c6354145964e256a09ec03901323df45c687b7104604f41f48371028a02dc02b8de51a8105165c58589007202645c688231efa1edc09e83e90d221f846eb827913b6257c16c837103721c5c79687150e463b7c7fe81451a7a37bc26ac189028226246f981e8828b1f8401c8099171a208c09e8f7d0f6e0fa43488dd704f22e2c2c489db0e321be43888e4112be0b640dc81d1028a2f2c6fe42d9851a090c16c82c1205e386a1b8cb8b0b121f8401c8099171a208c09e8f7d0f6e0fa43488dd704f2257c4ed87150f323b7c3888e410e321be41ec804f12b628c41b78371016e007c02b80671282091c03d907d061e05ec172813f073a13547238bfd0d4b1ddc10f858584a241521b8c1b91f0a40bc6f78bcb1af50dbe16e8155149d04f6411803901321c5476f87190f0e1be45c687111ffa12845c5858b0b1e16243f081c907b2363c5c88b9504f2276c4f88d1109460dc405b8015003e015c292824700f641f407a828d05920c8409e80fd043e366413287770ea60cec38286a506dd0dc601c8099171a072468887e11b1e179c5cb8b93172a2e443888e410e321e1c37c8ffd171606e42c28d99031e2f2c6a981d11f0a36b41888e450c3617ec6fb8df9027a03fc02d880d1ce20dc22c2cd11172e2e4c2c4828d05b2090c1578f8507063acc6a981830b0927c62f38b9717263904027895b1b3234a405b801d003e019c6428247061e0b947238dad133627c46a94e478d8612cc5164d29972e2e4c0dc8bcb15a6354a60ccc851f09276e03489da9797061c5044bbf83122622569cf8501ce3212504c33f1caa00340b3447f8d4e0ef41b843e98c3611fa0e4c091018e3ce40638fb903920fa44d6c9ad1c2e107c64e49ad883a108c64b41c99e76031c4b58fb903920fa44d685f50d8a186433a81c7056e30146098c1915a611bc5044a938f42349a504cbcb1c8905b6284818702d90fa60638f3901220fa45048bbf083e208c5494bbf95ea2be40e34a9397f22fdc0e34a0987d202444118423083a282457781c693530a3416c43e987d209e401c89a91cc22a4c14680f70d4e179c53e858912be3b440e3801514612a4e13c80c7056126a672683e903b200e430d8a93051a26a478c86a7104634a2549c61b07d209e401c85e7129a16242928ed087d3))) (q (q (ReplayFast.packedGroup 6 0x18e4317830506060bec18382c31cbe2d245aa872f015611ac5a88221067e16dc1418b4c8aa70b041639064802702f405980151f72056c17d830701e20574009848508ce397414989fd05860b042a981411222244c33582d1067e2db2335c475178e038c21089148aa70b0c1608add15c62b9c2a8c2d1067e24ba009c15b060e0bec078815d017a02cc00a846d00ae3e347dc86390c5e0b0c2a88a0700262b745758aff015611ac5738221067e16dc57182838b2624f2009c2c3005e05044148913121e004c5b98be101ba108414189ee80270b0c0a0891310520b04488802f084641f4384879720b203e414180128aa30054181830713fa075a070c303060e151c3dd81d71f1a0c0c183854703ae159c238815b1622038456b817f0a1206fc2b3847102b638ac57785510c2e1aec2a98f990fa515461ed85e1183e1c4404d40e18a1211c42a386350606037c7158b330d8a0f6c30b86190bda16e45a08aa3049d037e28481bf0ace11c40168c1b02fe003c07080df1e861c4438b8f7d1c821eb44c58f2d0f6e26142a885530d1607bc3488403073e1b5c3358421104e1d042674b1182b62c4456e8bcb16920624240841b084217945bb4bcb82b62b745888e2b016e2ddc00a842108f2201c3db817b19b92efe5998b41049e16e45ddc5ed0c291eee0ad82c3058e271c28a829f02f205ec0d081a303721eec20d8bb917762b6c21085e516b12eee0bd8567006a025c38b8f2d03d607bc0a08ae7077a2c125dcc41b02b62b5c21085e516651eee2b38471176a120456b814103d63cb43dd8690890300d42404bb595b62c347738f42973f068414f4a078a36281a3c6c31306ae1e343ed4b9d83460a7a5ccc2c30582247448d8357123d0a7e28a897e836b06d435b829f1305182613c82910b56035c12185df1bd60b04341863d0d5a0baa2f7c4690bde1ac430445f18b4e17c23a3c42300bd0d2e3a3807c833b039c1a5819c972b1abc35c45af8f6e100a16fc2df0b5e090a5c8c1b30a850fb62c483ec971b107402f4b8b836610a6027828d04f20b84214449f8992127a5b2c1b3098a3be42319000885304640118428904b00b4170804f00ba392c03c825f0272209421440a5817a0124052436f84f20dba5aec05d0126398c8404b4fa07a3232593c0bd01151dee71283ee8b6703b42d940bb92f2074400e80ba89971dec2654af7805a01e47bf8c7e95e7141c2664ad38f6e1ee47be87971dbe3d0c10580fd067929ce2d881c294db00e420e8a6c94e3017420e87b70f6a1ee43cb87a11dbe0fc4127807b0b1216e412f85d894db1c4c1dd45db886a176a3ffc17f0ffd27c616587150e461c643a7803102820b444f8880d08360034821840094ab005c28b4a51841e145c3574947852a16a44a34a4f884237b2525c41f1bd927c61658f7f210111b6236904493df1bbc383908092cb07444b249ed867e35c2352c6a70d4908b6235904f0a2a068411649bd9ca61e6c392859314a126ee32f82ee9367039c7ba49a385a20cfc4d14993806e027223ec56b08f926364ec8cb49313220c117888e928318cc35c480d8076062c16881048ff30b4411a477784361d360c782d10e9a0272052c29301491cbe5b28b63061d1c6e5898b11061d1bf625e81b30a861f6484446af8d5e1bf2075c1a301d505ae4d98c51030630fa0b3c16702d60034224828a8deb34bc6b5818d1aad1a961de836c8bf30e3408b41db83b634540c68d2c8b6712bc24f427584ea09bc187437586ea05e22c2c46f179108c6118800900e604122b9c5db09da17622adc33f088b110c2228f6c88bf086c2ad42f988be0be2292c56b1dd514362b587f88a17115c2a144d58ad6328a245c37b023110be1d6861680bf056c02f43b9937a03da1cec2c717b90dc60d1817706fe07921b7c2c1058a0902098c067075604c21a1c3f107de1624250804f051a0b840d98a4a85f310ec74542e59c5a0ac2098c95f02610b8e1e882b485bb38b41a1424d887615cc2454143885e271c80489e282630304123412f824201e2072c1212041017e271805e81830b045a74061807206240a08efd1d961c542c48edf0e4601f468e898880bf072401c83d900be0304633812f1932050c63982790bce01847158c9108e604c462289ef0312027438c87150f0e1e641f88589028a03dc64e847f016e0b240724145851a068c2d98e768263030402f80611c5632440e48c67028631cc2f38279025e326401c83d9028a03dc0c6809d0e22307c2178c5680c3030402f81c918ce050c63985e704f204bc64c8af315ee2bd457c803907b206e40988c450312027438c87110e2a1be472087a10f3226941f883ef039a073c2c4858f0b16128c12680f713b6208c7c28c9106221a0c09484730bb21bc42dc8507081a1f44005806105f20cec145424d84f20a344d481a30a4a264c4c68987061e09447558e7b0b962672098c1b90182017c0e48c67028631cc13c8039009e051407b818d013a1c6438887150df21e1c720879917960fbc62b84a101ce067c08c82c90261050e01c8e530f3a1e7c37c871b013a05fc0c48c57188a04ee4e3833904363952097c05f0182072463380390fc231cc13c812f016e039437a80990592162438c85250f0e0a3407b818d026311fc64e412f8182017c0e48c670fc231cc13c8af315ee2bd457c80390372) (ReplayFast.packedGroup 6 0x67628f819c8f17062474f8efc8917122c0f2472d9cfe069c08a87d90e591db61de81f281eb00bc07a455f83a2157a397c01507f902360468f570c41122e0d980e70916271a1d1c1dd07450b4e169876d04d10b5e18b80ff05ad1a6e34d872f151a1b5c561472f8daa1bb454e469b8dd21b9c3678a908c7f186c04f462187c2118c3e44133893a04cc077404b809618822bfc01317d1087610e824e8aa30eb41d486a0834b06b40d2408580a609e404240079efa02640039070822b069c0a88114805300a40098395818e18d418185ed12d615fa121c29104f216ac1214341885617042ee42c585820b1c024869a839700cc01e8ada82e30b1416383e30c7d04962f684690f9102c619f8a04805300a40ad8afe805302c45a0802917e2004c063812502f6183c3888e4102e20d040dc81cb03ea305c2848f111cfe2d8a1a0c809002505c600982c715022e02092c01305860b1c0928171170104960588b4100260b0c0928bc1034a2f4c0c38ab8834b0b0c16083d3051a0e52092c02917e202c45a0842300662b4400981d905820b1c04c8ffd0e2a128476f879907e206945e983d3024a060c5b18fcf0231049615b82c30582246c48e891f045e0d04189807b078204943c541a58582061c48d8b99123208bc15289168163004c0678283178202c45c081a5090a2f4c2a88e5f16c5121616182c105261eea0d2c30506060bec18381a503521cbc2a88bd2853f066414f446588ca1f4a21ec46f1fea1032014c7ad07c2004c16282c702b6031c014805700d61fe457f8c01087a2f042428b41005a24e221ec7ad07c20b14163802900d61fe4600815b15fe015c00980c7060a0c0c17d8307006224e45a0843d0162119c5e98b811cca154439747f988ca16a47d247d38b523f621ccc29507311eee1e983948463002c118439985860b0435b81ad0731154616182c10aa105c60e281708f5b005476880128d1717845e240c380d6030a335c03314e118c61618061030e2d2c4e38b688c0b10845ae455b884242022a9c35f1ca9149656e8adb067e0b4452244f99ffe3952260c2c3058e2f621fcc21b06df00ec3fc4283851e012c1b741b183660a0a070c0490362201a042c2c505823dba009c01301c2021476b8b16810b056c5708085171e108c1fc8b9300be3fc45d143f982b62b840428b8f0846017c5d180330bda18542dc824f0e261e8a1cec5b904ef093c091cfdf0f4503860ad801315c202145c78423058e005402b806b1726038458b805f174617b430a85b9049e1e8c3d38f7d0f2e1c3c7a1817b00c23d1c5a540e1802601ac5c9846f00ae00540ad8ae1010a2e3c2118acd017a11b45d180e101162e1a070c03307b218e431782b70586089c729821b0b26046c49185b70f2a24f41d2826104c61e8437787670246349a042d03d02b62b8416082c7162e00b4070801500ae01ac5c98421010a2d2c260855307390216210846f00c202147a187110e2a1e8476f840d1e1e16e412f85db0b522e8c30d8ba881c32c5c1f0815b15c20bec1628307058e00a4028815d169601847a187110e2a1e8476f8823172611bc210824f1a4e392c24085b90992097c2b184350bb60fe427c406182f6060c14f8b6880270384009806110460f8413b841b0ab610845998bfb08c63bfc28781c30972083c22c8b590b1216a435185e11dfa1494600455b84ee106c0ad8afb15ae0f842318eff038612e410787c915b6162430286a30bc23bf457f85259c7e180213bc3e102b618d431782c1058e09dc028852515f6130408c84631df206cc10787c90c0a1ae2292c3e104ee014478480570a4a156c59e83e100a23c2402b855b058a0b0416384c1022e04e4318807900fa00c412f8f6f163918c638387a1177e17dc345455b80a20b04163802d0982045c2a9c119027205ec7ee452587c20144784805705862ccc5fd802d12ca2ddc0bf8f430e2a3b7c03c81390aa509de13b852516662d6477e81890282379438b80571e5a02dc0dc87bb03d5149613b805d0cd611bc0ad8ded16c2118c25c856f0a1e14f40bd8bb50ad62d9a13bc15b15ae2b6c577818908de12042b58b0480c3004c070815b04ee018430486310ab61eb42928ad68ab70b0c1638b3317f6143c021855a8f5b0174536866b961a42043838edf0f421ee45df80930c77186c5a246318c122bac5958b551bda2f82304c60915d610845f0460988463a32030c15b07c60b14163806b005201543048bcf00c10a0e35b898280c32bec5f78b61167a0a0c0308291182d18260ad83e3058a0b1c035802900aa18e431d8631083637d43048bef0506305a13bc01301c2056c16189c704ee2bac5958b7302fe3d0c7be87b70cd62f846fa8bee8cd7056c575846f084211e42b58bf284ef0b0c4e3815b0cd6156c59e8ad717722ccc2378277177e1e945a287b90ad62f2213bc4bd00ba00cc16085f70d161e8c3d387970e1e0fc4729858904ee2c72345c56f097a143c31a862f049e16e430a8451041e14f40d986b88ab7056c3d6868b0a4a108c5368b7702fe3d0c76587190e223df42c486f91c821edc3dd81e11356156c5e347bb8ad63012292c15b15de11bc20e852516091eb63a38e8d00bd1a2e6008aff170210740bf8cdd077519ae16189c706060c1c7158df503ad0a0e57d87471679004e05e80b3002a004c81e89fd08da)) (q (ReplayFast.packedGroup 6 0x2145db821b009a2bd401687190e221c543fa86f91c821c8c18280c7123e0b1c5bd84311816143c5e285e105160cfc07b8947122a2d945ad81410a42128423181c31f92083a218c4d308610b1e063891f010a2edc02683e1097213040578f051e122fdc028805d16b62e744f880f680870b0c163851b00850c160428bb708b62dec14f830488b702145db821b15ea1c44026802d1f722fdc1ed805d0dde0374218d05716b50c160098af5123e0bec18382c30582271c5ce815d16b603dc0a082d112210346016803715c50136182804d167210c4182804d1672116c745404d809a119c38d80d1014e24d429584888e3739ac026891f02b602f44ae8af5050611b41498bb7122a03dc10d8031173e2dec19f8e550ec21c8c53f80e116b50c160098e6b060a207459943058f5a02145038b1d07c23c2402b8013060a0c0c17d830705820b1c83f829f161a1c6c06e815b15ae00c423783db005228147e14a079e3a004a502c0130a120f5459e49dd890a1f6454f495d817a3972319c57f03522f0a301c421005a2bc22acc71912ba1fd42508a750c0504d62ac83b3026a1b1431984da884f3c1400a84271f8a11442fa83fd07fe125c7d349db82ca39524aec03912b9275622685408f37276c4ea879b13a5276e4ed89e10dc227724edc6e713b51f5632286411569166620f805e8933205c40887d51d6a166431284a682670a042ef40ef826603bc24c84f6868f0e9c1a342698646094413449ef81ee31ec2108de293bf145429d45038a06076a1d5c3ab03ad276e36e89de8f371b6c3cd46f5889a114c29e45038dea140a285c4510a15275e3638a2093073d7c07b49399c5a177a3f7c1db0c7e03da3cdc9e10dce275a2bccbd9036d140e65d81811991118602f81da879717d422c4335824a08420ffc239079507b62c983f281e702f407989ef03b503ce0f6857918f603cc4c141ed8bce03dc4ed854d18fa0f6c07987ef18f6140c233804d07c22ba4573846508b103ce1ed80bd140a1e743ca879b0e9e3cb4503846112720cd461f8c6d0076086c2c98233046a097c05980b5056a122400a805703720ed40ff85631f2e1bbc630817b01e607b2503c5e701ee10745938c6d007e164c31f894c940b02f405f80f70192281a3f7c6f10f2a1fbc05e854d140a281e0458c6c940b31f44fe81db01ee032463d846701c638d42c4863f0bf927f605e89efa09611b24edc46f1307153463e496588a23fba4a2c03100ed24f639a875f141124ee19f8a57043624ec72a493981a2397a498c5e70436180479e828a9257076c19f8d56902b00fc72d408180ba0202310c8030c411eee25085208e6701e4081870888cb114423243cb86521f1a1e3c32d10290bc61e582f1078d147e2428e6f0a3e2a62318c1bf0e65121635d87ba87470c741d143af806a371a137c26f1cf509c613889da83830f6c60f4129838204a20d4c1a90909039e07383ae80c3062403042d78ca60b5a2d9c18d0c610b7e28885b284f709ec16f4923802a27f206bc29101ad247e0098b9a922b00a46084229807608a2414c469194d0dae0c5836a900f115c80a47f98d2e11620edc1db09c603da3d5ce9d0c1d076e3d587f91bd2076c81e8ce083b737c43fc8de903b6367c4038c83084237b441441db83b637c423787f91bd2201c6418421005a01747a187110e2a1e8476f84351f39243e25c8f90900f1fe40238de883b7076c6cf87f91bd2201c6b581831053118c4aa8d2c900f05ec7d941db82f61fe46f481d9121e076c37a8f0b1dfe14545e647f988ea056c64184230ff233845ea8d9f0f5637c452583bb1a5a201c7be82110c1e10cc37a47ab880a01ac3d548278aca027a3fcccb302b6320c41380bd1f1a1fe47dc8df108de2f243da87a1049e16e449947f9904e11d40ad8c83084611ac05e87f91285209e4148d6b0ace11ac41387751b89243e0ed80e70de920a605e822c904f08444a88d2d104e37d46f84827807e0f6420e882702b6320a413c0dd00ba420481f87088a97108423985091b8e2014388854b1525201e07b847300ba367c2b388071bd200cc0f080810f6e05047be8f1b1a5a41ac670480781ee017482b88271a591cce269856702fa0504399443d8762185a108c15b087a084441445f18b3a17c2108c8071bf6320427180f704223204487805d104637ba487c4e301ee32044038dfb087a031c6ce8de51a5640b46f38a6d1fe237ba403c43d100e20a605e8cde904f00bc0a08080900f138c07b863f09c603dc640802d01323df43db80931bde1d1c40e8de688cb17d43d9443d9902119421e42e58166019c15982e488cb11ac66f84e301ee11a46fd874708c6379a21ec4651902138c07b880719be10f4108c421084637bc1088de6887b00b427180f701321c443d085ed0166015c035843d1bdd201e640846508da01346f384e301ee108c14b892b0ff310ac071446589c603dc6fd863f1bf632043fc8de709c603dc403842108c9201e64087f91bce138c49889448ff3138c07b842300be337c1108dc31ca61e643dc80931f7237ba232c81d1bdd0846782801508c902062378421010102fe05f82108af310c42bc47d98a3e39bc3e9c51f0fa51eee3ec8e6f0a3e1eea3ecc6cf0dae1b2454d47d38dc62b2a28fc6e90da6147a3ddc6cf0d8e2a5a28fc6df15910fce01c8fd507e5) (ReplayFast.packedGroup 6 0x144c349854282b300d461c817b02b2065c0c68c5115be2b7482b8c53036a11a435b816b0836072462780390eaa3ff42a284a108e2150c2878c58839303a414d85ab0bdd05ae82b8c5302d606d435b80390bca31542378974836b316c5c6805f0b0231520b5c41b083a179462a415995be2b7401a8623187100d60bd80f10312060c01a819702b207ec0da816b18ae072435186b718ba316c30d85e71e0d07261098c5b0392085c629423b95762af436f8a8a842f12e45a9421387a60a5411d41b58312060c048819682b306240c181971e7606d40c48183032e063c0bd80f70aee2df45bd80c707a6085c10981591f590cd64e489cb095e1aba0fdc43b030606240fd8196839719dc33a8412836b06240c18197031e05ec1cc81cb073606d46b341cb831e060c1cc81cb1252359a0e5c1890306065c0c7839902f600d41d7842308d215dc5b78b71020615043db86ab0d62072c20b8334875f143c1088d6903950e6e5b78b711f5e144428983c0873306240c18197006a05ec1cc839b1f5e12e428785110a262d4c1d780610d6e0f746c38d8908e2159477443dd8c362e141e0cfa703850ebe0c48183032e0e6425c8b530d6e1a8c0bd8faf0a1e0e6c01a84d708e23c946c3439b8732106c21081890306065c0bd8faf0aee144425c840102f614fc2cf839b16ee2de4357439b897210042cf846307fa00540bd84150cee01844e543998312060c0cb803502f6018404c87151dbe0e642bb80c7042e04e46e080788733106c211842116ea35bc2bb8f131e2a3f142f98965092e201a11dc39b052a26ac11d82ae810f014c7d885b1044a021c1cacf83096a200c5e2432f8bf2044a028c05108c61314245432d8a2217c2183c327065e091a182c2c50c190bee1b288a6858f414c73a42c58d5a1acc20b42c3884600cc83642b7821a15b214fc25104c902360468d8b017f3f3c78e408d817e03dc0ad80f3011a356c141c9231dad023605e8e5f1a2e01c45d68bab08ea18c410882831b7a11ac0468ed700d6038a141c0bd1cbe345c31882110846412c23681db1bea36fc31f8b5c84eb12841fd41cb88e2209c0f041b58e8e076a0d8c38707ad06a62d884351de903a6074804f03660b8425b8118834b1af41274197832e056c6264197832e32c40d2903d1aa106960cb8cb109c635545b58b69084606946ab80bd035235340b18d4f05260b920d4c197164e32c20d2c19713fa32c20cbc02d013206946a884e31aaa108c38a8799005a0fc42c481971aae2dac5b485ed207218520d2c1971252355a0cbc4e31aaa1d1c6a8802d0132065c40e8d52832f3df43db84e31aaa024c30d8d58826309c413c80b3016a0ad400a801f026105d6059806705620acc13a417187ae1ebc1d4817482cb123407f84aa82970ed43ec809e822b19643c240e182de0d32067c659065a0bb2058c12102950216090848d01fe133c749814a80c301340248055171e0b0c030817f16aa271c5b94055809a012416080550092013414f8b731e762fa41ca8bf1018e0214595818301622f0c0d68bf30c36249a058c049009a0214595829f16e60ebc3888e410306031c19f8f530a1225ac5f740858092013414f8b731e760b0c1608633050606ac0c289a3175d015608a8b548093021401483d902b6013416080cf0066138c48a8243176e086c0248b39016203dc0708b5b00aa063c0b8809d17ee1c4402e8a4b0dde247c06e829f16f5038616082c3022a271c48f85b316f60b2c19f87190e221be472087a117763fc422285b917ee034620f8126816302142718915052a06c4042802909c62454160824300922ce4067815b009a2d6c02a817117ee292c1cc891e8093021401484e3122a0b041218bb7052e02f4236804916b62e7c5bd80b1036a03da058c2c305820b4405840cf810a00a40ad84e315e90216271815b019e2bd40b280cf01a203dc04285f7009a18e431782830b6e2edc2c9829302b6038448f8af505f60c1c5ad815d028225b2042c1a901090346067819705062edc0ad8af501a2058a0cbc15b019e2bd40b2cb3900be034620d841f0bca2fda067c0130392033c0688b1d034a2c8c0b286a71689059600981c902b62b5c21185e701a22c74019827914fa16247e78a3081a3004c0e485e702b62b5c21180330b2618ec4a640cf8026033c16281a905060b0c0688bab169a2e7c5b6833f030a06ac48e40d1802606a42f3815b019e0b140e58593043603445738423129a28cc30d825f13620ad2068c59300260a0c02686390c5e17dc2db80cf058a056c0b1841b08461824068881f1e26065c00a8451014d058e10d85930bce394c40a8e4f0f3a0d7c34440d185860b042924085809a2fa40e48b38809b011c271804d010a0344163801302c60adc5d981650e562db215bcfbb00250596014801301321c442f381c107aa2ef20b1c04d058e021406880130e560c1404c80c702c63ee415b41638026031c026896b0e321be4388846f07b600a410d85e71caa266c3788afb02ca058c02e8958856f004c06381d900520adc1608acf043602642f387190e221be45078e55074a0cfc1a2896b178e2fec1e9899b056a20c41ef83dd105a097c18983c11c7a1e3c2c88788860b004c063802915ba026438887a10bce25ac7dc8b7f16ee11c41ed84210de2349c2a48ee8858f013457a802d0132))))) (q (q (q (ReplayFast.packedGroup 6 0xf0c665829501aa30da14ac03d028239e429040c583ce0f9c1f2841301362d1c5a286af08a611342a0854307c633d41e18ccb0536031465e84e70aea12f467d8caf083a05f442f40c583ce0f9c1f2841301362d1c5a286af08a611342a184550871026e0f38453089a009404d80c509420dc2062c09b03ce114c2268025034605dc1bf85410aea100204dc3790536026c14a8489087e3ff406284a1065e317214ac09b06f20a5414d8d8514da056c62e443f81360de414d84891ffa20d4250832f087e3172197c09b06f20a5414d90050e2a3b7c01c81e70036009452581571a1604e41974489883e035462e44018536401438a879903e20f8c0ad89ac8137026c0ad829b200a1c543cc84a103e20f8c0a9c4e31359026e14a817f0802026c0a9440188a6113474d81e708a611341c98e9882a7054c14a829b200a1c4472081e7089a0f9c0128c151826351c2698a511c41054e14d8039200a1c5476f8379003600940f3832f0272055c229844d07ce0f940a98b09160a10020a9c01b004a079c0a9832e88031abc5c8437987c60de420084bd1a8110061bc81e707ce0f941f18c05180e1abc14a829b200a1c44720845508a6113420085410ade386c2698d7f087306545214401852a0de40f383e707ca0f8c6028c070d5e0a6c80287111c821154229837d034635fc2698e1b149a290a1bcc1e707ce0f941f18c05180e1abc14a829b200a1c447208453089a00940f285431afe06cc6a084d314a2386a14ac3c307c636c414d81e7052a056c6dd859918d50a6e0f3829b07c2104c67683c31b520de421d844d1d150de604d8e0c85370f842098ced17ea0f0c6d48bf308a611340bf8189080235dc69c829b06f20792200c3e1082633b41e18da908aa11340bd817f032a35da0f3c4e3078610041f081e7087236a480287110f42119e1e183e31b6211540ad845b18d510e620081e7013e063404dc09b0e221e8422a83e107c6056c21c8e07191e116e7fa824e8873026c38a879907c600e44d683f100be16241e1801308b629b4584843888b711541f383e3180e3fa470e443988aa0f9c7f48ca283cf0f0c209840108aa0f8401083e319da332c67a841d02b630dc019805d01660aa405b86150c2e16e409a824f0f461e9c3d287970e1e1ee410583f121020cf42c286910c9e04fc0f39021118110062098cfb07c2383401c809f078636dc0c6809d0e2a1e641f08e0d082633ec01c8c13182a0f8c229815b135a0fc402f85891052388a1b4c4010c150b1e229802510ba0da416388cc886f387420f8ca2886319941774415a06622fa209c0211dad10063f485a71ef50f2e22a8fa28793211c42b80fb11050f0e06383a2860b1154226829506090e8e01080b286f30f9c1f083e517e62fd4357436790ba22bc1b088cc86a314641e54329831e264a18fc62d12810bc647888a306be22ca15bc53b021e150212bca430a2d08f611e8257143e1b3c50e429f8a4614c482942698ce213da12bc6d50dce28a211eca21144a1b4450d4237822e0cbc80f420381960b920eec25704aa1bca0d7c68f0871052e02a8049009a2e3a095c35906c6291a086c51b0abd0386322867c8163123405887c1095501c60d7810d01c204ac529810d00e22ac453d86a303ba29941be814a83bb1b7c323881b0f221f6a095c10d071a01c45588a7b063e2ab40a586e90fee25ec33f83a3078627a41cf8f7314c904364e28071035e2ac453d8aad02560434550412b8dd20c7c322866910361e44218410d8dd213ac4bd81e31072206c3c882f080e306bc53d8ab100e22acc08689c50a522a843228aad14760d8c52981ff13f20e8418f86e91086205c40d87570f22116c1e481e312f504365588a7b035e01c4070c531156501c61aa831f0dbe0d9c1b2835b138a294c532807112f603844fc8329080208e408782e9154218ac4098351103227a4398812a81c30d5418f810d154e198c11f82ef021e2a8407088128257047c0ee8e94821b0d5418f864301c3206c3c88a3b07420f240ee80e113d101c646c82030656043415b8bd10802089c11e8237154e27e4095864302ba205c038875704d228ea0d7cab114f60c7c2098a53086e205c3ab8415142e0de41aa845b15660d9c4e2810d035e0a7c15b445b86560d5418f81ff0f8e0a7e4fc8227053d0de650b841314a62ac453d8aa50dd60de41c7809e86f3285c558841314a610dc40887b114f62a943758ab30c82027c1bc86a914c910565528a7b12f6079c558843710361e44375831f082a0f2221bca7b154a1bac41c441395622a9453d86eb0c8e29ec552881b0f222ac420986eb063e10c61fd8a3a882b0e8451d44138dd60c7c1aa836306ca0d5c4e28ab314ca3dcc4f4864710361e4471941ff871e07fa200c239086d0fee1d083c2853f0a7c51d43dfa00e02da0c9c731029106463bf873d032600d40c843dd820203f442443af9d8a00d4661817d19690e6e4a98eaf02910e661d0825106364062196c5ed0c250a6e25b84c71ee1085e01f823284270d7c4c741fb8bda11a47d184171f0639420e4c32d1ca10186271806102b200b401a817b1b0634240e4819703f61c4c3db82170b0a084c6be42178ad63622109c4231ffa12844b28f1283f7158c6c18423005a15bc6c384711dd107265c1862282b305642718c56836b3be407485a482d7) (q (ReplayFast.packedGroup 6 0x114c122809b0332113429e865d0d721a3c0a8c4550c2d026e0968061040605441c3838908a61134122820d0a8613a404d424588a627520a8c12d02a20814415415182a204b400d80251c920544096820300c2114c22683e707c20f94122848b0a7a0904277867107920bc65aa86ae848b04b41018061112a1b84245888c82a304b421b820308a600941c28373070605dc0a882c100c211341f383e10956215c3388467139105461c1838500c2006c01284ab112a1b840a8888d09d2044a101c891025a0e1c1c48453089a0cb42a0412d825a224417d812d89c604b422a83e707c20f942bf8fa3096a080c19986af07ad080e09683e108aa3e8c2bf83e707ca1abc03084b508aa04b4013801b0042009410182a90c2e1f2c2b7883f0dce1d6a101c061096a07dc0968171040614c4120c88d0dce224a101c45307c2006c01284b720a604441d7885682e30e1472b412d80c205c419384b507ae0e042558171064e12d41eb83811056113419384b507ae006c1c084551f46114c01380210556185477785c50182091405b80cf025a1bf20b8c06102e2080c03084ab02e305c419984e305e209040cc84550c2a17342e2843e8483018430d824085e3115421781b0848311541f08027003620ac15586150482171421d8dca82e30bc40b884c085e312dc030843900360094263811909de0bc422d8368898f12dc03083e109820ebc43486e109ea218a21cc4b700c2114c22683e10036009408884c102e20ebc43486e110c60656274854282e30ccc338845508a611344bf8171032a10e2260c0610956080c03044b7889a006c05382a9015912d622a842e8957225424bc8930db62242245c20d105510de226801b086d12262ab8e9088b70f8422d84678aee0eba22dc01b004a04442758118887f25a41f08dcf0877262443c44398d02105a21bc0ad040a02a21bcc3790ba2212c1e1808f00ea321a209c9ed01ed09b60b08d6684cf09b417982668787233403081031192171437088c706ff230c20384e111810de645e85d102050dc608185d111a5054e0a988d6865f0d5c07f8d24865b083441e42958ce61a3c20b42378ba60902101c2a90135066622a876b08aa3e8c0cc82f908aa11344ab806107c2080c14b8cd9065e181c11b829505f70aa441e42959206040c464901f05f508de22a8237020609762e28614846f115415486150b8a026a101c3e105361154226860d07ca182c761868f065a171411b419985f201840cc83e108aa113414d83e71fce0f8407b83e31bc611bc22a844d12ae36f401b815b13de038c1b8837e83330f8417c829b08aa11344ab81990406183430383e11b9601841f083e31b92056c1bc8c6f0206108480f85d1113e235c1b288bc84071154226820283330f8417c844d05360f9c22a8fe7033108de22a844d07ca182c14a868f1d8506660cc809507c20be414d8455089a255c030860d0c0e08dc1e185d30b8a104c229844d0d0613a42a1825d036d104e229844d0a8206dc341825d804e008405b825d1f091006229844d09de100211bc0610786114c226801b004a12f411b840189ea14ea1e5c45508a60ccc2a883d687870de4081c1031206240436f88c886f3008415480b286d30f0c47788f10db623b20ccc3e105f20a6c22a844d12ae018419786070b4e0da4048819885e321a443286db10cd06662c4803707c2006c012819904361d345448c408333162417883e1089a0f9c00d80250aee2a244e4819906f235c4699833f05a20bbc44d4379806e0f841f184210eee34c2178c379034e0bbc2bb837f0ba20bc41e1c3c312061b9c48343c38dc21b74480437f91a2235c37088d286f3114c2268ee286e3158c774436987620fd2197c3e105f2113414d83e708aa3f9a162c8a30db222b214dc0550afd0a5644b88910d9e224a101c3e71fcd059e0b386d70dd224220f3c1e70dae1b8c48541e7920a1b344814167919e1b3c465415380ea2152081c103119a1b6c46541038dd21b8c48340c58dd223ba04dc83f0db62102030c455089a0f9c1f0809b02a601845f98bf506d23842030c153018a308460e809b0406079c1f1815b02a6031421b8167078636ec6518ded1a961154229844d0042388c1dd8f7d020612f405b86171e8610b472189e300c1031622a809b089a182c2c4860d03ce00e40b38049052a107476583f10f2a1e841e58467058a031214ac09b02ce0a5414d841f11110a6e14a844d02b63a2c64e429583ce00e422a809b089a182c2c4841b1fed079e0a9809b0826115422683e7168a2d1c1b48d0082a7079c0b3815b013611541f08153191e00b414a809911121c443d0843b08b6383214ac16702b60f840a98c8f0842138c706415383ce056c1f1815300bd079e04d841307c2009c00d8ced03ce16242c98fb519ad079e1f0841319da059c0ad8c37083e026c22a8889111e171c30a416787c6104c67a83e11c0e00e404d8455089a401438a879902ce017c1f886991c39059e1f183e11c0e026c415815b019626b206ac33f02cd03160c6809e81370f8c209809b19ea2d1c5a283c319960a6c0f3844d07ce009406281a3036632f4657803d01aa33ec20e815b186e0174840863102821c2467f870b0f76294206ac44d0aea3d5422981e707ce0f94209809b168e2d1435780c5089a15d429d84a1053606cc65781a3197a) (ReplayFast.packedGroup 6 0x59e0b280ad07c2195414a84e305350596047817b015a04b6229844d032a1502080c2fb0dc61b9447640ad80c2026c0568102819f114c0128177091205ca056c09b00c2033c08082c10cbe0a540b3812d015a1b4c48240ad8582197c14a808f02f6026c030844d0036233c36888c302ca02b40ff838f10f60bbc1918529044e08fc45f88c501c2191424c416581360184160865f052a233c36888c3004a023c0bd8453033205940bb83e108cd04b60cc8165011e026c03082c10cbe0a540b388c90582197c14a802502f6114c0bb844d07c2006c36981ad117614a41ac81130656060c6b3823705d204b443b41838582197c14a838f112d0406047817b00360094751809b034e2274030809b011e09240bd83e103f2233c36888c30a5222fc08081831a4a0d7416388ae849305ec22983e112fe2d545b9817d029507e6347867302f6114c22683e707c20f9401286af082e197445f853d0202390c692817306ba38dc45741a780c21bac36986e9034e14a447641a7811e05ec0308453089a0f8429e81f9034e34941de836306b2343c456889b040715c474841a782f6114c1f08025034e390c0b98e37040608dc44d8101116108de1ac826c840721ac080886e83f3114c226817b0a7a0f9c1f083e5004a1ad40c181a70ce6390c74386af02e62dcc43981611169069e47181011159060e1f383e107ca2d5c17840cf811e05ec04d806107ce0f8400d83e5004a232c0d3852911be033c454811906c604045ab8b5503f1033e030808f0136232c0d3852911be05ec0cc845307ce0f841f28025058205940bb88b706b2033c0c1885301fa2d5c0fcc6af1a49060e32f82c102f611341f383e107ca0cac81a82ed0d5e0a645ba8b5703062cba067c17b00360094067811282cb197c34a837b0d71033e195865f034e05ec229844d07c200940bb88b706b2033c1748d6702c221d4096c1f91b2e012c0bf8cd8819f0e3c449408f813601840968165011e040c29880cf034f080c47740cf80c2026c0968165011e040c29886eb0dd223b2047c1a702ca04b40cc8061011e14c40d780b185ae1bb436b88f2811f0924067822702ca04b404d8061004e006c0588237048e023c2e286e3080223f4453885110fe0dc4129831306ca193403a82d2816301840b28249034e033c0968453089a196408a8539078e03c415b84e109e20b1411f808f0dc623d442888dd10fe23944698649063a01d405842c5912a1b8c448424984f2033a11bc027003608dc12441a7819e026c13c8e26819f04b40d382c5203e06cc06742c5834e0594096809b0332018408180610a620e4432f8ead0359069e04d8061034e040c0d38165025a018429880c58406031447642038dda1bac48041ad835a23cc36988ee835b1bac36c8908834f080c0d38199035a06bc096853102ca018422a8ec105890b5e48286d911d90b1643f86ed10f906b6338812d07ce0f841f281ad040b1abc271857e834f080c32a812d0a62069c2c48165033201841f082050c6a2ebc35c83931311081632a867107ce0f841f286af082e06bc34a82c5045e36f41ab88b30db222ea101c1a7040622ac3288165062604b403083e707ca081429588e103ce1384473848d094e1f14381868108023a1c42a88b906ae3b22102c2fb00c1080e0d3864902ca018437286e3025a229c47684e10a56239446e848d094e1f1438183c509ea21420d3c165025a026c0cc80610406040c08781a684070f9c1f0853104062f5c47486eb11ed080e08788e90dda23d20d3c8f90dc623d20b2c09b033201841f383e1040605942db810f0cb6040a0b2c09b118a080c096809b033201841f083e31192081446681030bf638146e781a710f608bc44e8165110d069e04d81a700c1081629888c30daa1b9c46788cb035e0e4c4434203825a009c00d8203040a0b5c1c883930491081610282d78136080c46288cd0c92089c09680611192040c37085fb1186138429588c1117e12342cd87010fc50816096809b0332018429888c311921b5437388cf035e232a101c12d013606640308203040a14c432d86b911861a3c11cc8cf0daa2322102c09b00c20f8400d802107c6040c2e9840106f221ea101c28d0136221a0d3c5cd0baa232446388bd0dc20dfa0b2c38d203d043e1f383e1034d023e03083e707c2006c1f28021021e08fc2e98657115622042e881e712063a1c37688b911e20d5c27a8153011e0a3463d410f844e23e408788ab0ca2080c47884e911c213d442a82d70ede1f0c270816511cd080e1028060821f01841c68239022a14e444080f1021e0c6c470864f04060bee47882058dda240a101c85509e213840a980b111cd069e32b85b6825b026c42e8061025a219c3748864825b026c42e8061025a218c3768864825b026c42e812d0caa19c41f383e100360f94012852909ea044c43088450aee15d42bf86af082e045434a8859065e216a096c06108a611342a088690a861b7c2748866813704b42bb809a823f240448286c71205026e08f809b02a1047e0968203040a08040fa81d900c20da40d385371d660bec18c88ef1146213c438811f11b50c66373883e85f721cc428890111ba229c08fc11f063203fc1cd409b825a026c02a8199035e0ccc1d6844d040608040fa8453026e137429d41378ce6009c0108025026e0c3c7168eee8407))) (q (q (ReplayFast.packedGroup 6 0x42e14e8b890215060e2378421124a34344be821d095a15ec32787b904a63b7c37d832102ad042676f8d2700f2048405cc21b0bce02e450740e3805a00cc66140d78306368c08480d7198a363c0e185890b5236bc3aa87190fea179c07185fc8307042466280d71b1e2e5c00984230fc236bc0b8cbbb02a316fc00d85ed08d207247f44109821240f46d1412b8c02154c11a4109825636bc06b8d8f0026108c5cb81090526058c6cc412b972e042e00982970211035e5398da30846042c662805f1b5e0a4413c80d704860fd415783ad02e1042e1478b970026042605e82e481c7186c6d840cf857a0afc37740c58bce086c729879d0f2a1be437889db0ddd000e0858003021102c61c79088815b0fac02f409b80361f5c3fc86c4811f0e943b9406188423a02010c67704d1006e047801b004202b2013c46f0b0a366c206402588de19ac23c402183ce006e27181510042153c0d3806100360904448401b8306009c00d81af072613b427886f48037009c0248441004a19cc34781950322006c03083a3055203142798117082e11341f383e507c61abc02085770a6215bc05880cf1d22026c071812b0c363d6c689412b825623220c1c67308aa11341f380491fcd02c643288670dd22172013c0270162060c44a40b1836202c20c1c3a3055202b207dc0fb083a108c64940fb8306384a058c151035602c42ef83a3055602b2058c1f50a52018407d81ab035a02c4374819883eb03ec1da80c500c103ee339868f032a06ac0d681f501f622941f588a10a5207f4030419587ce0f940ca41fd914e1b9c45141f583560664024819081f71a3c0d581ad009206440588415075a018437380fb19820e8c10682c909fa07dc1aa8389055610ec75e41ab835602b40f3c3a3004e0aa444a41ad91a606b40fa81e711a907e6343839f1db1079e1d180610dd2079a0fac1f511b2009c0d388d683eb06b446983a300c21b5c0f3c2ab117906b60d6802711ad06b60d688d50363115430b81a78caa069a0d6c6790bbe234c03080270d9e235c46c81ab8cb6069e02482948333237c46a83eb11ed0656160865f0c79031606288c311961b9c46441918cba0a520c1c41f1931059e17b8e830cf502b605680271199058620f83ba82af00cc0ab40f382b603ca0a9c6d70fa504de01c83f081c30c94070412d80d209ba08fc0490535009e351802682330b0416d411582fe103a089c30b1c8d00060008230821f14444b140bb8a3602ea081c03d0ef504060178482810b00c453f4027804e040c0308101010a009c41f41038202018401386db00c220f4042c2a9092d009e08184e902020ccc3388027010a023c08783cb07ae0c0c1d684170cae13c40b3410f820613c40808103011e045427481190ce2012418282b1051a043c08941198202040c274808f00420aa405b89330b8a222c44783eb11110456274808f0ba60aac089c83b106a0fac41b41038202009c1998061010a04dc1d682450362045207dc0fb11b50406080810300c10406056808f00c2232437088c309d2138427a84f1117e230442588bd07d6123409088c50ba617141e1887b118e133c12987cd0fd616f2013c0ad004e018408088c30dc22322080c0ad004e047c08084e90259009e0808453089a009c2748112822b22343708890804f009c0d584b6804f040422a844d0c2a1714303810108aa045430a85c5004e0a941e9833308a6113400d82a10232091a09bc9050dc223ca08cc659056e0baa08ac08f00920f3c0808333010a225c122820103ea045426e8136822b114c226853a8203018408086dd010a02b408c88cf1186080c03081010dba02b408c88c3022a07f44194115815a046403081010dba230c0ec8115023f081c4194115804a114c0bc80ad10da22bc343885d06ce045208cc06102020da410680610db620f2080c0ad1196018408c8368810b018435d80850202047a08cc20d107d04561a381610321044e104854282031b3c3648906810b1aec0308101022a13a408c811302a622ac04784e109e213d447388d710aa0fac18b88f90ba61714440808511fd044e27482c10225054e03086c9022a13a408c808f114e138427884f511ca234c42880b1062e174c2e2887f11fa021603a84070109046647086c911b9045608a86c90d9623b208ac9030daa23c2089c67108aa114c00d802509ea196420b86a107520dcc3258113022904060568061119a1b2446440ad80c202b435d81e6815b01841da8103015a242c03083e707ca04642e986570b8a220474388ff02020c6c12988b90cda138427a82bb073e239c42a81210ee61d4c13584f102a50466056808f00c223e408084f111ae0fac27488e0815b02b408c84e900c21b8c047845509e2097405888d282cf236447d83eb11c505961d98e38825b114c22685428233040403040fb87d623a2058c8f507d62372056c061076a040a04dc3dd114203ec426408f811e05ec056812d02ce026c030811902ca02c411c4119815a19c41f383e107ca15dc10280ad0caa0464047817b0332114c22683e10036009435c869502ee41240c1803519b2061465a41839a4a34140c38ca882cb059c04d80610162230a08cc165015a023c0bd801b004a04620b2c165015a19641608671011e05ec229844d07ce006c1f280250d5e04541e3811309ea14f208cc7f10231) (ReplayFast.packedGroup 6 0x4ce81e828301e6056c49d8c5282073d44645408581520a0c1498031084202142b3869101021edc0a087351a4a295c682408580ba34d46b982110ab61c8404240cd8ade11ac0ff85f30a1e3c5c2fa8a4300fe27ac34e820f12a217dc81e80cd0d72195408184410502160a081cc5318f6323c05e850c819b07fc2f085f708ea017406686050ab6186c3f7870904d235da066cd25035634e2046c025002640f40468dcd0ace41ac68c8f5118de00bc0cc408da07a2ec423581ff003617842f98a4313d636f40ad8c6f03563742012c41d002641ac012803f0b26032412089210f32186c3dc85850ac602340818ca1019a02ac0b182108207107401f8593124203243cf870f0f2a1e843ce86f908de0174693824f067a01ec2ad866f0242094c0a38b5f01710236235850f03fe3c5c2f085f30bea290c10786a310290096835841d004a02342b386910f6e1ed43dc87350f2e1e8476f820902b630f476b84d31246313a046cd1f02b602f476b8f8d18ea02ac0468057124606e42ad818b0206358a012c5f708d6004c28781ff0ade3c5c2f985f5148627ac107807f0a7a05ec04686b90cb619540128167088204ca0b3cc79017a186c2b5894a804b107402e80250ad6348c6b28f8d0ab606e4081c93d0e110396072810303063d445a7410381ae059c072906b0026108402e81c904de02f476b90810156248c38481db04d209da072c0d702ce0f6c009906b01ca072401f80bd02b63b5c7c680ab189208b402b81b903b6086c62d818b01ba0cfc7e940e5883a11bc013856b0ace03944be861d0ffa1d040e4805d08d602f476b80ab002a076c053817b1a9642040a082d10e121c1c081870b0f42203469380db0cf5059e009903d02ce09b45d8817082cf004c835816702b6069663b8ae502e1059e20e846f00ba091c2b382912102050438487070b0e1e5c3d0820b081a102c2528e2f034a059c3ee42919a42049468f4277a07a35d2137d03d1a6d09b681e8dce84d31c2c042424988d607fa013c03100ba10842378081004e16140a087b70f6a1ee407287970f423b7c490820b14b2349a123c05d084211bc0198585004e02043db87b502821e5c3d0820b07e2165c20542458c36335a121c61b186d0906237841d14b908fe006836e8473033c05c42378cda19bc20442318c36323a110cfab1e2d08362f587288413107402e80330102093c03d8a5b07e1081e13080b8840b0df415741c9852e02a2072c03300ba107423787b70f6a1ee43cb87a11dbe082c1f88d27067a42042ca80e48333050404040d78332035c0ad8c648333072402381c914e607240cc80d718be00dc04c87190fea08142f381c30b120b642fe4205925231a200dc01b06a105ae00d816a824b006c092420380361842100c01b0d2507fe00d87c883fb006c71441f5803611620ccc0d70332309c02381c981ae07240fe8b8d03e907f60cc80d702b6309a0fdc51b06ea3c7a0fac15b18c5072606b818302b631a2062c03f018904262f381088113130c2d68088835b256c1f684288333035c0ad80bd18ca3b5c1ed801500ae11b4634846b1cbe02ac8278221187631840cb8c5f067e037410d803b09f104c634f8352823b09fc171410b8b6204c2084c75107f1038e2df861481af035c071810b00620174237842107b604743aa82770b461c6438887150cda098413186f90f42033c084411d81ae038c085811d0332006c2318b1b0026070c2c485ad0b3e3e0c22c85e1035a1d720ccc031084207242378421033107262378cc30b2606b449241998e8e066426b41ab8c361a9c3b88092823b042c07180d7017a3e3476b80ab1246065c1a6811d0c3640f4018805d08de10841ed81ab02c636a20d5c0c51b2d04be33a8dfe823b00c402e846f08420f6c04984ad043a24b449f87b50f720984131866d019e0e943d08edf0ece04bc69340a99dae005405e82e5015211447d1410b8216038c06b8183199200c402e846f0842047449b8da6834f1e8476f81919a4e01e421a890e823b33245d08ba500620174237842107b6048c12785b90c2a1784228845704363c6c2d18ee90e321c4413082630ac61be4377873305163f1c08e90628307004c0a8c5ed17763e8c0a8410b81c600c406b805d07b6042c05e8f8d1cbe02ac11681b91a2a076c0cb892b0436061406e8fd282170a5c23580130fd212fc32d86ab0b3a07ea071c0e314e6042c65f80d70306364c0c8860283070e745dd410ba07a038e0c181a71b4e06640c1810b1986038c38e80d6834f060c3868d8c8307042c0d381ab01c6035c0c18b8d16322c540d681b188de10841ed8093043a249468684ad0f6e1ed43dc857b0b1e1f7c7db87a11dbe1f9c3f6848f1a4e055c3e887cf02422bca0c1c279030609c46dd8cc908de10840e4828d1dd2158c2b286ed0dc206c46dc41c999922e9c2378013055e0ed40e48d1515a607842b185650dc236e40d881e787a20f340d741b1817606c20e4ccc908de10840e4834303661e7c38788248393332477485650dc236e421981b19992076c281892b0f063d0a089c6810d06044c0d7d02f07bd06b630d8cca83571c340d3c10b00262e2465f874702e2364a085c46b0eea042c06b8d931b1a0644019846f0842024c10e8925095a1ee41298edf02ae0c8481141998c3636a20cac28f017a05d20c8c61b1b29)) (q (ReplayFast.packedGroup 6 0x67450c410382ce011c0108227004a33ac0ad8133048e15ac081412d9866295c61241238c0a30b2049c4c502d606d2048c51503e90186283820c808f02440238061080a035c01281230126186c1ea8cfe824701842f38047084211bc3da87a1024e16e4048804700c2052c20280d7004200941ea812d167e33fc156828d03560842048c04700c2101406b8025018e25cc2f3809103821ed4049861b0245024620280d70296009458981c6808f101406b80910296101406b8025008d059e386802080c30084386814b080a035c01281a480ab11d42028060809329cc0104027802e0852010c02500420124202802700aa2c7c0e340498092101401083d5004d03d621a8500809303d42028021004e01540a880250042101401381670092108402a81230aca16143db87971ca606965a181c681eb0724010802501ea33ac0108025080a009c0638cfd009210840128d010aca15dc21a894282cf01540d240f5880a00840138055004a03d4091861b02ce069659f81c682cf1594120412380aa2d1c0e340f5804210140638026809310140108027004a056c02a804795b2071a010c021171a011c0249005011b107423787110e2a1e8476f8799024e340c19e81f1026e094c190857b0c9e1bea024c04700422e340ad80490349011e010804714da0084023900500422e340ad8f7d0f6e16142b5804902a2328a023c021080a035c023808d200903364b98034811b048c20e846f00ba102c1ed87110e2a3b7c3cc8d03067a07c409b826304560484246859501ea1bfa023c0470eaa0084063815b1efa1edc2c283d50e5a311c2b28c4a808f0084802802102b601243888f7d0f6e16140638973006a0f5402380dd011a2bf40e3408d9c82202c111404798b2159462e4021804202340668047149e059c82b89291a410646016805d084211bc38887151efa1e8476f87b7024e349c03c8f0f08f61a4423c812104a615ac2494167811a011c016805d084200842378f1b0e221c540c887a11dbe151c0938d2700f23c3c090814704a609940b38752832310842378f7d0f6e06f43488dde808f00840468047019904a600b9052808f04a4494804718ed04a6237804720ae30f477e8f7d0f6e06f463c40cd83b2004c23780cd0842293c68c81511b9e04a46e684331ba2357430d87fe825300b42b38ee8811b0234010840501ae052c0ad8191025200b40d34191884204a657281c6811b00845d8814b080a071c06b407b84e609fc0d7402183920914046843508c612e41fe80170386167c2d68589008e00dc04c8f7d0f6e1c643fa8013080a035c23781291dd21a442b180211f0614ec351819100f6327c345860083231c5476f87110f4201740c84129886a118c25c83fd002e070c2cf85ad008e00dc04c8f7d0f6e004c20280d708de108409481ef0ade083c28b801b00422e520f7cc9f037a3282094c43508c612e41fe8015006e026438c874f0386162415c859f0b5a415c0238f7d0f6e1c5c79686f90e2a004c20280d708de159c12a81bd16022c0c6248f83031204a45e280b70bc206e40f782331f8d095638b8f2d0e321be43a78715006e328c6258b07031204a405b81b903de283c119c3990465033e0de8c8e811b00dc04c8f7d0f6e1c5476f87110f421c6437c8245080a035c23783db011a3ba426b86910ad6095402e85a3024e349c03c80cf04c60984336813f0172124a046c03701323df43db846f084202340de825582b6323a127c2d1031e000a122c055048704bc0e341a780ba15dc23781c3097210d42d6859f00423e0c7d7817b1e861c440d38714848315dc4a5420b8a921bc2103c46307fa0ffc261859f072907262fb802902a106f630d847c83631b8c0f941ad8d86185a012c1ad164e0092002c33f0bce05f43db87b50ebe24f4144828b037a06ec12a80050ece0b341b5402583b200920d6c405017e035a0ccc5f30669060e37b8449089d05c601d903e82cf1f9474182d481cb061406e821b067e1bcc39b8f52819317840ff4025880a0092054c0330361021614780a8807f09e40d6402b80662482013c0d7004a00fc013802b010901ee28b86208057035c00980c900f6118c023843512aa070c2c4859f0b5a00ac6198ad91f0607d42f0824304b500ae23184b907fa00ac00b8a13084211bc040847902821ed458787a11f06349c0fa84c91ad901ee0648ce901ca159c5948b2d0842017401880810d22051c09f87b70f721d7c76f820700f50326009850f0ade3c5c064812588c612e421a81c300360ff42cf83c1002e095a064c0c901cb056c61640c9965a0f6c210805d006233b430d856b07d208742568081147a1edc3da825904c604fc3af8238810b0914072403f804e004c2378151168633ac23184b9008e10d44aa81c3186a0ff4656859f0b5a108402e80170ab63e0c3838bc50f4202144014027804e04942b58cd702b630dc064879f0e1e1e543d0879d0df200fc20e846f07b6017419e807b1a4e051c09f82610cde08e2092c5850f6e1e5c06485850f723b7c3da87a10f6e1e5c0ad82091851009e013856b0ace33fc081c1251a01009e0098103004e056c0a88c348267049461a410382a23352072cccf08c6011c4aa8c290c0a3292066c15b18dd02360ad8c8c810b127c693402581ae03948358013004a0234066903d010a040c09982930151) (ReplayFast.packedGroup 6 0x1dd402b80ab069a35bc6e48de3032200a2070c54d01bf11d4010817701be208c07080051c0611c423a80251c0a05840e380d703263c6a070c17701be208c1ea80d70ade11d401280051c0a00b4703861b0ad628f40708d6f03a210cc05b8d31003a062478f896f03463de46f140e18ad6186c475800517c62f7c016817f1e8625bc4e987110e2a1c5c2218e411e5a3de46f181b31a62050406e8f53100a07cc0ee83a703760efc3b340df82ee001423a80250042090c40e80d701c2118c25c813d1c3211c406f85671afa014469f814103121e2c24081b908361cbc05b40e188ea00840bb8243103a035c25c8463000a070c82b8435025e16242cf85ad040e3e0c00a8bc5016e17840dc8f1b0e321fd430085fd0d46186c29d8d410ac6038209ec4630ade143c00d8f170972118c3d98a5507810396072813d0d921b3c51341939efa1edc0de8e0682ef05dc23a8021103a090c06b84b908ea00940028cf3166e070c21a85890b3e16b41038f83002e2f142f088030a2e33c40c9825a80a313142318515033e014481541938c3633d20c8c33f105d020678d8141010102e613180b8831f186c64b4185800a30ba0c1c2a705520cda0c0c94f00ea261a070c1410f15020e23a8021084a072c2e084270c29011e6fa84190b822084023801d01c2185430c8457010505de002882319c905be7188ed2820b0b440c7810482cf164c2ac900482c310645f24153893612740bb415183161d220a7c61500da3a3a0a5c4a10351052633a86710bad04f64eb8a22800300c400041279e0239dc0e781fc81cb28544d0864b0a6205bc5058a2b06be2842000c2d10a12039419f81851ea61cec000873681033fec12740618d36018404086eb0db22b1a040c0610d362a643688a9480df10ac040806e824729dc55486d3155904865548aad0d8e2aaa08fc69d087900ae211802a822719445904103897a3522074c66f076d03867488618819f035c6d540cd952e26fc1b08a5e81531b84054406f80de136418740bb802e2832054c6e70dda2a6a04fc23b013e2b043748a8e813f1b8c37086db1519026e1d9809a811b073c05b40818cee269a03cd017022d01b61d9861680c7267c109899080c31a6c55f8abb0da62a2a02ac48513ba147c0a986db153900063a78723000101261d987ca808f2084036806f1c5a1a0c1a04045813e117c6bf403f8ad6159c70d40298076086c19f80e501ba060a012c1510043013408f40138ad207ca003c5c3150d00160108a73004a00140038013005a01742108021044e11bc1ed87110e2a3df43d08edf0f6e349c0938f0f00f211e41908253024209943a987e51d0616ec31285e304161332009c013000a001c016805d08420084113846f080a009438887151efa1e8476f87b71a4e049c787807908f213241298321024200a40c8826501ae1d64781872b0e62383c6ba854b029100a601480210bda3e8c7f54025800e3c6c0024013800a2e340038421000a0084113846f080a004c01f87090f460584681833d1a4e049c06b832104a604840638265019a009201fcf9f000900960c98758800f00940ad803f191a08c4202815b004a2bb45758021038e035c01f8c8d000a11bc0038c7b008a3df43db80ce800f08945758133000e16bc645404598fe3c847998c4101ae1ea4629400795da2bac7be800718fe314c0748c40807f056c012802115da2bac7f5402588ea059c08f815b083a001402f8b0308de101477581c709aa035a009c0050042089c046860e800b01240b3804703b2004c010802508de0f6c002803f083a015413e804519d22cbc675827100c6092c0a78ca9016e179c0e7898c807f001402381d900260084012846f015200fc5978ce902b6089434885e7185a1ed43dc805d0f42070476f8127196a42042dc8ca90c2a03a42288202807f02a4002803f0c36056c0238021044e00945098c370b0a1edc3da87b90f2e1e8476f8208807f11bc054847b0f723b7c3da87a10f6e1e5c76e8021000a011c113802514260824030803f02b60202030c025008e0014509802104f202a4237847b0f6a1e8411b87b91dbe1edc3cb80470042089c01283db0412056c23d87b71866308c56a803d20a2018449084a50946162c3828753101e099c4fd89f709e613c44b380e113fd02a60028167008e0084113802519d633f40ad8567048e30d2002c04703b2004c0108025000a107402a8b2f04e2011413e80631292053a002c1030152001201fc1b3007d02a601280a90c3633b401280470042056c054861b03b2004c0998c3702ce02ec2c28563044209c430d84330a1e0764009846f08ea1fbc65e84bd0226060409181b9205e24f40aa87a319c5048e05b8f45003a32140d740a982b6008402381d900260094237847b0f6e3b7409980a9043a16e405d861519b233b42f08a0281770084138866b0ce2044a054cedd010330ac2f385ff0d4e30da002c103004a001430d8ced004209e4138815b0a1e011c0ec8013004a11bc657803d186e017484081410e0e161c04087a10b12158c0938d2712be16e426485d9027a1572002c15b0296040c023802508de11ec3da87a1046e00140918ca8800b0094023815b0152181456a8c2b000a15bc05d8c248153009458580a91845052e02381d900260084099c27104f2389c1e883cd025e06ba074c0e912e2)))) (q (q (ReplayFast.packedGroup 6 0x3f40a34217806e1d3c2c9821b042e415472a8235062a0e94128826b0ea608c63b282a28257179c10d812a820f00940de402f805e041a117c41f1379041e0a08106836300bc0a0903b020104464b086831271032608881b1022d013623184b9041e1a8c0e1858901921802003c04d086a3e9c1178007127108be0268e2d1f4e176a116c025033d088e0c686a483eb16d480b41b182f612841f941998bce088a0b8c3391261048e0c485e71dee180437081b081f302440d18198807b086c2c9803d07b21d2c3cb8171046a03e482d407180e2048c36b86cf14f104c634e813103e9081683b8e5483f718b431b417382e605e40fd82048457063474f809c844b084c04e42238b261fcc82d414f825e053a06ac18701a9034e28e80d283430be40124119825e0462082c3290e321c543a78723049e09d411f8037020905460d080f702a2088623582ef0cbe19944f24005800a3d9a10ec005082508560028982842700141dc4211800a2692106c0051ec9082e0028af48413001457c40f7800a03da103c00519f1080e0028c3083fb001466341f1800a32e20f7c00519f50786002861e83bf001464d41dd800a376a0edc0051c29072e0028e1e8393001471141c7800a36d20dec0051a8906ee0028cf6836b00146d941ab800a32620d4c0051911069e0028be6834b00145f5419f800a382a0cdc0051c01064e0028e0883230014706418f800a36920c2c0051a6505de0028bec82db00146a14167800a31120b0c005195505660028d46828f0014689413f800a36da09ec0051ae104ce0028d06825b00146c14129800a3582093c0051b09047e0028c56823700146bc410d800a384a084c0051a7503d60028c9081e700146e940e9800a33ba070c00517f1035e0028e168187001464e40b9800a319a053c0051b95024e0028dd8811f00146ee4083800a31ca03ec00519a501ae0028ce680972cec002c15b000900fe0d98092805701d44864005810600fc0238823005601f44d7806b01ae07241ec8005185e325464980390ace012c4b7840302f606240bf87b7188626cc62a407d809600ac035882301ae11d4010803f039200146178c95007215bc0998c9718e215ac2c9875502ce1c640bd87f5092a25ba025c0050056208c0e4818f1929011e05e80aa807f00ac0418005007e023c23581a10096011c63e8c710336029c6218c950b2601f4084874f0d461e743a289e4814f11ac0d08515052e049a047c03f000a01ac0158047185e001463e80d708ea009464a8f211efa1edc074816080fb164c1fc404788ea00fc0108046807f020c015803f08d600141ec80bd01e61dd472f854d1dae31546388c4300ae00a201fc00500d600ac04183d908ea009403e803f18aa30bc6498c7d135e05b464a403f88ea009401f8581011d00fe23a802507b200fc6128c27025a30cc61a85090e72179c238844a807f38ac0dc8475004a160401f407d88ea0094002807d1bea31546178c7d192a10b401c8f7d0f6e325c30d86a71e3206f201fc03f0c1e017c38c871101c2316a047c461185501f623a8025184e31a406b80c300bd01ae23a80458042090a01fc18702b100ae23a8025010600ac2a680bd1cbe02ac211806b017e035c002803f008a076c70e8e191a7e062c1de86270d21011606b8005007e02f472f80ab08d61dd42118f8d05063b5c0dc852d002a019c15a80a703ae097c0bd806d069617840a080451a3501ce23585150342413c094854080d7153405e8e5f015611ac3ba842307b217a412480d70bc208b434e80050ade01ac02281db1a7e35f401480571dad01160028e530f3a1e6437c87b907d20112035c0051bae357c2868dbe805711d40128083084611d4010806b00e60014411802b1c322c94679402b800a00cc211874719e22cdc59a8b3108e200ac34885890b26163c2c587b70f7233443af8797150a3b7c13883ef0a0a142428387050c5232dc3df80f50016015c02d8059016e3e1418889a90ef2336c19d8e5480e7208c12180d680d7020c23a802100d600140398df5017233cc0028c0317fe089c211810d1a7e379477e81410312002c004805b00b21c6438a84871d961be476f87230c9e01f408083150df609942be8753050e023c145410d800a00cc21184331afa10b40bf87190e221c547be86f91c823b7c3cc87b70686076c06a833f0372111405b81e100ae077c83e40b98e8e001409980b901d326dc1d8856f021902e665b813319b6047c19f856f19ea186c2b58a6680e701ac0028083084602e46fa80731a7e33cc6ea8de51dfa05040c480090e2a3b2c76f8723020208bc03e40b980d60014041842301e210cc6fa807319e62ffc6ea8d7d085a05fc7fe87190e223df476584a10df239043db864f0b1a15bc70e856b03c2111419f834503b603a40d98103139a265c4e184e5016101ce002803308460f643a38cd1166a2cc410d8e53017228cc3ce8795027e051c03982610df208e2035c3d501ae01ac09e40b98846164c729811b0b0e1e74161825100b21be405c413d979e035a07ad0810951037e34180f48127118c049408381be020c4118005190d020e81e80df010611d40108475004a001464a8a730486035c0c2800518e21d547be87b7027a05864d781bd192d038637c8e4101a9037e06f80e1207a41ac002846b1a623b5c05e8f8d0506) (q (ReplayFast.packedGroup 6 0x85c041402f84e209e40f38e26803f1be43fa80f7008e080c104820b0346085c041828d003e128425784bb07e6200c2c480910a66409200fc5e70346011c1018995018602b477b860113321a8c36d850b04ba2672009c02503be001407b804704060764005800100720f64104820b036612f400981ab104610a407a808308e6164c00f811f02fe14240b7401f8366145407389c7033a1b1419c861712621a8c2854013897a06cc2b784b312ca14fc30a85bf0d5d002e82b800501ee011c10182090416059c0058efd03461c4472081250421002e0b384b908c600940ef82090416080c77e816b0e321c443fa8e4114e61ecc1e0804d0386020c00b810f0422162483a86a302e1002682b8000800b056c004815b0016020c0ec801300022c9c2f38203031a183c38c87f5000a162400f8600800b056c0058083164e080c0ec80130002017c13c82710836063430787190f0e082410585df01861a0c23f8223059200142088f85016d007e35380c28027056c0058a730105004620c80e080170094005815b0022080c0c681df03b200dc04e87190df21d3c3fa90570002164c0954011a0d6002e005815b02ce0764008828305a20d5408f80051f1a3b5c1a68057113200a2008c46b044e0d5411089bb05ce10c418082fd041e075c7c6400b82b6080c0b3803b06aa076411287190f0e0b440c580c308fe002601281de8007208c084400182b608b400180a7000212840c781a900121d0c035802d01321c6438a86f90e460044009813d0d1a002a009c4a1034612f40c2802f01b2003410240118e8601ac0c4800a8013000c053829b010a08b407b81a9031e01ac0c682cb0e321c5c3c38f2d03220ef43528339043a007c4db81850326050400940038022056c0d48031001204f400186f90e32016c0c280a5013201aa02dc009027a000c37c871902b606a4008818f008e01ac0c48f428013056c0d4803100220004250818f001206140a0817d0a421c9438b80471e8601aa004c4bd0001000e10d8003030a271c19c805a8007056c0d480310436004400084a1031e06940d38141008e01ac0c4809d0e2a1c5c76f87231e5a00bc00180d90012036c167807704c2068c73b907503720ce40f48477050900460ad81a901ee0004250818f002201ac16587190df202040c2821b003e016e72a822c803f0ce44e3821c8023056c0d480f7044e0004250818f017a397c7c681850372062c168814100061c9c38f86f91c8200940cf8a09027a05442758072801712f40c24001831e002c035801100ca03dc00f819300020a5c147819f014e24ec09e807f13ce413c00b829e8003002c0358011000204f423582f48003002c03580111f1a016c0c2806501ee007c0c9815b0352057c19f834d110a000404580a680cb002c03580110155016628b801d1291007e00f817705360044172401f80b601640c2818f001601ac0ad829300220a3c07b89b9014e15b40c5815d05a2246c17e801f1ce60874497405b801601ac0088e5e80b3063c0ad81a9030a0504005806b0526004407b818b121a028c00f8131043a244a00fc1d1014202d2008c0bd001601aa007c00f088e05a2005c15b03523c6c0058719030a1be400880eb045a25c409d80a68023004409e822d0bce056c0d48f1b0e2a1c4401681770536007c053821b00b2185c30c84510be617040cd83db00ba0704379819301b2294202cc13d053608b40ad81a91e36004412185e700160614388817700b20ecc02d80650326155c0d9810312ca07d40584065827a0a6c2a381c103ae066c180830d00ce01ba02dc3b30536090c09e817705ca02bc02d819303ae0704180830d00de066a02dc3b3053605dc0e9855700f60abc1e8814f0366259202cc177053602dc715801d002a019c034819b0382064c08c86c300f1007e0bb829b051a05d4063818f02fe0192008c13d045a179c0ad81a91e361c4472087190df203dc10e80d5030e395422281b90022086c4c58809014e064c00f818e8017056c0d4800b0282063c40483d5037207140c985a10279002e14d800b0486063a005c15b03523c6c00587171e5a062402c821b014e007c032819301ee06442b4876c80b308b40ad81a915ee106c0168f1b0e2a3b7c03b87171e5a1c6437c90551caa0e9419c80590de60f6c2f2819a80b309440c481d901e202540ad81a9034a069c06c80dd01b604f43b382630636029c0f48065037215e44e7400b845a3c6c38b8f2d0e2a1c8c38c86f9034a069c00580570012016c02c8ed1016e063c0dc8141031207a4080831308ee4152075c143138e114421e40658322007c0c9815b035200b404b87171e5a1c44720856900ca04f42698185009e0b8408a4065804a067c0ad81a9005a025c38b801f032615a41468f2d0e321fd40ec89710346061448c8141024607ac4a78589037203ac0328144803f00940cf815b035200b404b87150e463b7c38c87870df20644089813d12f226dc00a801f00ae0ce472a86a5001a03dc1468971028d044e0ad81a9004a067c0c8802d012e1c643c38113067e088a089cdf5033603dc012819f02b606a40c8811317160612089c05d07b600b404b87171e5a1c543918edf0e321fd40a080dd024601dc3798101043e044a0a3c1b1030900d60f181fd006a051a0f1c1e303e205f40b041e3806a05fc09940fd83c6) (ReplayFast.packedGroup 6 0x4c017812d038e07747c68ed71f0e086c00b8067061e0acc03682930bc203dc19f845d14ad00be014800b025e02f4010801302b600147c68ed71f0e005c02b8067061e0eac15983b3056a0a4c30c85cd0b9203dc2e78e35000200bc20f8071006500be067811b127603ca014c00b025e02f4010801302b6072c2a68f8d1dae06547c3801700ce024c18783ab05660ecc15a82930c32172407b85cf1c6a000407d8162801702f47c3812f004200e44dc830f00263b5c2a6819500ae00bc07b800b025a076c0ee83db0052397c083400b817a3e1c0978021007226e41878195005e03dc009854d1f1a06e476b805700661a9c00a8f2f1c7603040fb83b5006e0cfc0098197025203dc2a680bd02b600142358e5f0036002c099800102820b4404486b912ed00de1b687811c82396472a8a09043604a2019c0d7011e049c1ed80291cbe0562017c0bd0239009e022882301d2009c0dd8473002607c4284815b000a01741ed8025040e07f42f3802f00d600cc20f80c5038227444ec807d0f2a03dc1a18160805f009410385e7104607f40748027037611cc00981f107b6415c4ec8160804f0084025882307aa07bc2b7850f03fa03a40128207002607c40ad8005004e006c0ff85f31486083c29e803701ee1ae47c581b70caa3be4035841f005e058c2dc807d04f2176201bc56f0a1e14f4107838b0d5e0e4c157805900f5009e01282070bce208c1ea81ef0ade07f40ad800501d2017400981f108a2118c30a806b0b72107c017802702c2040c3518036804f0f540fe8025040e012c010815b000a4204384803d004d00de01282070096008440a8026805f004c0ad8005042a03dc1de86a7067e3d743c08e411cb21e8401d4027805e01f200bc3010921004e1228823006e14540218013002e185c2fa86190b7e04bc27180250042290c01381c307823e2c06981a302a5009e28a80430026005c30c85c3025e138c0108037136a3e1430b85f50b7e009400080271f160f4402a4027825e14540218013002e18642df86170bea138c0108a4300ee00dc4da81cf1c5a170c7c280490bc21a8c141802500ca106c02880c107a20cc435c831f09b613ec14f801d004e02cc020805f102a01f2028c12f09c6008403b8515006e26d40e78e2d0086004c00b86190b863e1402486170bea014471d82af09e6137c0c182df0cbe020201bc5150086004c00b86170bea18642df85c3025e138c012802106ee290c028803700aa01bc35a8793053e0074046406f8a6217d42718021025e01dc01288030d7203b406983491cee137c08840559f16196c2db85c91c4d00de0e185ad0b9200da028c4e30506010c28a8013002e012430b85f508a204bc012802100c203e4050831f07820002024c5150086004c00b86170bea114409784e3004a008432a805101f21ae201bcef3055d005e74880491369004e02184e3004204bc03b8515006e004c00b84510c2e185474885c30b8a172c4da81cf00c9005e01b8013025e138c01080910bea17cc00b8051825e138c01084e10d020b7c0404037825e0a0c27180250042056c002813f03de028400084b908c6014421a808703ca0564047803701ed004e021812f09c6008402a8013012217d473386190b8602641d4834f07a201ba04cc04300aa004c04885f51cce18642e185f30a2a0ed42718021025e01dc141802502b6271c4da81b9039e3e1406083d101ee02642b18a430a8605ec052809b014600047c482a101c9029609784e30042137c2e382df0cce0202051c0050066107c06780e902120504115409b8242026c55986cf155d026e36486db1561026604885f30bea138c01080179486277a009c04300aa138c010812f00ee0a0c012851508a2118c30b8615085e00047488e670b8626d404c80c1026a0f44198809b002614d427d401381ee0cc44e390750a7e1e6c00b8023094213fc10985c7060e004a04dc4e307a203dc19889c708c6000414180250a5e149c83a84fd002e0074011841b0b8e02cc18382a900c6084c103816300f901562718021025e01dc28a815f013e015474889c7136a073c0b2809b1c5a1a1404c852f0a4e0c4405180a514722a0c54d89f514c6191405340a58622029437487d514d6280452080a78cfa0e941288231101d02965378ab713c203f41ac898101ee0cac1cb40a381461b7c3718a2f147e27fc534825106b61da40fc40a381461b6c320867d14be033451a84cb101d028e51b89c114c227cc1d2836104a21df2021c51503a215bc79589791e8a1afc00e8042813f027c05480a30dca1b7454a40a381522a5c3758ac48143138c06b81c900f207ba04ec12f05ca042c15040998d2e138c01086150d82170c037408587420d9437181e10ff620043b2879105460bcc1fd40838f5607aa040c63d1006038a03fc1bd021201e60ad8599000901de1808309039a0f7a039c5e11fe901be7c283de80cb052416e402b8056245a021c1d10a3605e42b0804300f605cc1a7405b8196093201bc141020900162718005006e082c121404da02e0322023c2010ec500ee22280d08073075405a403789c602e2018c1551491007e239816e8027081c03e81ef0d4e0662005c005025204cc096822f023500160ad8025000a03dc02381df0406082410581d900160004009816703123bf438c87110df2390400f8211005e))) (q (q (ReplayFast.packedGroup 5 0x1c2718093002205b40a080dd002a1c543918edf0e22056c00283db00ba005a008c4e3000e006c0044003800e138c001801b00024134008401b801601e400ac823021900460ad8005001605fc01680970e2a1c8c0b6814b0d19000e0ad8005001605fc01680970e22390427184d30006000402980110bce070410c81088023138c001800102b60014005802d037e05fc04b87111c821c6437c80150bce28240e080f7002200fa001c15b000a002c0168c1b01b205fc04b87111c82134c0df84e300f2000c027800b00f200440ad8005005a025c3888e410e321be400a827904e2282407b82e112b6389c2c483cd00990066005805f02b6001401680970e2e3cb438c874f0b2607b411a8e3d0ca601d404181e90ad21e3200bc229128900562718020800f016c0978021000e00540d686150b8606ba00ac05b004204bc00380150342005c0d7807b00d209c477785c30046006428b81fb0ae5006602d812f0042001c00b81af0b8601ec2f985f508a218f434085d90cc2011c107401788ae07542b78f44802b005c4a481ad002a119200bc1af00f60f7c18680691dde053c00c8464800f016c097802106020bf4341827f000e005c21a85dd127216fc00d4017800e128402d800b00021ef400e400784fe005c157868305fe0c046fa805b025e00840d0800b012a056c00280070002401438a8edf0f32007420d805f026e071c0ed85891bda055c03f813900620cdc08c82a0803b09fc00b800b00b6000480287150f321a0c17e83011bea008409781a102b6001401685dd127216fc2c483f1135a15bc030809f0d7e0152003c68305fa0c0421a89390b5a001c30b846514aa200a003c4350d060bf418080130d7e001c2598517003a03bc2ab80b6802f09fc34182fd0602016c010812f07a207dc00b84350bba24e42df85ad0036037c27e84d10aaa28b200dc4b107ee006a00bc05b07a2002c04a80170552004c10a82fd03ee09fc0ad80050002009c2508edb0302121a013c05b004204bc00b82a907a20bf40fb8327004e00040058095002608541da86831bea068474b8029003a005405781170af201fc4a7899501fe263a014c05b001602540d08013042a03dc00b812f004202dc0dc814d0c2e11442fa802910061ae425981b700c500a600580950026085407b856f041e08f43518041041a00da013c27f0d0609ec05d8f610a2e02dc401814d0c2d005e02d812f0042068400580950026056c00289b900723e1c05981af003a0b9471d827f023a07dc19382150542027420880010b120fcc76584a1005632140db400b89c6009401380bf017a3ee405e808b0052002c09780bd0042) (ReplayFast.packedGroup 3 0x14016809502521d5438c87170fea1d3c37c8f2d1046046c03c8001086a179c10d8a0f1dfe070c01a81330b123bdc0a08127046a1804370808503e5000e271802509c6001c00181cb0a1206fc00580090e7e06f2004c82309c6001c00181cb0016056c00281db08e6415c000842d0e221e840e0807301a1000e005817f02b60014271802d012e1c447208003002206fc284800f002a0024411801f01e50026005817f02b6001401680970e2239040088985183600340df84d309c600640044015801605fc0ad8005005a025c3888e41000600440df800f09a614242718823003e0422008c15b000a002c0bf802d012e)) (q (ReplayFast.packedGroup 1 0x40cb84e302b6001478d85e70e22070441180ce8003138c0018013034204b400580091046046c03c8a730001002600584e30006004c0d0812d02b6) (ReplayFast.packedGroup 0 0x12284e30002000c00381b4800700042718003004a071a001c00b0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26602 : (runProg 6 (evenMask 217) (s26602,get4 s26602 0) p26602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [24, 58] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5951 := (m.poolC false [63] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h38 h46 h52 h71 h85 h88 h108 h110 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u87 := (R u119 (R u88 (R u71 Z1184 71) 88) 119)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u119 (R u101 (R u71 Z2000 71) 101) 119)
  have u44 := (R u108 Z2223 108)
  have u55 := (R u119 Z2806 119)
  have u120 := (R u119 (R u116 (R u88 Z2892 88) 116) 119)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s26602 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3832,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z815,(R Z5413 u120 120),Z815,Z815⟩,⟨Z1762,Z6590,Z1762,Z1762⟩,⟨(R (R Z2778 u22 22) u38 38),Z7733,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z181,Z4308,Z181,Z181⟩,⟨(R u116 (R u88 Z1034 88) 116),Z5722,(R u116 (R u88 Z1034 88) 116),(R u116 (R u88 Z1034 88) 116)⟩,⟨Z2055,Z6834,Z2055,Z2055⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨Z478,(R Z4712 u120 120),Z478,Z478⟩,⟨(R u91 Z1381 91),Z6019,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2275 108),(R Z7035 u128 128),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3337⟩,⟨⟨Z674,Z5054,Z674,Z674⟩,⟨Z1537,Z6282,Z1537,Z1537⟩,⟨(R u57 Z2503 57),Z7372,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z5503 u22 22) u120 120),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1825,(R Z6708 u128 128),Z1825,Z1825⟩,⟨(R u57 Z2916 57),(R Z7811 u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z287,Z4436,Z287,Z287⟩,⟨(R Z1146 u85 85),Z5760,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2117,(R Z6877 u128 128),Z2117,Z2117⟩,Z3155⟩,⟨⟨(R u27 Z522 27),(R Z4758 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1402 27),Z6057,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u110 Z2356 110),Z7212,(R u110 Z2356 110),(R u110 Z2356 110)⟩,Z3413⟩,⟨⟨(R u110 Z706 110),(R Z5101 u22 22),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u27 Z1558 27),Z6337,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2571 116),(R Z7443 u128 128),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4044 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z930,(R (R Z5582 u87 87) u120 120),Z930,Z930⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6754,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z384 71),Z4524,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5850,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2158 108),Z6935,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u119 Z3252 119)⟩,⟨⟨Z576,(R Z4859 u8 8),Z576,Z576⟩,⟨(R u21 Z1461 21),Z6090,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u110 Z2379 110),(R Z7264 u128 128),(R u110 Z2379 110),(R u110 Z2379 110)⟩,Z3469⟩,⟨⟨Z731,Z5145,Z731,Z731⟩,⟨(R Z1627 u24 24),Z6390,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u119 (R u116 Z2626 116) 119),Z7514,(R u119 (R u116 Z2626 116) 119),(R u119 (R u116 Z2626 116) 119)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4156,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z992,Z5660,Z992,Z992⟩,⟨(R u101 Z1935 101),Z6782,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u1 Z424 1),Z4616,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1350,Z5970,Z1350,Z1350⟩,⟨(R u108 Z2255 108),Z6989,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3278⟩,⟨⟨Z621,Z4920,Z621,Z621⟩,⟨Z1510,Z6214,Z1510,Z1510⟩,⟨(R Z2434 u103 103),Z7312,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3521⟩,⟨⟨Z787,Z5190,Z787,Z787⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6534,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2700,(R Z7565 u128 128),Z2700,Z2700⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3840,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z819,(R Z5440 u22 22),Z819,Z819⟩,⟨Z1786,Z6609,Z1786,Z1786⟩,⟨(R Z2801 u120 120),Z7743,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z188,(R Z4332 u22 22),Z188,Z188⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5732,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R (R Z2061 u103 103) u120 120),Z6840,(R (R Z2061 u103 103) u120 120),(R (R Z2061 u103 103) u120 120)⟩,(R u57 Z3116 57)⟩,⟨⟨Z482,Z4728,Z482,Z482⟩,⟨(R u91 Z1388 91),(R Z6028 u128 128),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2291 37),Z7185,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3352⟩,⟨⟨Z682,Z5079,Z682,Z682⟩,⟨Z1541,Z6296,Z1541,Z1541⟩,⟨Z2541,(R Z7396 u128 128),Z2541,Z2541⟩,Z3613⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3975 u8 8),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z885,(R Z5507 u22 22),Z885,Z885⟩,⟨(R u108 Z1849 108),Z6717,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z296 u69 69),Z4460,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u88 Z1241 88),(R Z5783 u120 120),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R (R Z2140 u44 44) u46 46),Z6907,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,(R Z3181 u46 46)⟩,⟨⟨Z534,(R Z4765 u8 8),Z534,Z534⟩,⟨(R u91 Z1422 91),Z6061,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u110 Z2367 110),Z7240,(R u110 Z2367 110),(R u110 Z2367 110)⟩,Z3425⟩,⟨⟨Z711,Z5118,Z711,Z711⟩,⟨(R u91 Z1580 91),(R Z6346 u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2579 116),(R Z7452 u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4072,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z934,Z5598,Z934,Z934⟩,⟨(R u37 Z1885 37),Z6761,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u71 Z388 71),(R Z4540 u120 120),(R u71 Z388 71),(R u71 Z388 71)⟩,⟨Z1307,(R Z5871 u120 120),Z1307,Z1307⟩,⟨Z2170,Z6943,Z2170,Z2170⟩,Z3266⟩,⟨⟨(R Z588 u44 44),(R Z4883 u8 8),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1476,Z6170,Z1476,Z1476⟩,⟨Z2383,Z7284,Z2383,Z2383⟩,Z3475⟩,⟨⟨(R u71 Z758 71),Z5162,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R Z1631 u24 24),Z6500,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u116 Z2677 116),Z7522,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4184,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1013 u52 52),(R Z5702 u120 120),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u110 (R u101 Z1939 101) 110),Z6790,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u65 Z441 65),Z4652,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,Z5988,Z1355,Z1355⟩,⟨(R u108 Z2261 108),Z6996,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3282⟩,⟨⟨(R Z640 u5 5),(R Z4953 u22 22),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1519,Z6234,Z1519,Z1519⟩,⟨Z2445,Z7345,Z2445,Z2445⟩,Z3540⟩,⟨⟨(R Z798 u8 8),Z5276,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1712,Z6538,Z1712,Z1712⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7694,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z826,(R Z5453 u22 22),Z826,Z826⟩,⟨Z1799,Z6618,Z1799,Z1799⟩,⟨(R u119 Z2843 119),(R Z7767 u128 128),(R u119 Z2843 119),(R u119 Z2843 119)⟩⟩,⟨⟨Z192,(R (R Z4356 u22 22) u120 120),Z192,Z192⟩,⟨(R u88 Z1134 88),Z5737,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u57 Z2074 57),Z6848,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 Z3136 121)⟩,⟨⟨Z506,(R Z4738 u8 8),Z506,Z506⟩,⟨Z1394,Z6038,Z1394,Z1394⟩,⟨(R u110 (R u101 Z2307 101) 110),Z7193,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,Z3372⟩,⟨⟨(R Z694 u46 46),(R Z5090 u22 22),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1545,Z6313,Z1545,Z1545⟩,⟨Z2559,Z7403,Z2559,Z2559⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4007 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z904 u22 22),(R Z5533 u87 87),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u108 Z1855 108),Z6723,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u121 Z2938 121)⟩,⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),Z4480,(R (R u71 (R Z348 u69 69) 71) u103 103),(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,⟨(R (R u88 (R Z1250 u87 87) 88) u120 120),Z5787,(R (R u88 (R Z1250 u87 87) 88) u120 120),(R (R u88 (R Z1250 u87 87) 88) u120 120)⟩,⟨(R u108 Z2145 108),Z6917,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u110 Z3201 110)⟩,⟨⟨(R u91 Z548 91),(R Z4827 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1426 91),Z6065,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u110 Z2371 110),Z7248,(R u110 Z2371 110),(R u110 Z2371 110)⟩,Z3437⟩,⟨⟨(R u110 Z715 110),Z5124,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u91 Z1592 91),Z6364,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2583 116),(R Z7460 u128 128),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4108 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z941 27),Z5607,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1892 101),Z6768,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u88 Z395 88),Z4564,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1324,Z5943,Z1324,Z1324⟩,⟨(R u108 Z2197 108),Z6950,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3270⟩,⟨⟨(R u108 Z604 108),(R Z4907 u87 87),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1496,Z6190,Z1496,Z1496⟩,⟨Z2404,Z7297,Z2404,Z2404⟩,Z3496⟩,⟨⟨(R u71 Z765 71),Z5172,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u88 Z1643 88),Z6504,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u116 Z2687 116),(R Z7530 u128 128),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3750⟩⟩,⟨⟨⟨Z141,Z4228,Z141,Z141⟩,⟨(R u116 Z1019 116),Z5708,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 Z1960 37),Z6797,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z459,Z4668,Z459,Z459⟩,⟨(R u27 Z1363 27),Z5996,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2266 108),Z7004,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3319⟩,⟨⟨(R Z665 u69 69),Z4981,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1526 u22 22),Z6252,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u110 Z2465 110),Z7354,(R u110 Z2465 110),(R u110 Z2465 110)⟩,Z3570⟩,⟨⟨(R Z802 u8 8),Z5366,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1735 u38 38),Z6558,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u101 Z2734 101),Z7702,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z830,(R Z5488 u22 22),Z830,Z830⟩,⟨(R Z1817 u103 103),(R Z6686 u128 128),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R u119 (R (R Z2857 u87 87) u103 103) 119) u120 120),Z7788,(R (R u119 (R (R Z2857 u87 87) u103 103) 119) u120 120),(R (R u119 (R (R Z2857 u87 87) u103 103) 119) u120 120)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4423,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1138,(R Z5749 u120 120),Z1138,Z1138⟩,⟨(R u121 Z2100 121),Z6858,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3143 121)⟩,⟨⟨Z510,(R (R Z4753 u8 8) u22 22),Z510,Z510⟩,⟨(R u27 Z1398 27),Z6043,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2316 101),Z7205,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3378⟩,⟨⟨(R u110 Z701 110),(R Z5096 u22 22),(R u110 Z701 110),(R u110 Z701 110)⟩,⟨Z1551,Z6317,Z1551,Z1551⟩,⟨(R Z2565 u52 52),Z7435,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4024 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z920,(R Z5540 u87 87),Z920,Z920⟩,⟨(R u116 Z1860 116),Z6748,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z380 71),Z4508,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5820,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6924,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,(R Z3206 u128 128)⟩,⟨⟨Z565,(R Z4835 u8 8),Z565,Z565⟩,⟨Z1447,Z6070,Z1447,Z1447⟩,⟨(R u110 Z2375 110),(R Z7256 u128 128),(R u110 Z2375 110),(R u110 Z2375 110)⟩,Z3446⟩,⟨⟨Z724,Z5139,Z724,Z724⟩,⟨Z1610,Z6371,Z1610,Z1610⟩,⟨Z2594,Z7480,Z2594,Z2594⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4140,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z954 27),(R Z5647 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),Z6774,(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,(R u121 Z2976 121)⟩,⟨⟨Z406,Z4588,Z406,Z406⟩,⟨Z1344,Z5956,Z1344,Z1344⟩,⟨(R u108 Z2205 108),Z6982,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3274⟩,⟨⟨(R u108 Z610 108),Z4911,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1503,Z6198,Z1503,Z1503⟩,⟨Z2427,(R Z7306 u128 128),Z2427,Z2427⟩,Z3514⟩,⟨⟨Z777,(R Z5179 u120 120),Z777,Z777⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6530 u128 128),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R u116 Z2695 116) u120 120),Z7541,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,Z3762⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4256 u22 22),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u116 (R u88 Z1028 88) 116),Z5714,(R u116 (R u88 Z1028 88) 116),(R u116 (R u88 Z1028 88) 116)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6805 u128 128),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z3052⟩,⟨⟨Z469,Z4688,Z469,Z469⟩,⟨(R u27 Z1377 27),Z6000,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2271 108),Z7013,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3326⟩,⟨⟨(R Z670 u69 69),Z5005,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1531,Z6260,Z1531,Z1531⟩,⟨(R u110 Z2476 110),Z7362,(R u110 Z2476 110),(R u110 Z2476 110)⟩,Z3579⟩,⟨⟨Z810,Z5381,Z810,Z810⟩,⟨Z1758,Z6572,Z1758,Z1758⟩,⟨Z2754,(R Z7711 u128 128),Z2754,Z2754⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z816,(R (R Z5424 u22 22) u87 87),Z816,Z816⟩,⟨Z1763,Z6591,Z1763,Z1763⟩,⟨(R (R Z2779 u22 22) u38 38),Z7736,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z184,(R Z4320 u22 22),Z184,Z184⟩,⟨(R u21 Z1053 21),Z5723,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R (R Z2058 u103 103) u120 120),Z6836,(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨Z479,(R Z4716 u120 120),Z479,Z479⟩,⟨(R u91 Z1383 91),Z6020,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2276,Z7177,Z2276,Z2276⟩,Z3339⟩,⟨⟨Z676,Z5060,Z676,Z676⟩,⟨Z1538,Z6284,Z1538,Z1538⟩,⟨(R u121 Z2516 121),Z7374,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z859 65),(R (R Z5504 u22 22) u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1831,Z6714,Z1831,Z1831⟩,⟨(R u57 Z2918 57),(R Z7816 u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z293,Z4444,Z293,Z293⟩,⟨(R (R (R Z1173 u7 7) u24 24) u55 55),Z5771,(R (R (R Z1173 u7 7) u24 24) u55 55),(R (R (R Z1173 u7 7) u24 24) u55 55)⟩,⟨Z2126,(R Z6882 u128 128),Z2126,Z2126⟩,Z3158⟩,⟨⟨(R u27 Z528 27),(R Z4759 u8 8),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1403 27),Z6058,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u110 Z2358 110),(R Z7214 u128 128),(R u110 Z2358 110),(R u110 Z2358 110)⟩,Z3415⟩,⟨⟨(R u110 Z707 110),Z5115,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u27 Z1559 27),Z6338,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2573,Z7444,Z2573,Z2573⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4051,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z931,Z5587,Z931,Z931⟩,⟨(R u37 Z1879 37),Z6755,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u88 (R u71 Z385 71) 88),Z4528,(R u88 (R u71 Z385 71) 88),(R u88 (R u71 Z385 71) 88)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5851,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u110 Z2160 110),Z6936,(R u110 Z2160 110),(R u110 Z2160 110)⟩,(R u119 Z3257 119)⟩,⟨⟨Z577,(R Z4861 u8 8),Z577,Z577⟩,⟨Z1463,Z6092,Z1463,Z1463⟩,⟨(R u110 Z2380 110),Z7267,(R u110 Z2380 110),(R u110 Z2380 110)⟩,Z3470⟩,⟨⟨(R Z749 u7 7),Z5150,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R Z1628 u24 24),Z6494,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u119 (R u116 Z2627 116) 119),Z7517,(R u119 (R u116 Z2627 116) 119),(R u119 (R u116 Z2627 116) 119)⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4164,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1003,Z5661,Z1003,Z1003⟩,⟨(R u110 (R u101 Z1936 101) 110),Z6783,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,(R u121 Z2981 121)⟩,⟨⟨Z429,Z4620,Z429,Z429⟩,⟨Z1352,Z5974,Z1352,Z1352⟩,⟨(R u108 Z2256 108),(R Z6991 u128 128),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3279⟩,⟨⟨Z628,Z4924,Z628,Z628⟩,⟨Z1512,Z6222,Z1512,Z1512⟩,⟨Z2435,Z7315,Z2435,Z2435⟩,Z3524⟩,⟨⟨Z789,Z5236,Z789,Z789⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6535,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2706 37),Z7688,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3841,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z821,(R Z5442 u22 22),Z821,Z821⟩,⟨Z1787,Z6610,Z1787,Z1787⟩,⟨(R Z2802 u120 120),Z7745,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z189,(R Z4336 u22 22),Z189,Z189⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z5734 u120 120),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R (R Z2062 u103 103) u120 120),Z6843,(R (R Z2062 u103 103) u120 120),(R (R Z2062 u103 103) u120 120)⟩,(R u57 Z3123 57)⟩,⟨⟨Z485,Z4732,Z485,Z485⟩,⟨(R u91 Z1389 91),Z6033,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2294 37),(R Z7187 u128 128),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3353⟩,⟨⟨Z683,Z5085,Z683,Z683⟩,⟨Z1542,Z6306,Z1542,Z1542⟩,⟨Z2547,Z7400,Z2547,Z2547⟩,Z3614⟩⟩,⟨⟨⟨Z35,(R (R Z3992 u8 8) u22 22),Z35,Z35⟩,⟨Z887,(R Z5508 u22 22),Z887,Z887⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6720,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z297 u69 69),Z4464,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u88 Z1244 88),(R Z5784 u120 120),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R Z2141 u44 44),Z6909,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u110 Z3192 110)⟩,⟨⟨(R u91 Z541 91),(R (R Z4803 u8 8) u22 22),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1423 91),Z6062,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u110 Z2368 110),Z7243,(R u110 Z2368 110),(R u110 Z2368 110)⟩,Z3432⟩,⟨⟨(R u110 Z712 110),Z5120,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u91 Z1585 91),Z6358,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2580 116),Z7453,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4080,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z935,Z5601,Z935,Z935⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6763 u128 128),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u88 (R u71 Z389 71) 88),Z4544,(R u88 (R u71 Z389 71) 88),(R u88 (R u71 Z389 71) 88)⟩,⟨Z1318,Z5872,Z1318,Z1318⟩,⟨Z2188,(R Z6945 u128 128),Z2188,Z2188⟩,Z3267⟩,⟨⟨(R Z589 u44 44),(R (R Z4885 u8 8) u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1483,Z6174,Z1483,Z1483⟩,⟨Z2389,(R Z7291 u128 128),Z2389,Z2389⟩,Z3489⟩,⟨⟨(R u71 Z759 71),Z5164,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R Z1632 u24 24),Z6501,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨(R u116 Z2681 116),Z7523,(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4204,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1014 u24 24) u52 52),(R Z5703 u120 120),(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R u110 (R u101 Z1940 101) 110),(R Z6792 u128 128),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u65 Z443 65),(R Z4659 u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1356,Z5990,Z1356,Z1356⟩,⟨(R u108 Z2262 108),Z6998,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3283⟩,⟨⟨(R Z642 u5 5),(R Z4959 u22 22),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1521 u22 22),Z6236,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2455,Z7350,Z2455,Z2455⟩,Z3564⟩,⟨⟨(R Z799 u8 8),(R Z5320 u22 22),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1726,Z6539,Z1726,Z1726⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7696 u128 128),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3860,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z827,(R Z5457 u22 22),Z827,Z827⟩,⟨(R Z1812 u103 103),(R Z6626 u128 128),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R u119 (R Z2853 u103 103) 119) u120 120),Z7771,(R (R u119 (R Z2853 u103 103) 119) u120 120),(R (R u119 (R Z2853 u103 103) 119) u120 120)⟩⟩,⟨⟨Z193,(R Z4360 u22 22),Z193,Z193⟩,⟨(R u88 Z1135 88),Z5742,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u57 Z2076 57),Z6851,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z3137 121)⟩,⟨⟨Z507,(R Z4739 u8 8),Z507,Z507⟩,⟨(R u27 Z1395 27),Z6040,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z7194,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,Z3373⟩,⟨⟨(R Z695 u46 46),(R Z5092 u22 22),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1546,Z6314,Z1546,Z1546⟩,⟨Z2560,Z7408,Z2560,Z2560⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4008 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z906 u22 22),(R Z5535 u87 87),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u116 Z1856 116),Z6726,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u87 87) u103 103),Z4488,(R (R (R u71 (R Z349 u69 69) 71) u87 87) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u87 87) u103 103)⟩,⟨(R (R u88 (R Z1251 u87 87) 88) u120 120),Z5788,(R (R u88 (R Z1251 u87 87) 88) u120 120),(R (R u88 (R Z1251 u87 87) 88) u120 120)⟩,⟨(R u108 Z2147 108),Z6921,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3202⟩,⟨⟨(R u91 Z554 91),(R Z4828 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1427 91),Z6066,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u110 Z2372 110),Z7249,(R u110 Z2372 110),(R u110 Z2372 110)⟩,Z3441⟩,⟨⟨(R u110 Z716 110),Z5126,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u91 Z1598 91),Z6366,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2584,Z7463,Z2584,Z2584⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4112,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z945 27),Z5616,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1898 101),Z6769,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u88 Z396 88),(R Z4576 u120 120),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1329,(R Z5951 u128 128),Z1329,Z1329⟩,⟨(R u108 Z2198 108),Z6951,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3271⟩,⟨⟨(R u108 Z606 108),Z4908,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1498 u85 85),Z6191,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2406,Z7298,Z2406,Z2406⟩,Z3508⟩,⟨⟨(R u71 Z768 71),(R Z5174 u120 120),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u88 Z1646 88),Z6522,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u116 Z2688 116),Z7531,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3752⟩⟩,⟨⟨⟨Z149,(R Z4240 u120 120),Z149,Z149⟩,⟨(R u116 (R u88 Z1022 88) 116),Z5709,(R u116 (R u88 Z1022 88) 116),(R u116 (R u88 Z1022 88) 116)⟩,⟨(R u37 Z1969 37),Z6798,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z462,Z4672,Z462,Z462⟩,⟨(R u27 Z1364 27),Z5997,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2267 108),Z7006,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3321⟩,⟨⟨(R Z666 u69 69),Z4984,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1527,Z6254,Z1527,Z1527⟩,⟨(R u108 Z2466 108),Z7357,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3572⟩,⟨⟨(R Z803 u8 8),Z5370,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1737 u38 38),(R Z6566 u128 128),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u119 (R u101 Z2738 101) 119),(R Z7704 u128 128),(R u119 (R u101 Z2738 101) 119),(R u119 (R u101 Z2738 101) 119)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z5490 u22 22) u120 120),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1818,(R Z6705 u128 128),Z1818,Z1818⟩,⟨Z2873,(R Z7790 u128 128),Z2873,Z2873⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4424,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1139,Z5750,Z1139,Z1139⟩,⟨(R u121 Z2102 121),Z6860,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3144 121)⟩,⟨⟨Z511,(R Z4755 u8 8),Z511,Z511⟩,⟨(R u27 Z1399 27),Z6044,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2317 101),Z7206,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3380⟩,⟨⟨Z702,(R (R Z5098 u22 22) u120 120),Z702,Z702⟩,⟨Z1552,Z6318,Z1552,Z1552⟩,⟨(R Z2567 u52 52),Z7436,(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4028 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z924,(R Z5550 u87 87),Z924,Z924⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6749,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z381 71),Z4512,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5847 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6929,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,Z3211⟩,⟨⟨Z566,(R Z4842 u8 8),Z566,Z566⟩,⟨(R u21 Z1449 21),Z6072,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u110 Z2376 110),Z7257,(R u110 Z2376 110),(R u110 Z2376 110)⟩,Z3447⟩,⟨⟨Z725,Z5141,Z725,Z725⟩,⟨Z1619,Z6372,Z1619,Z1619⟩,⟨(R (R Z2616 u52 52) u55 55),(R Z7487 u128 128),(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4144,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z971 91),(R Z5649 u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1932 101),Z6776,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u1 Z408 1),Z4596,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,Z5962,Z1345,Z1345⟩,⟨Z2222,Z6983,Z2222,Z2222⟩,Z3275⟩,⟨⟨(R u108 Z611 108),Z4912,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1504,Z6202,Z1504,Z1504⟩,⟨(R Z2429 u103 103),Z7309,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3515⟩,⟨⟨Z781,Z5180,Z781,Z781⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6531 u128 128),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R u116 Z2696 116) u120 120),Z7543,(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩,Z3763⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4272,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u116 Z1030 116),Z5716,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6829,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R Z3074 u52 52)⟩,⟨⟨Z471,Z4692,Z471,Z471⟩,⟨(R u91 Z1378 91),Z6010,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2272 108),(R Z7015 u128 128),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3327⟩,⟨⟨Z671,Z5020,Z671,Z671⟩,⟨Z1533,Z6262,Z1533,Z1533⟩,⟨(R u57 Z2490 57),Z7365,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3589⟩,⟨⟨Z811,(R Z5399 u120 120),Z811,Z811⟩,⟨Z1759,Z6582,Z1759,Z1759⟩,⟨Z2764,Z7724,Z2764,Z2764⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z817,(R Z5431 u22 22),Z817,Z817⟩,⟨Z1765,(R Z6598 u128 128),Z1765,Z1765⟩,⟨Z2784,Z7738,Z2784,Z2784⟩⟩,⟨⟨Z185,(R Z4323 u22 22),Z185,Z185⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5725,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R Z2059 u103 103),(R Z6838 u128 128),(R Z2059 u103 103),(R Z2059 u103 103)⟩,Z3105⟩,⟨⟨Z480,(R Z4720 u120 120),Z480,Z480⟩,⟨(R u91 Z1384 91),(R Z6026 u128 128),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2287 37),Z7178,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3341⟩,⟨⟨Z677,Z5066,Z677,Z677⟩,⟨Z1539,(R Z6292 u128 128),Z1539,Z1539⟩,⟨(R u121 Z2525 121),(R Z7376 u128 128),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z866 65),(R (R Z5505 u22 22) u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u108 Z1846 108),Z6715,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2926 57),(R Z7847 u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z294 u69 69),Z4448,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u88 Z1238 88),Z5773,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2137,Z6903,Z2137,Z2137⟩,Z3167⟩,⟨⟨(R u27 Z531 27),(R Z4762 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1404 27),Z6059,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u110 Z2365 110),Z7238,(R u110 Z2365 110),(R u110 Z2365 110)⟩,Z3417⟩,⟨⟨Z708,Z5116,Z708,Z708⟩,⟨(R u27 Z1564 27),Z6339,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2577,Z7445,Z2577,Z2577⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4052,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,Z5592,Z932,Z932⟩,⟨(R u37 Z1880 37),Z6756,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u71 Z386 71),Z4532,(R u71 Z386 71),(R u71 Z386 71)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5869 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u110 Z2161 110),Z6937,(R u110 Z2161 110),(R u110 Z2161 110)⟩,(R Z3260 u128 128)⟩,⟨⟨Z579,(R (R Z4864 u8 8) u120 120),Z579,Z579⟩,⟨(R u21 Z1467 21),(R Z6098 u128 128),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u110 Z2381 110),Z7269,(R u110 Z2381 110),(R u110 Z2381 110)⟩,Z3471⟩,⟨⟨(R u71 Z752 71),Z5156,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1629,Z6496,Z1629,Z1629⟩,⟨(R u116 Z2675 116),Z7519,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4176 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1011 u24 24) u52 52),Z5671,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u101 Z1937 101),Z6784,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z434 65),(R Z4636 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,Z5976,Z1353,Z1353⟩,⟨(R u108 Z2258 108),Z6992,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3280⟩,⟨⟨Z637,Z4939,Z637,Z637⟩,⟨Z1513,Z6224,Z1513,Z1513⟩,⟨Z2443,(R Z7319 u128 128),Z2443,Z2443⟩,Z3536⟩,⟨⟨Z790,Z5261,Z790,Z790⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6536,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2708 37),Z7689,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z823,(R Z5447 u22 22),Z823,Z823⟩,⟨Z1788,Z6611,Z1788,Z1788⟩,⟨(R Z2803 u120 120),(R Z7747 u128 128),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z190,(R Z4344 u22 22),Z190,Z190⟩,⟨(R u88 Z1132 88),Z5735,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u57 Z2067 57),Z6845,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z3124 57)⟩,⟨⟨Z497,(R Z4733 u8 8),Z497,Z497⟩,⟨(R u91 Z1390 91),Z6034,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2296 37),Z7191,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3355⟩,⟨⟨Z685,(R (R Z5088 u22 22) u87 87),Z685,Z685⟩,⟨Z1543,Z6308,Z1543,Z1543⟩,⟨Z2551,Z7401,Z2551,Z2551⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3999 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z892,(R Z5514 u87 87),Z892,Z892⟩,⟨(R u108 Z1853 108),Z6721,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z298 u69 69),Z4468,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u88 (R Z1248 u87 87) 88),(R Z5785 u120 120),(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨(R (R Z2143 u44 44) u46 46),Z6914,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,Z3193⟩,⟨⟨(R u91 Z544 91),(R (R (R Z4822 u8 8) u87 87) u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1424 91),Z6063,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u110 Z2369 110),Z7245,(R u110 Z2369 110),(R u110 Z2369 110)⟩,Z3433⟩,⟨⟨(R u110 Z713 110),Z5121,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u91 Z1586 91),Z6360,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2581 116),Z7456,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4088,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z936,(R Z5604 u120 120),Z936,Z936⟩,⟨(R u101 Z1890 101),Z6764,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u88 Z391 88),Z4548,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1319,Z5895,Z1319,Z1319⟩,⟨(R Z2193 u44 44),Z6948,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3268⟩,⟨⟨(R u108 Z595 108),Z4905,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1494 u85 85),Z6178,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2392,Z7293,Z2392,Z2392⟩,Z3491⟩,⟨⟨(R u71 Z761 71),Z5165,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u88 Z1634 88),Z6502,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u116 Z2682 116),Z7526,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4212,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1015 u24 24) u52 52),(R Z5704 u120 120),(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨(R u101 Z1941 101),Z6795,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u65 Z450 65),(R Z4660 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1357,Z5992,Z1357,Z1357⟩,⟨(R u108 Z2263 108),(R Z7000 u128 128),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3284⟩,⟨⟨(R Z643 u5 5),(R Z4960 u22 22),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1524 u22 22),Z6238,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R (R Z2458 u44 44) u46 46),(R Z7352 u128 128),(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,Z3568⟩,⟨⟨Z800,Z5345,Z800,Z800⟩,⟨(R Z1733 u38 38),Z6540,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u119 (R u101 Z2729 101) 119),Z7697,(R u119 (R u101 Z2729 101) 119),(R u119 (R u101 Z2729 101) 119)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z828,(R Z5463 u22 22),Z828,Z828⟩,⟨(R Z1813 u103 103),(R Z6628 u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R u119 (R (R Z2855 u87 87) u103 103) 119) u120 120),Z7773,(R (R u119 (R (R Z2855 u87 87) u103 103) 119) u120 120),(R (R u119 (R (R Z2855 u87 87) u103 103) 119) u120 120)⟩⟩,⟨⟨Z247,(R Z4364 u22 22),Z247,Z247⟩,⟨(R u88 Z1136 88),(R Z5747 u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u57 Z2080 57),Z6853,(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u121 Z3138 121)⟩,⟨⟨Z508,(R Z4741 u8 8),Z508,Z508⟩,⟨(R u27 Z1396 27),Z6041,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z7199,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,Z3375⟩,⟨⟨Z698,(R Z5093 u22 22),Z698,Z698⟩,⟨Z1547,Z6315,Z1547,Z1547⟩,⟨Z2561,(R Z7410 u128 128),Z2561,Z2561⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4012 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z908 u22 22),(R (R Z5538 u87 87) u120 120),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6728,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u87 87) u103 103),(R Z4500 u120 120),(R (R (R u71 (R Z350 u69 69) 71) u87 87) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u87 87) u103 103)⟩,⟨(R (R u88 (R Z1252 u87 87) 88) u120 120),(R Z5812 u120 120),(R (R u88 (R Z1252 u87 87) 88) u120 120),(R (R u88 (R Z1252 u87 87) 88) u120 120)⟩,⟨(R u110 Z2148 110),Z6922,(R u110 Z2148 110),(R u110 Z2148 110)⟩,(R u110 Z3203 110)⟩,⟨⟨(R u91 Z557 91),(R Z4829 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1428 91),Z6067,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u110 Z2373 110),Z7252,(R u110 Z2373 110),(R u110 Z2373 110)⟩,Z3443⟩,⟨⟨(R u110 Z717 110),Z5129,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1606,Z6369,Z1606,Z1606⟩,⟨Z2587,Z7465,Z2587,Z2587⟩,Z3689⟩⟩,⟨⟨⟨Z87,Z4116,Z87,Z87⟩,⟨(R u27 Z947 27),(R Z5634 u120 120),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 Z1899 101),Z6770,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u88 Z398 88),Z4580,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1330,Z5953,Z1330,Z1330⟩,⟨(R u108 Z2201 108),Z6956,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3272⟩,⟨⟨(R u108 Z607 108),Z4909,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1500,Z6194,Z1500,Z1500⟩,⟨Z2414,Z7299,Z2414,Z2414⟩,Z3509⟩,⟨⟨(R u71 Z770 71),Z5175,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u88 Z1649 88),Z6524,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u116 Z2693 116),Z7536,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3756⟩⟩,⟨⟨⟨Z161,Z4244,Z161,Z161⟩,⟨(R u88 Z1026 88),Z5710,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z2011,Z6801,Z2011,Z2011⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z463,(R Z4680 u120 120),Z463,Z463⟩,⟨(R u27 Z1365 27),Z5998,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2268 108),(R Z7008 u128 128),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3322⟩,⟨⟨(R Z668 u69 69),Z4988,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1529,Z6256,Z1529,Z1529⟩,⟨(R u110 (R u108 Z2472 108) 110),Z7359,(R u110 (R u108 Z2472 108) 110),(R u110 (R u108 Z2472 108) 110)⟩,Z3574⟩,⟨⟨Z806,Z5371,Z806,Z806⟩,⟨Z1752,(R Z6568 u128 128),Z1752,Z1752⟩,⟨(R u119 (R u101 Z2740 101) 119),Z7707,(R u119 (R u101 Z2740 101) 119),(R u119 (R u101 Z2740 101) 119)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z840 1),(R Z5491 u22 22),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1819,(R Z6706 u128 128),Z1819,Z1819⟩,⟨(R (R (R Z2881 u24 24) u52 52) u55 55),(R Z7795 u128 128),(R (R (R Z2881 u24 24) u52 52) u55 55),(R (R (R Z2881 u24 24) u52 52) u55 55)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4428,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1140,Z5751,Z1140,Z1140⟩,⟨(R u121 Z2106 121),(R Z6862 u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u27 Z515 27),(R Z4756 u8 8),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1400 27),Z6046,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2320 101),Z7207,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3401⟩,⟨⟨Z703,(R Z5099 u22 22),Z703,Z703⟩,⟨Z1553,Z6319,Z1553,Z1553⟩,⟨(R u116 Z2568 116),Z7439,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4036 u8 8) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z926,(R (R Z5568 u87 87) u120 120),Z926,Z926⟩,⟨(R u108 Z1862 108),Z6750,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u88 (R u71 Z382 71) 88),Z4516,(R u88 (R u71 Z382 71) 88),(R u88 (R u71 Z382 71) 88)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5848 u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u110 (R u108 Z2156 108) 110),(R Z6931 u128 128),(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,(R Z3233 u55 55)⟩,⟨⟨Z567,(R Z4843 u8 8),Z567,Z567⟩,⟨Z1450,Z6082,Z1450,Z1450⟩,⟨(R u110 Z2377 110),Z7260,(R u110 Z2377 110),(R u110 Z2377 110)⟩,Z3456⟩,⟨⟨Z727,Z5142,Z727,Z727⟩,⟨Z1622,Z6382,Z1622,Z1622⟩,⟨(R (R Z2619 u52 52) u55 55),Z7512,(R (R Z2619 u52 52) u55 55),(R (R Z2619 u52 52) u55 55)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4148,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z985 u87 87),Z5656,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u110 (R u101 Z1933 101) 110),(R Z6778 u128 128),(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u1 Z411 1),(R Z4608 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1347,Z5966,Z1347,Z1347⟩,⟨(R u108 Z2252 108),Z6984,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3276⟩,⟨⟨Z612,Z4915,Z612,Z612⟩,⟨Z1506,Z6204,Z1506,Z1506⟩,⟨(R Z2430 u103 103),Z7310,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3517⟩,⟨⟨Z783,(R Z5187 u120 120),Z783,Z783⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6532 u128 128),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R u116 Z2698 116) u120 120),(R Z7545 u128 128),(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩,Z3775⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4288,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u116 Z1031 116),Z5718,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6830,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z472,(R Z4696 u120 120),Z472,Z472⟩,⟨(R u91 Z1379 91),Z6012,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2273 108),Z7028,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3328⟩,⟨⟨Z672,(R Z5038 u120 120),Z672,Z672⟩,⟨Z1534,Z6264,Z1534,Z1534⟩,⟨(R u57 Z2493 57),Z7367,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3594⟩,⟨⟨Z812,Z5400,Z812,Z812⟩,⟨Z1760,Z6583,Z1760,Z1760⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7726 u128 128),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3837,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z818,(R Z5436 u22 22),Z818,Z818⟩,⟨Z1773,(R Z6600 u128 128),Z1773,Z1773⟩,⟨(R Z2800 u120 120),(R Z7740 u128 128),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z187,(R Z4328 u22 22),Z187,Z187⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z5728 u120 120),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R (R Z2060 u103 103) u120 120),Z6839,(R (R Z2060 u103 103) u120 120),(R (R Z2060 u103 103) u120 120)⟩,(R u57 Z3112 57)⟩,⟨⟨Z481,Z4724,Z481,Z481⟩,⟨(R u91 Z1385 91),(R Z6027 u128 128),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2290 37),Z7180,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3351⟩,⟨⟨Z679,(R Z5073 u22 22),Z679,Z679⟩,⟨Z1540,Z6294,Z1540,Z1540⟩,⟨Z2537,Z7389,Z2537,Z2537⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z883,(R Z5506 u22 22),Z883,Z883⟩,⟨(R u116 Z1847 116),Z6716,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z295 u69 69),(R Z4456 u120 120),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u88 Z1239 88),Z5778,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R (R Z2138 u44 44) u46 46),Z6906,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,Z3173⟩,⟨⟨(R u27 Z532 27),(R (R Z4764 u8 8) u120 120),(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u91 Z1421 91),Z6060,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u110 Z2366 110),Z7239,(R u110 Z2366 110),(R u110 Z2366 110)⟩,Z3418⟩,⟨⟨(R u110 Z710 110),Z5117,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u27 Z1565 27),Z6340,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2578 116),Z7450,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4064 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z933,(R Z5594 u120 120),Z933,Z933⟩,⟨(R u37 Z1882 37),Z6759,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u88 (R u71 Z387 71) 88),Z4536,(R u88 (R u71 Z387 71) 88),(R u88 (R u71 Z387 71) 88)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5870 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u110 Z2162 110),Z6938,(R u110 Z2162 110),(R u110 Z2162 110)⟩,Z3265⟩,⟨⟨Z582,(R Z4869 u8 8),Z582,Z582⟩,⟨Z1470,(R Z6100 u128 128),Z1470,Z1470⟩,⟨Z2382,(R Z7271 u128 128),Z2382,Z2382⟩,Z3472⟩,⟨⟨(R u71 Z755 71),Z5158,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R Z1630 u24 24),Z6498,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u116 Z2676 116),(R Z7521 u128 128),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4180,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1012 u24 24) u52 52),(R Z5689 u120 120),(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,⟨(R u101 Z1938 101),Z6785,(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2998⟩,⟨⟨(R u65 Z437 65),Z4644,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1354,Z5986,Z1354,Z1354⟩,⟨(R u108 Z2260 108),Z6993,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3281⟩,⟨⟨(R Z639 u5 5),(R Z4948 u120 120),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1516,(R Z6230 u128 128),Z1516,Z1516⟩,⟨Z2444,Z7343,Z2444,Z2444⟩,Z3539⟩,⟨⟨Z796,Z5265,Z796,Z796⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6537,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7692,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z825,(R Z5451 u22 22),Z825,Z825⟩,⟨Z1789,Z6612,Z1789,Z1789⟩,⟨(R Z2805 u120 120),Z7760,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z191,(R Z4348 u22 22),Z191,Z191⟩,⟨(R u88 Z1133 88),Z5736,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u57 Z2070 57),(R Z6847 u128 128),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z3132 121)⟩,⟨⟨Z504,(R (R Z4737 u8 8) u87 87),Z504,Z504⟩,⟨(R u91 Z1393 91),Z6036,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u110 (R u101 Z2304 101) 110),Z7192,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,Z3359⟩,⟨⟨Z688,(R Z5089 u22 22),Z688,Z688⟩,⟨Z1544,Z6310,Z1544,Z1544⟩,⟨Z2558,Z7402,Z2558,Z2558⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4003 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z898,(R Z5529 u87 87),Z898,Z898⟩,⟨(R u116 Z1854 116),Z6722,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u71 Z331 71),Z4472,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u88 (R Z1249 u87 87) 88) u120 120),Z5786,(R (R u88 (R Z1249 u87 87) 88) u120 120),(R (R u88 (R Z1249 u87 87) 88) u120 120)⟩,⟨(R u110 (R u108 Z2144 108) 110),(R Z6916 u128 128),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,(R u110 Z3194 110)⟩,⟨⟨(R u91 Z546 91),(R Z4826 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1425 91),Z6064,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u110 Z2370 110),(R Z7247 u128 128),(R u110 Z2370 110),(R u110 Z2370 110)⟩,Z3436⟩,⟨⟨Z714,(R Z5123 u120 120),Z714,Z714⟩,⟨(R u91 Z1591 91),Z6362,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2582 116),Z7458,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4096,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z938 27),Z5605,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 Z1891 101),Z6765,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u88 Z393 88),Z4552,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1321,Z5919,Z1321,Z1321⟩,⟨(R Z2194 u44 44),Z6949,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3269⟩,⟨⟨(R u108 Z600 108),(R Z4906 u22 22),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1495 u85 85),Z6189,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2401,Z7296,Z2401,Z2401⟩,Z3495⟩,⟨⟨(R u71 Z764 71),(R Z5168 u120 120),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u88 Z1640 88),Z6503,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u116 Z2683 116),Z7528,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4220,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1016 88),Z5705,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u37 Z1959 37),Z6796,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z455,Z4664,Z455,Z455⟩,⟨Z1358,Z5994,Z1358,Z1358⟩,⟨(R u108 Z2265 108),Z7001,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3317⟩,⟨⟨Z647,(R Z4966 u87 87),Z647,Z647⟩,⟨(R Z1525 u22 22),Z6250,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u110 (R u108 Z2462 108) 110),Z7353,(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,Z3569⟩,⟨⟨(R Z801 u8 8),Z5364,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1734 u38 38),Z6550,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 Z2732 101),Z7700,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z829,(R Z5472 u22 22),Z829,Z829⟩,⟨(R Z1814 u103 103),Z6678,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R u119 (R (R Z2856 u87 87) u103 103) 119) u120 120),(R Z7775 u128 128),(R (R u119 (R (R Z2856 u87 87) u103 103) 119) u120 120),(R (R u119 (R (R Z2856 u87 87) u103 103) 119) u120 120)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4368 u22 22),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u88 Z1137 88),(R Z5748 u120 120),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u121 Z2093 121),(R Z6855 u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3142 121)⟩,⟨⟨Z509,(R Z4752 u8 8),Z509,Z509⟩,⟨(R u27 Z1397 27),Z6042,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2313 101),Z7204,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3376⟩,⟨⟨Z699,(R Z5095 u22 22),Z699,Z699⟩,⟨Z1549,Z6316,Z1549,Z1549⟩,⟨(R Z2563 u52 52),Z7434,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4016 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z914,(R Z5539 u87 87),Z914,Z914⟩,⟨(R u108 Z1859 108),(R Z6730 u128 128),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R (R u71 (R Z352 u69 69) 71) u87 87) u103 103),Z4504,(R (R (R u71 (R Z352 u69 69) 71) u87 87) u103 103),(R (R (R u71 (R Z352 u69 69) 71) u87 87) u103 103)⟩,⟨Z1254,Z5814,Z1254,Z1254⟩,⟨(R u110 Z2150 110),Z6923,(R u110 Z2150 110),(R u110 Z2150 110)⟩,(R u110 Z3204 110)⟩,⟨⟨Z560,(R Z4831 u8 8),Z560,Z560⟩,⟨Z1446,Z6068,Z1446,Z1446⟩,⟨(R u110 Z2374 110),Z7254,(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3445⟩,⟨⟨Z718,Z5138,Z718,Z718⟩,⟨Z1609,Z6370,Z1609,Z1609⟩,⟨Z2592,(R Z7467 u128 128),Z2592,Z2592⟩,Z3690⟩⟩,⟨⟨⟨Z88,(R Z4132 u22 22),Z88,Z88⟩,⟨(R u27 Z953 27),Z5635,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u101 Z1901 101),Z6771,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u88 Z399 88),Z4584,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1331,Z5954,Z1331,Z1331⟩,⟨(R u108 Z2203 108),(R Z6958 u128 128),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3273⟩,⟨⟨(R u108 Z609 108),Z4910,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1501,Z6196,Z1501,Z1501⟩,⟨Z2418,Z7304,Z2418,Z2418⟩,Z3512⟩,⟨⟨Z773,Z5176,Z773,Z773⟩,⟨(R Z1655 u128 128),(R Z6529 u128 128),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R u116 Z2694 116) u120 120),(R Z7538 u128 128),(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩,Z3760⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4252,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 Z1027 88),(R Z5713 u120 120),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2028,Z6803,Z2028,Z2028⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z465,Z4684,Z465,Z465⟩,⟨(R u27 Z1374 27),Z5999,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2270 108),Z7011,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3325⟩,⟨⟨(R Z669 u69 69),Z4989,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1530,Z6258,Z1530,Z1530⟩,⟨(R u110 (R u108 Z2474 108) 110),(R Z7361 u128 128),(R u110 (R u108 Z2474 108) 110),(R u110 (R u108 Z2474 108) 110)⟩,Z3575⟩,⟨⟨Z808,(R Z5378 u120 120),Z808,Z808⟩,⟨Z1755,Z6570,Z1755,Z1755⟩,⟨Z2753,Z7709,Z2753,Z2753⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z5493 u22 22),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1822,(R Z6707 u128 128),Z1822,Z1822⟩,⟨(R (R (R Z2884 u24 24) u52 52) u55 55),Z7809,(R (R (R Z2884 u24 24) u52 52) u55 55),(R (R (R Z2884 u24 24) u52 52) u55 55)⟩⟩,⟨⟨Z284,Z4432,Z284,Z284⟩,⟨Z1141,Z5752,Z1141,Z1141⟩,⟨Z2112,Z6875,Z2112,Z2112⟩,(R u121 Z3150 121)⟩,⟨⟨(R u27 Z518 27),(R Z4757 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1401 27),Z6048,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2322 101),Z7210,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3412⟩,⟨⟨(R u110 Z704 110),(R Z5100 u22 22),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u27 Z1554 27),Z6320,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2570 116),Z7441,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4040 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z927,(R (R Z5581 u87 87) u120 120),Z927,Z927⟩,⟨(R u116 Z1863 116),Z6753,(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2946⟩,⟨⟨(R u71 Z383 71),Z4520,(R u71 Z383 71),(R u71 Z383 71)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5849 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2157 108),Z6932,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u119 Z3251 119)⟩,⟨⟨Z570,(R (R Z4845 u8 8) u120 120),Z570,Z570⟩,⟨(R u21 Z1455 21),Z6084,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u110 Z2378 110),Z7262,(R u110 Z2378 110),(R u110 Z2378 110)⟩,Z3463⟩,⟨⟨Z728,(R Z5144 u120 120),Z728,Z728⟩,⟨Z1625,Z6384,Z1625,Z1625⟩,⟨(R u119 (R u116 Z2621 116) 119),Z7513,(R u119 (R u116 Z2621 116) 119),(R u119 (R u116 Z2621 116) 119)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4152,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z989,(R Z5659 u120 120),Z989,Z989⟩,⟨(R u101 Z1934 101),Z6779,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u1 Z417 1),Z4612,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1348,Z5968,Z1348,Z1348⟩,⟨(R u108 Z2254 108),Z6987,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3277⟩,⟨⟨Z618,Z4918,Z618,Z618⟩,⟨Z1507,Z6213,Z1507,Z1507⟩,⟨(R Z2432 u103 103),Z7311,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3519⟩,⟨⟨Z784,(R Z5188 u120 120),Z784,Z784⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6533,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R u116 Z2699 116) u120 120),(R Z7560 u128 128),(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩,Z3776⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4300 u120 120),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u116 (R u88 Z1033 88) 116),(R Z5721 u120 120),(R u116 (R u88 Z1033 88) 116),(R u116 (R u88 Z1033 88) 116)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6831,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z475,Z4704,Z475,Z475⟩,⟨(R u91 Z1380 91),Z6018,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2274 108),(R Z7030 u128 128),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3331⟩,⟨⟨Z673,Z5039,Z673,Z673⟩,⟨Z1535,Z6274,Z1535,Z1535⟩,⟨(R u57 Z2497 57),(R Z7369 u128 128),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3595⟩,⟨⟨Z813,(R Z5412 u120 120),Z813,Z813⟩,⟨Z1761,Z6589,Z1761,Z1761⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7731 u128 128),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26602 ok26602)
