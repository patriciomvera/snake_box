import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s35609 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770506747171700960) (lf 8781587015776552484896) (lf 57349)) (node (lf 15167963299) (lf 783712106397941788) (lf 15167963299) (lf 15167963299)) (node (lf 70922862469153) (lf 131951596797976) (lf 70922862469153) (lf 70922862469153)) (node (lf 7315693637) (lf 7084387488397454164012) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187370119) (lf 3260715) (lf 130855037943876) (lf 110511187370119)) (node (lf 103915728511117) (lf 1080971124227833896) (lf 103915728511117) (lf 103915728511117)) (node (lf 1477224663142154248) (lf 123157382692916) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 62129856897071) (lf 9372026976508780085344) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 6641530511650192507012) (lf 3375457) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1080969475564880040) (lf 1144013270727770164) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6107619411) (lf 6346436651858344083484) (lf 6107619411) (lf 6107619411)) (node (lf 8121131093) (lf 7231790286609372577804) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537319477261) (lf 12080734260) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860077) (lf 1080980471888609364) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967070931) (lf 9298275991627431346204) (lf 14967070931) (lf 14967070931)) (node (lf 1153060609606910140) (lf 7674737325460087685134) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1335435) (lf 3547567) (lf 107763951239216) (lf 1335435)) (node (lf 15503532199) (lf 1026927927893983260) (lf 15503532199) (lf 15503532199)) (node (lf 141300197728433) (lf 131951865233436) (lf 141300197728433) (lf 141300197728433)) (node (lf 127008828350631) (lf 8855446056262632734764) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 147337511141389) (lf 3473719) (lf 122059079008326) (lf 147337511141389)) (node (lf 3154436111) (lf 1026915282369413164) (lf 3154436111) (lf 3154436111)) (node (lf 1486246157188972610) (lf 131954818023496) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1144046262788374702) (lf 5903597689503081414664) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14429659287) (lf 3342701) (lf 14429659287) (lf 14429659287)) (node (lf 516119) (lf 1135014320964337722) (lf 516119) (lf 516119)) (node (lf 14295916693) (lf 8412490002516081475612) (lf 14295916693) (lf 14295916693)) (node (lf 16443547829) (lf 7231970430594467725324) (lf 16443547829) (lf 16443547829))) (node (node (lf 34636831121423) (lf 15436177510) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021045) (lf 1144031962425442390) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202833862875) (lf 9150539910550412492830) (lf 140202833862875) (lf 140202833862875)) (node (lf 140204578824383) (lf 140747018862606) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9463472261) (lf 3244303) (lf 1441840) (lf 9463472261)) (node (lf 828759099802173576) (lf 864777999202385950) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1630403) (lf 95668786282536) (lf 1630403) (lf 1630403)) (node (lf 15906726115) (lf 9298059835337991585850) (lf 15906726115) (lf 15906726115))) (node (node (lf 86871016292486) (lf 3342661) (lf 1818718) (lf 86871016292486)) (node (lf 8781505959783715618958) (lf 954870335063883822) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906480269) (lf 136355548954736) (lf 15906480269) (lf 15906480269)) (node (lf 13577380161132323012656) (lf 96766150443016) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10330428900450345582600) (lf 3408249) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4362543129) (lf 1116999922857476160) (lf 4362543129) (lf 4362543129)) (node (lf 15101255893) (lf 8855274910680699322396) (lf 15101255893) (lf 15101255893)) (node (lf 8389615675) (lf 114358605185036) (lf 8389615675) (lf 8389615675))) (node (node (lf 999903581552427150) (lf 878296495538143256) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9298023808194401697948) (lf 1080989267981631588) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332689952801) (lf 8855274917277769089064) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023743041) (lf 114359142055956) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 11208302727) (lf 3293467) (lf 130854501072956) (lf 11208302727)) (node (lf 499757) (lf 774711504212951080) (lf 499757) (lf 499757)) (node (lf 98530627489893313900199942) (lf 109962706092076) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104127639781) (lf 9298167925027583557696) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 46731190542357) (lf 3293521) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124835161333678120) (lf 900818890849321012) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1513271052884099144) (lf 8264952076524132401176) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 1007733) (lf 8707800026287440527368) (lf 1007733) (lf 1007733))) (node (node (lf 6789122479188201341064) (lf 3408255) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1531963) (lf 1080973874818842696) (lf 1531963) (lf 1531963)) (node (lf 16711950537) (lf 9298122869240100470812) (lf 16711950537) (lf 16711950537)) (node (lf 14020102025499227619436) (lf 7231844330904412749838) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10625756967207516209176) (lf 1026927927625547800) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575599) (lf 1135039060579942512) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564843680) (lf 9371900844932887904296) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304359002305) (lf 7231916398394055458848) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 548883) (lf 9482770504547611443392) (lf 130852622024736) (lf 548883)) (node (lf 6778429485) (lf 837755301926486044) (lf 6778429485) (lf 6778429485)) (node (lf 96718788228421268288176160) (lf 92369446043676) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1099008066820260036) (lf 7379562415175108132908) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 110512261243017) (lf 3178801) (lf 8781650085962545086532) (lf 110512261243017)) (node (lf 103365905588364) (lf 783720902490964012) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027399367) (lf 123157785346106) (lf 14027399367) (lf 14027399367)) (node (lf 110620845065368920025317422) (lf 9372026978707803340900) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230220957683957892) (lf 3309923) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11363716799950966136852) (lf 900822189384204346) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14698602707) (lf 7822176177757792567324) (lf 14698602707) (lf 14698602707)) (node (lf 8389566517) (lf 6493974566855176880140) (lf 8389566517) (lf 8389566517))) (node (node (lf 103914654638221) (lf 12886040640) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311925) (lf 1144030862913814612) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690034775) (lf 8412471989217083588638) (lf 53332690034775) (lf 53332690034775)) (node (lf 70927023726687) (lf 114358739402766) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 7158066364012550996100) (lf 3227913) (lf 8781532981377116962864) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 1116978478823964700) (lf 15503581351) (lf 15503581351)) (node (lf 141300197695649) (lf 92369580261406) (lf 141300197695649) (lf 141300197695649)) (node (lf 127008761233574) (lf 9150666019036560490540) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 918820095354028164) (lf 3195197) (lf 130855172161606) (lf 918820095354028164)) (node (lf 91277957943850287122137102) (lf 1080958477897957420) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679499) (lf 123159530176596) (lf 1679499) (lf 1679499)) (node (lf 70926084202605) (lf 7231790284410349322248) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14429708439) (lf 3342703) (lf 14429708439) (lf 14429708439)) (node (lf 1515687) (lf 900827140743299136) (lf 1515687) (lf 1515687)) (node (lf 1098995421161226388) (lf 7084333436405832597532) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 206716776947828) (lf 7674728317161321299980) (lf 206716776947828) (lf 206716776947828))) (node (node (lf 86441664369572614550765582) (lf 16644137080) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 106115557138605) (lf 1035951068926492768) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202833862815) (lf 9298239963929923944478) (lf 140202833862815) (lf 140202833862815)) (node (lf 1153061709118423230) (lf 96766955749396) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 13221601413) (lf 3178773) (lf 129754184122416) (lf 13221601413)) (node (lf 828759099802173576) (lf 963857191004717086) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 55531042054213) (lf 109962437656616) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941613) (lf 9371900854828492554298) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 3342663) (lf 1933420) (lf 1204243)) (node (lf 35737416622125) (lf 1026927929101942830) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465167) (lf 139654620758136) (lf 5436465167) (lf 5436465167)) (node (lf 141303419363537) (lf 103363220307976) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10805780631) (lf 3506553) (lf 10805780631) (lf 10805780631)) (node (lf 8120639513) (lf 1144021520621748288) (lf 8120639513) (lf 8120639513)) (node (lf 15101255881) (lf 7379562406379015110684) (lf 15101255881) (lf 15101255881)) (node (lf 17114833147) (lf 129751768203276) (lf 17114833147) (lf 17114833147))) (node (node (lf 53328528793629) (lf 878300893584719896) (lf 53328528793629) (lf 53328528793629)) (node (lf 1564735) (lf 1135032463510175844) (lf 1564735) (lf 1564735)) (node (lf 1585337444088922144) (lf 8265006128515753967656) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 70926889590849) (lf 122055723565076) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13355835527) (lf 3326241) (lf 140750105870396) (lf 13355835527)) (node (lf 7315365933) (lf 878300894658461736) (lf 7315365933) (lf 7315365933)) (node (lf 127007083520135) (lf 125355869110316) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104396091565) (lf 9298276011418640646208) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 83418980732527781374738436) (lf 3490133) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030849709) (lf 963869285632622644) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178579145) (lf 9372026936926361485336) (lf 132505178579145) (lf 132505178579145)) (node (lf 811091) (lf 130851011411976) (lf 811091) (lf 811091))) (node (node (lf 1270064574955225106) (lf 10201686040) (lf 1270064574955225106) (lf 1270064574955225106)) (node (lf 137451705696443) (lf 1135017070347386952) (lf 137451705696443) (lf 137451705696443)) (node (lf 1117015867253227720) (lf 9150593952646429409308) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 14020088513050675347516) (lf 6936768483318561112078) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 106113677910169) (lf 1116976279800709144) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325087) (lf 1135043458626453624) (lf 12819325087) (lf 12819325087)) (node (lf 13060772241828668530754) (lf 9372026945722454507560) (lf 13060772241828668530754) (lf 13060772241828668530754)) (node (lf 141304358904001) (lf 8707655924293503942688) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 130852622024736) (lf 1204357)) (node (lf 10773348927599370633220) (lf 900827138327379996) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 106115691421857) (lf 102265050841116) (lf 106115691421857) (lf 106115691421857)) (node (lf 1099008066820260036) (lf 9298023798844391161900) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 7379454317793297612932) (lf 3375413) (lf 114362497499206) (lf 7379454317793297612932)) (node (lf 129754989961356) (lf 837764098019508268) (lf 129754989961356) (lf 129754989961356)) (node (lf 114912455598217) (lf 109964048269376) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203907735783) (lf 9372081032898448162936) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2080579607) (lf 3457383) (lf 2080579607) (lf 2080579607)) (node (lf 103366442524820) (lf 1008908580441292858) (lf 103366442524820) (lf 103366442524820)) (node (lf 1744981) (lf 9150341751067296202780) (lf 1744981) (lf 1744981)) (node (lf 16980582645) (lf 87970325725196) (lf 16980582645) (lf 16980582645))) (node (node (lf 103364831715476) (lf 14228217940) (lf 103364831715476) (lf 103364831715476)) (node (lf 68723570810909) (lf 1026938372113596502) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690001951) (lf 7895981169550786134046) (lf 53332690001951) (lf 53332690001951)) (node (lf 14093889002892771967038) (lf 122055320911886) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 73733) (lf 3178765) (lf 8707755012281399296048) (lf 73733)) (node (lf 2751782921) (lf 1144000076588236828) (lf 2751782921) (lf 2751782921)) (node (lf 9445602264933595545760) (lf 117658348077086) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449976939) (lf 9372080991117006307372) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 3408193) (lf 1704016) (lf 1171471)) (node (lf 131404458762415) (lf 1135001673426501676) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794187) (lf 125359358771296) (lf 1794187) (lf 1794187)) (node (lf 70926084202545) (lf 81372987424776) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 13745439023113) (lf 3482023) (lf 13745439023113) (lf 13745439023113)) (node (lf 1368215) (lf 963877535526600768) (lf 1368215) (lf 1368215)) (node (lf 1540278906820018198) (lf 8855220867485170778140) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 206716776947768) (lf 8707745985290935238668) (lf 206716776947768) (lf 206716776947768))) (node (node (lf 122606352326799) (lf 16913031292) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472877) (lf 1117015862219309152) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202699579551) (lf 7822194198753371848744) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023841401) (lf 103364025614356) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1543577607) (lf 3408153) (lf 107764756545596) (lf 1543577607)) (node (lf 163834346455084) (lf 1026927928028200990) (lf 163834346455084) (lf 163834346455084)) (node (lf 8412670172896167502018) (lf 125355600674856) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 68726792429613) (lf 9298239979323086733370) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10134659219) (lf 3195211) (lf 140753327095916) (lf 10134659219)) (node (lf 62126769446959) (lf 1080971124630487086) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449862223) (lf 8486258962213521129496) (lf 7449862223) (lf 7449862223)) (node (lf 141303419347121) (lf 8191237149027105013768) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10805780629) (lf 3375485) (lf 10805780629) (lf 10805780629)) (node (lf 16711622837) (lf 963880284506996808) (lf 16711622837) (lf 16711622837)) (node (lf 14430052505) (lf 9298059818845317169180) (lf 14430052505) (lf 14430052505)) (node (lf 17114816747) (lf 129751768203276) (lf 17114816747) (lf 17114816747))) (node (node (lf 35736342732825) (lf 900803497686532120) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523358271) (lf 1080990367493259366) (lf 8523358271) (lf 8523358271)) (node (lf 15101321377) (lf 9371810772940340330536) (lf 15101321377) (lf 15101321377)) (node (lf 70926621089889) (lf 140747421515796) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1122313) (lf 3309861) (lf 108864805060676) (lf 1122313)) (node (lf 7315267629) (lf 954855489308098600) (lf 7315267629) (lf 7315267629)) (node (lf 1035937878814244998) (lf 139649520484396) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8855504637150434525356) (lf 9150666041026793046100) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516339626131) (lf 3424599) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751766697) (lf 1026927929504596020) (lf 106114751766697) (lf 106114751766697)) (node (lf 123159329734856) (lf 6862900449926877265948) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007251) (lf 129751499767816) (lf 2007251) (lf 2007251))) (node (node (lf 2214830101) (lf 10604339230) (lf 2214830101) (lf 2214830101)) (node (lf 1548349) (lf 963886881576763476) (lf 1548349) (lf 1548349)) (node (lf 1117015867253129368) (lf 9150611967044938924060) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 139105067180221) (lf 8191147080333092323342) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 123705863938201) (lf 1143997877564981272) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325151) (lf 1144052856904466556) (lf 17114325151) (lf 17114325151)) (node (lf 15504007331) (lf 7084333445201925619756) (lf 15504007331) (lf 15504007331)) (node (lf 141304224751809) (lf 107762877497376) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1204359) (lf 3326211) (lf 103365904662576) (lf 1204359)) (node (lf 6912598055) (lf 963877533110681628) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744801) (lf 117658213859356) (lf 141300197744801) (lf 141300197744801)) (node (lf 1612349146651181094) (lf 9298113870836938735660) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 1171595) (lf 3522869) (lf 122059079008326) (lf 1171595)) (node (lf 7449485359) (lf 954870334929666092) (lf 7449485359) (lf 7449485359)) (node (lf 745551) (lf 138551351017536) (lf 745551) (lf 745551)) (node (lf 140203773485231) (lf 7674476113383164837896) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5838659591) (lf 3195245) (lf 5838659591) (lf 5838659591)) (node (lf 134153036538004) (lf 1080971125435793466) (lf 134153036538004) (lf 134153036538004)) (node (lf 1531287650685304852) (lf 6862963500321660567580) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16980549861) (lf 96766418878476) (lf 16980549861) (lf 16980549861))) (node (node (lf 1302559) (lf 15033524320) (lf 1302559) (lf 1302559)) (node (lf 106115557187765) (lf 1080981571400237142) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825364418591) (lf 8486285987109820284958) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358887647) (lf 140747018862606) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4630618117) (lf 3293453) (lf 114361021104176) (lf 4630618117)) (node (lf 3825541129) (lf 878296495940796446) (lf 3825541129) (lf 3825541129)) (node (lf 565315) (lf 136350046027806) (lf 565315) (lf 565315)) (node (lf 909419) (lf 9372026949020989390894) (lf 909419) (lf 909419))) (node (node (lf 1216014783430770703) (lf 3178821) (lf 8781650092559614853200) (lf 1216014783430770703)) (node (lf 855780697969049742) (lf 878300895061114926) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15906513101) (lf 139653010145376) (lf 15906513101) (lf 15906513101)) (node (lf 62129722499121) (lf 87970057289736) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10330320810210796666888) (lf 3506547) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3825639465) (lf 1026927930309902400) (lf 3825639465) (lf 3825639465)) (node (lf 14967038151) (lf 7379535384781250838556) (lf 14967038151) (lf 14967038151)) (node (lf 140754200461496) (lf 8781541968785162420236) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 855771900802154638) (lf 878287699444989976) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 139100905971869) (lf 1144037459983581280) (lf 139100905971869) (lf 139100905971869)) (node (lf 1144037465621446814) (lf 8855220874082240544808) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70927023808625) (lf 8707745989688981749780) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 2617368583) (lf 3162395) (lf 108864268189756) (lf 2617368583)) (node (lf 401453) (lf 1116979578335592478) (lf 401453) (lf 401453)) (node (lf 8412670172895966150788) (lf 139649252048936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13429788193594314358828) (lf 9372080998813587701818) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 15944596496403) (lf 3342667) (lf 8781713150650979549278) (lf 15944596496403)) (node (lf 62126769446953) (lf 837768496066019380) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843434569) (lf 8264916047727113371672) (lf 62127843434569) (lf 62127843434569)) (node (lf 1153054011731837104) (lf 108860778528776) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 101715631349897) (lf 3473789) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416524441) (lf 1026930679290298440) (lf 12416524441) (lf 12416524441)) (node (lf 15101239449) (lf 9150539909450900865052) (lf 15101239449) (lf 15101239449)) (node (lf 16846119099) (lf 5903624714399380570126) (lf 16846119099) (lf 16846119099))) (node (node (lf 10625612834976808796184) (lf 963853892469833752) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4228243487) (lf 1144040758518464614) (lf 4228243487) (lf 4228243487)) (node (lf 17248821457) (lf 8486457129393218813992) (lf 17248821457) (lf 17248821457)) (node (lf 116061638510497148122693696) (lf 130851816718356) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 9740205143286557491204) (lf 3457321) (lf 114362363281476) (lf 9740205143286557491204)) (node (lf 4094009357) (lf 1026913083346157608) (lf 4094009357) (lf 4094009357)) (node (lf 44535120453701) (lf 138550143057966) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 9372081013107238862932) (lf 1957999) (lf 1957999))) (node (node (lf 117108525703317) (lf 3162463) (lf 117108525703317) (lf 117108525703317)) (node (lf 864788446912544936) (lf 1116991672963498036) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1728595) (lf 8412426952121298173980) (lf 1728595) (lf 1728595)) (node (lf 137455329886418) (lf 7305550241306580729868) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 4093878293) (lf 11543863340) (lf 4093878293) (lf 4093878293)) (node (lf 33539064504365) (lf 1026937276360065108) (lf 33539064504365) (lf 33539064504365)) (node (lf 8255168603) (lf 9298194926834138529820) (lf 8255168603) (lf 8255168603)) (node (lf 139104664527037) (lf 107761669537806) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1008894837821505688) (lf 756690508633669660) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 35738221944865) (lf 98966247473176) (lf 35738221944865) (lf 35738221944865)) (node (lf 59930162520133) (lf 7084360466799689891884) (lf 59930162520133) (lf 59930162520133)) (node (lf 141303956250849) (lf 8191246169420499304480) (lf 141303956250849) (lf 141303956250849)))))) (node (node (node (node (node (lf 155653) (lf 9482770506747171700928) (lf 122056528871456) (lf 155653)) (node (lf 3557138473) (lf 878297595318222876) (lf 3557138473) (lf 3557138473)) (node (lf 96716463925156082222497824) (lf 136349643374616) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852564549) (lf 7822257251347178405932) (lf 7852564549) (lf 7852564549))) (node (node (lf 92919001325701) (lf 3309867) (lf 140750642741316) (lf 92919001325701)) (node (lf 130304812916909) (lf 1134999474403246120) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455614661) (lf 131953475846196) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826572574767) (lf 9298276029010826690656) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822122132367603810436) (lf 3440993) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1080969475564863656) (lf 1144021519816441908) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14430150867) (lf 6420223628153316507676) (lf 14430150867) (lf 14430150867)) (node (lf 8121131061) (lf 81373255860236) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537050976269) (lf 13087703092) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 1117009265149542484) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846151899) (lf 9372062967922403770396) (lf 16846151899) (lf 16846151899)) (node (lf 1139548161054703804) (lf 108861181181966) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1597579) (lf 3383707) (lf 8191237171017337569328) (lf 1597579)) (node (lf 11745419427) (lf 1035913685531148316) (lf 11745419427) (lf 11745419427)) (node (lf 141300197728417) (lf 136349911810076) (lf 141300197728417) (lf 141300197728417)) (node (lf 131407143297191) (lf 9298167914032467279916) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1206988891270258692) (lf 3506487) (lf 8707863110767084290118) (lf 1206988891270258692)) (node (lf 7449468967) (lf 1026927928967725100) (lf 7449468967) (lf 7449468967)) (node (lf 1679555) (lf 136352864600136) (lf 1679555) (lf 1679555)) (node (lf 1144046262788341934) (lf 78074452492296) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10671546515) (lf 3211631) (lf 10671546515) (lf 10671546515)) (node (lf 319511) (lf 1144016569262653498) (lf 319511) (lf 319511)) (node (lf 16443416773) (lf 9150359765465805717532) (lf 16443416773) (lf 16443416773)) (node (lf 16443416757) (lf 103363488743436) (lf 16443416757) (lf 16443416757))) (node (node (lf 52229017165839) (lf 15436636262) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916399599773) (lf 1144031966183538774) (lf 103916399599773) (lf 103916399599773)) (node (lf 123710025195679) (lf 9298113863140357341214) (lf 123710025195679) (lf 123710025195679)) (node (lf 140203773386943) (lf 8781713106670514438158) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 10000343173) (lf 3260687) (lf 129754184122416) (lf 10000343173)) (node (lf 101166882300070) (lf 900806796221415454) (lf 101166882300070) (lf 101166882300070)) (node (lf 1728707) (lf 98967321215016) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 8855392020763685584954) (lf 16846266603) (lf 16846266603))) (node (node (lf 95667109314694) (lf 3162439) (lf 129757271130206) (lf 95667109314694)) (node (lf 1071961176664227982) (lf 963865987097739310) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465223) (lf 138554572243056) (lf 5436465223) (lf 5436465223)) (node (lf 141303419363565) (lf 8191147077034557440008) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 84122774184073) (lf 3424633) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120705081) (lf 1135012668542779456) (lf 8120705081) (lf 8120705081)) (node (lf 14430150857) (lf 9150422815860589019164) (lf 14430150857) (lf 14430150857)) (node (lf 8523833403) (lf 8781587004781436207116) (lf 8523833403) (lf 8523833403))) (node (node (lf 1318945) (lf 783709907374686232) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401632412) (lf 1117018061242564708) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010329633) (lf 9150422822457658785832) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023611969) (lf 8191291198819703324692) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13355786375) (lf 3359007) (lf 122058407919676) (lf 13355786375)) (node (lf 368653) (lf 878296496611885096) (lf 368653) (lf 368653)) (node (lf 98531217785703672605851654) (lf 116559775957036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104127639725) (lf 9150666030031676768320) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801155093) (lf 3342673) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124835161333661736) (lf 900827139937992756) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1513271053890756686) (lf 9371756720948718764056) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 958563) (lf 122054918258696) (lf 958563) (lf 958563))) (node (node (lf 3959676957) (lf 3441023) (lf 3959676957) (lf 3959676957)) (node (lf 499771) (lf 1117002668079775816) (lf 499771) (lf 499771)) (node (lf 15101141145) (lf 9371909845535072895004) (lf 15101141145) (lf 15101141145)) (node (lf 114852675792889672658419772) (lf 7305631307199385174030) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88521357631641) (lf 1035911486507892760) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575583) (lf 1144046256076603504) (lf 12953575583) (lf 12953575583)) (node (lf 1859683) (lf 8855446054063609479208) (lf 1859683) (lf 1859683)) (node (lf 141304358969585) (lf 96767761055776) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 1161964988953313284) (lf 9482761497348356702400) (lf 140748226822176) (lf 1161964988953313284)) (node (lf 1315079681447624708) (lf 878304192388087836) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 96718788228421268019740704) (lf 94568469331996) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 134156258156770) (lf 8265006130714777223212) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 756688309476966532) (lf 3211569) (lf 129755526299716) (lf 756688309476966532)) (node (lf 129754989985965) (lf 878297596391964716) (lf 129754989985965) (lf 129754989985965)) (node (lf 114912455614601) (lf 131953878499386) (lf 114912455614601) (lf 114912455614601)) (node (lf 110621361578709332567638062) (lf 9298276037806919712880) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7822230220957885309060) (lf 3359079) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103916265447573) (lf 900827140340645946) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 8264898035527627112476) (lf 14430134419) (lf 14430134419)) (node (lf 7852564565) (lf 6936696424625011425292) (lf 7852564565) (lf 7852564565))) (node (node (lf 103914386137229) (lf 13087801408) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311917) (lf 1144030866671910996) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825498701915) (lf 9150341752166807830558) (lf 69825498701915) (lf 69825498701915)) (node (lf 70927023726655) (lf 8191291195521168441358) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 1089541) (lf 3260681) (lf 108863462883376) (lf 1089541)) (node (lf 15503515783) (lf 1116999920441557020) (lf 15503515783) (lf 15503515783)) (node (lf 141300197630113) (lf 94568603549726) (lf 141300197630113) (lf 141300197630113)) (node (lf 130857387475110) (lf 9372026947921477763116) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 918828891447050372) (lf 3309885) (lf 140750776959046) (lf 918828891447050372)) (node (lf 97318524477583) (lf 1080971124496269356) (lf 97318524477583) (lf 97318524477583)) (node (lf 1794243) (lf 138552693194836) (lf 1794243) (lf 1794243)) (node (lf 62129856946257) (lf 7305577260705321746440) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14429642887) (lf 3375473) (lf 14429642887) (lf 14429642887)) (node (lf 1515671) (lf 954868683447631936) (lf 1515671) (lf 1515671)) (node (lf 1761367) (lf 7379481341585722294300) (lf 1761367) (lf 1761367)) (node (lf 1693423836756607032) (lf 107761535320076) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 88521357582479) (lf 16644595832) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557138589) (lf 1035951072684589152) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202699612375) (lf 9372080983420424912926) (lf 140202699612375) (lf 140202699612375)) (node (lf 1153061708313116862) (lf 96766955749396) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 13221666949) (lf 3227925) (lf 130853695766576) (lf 13221666949)) (node (lf 101166882300040) (lf 1008893187278503966) (lf 101166882300040) (lf 101166882300040)) (node (lf 11953868501719538221060) (lf 116559507521576) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 68727060930661) (lf 9150620990736868098106) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 172051) (lf 3375433) (lf 1949806) (lf 172051)) (node (lf 62125695688749) (lf 1035923581135798318) (lf 62125695688749) (lf 62125695688749)) (node (lf 6375989319) (lf 139654889193596) (lf 6375989319) (lf 6375989319)) (node (lf 141303419363505) (lf 7305793433487435923464) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268893321) (lf 3539321) (lf 10268893321) (lf 10268893321)) (node (lf 12953526453) (lf 954873081494143048) (lf 12953526453) (lf 12953526453)) (node (lf 16711950551) (lf 7822284264148849655836) (lf 16711950551) (lf 16711950551)) (node (lf 16980599019) (lf 130851279847436) (lf 16980599019) (lf 16980599019))) (node (node (lf 35736342749209) (lf 837753102903230488) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592315) (lf 1144039659006836836) (lf 4362592315) (lf 4362592315)) (node (lf 12987084341976450596896) (lf 8855301938875533361192) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 70926889525345) (lf 1212436) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13355901063) (lf 3178789) (lf 7674737355146901635140) (lf 13355901063)) (node (lf 7315234829) (lf 837761898996252712) (lf 7315234829) (lf 7315234829)) (node (lf 127008023044231) (lf 131952938975276) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127590573) (lf 9372062987713613070400) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83418980840616371454885892) (lf 3539285) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106114751783081) (lf 1008905281906409524) (lf 106114751783081) (lf 106114751783081)) (node (lf 132506252353741) (lf 6198817663272125448220) (lf 132506252353741) (lf 132506252353741)) (node (lf 1666398940121808978) (lf 140746616209416) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 1270064576834289692) (lf 13087473688) (lf 1270064576834289692) (lf 1270064576834289692)) (node (lf 137451705696443) (lf 1144024265844047944) (lf 137451705696443) (lf 137451705696443)) (node (lf 1008923978503880856) (lf 9298167905236374257692) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 14020102025498824900668) (lf 7231916388498450808846) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 123705863954585) (lf 1116999920173121560) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325179) (lf 1144050654123114616) (lf 17114325179) (lf 17114325179)) (node (lf 15504023779) (lf 9298275998224501112872) (lf 15504023779) (lf 15504023779)) (node (lf 141304358772929) (lf 8781442900588476366880) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 7231970450385677025328) (lf 1335429)) (node (lf 1368103) (lf 954848892238331932) (lf 1368103) (lf 1368103)) (node (lf 141300197744829) (lf 105563585773596) (lf 141300197744829) (lf 141300197744829)) (node (lf 134156258156740) (lf 9371810775139363586092) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 900812294652502150) (lf 3391797) (lf 8191291226307494019142) (lf 900812294652502150)) (node (lf 1062952877965025420) (lf 878304193461829676) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 13490495625) (lf 123158187999296) (lf 13490495625) (lf 13490495625)) (node (lf 132507192058031) (lf 5460866824533992112136) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5838675991) (lf 3506535) (lf 5838675991) (lf 5838675991)) (node (lf 134153036562613) (lf 1026922978950807610) (lf 134153036562613) (lf 134153036562613)) (node (lf 46734814781461) (lf 9297915703657241051164) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114405) (lf 6936768482219049484300) (lf 16712114405) (lf 16712114405))) (node (node (lf 103364831715468) (lf 14228676692) (lf 103364831715468) (lf 103364831715468)) (node (lf 68723570745373) (lf 1026938375871692886) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825498701855) (lf 8264916051025648255006) (lf 69825498701855) (lf 69825498701855)) (node (lf 14093884496544365527102) (lf 1163278) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630585349) (lf 3195149) (lf 8781541988576371720240) (lf 4630585349)) (node (lf 26940786663433) (lf 1144021518205829148) (lf 26940786663433) (lf 26940786663433)) (node (lf 9445602264933595480224) (lf 123155906297886) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8255283307) (lf 9297996778346138517550) (lf 8255283307) (lf 8255283307))) (node (node (lf 1215997190170861574) (lf 3440961) (lf 129756331606096) (lf 1215997190170861574)) (node (lf 131403519221903) (lf 1144008872681259052) (lf 131403519221903) (lf 131403519221903)) (node (lf 1925259) (lf 131956428636256) (lf 1925259) (lf 1925259)) (node (lf 62129856716849) (lf 6493974564656153624584) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143619768329) (lf 3359091) (lf 18143619768329) (lf 18143619768329)) (node (lf 104465954029718) (lf 1008911878976176192) (lf 104465954029718) (lf 104465954029718)) (node (lf 1540282755446259734) (lf 9150368772665060474908) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 17249018101) (lf 108861046964236) (lf 17249018101) (lf 17249018101))) (node (node (lf 122608365609119) (lf 17046790270) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472861) (lf 1117015865977405536) (lf 139101174472861) (lf 139101174472861)) (node (lf 1144037465621479638) (lf 8855211866882985787432) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70927023841393) (lf 107762072190996) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 2617319431) (lf 3424537) (lf 107764756545596) (lf 2617319431)) (node (lf 1342130966965370924) (lf 1035914785042776094) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 7822338331541218279556) (lf 131952670539816) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13429734148749317144620) (lf 9372026955618059157562) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14161191059) (lf 3244363) (lf 129757271130206) (lf 14161191059)) (node (lf 35737416605737) (lf 1116988374428614702) (lf 35737416605737) (lf 35737416605737)) (node (lf 6375989263) (lf 8855193843688383250456) (lf 6375989263) (lf 6375989263)) (node (lf 132507057660081) (lf 107761266884616) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 101715094446217) (lf 3391869) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526441) (lf 1008916277022687304) (lf 12953526441) (lf 12953526441)) (node (lf 16711868569) (lf 8265096193911231774748) (lf 16711868569) (lf 16711868569)) (node (lf 17114816731) (lf 130851279847436) (lf 17114816731) (lf 17114816731))) (node (node (lf 53328528777241) (lf 900827138058944536) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228341807) (lf 1117019160754192486) (lf 4228341807) (lf 4228341807)) (node (lf 141302345490641) (lf 7822320299542938452008) (lf 141302345490641) (lf 141302345490641)) (node (lf 70926621089857) (lf 122055723565076) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 22541666164743) (lf 3326245) (lf 8707755023276515573828) (lf 22541666164743)) (node (lf 33538393350157) (lf 954870334661230632) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486466154191170060422) (lf 105564793733166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9298240007368015970476) (lf 9372026969911710318676) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 117108525670547) (lf 3473751) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833321) (lf 1035926879670681652) (lf 132503030833321) (lf 132503030833321)) (node (lf 131955422757064) (lf 7084261378811794538524) (lf 131955422757064) (lf 131955422757064)) (node (lf 2056419) (lf 130851011411976) (lf 2056419) (lf 2056419))) (node (node (lf 2214830093) (lf 13087522846) (lf 2214830093) (lf 2214830093)) (node (lf 35738222026805) (lf 1008922874092453972) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117015867118911640) (lf 9298185919634883772444) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 141304224719085) (lf 96766553096206) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 123708011454621) (lf 1144021517937393688) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581121) (lf 85772107743256) (lf 1581121) (lf 1581121)) (node (lf 15772442787) (lf 7379481350381815316524) (lf 15772442787) (lf 15772442787)) (node (lf 141304224686305) (lf 8191237162221244547104) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 8707709976285125509168) (lf 1335431)) (node (lf 11342766243) (lf 1008892087766876188) (lf 11342766243) (lf 11342766243)) (node (lf 106115557171377) (lf 123155772080156) (lf 106115557171377) (lf 106115557171377)) (node (lf 1612345298024710182) (lf 9371900847131911159852) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 1155085) (lf 3359031) (lf 1622086) (lf 1155085)) (node (lf 26941189316623) (lf 963877534184423468) (lf 26941189316623) (lf 26941189316623)) (node (lf 876623) (lf 139650862661696) (lf 876623) (lf 876623)) (node (lf 140203773452463) (lf 76974940848136) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268893331) (lf 3244397) (lf 10268893331) (lf 10268893331)) (node (lf 516153) (lf 1116994971498381370) (lf 516153) (lf 516153)) (node (lf 12544308434414017740820) (lf 7379472334386467536924) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549845) (lf 8191147079233580695564) (lf 16980549845) (lf 16980549845))) (node (node (lf 2214846479) (lf 15033983072) (lf 2214846479) (lf 2214846479)) (node (lf 106115557187757) (lf 1117010364661170262) (lf 106115557187757) (lf 106115557187757)) (node (lf 105784551419033653416149022) (lf 8855220868584682405918) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358887615) (lf 122055320911886) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 172037) (lf 3326221) (lf 8707800048277673082928) (lf 172037)) (node (lf 10920724719606218145800) (lf 783713205909569566) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 581699) (lf 138549069316126) (lf 581699) (lf 581699)) (node (lf 876643) (lf 9298276001523035996206) (lf 876643) (lf 876643))) (node (node (lf 9961593105864873598982) (lf 3195205) (lf 129756331606096) (lf 9961593105864873598982)) (node (lf 1071961176731410598) (lf 864786795295408174) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027432077) (lf 131956697071716) (lf 14027432077) (lf 14027432077)) (node (lf 70926083956785) (lf 8191075019440519381000) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10330428900450345598996) (lf 3539315) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3825639449) (lf 1035933476740448320) (lf 3825639449) (lf 3825639449)) (node (lf 14967038103) (lf 7822257242551085383708) (lf 14967038103) (lf 14967038103)) (node (lf 2056315) (lf 9445624755439914237964) (lf 2056315) (lf 2056315))) (node (node (lf 999887088878010510) (lf 711652313336627224) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 139100905906333) (lf 1144037463741677664) (lf 139100905906333) (lf 139100905906333)) (node (lf 1144036915530088606) (lf 7084360464600666636328) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70927023808609) (lf 7674737328758622568468) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4764852231) (lf 3195163) (lf 114361826410556) (lf 4764852231)) (node (lf 4094042157) (lf 1134993976845107230) (lf 4094042157) (lf 4094042157)) (node (lf 1630279) (lf 98967589650476) (lf 1630279) (lf 1630279)) (node (lf 132507057873125) (lf 8412724209487914467392) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 46730922074131) (lf 3178833) (lf 130857722298476) (lf 46730922074131)) (node (lf 11215908654132681343016) (lf 878304193998700596) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 62128917192777) (lf 8412490000317058220056) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367919390896) (lf 114358336749576) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10805780617) (lf 3539325) (lf 10805780617) (lf 10805780617)) (node (lf 16711622825) (lf 1035937874786959432) (lf 16711622825) (lf 16711622825)) (node (lf 16711852233) (lf 9298113862040845713436) (lf 16711852233) (lf 16711852233)) (node (lf 9372081034554964132026) (lf 81373390077966) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10625756950164884652056) (lf 1008889888743620632) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523341871) (lf 1117024658312331376) (lf 8523341871) (lf 8523341871)) (node (lf 15101206689) (lf 8855392010868080934952) (lf 15101206689) (lf 15101206689)) (node (lf 141304359002361) (lf 140747421515796) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 9740205152082650513412) (lf 3162411) (lf 122058944790596) (lf 9740205152082650513412)) (node (lf 7315365933) (lf 1026927928699289640) (lf 7315365933) (lf 7315365933)) (node (lf 40136939708425) (lf 102266661453876) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929895) (lf 9372026971011221946454) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 99516071190661) (lf 3211615) (lf 99516071190661) (lf 99516071190661)) (node (lf 8855301943827497320616) (lf 1116999922052169780) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 5839167571) (lf 8855148809891132719132) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 78074720927756) (lf 2007157) (lf 2007157))) (node (node (lf 4093878285) (lf 13087637548) (lf 4093878285) (lf 4093878285)) (node (lf 33539064504349) (lf 1035944471856726100) (lf 33539064504349) (lf 33539064504349)) (node (lf 778331) (lf 9150666010240467468316) (lf 778331) (lf 778331)) (node (lf 1153060609606975724) (lf 8191237152325639897102) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 8265006124671624773784) (lf 878294296783290396) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862567473) (lf 105563317338136) (lf 70922862567473) (lf 70922862567473)) (node (lf 7315693667) (lf 7822230229749414133804) (lf 7315693667) (lf 7315693667)) (node (lf 141303956250817) (lf 108862389141536) (lf 141303956250817) (lf 141303956250817)))))) (node (node (node (node (node (lf 155655) (lf 9482770506747171569856) (lf 1310752) (lf 155655)) (node (lf 6778363945) (lf 810733704162213916) (lf 6778363945) (lf 6778363945)) (node (lf 96718788228421268288241712) (lf 138548666662936) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 130307497681093) (lf 8855274919476792344620) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 110511187370117) (lf 3326251) (lf 122058944790596) (lf 110511187370117)) (node (lf 130304007577741) (lf 1135014319756378152) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512069) (lf 138550545711156) (lf 13490512069) (lf 13490512069)) (node (lf 69826438291503) (lf 9372063005305799114848) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822230220957885309074) (lf 3490145) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1482805) (lf 864793392365174842) (lf 1482805) (lf 1482805)) (node (lf 14698586323) (lf 6862945485923151052828) (lf 14698586323) (lf 14698586323)) (node (lf 8389566565) (lf 8191020978444014092300) (lf 8389566565) (lf 8389566565))) (node (node (lf 88521223348365) (lf 12483387450) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738221977645) (lf 1135023663659057236) (lf 35738221977645) (lf 35738221977645)) (node (lf 137453853434066) (lf 9372080982320913285148) (lf 137453853434066) (lf 137453853434066)) (node (lf 1153060609204256956) (lf 108861181181966) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 1597587) (lf 3178761) (lf 107763951239216) (lf 1597587)) (node (lf 15503515811) (lf 1080949681804935196) (lf 15503515811) (lf 15503515811)) (node (lf 106115288670369) (lf 138548935098396) (lf 106115288670369) (lf 106115288670369)) (node (lf 130857387704518) (lf 9371954890327439704108) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 95118293049477) (lf 3522871) (lf 8781650087062056714310) (lf 95118293049477)) (node (lf 7449600047) (lf 1035922481624170540) (lf 7449600047) (lf 7449600047)) (node (lf 1794253) (lf 138551887888456) (lf 1794253) (lf 1794253)) (node (lf 1144045712696983726) (lf 78074452492296) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14429642899) (lf 3285391) (lf 14429642899) (lf 14429642899)) (node (lf 1396149973103722518) (lf 1144021520219095098) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 14295802005) (lf 9297933718055750565916) (lf 14295802005) (lf 14295802005)) (node (lf 9298276040562678857908) (lf 8707709956493916209164) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6375596047) (lf 16107266160) (lf 6375596047) (lf 6375596047)) (node (lf 139100906021037) (lf 1026943869671735392) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202833862871) (lf 9298194927933650157598) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153061709118554334) (lf 87970862596116) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 13221568645) (lf 3293455) (lf 130853695766576) (lf 13221568645)) (node (lf 96768366002312) (lf 954849991749959710) (lf 96768366002312) (lf 96768366002312)) (node (lf 1859779) (lf 102265856147496) (lf 1859779) (lf 1859779)) (node (lf 16040943843) (lf 9150539925943575281722) (lf 16040943843) (lf 16040943843))) (node (node (lf 95668115988618) (lf 3211591) (lf 130856782774366) (lf 95668115988618)) (node (lf 1450033) (lf 1008901983371526190) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 139654083887216) (lf 6376005711) (lf 6376005711)) (node (lf 132507192107217) (lf 96766150443016) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893333) (lf 3449251) (lf 10268893333) (lf 10268893333)) (node (lf 3825541145) (lf 1135014321366990912) (lf 3825541145) (lf 3825541145)) (node (lf 16711868629) (lf 9297996768450533867548) (lf 16711868629) (lf 16711868629)) (node (lf 8255266875) (lf 122055186694156) (lf 8255266875) (lf 8255266875))) (node (node (lf 18144022470681) (lf 878297595049787416) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298010295745849426076) (lf 1117018065000661092) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010214945) (lf 9297996775047603634216) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926889590897) (lf 114359142055956) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 10134610055) (lf 3178785) (lf 129754989428796) (lf 10134610055)) (node (lf 892973) (lf 783718703467708456) (lf 892973) (lf 892973)) (node (lf 98531217821735768159698950) (lf 117659287601196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091621) (lf 9298239982621621616704) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46732801187861) (lf 3375445) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524526761) (lf 954862086377865268) (lf 97318524526761) (lf 97318524526761)) (node (lf 1513271053890756680) (lf 9150593950447406153752) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 958547) (lf 1114120) (lf 958547) (lf 958547))) (node (node (lf 6107389983) (lf 3506559) (lf 6107389983) (lf 6107389983)) (node (lf 1007675) (lf 1117002671837872200) (lf 1007675) (lf 1007675)) (node (lf 16711950489) (lf 8412724189696705167388) (lf 16711950489) (lf 16711950489)) (node (lf 14020102025499227619388) (lf 87970459942926) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 106113677910173) (lf 1080947482781679640) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114341567) (lf 1144046259834699888) (lf 17114341567) (lf 17114341567)) (node (lf 6913040483) (lf 9298167911833444024360) (lf 6913040483) (lf 6913040483)) (node (lf 141304358969537) (lf 8191147090228696973344) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 122056528871456) (lf 1106053)) (node (lf 1315106069726691332) (lf 864776899690758172) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 96718788228420168508112928) (lf 95667980976156) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 129757741859012) (lf 8855301941074556616748) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 900803497552822404) (lf 3244337) (lf 130855037943876) (lf 900803497552822404)) (node (lf 129754184654988) (lf 810742500255236140) (lf 129754184654988) (lf 129754184654988)) (node (lf 13490512009) (lf 136351925076026) (lf 13490512009) (lf 13490512009)) (node (lf 110621361578709332299202606) (lf 9372063014101892137072) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1237015) (lf 3408231) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 954865384912748602) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698569875) (lf 8486258964412544385052) (lf 14698569875) (lf 14698569875)) (node (lf 7852564533) (lf 7305631306099873546252) (lf 7852564533) (lf 7852564533))) (node (node (lf 846764701413179532) (lf 13422911560) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 68723839311901) (lf 1008923973604081750) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332690034719) (lf 9297915704756752678942) (lf 53332690034719) (lf 53332690034719)) (node (lf 14093889002893577404478) (lf 114358739402766) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 872488965) (lf 3293449) (lf 8191246178216592326704) (lf 872488965)) (node (lf 8486285992611741450374) (lf 1134992877333479452) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7121298999747529801888) (lf 95668115193886) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1071983720075411622) (lf 9298276000423524368428) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 918828892453707914) (lf 3350935) (lf 8781713137456840015942) (lf 918828892453707914)) (node (lf 131403519221927) (lf 1116987274916986924) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925315) (lf 123159664394326) (lf 1925315) (lf 1925315)) (node (lf 62129856946225) (lf 81372987424776) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7895918115861830975622) (lf 3441009) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564839) (lf 954870336271843392) (lf 1564839) (lf 1564839)) (node (lf 1540282755446358086) (lf 7822203199355556839452) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 1693423836756607032) (lf 8191237151226128269324) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 122606352326807) (lf 16912572540) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472885) (lf 1080987065200279648) (lf 139101174472885) (lf 139101174472885)) (node (lf 122610245099679) (lf 6420241649148895789096) (lf 122610245099679) (lf 122610245099679)) (node (lf 1148555359906676926) (lf 7231970434992514236436) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1105927) (lf 3326229) (lf 140749300564016) (lf 1105927)) (node (lf 3959808045) (lf 1008913529518686238) (lf 3959808045) (lf 3959808045)) (node (lf 11953940559313576148996) (lf 117659019165736) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129722662957) (lf 9298194943326812946490) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 188435) (lf 3457353) (lf 2097280) (lf 188435)) (node (lf 35737416622121) (lf 1035935128356700206) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449731143) (lf 6198808653873847435288) (lf 7449731143) (lf 7449731143)) (node (lf 132507191877809) (lf 7674728314962298044424) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88520954912905) (lf 3187075) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416622761) (lf 954873085252239432) (lf 12416622761) (lf 12416622761)) (node (lf 15101255833) (lf 8412580074508629049372) (lf 15101255833) (lf 15101255833)) (node (lf 16980599003) (lf 140746884644876) (lf 16980599003) (lf 16980599003))) (node (node (lf 53328528793625) (lf 864774700667502616) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592303) (lf 1144039662764933220) (lf 4362592303) (lf 4362592303)) (node (lf 15101321425) (lf 9150449844055423057960) (lf 15101321425) (lf 15101321425)) (node (lf 70926889525313) (lf 129752305074196) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 13356032135) (lf 3195173) (lf 108864805060676) (lf 13356032135)) (node (lf 4094042157) (lf 864783496760524840) (lf 4094042157) (lf 4094042157)) (node (lf 1035945575462789314) (lf 136350985551916) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9298240007368016167116) (lf 9372081002112122585152) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 86321931657363) (lf 3359063) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030849705) (lf 1008913530995081268) (lf 132503030849705) (lf 132503030849705)) (node (lf 132506252353737) (lf 6346391615862070296604) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056437) (lf 122054918258696) (lf 2056437) (lf 2056437))) (node (node (lf 1270064576834273298) (lf 10470121500) (lf 1270064576834273298) (lf 1270064576834273298)) (node (lf 16778756283) (lf 1144024269602144328) (lf 16778756283) (lf 16778756283)) (node (lf 1117015867253227672) (lf 9371954881531346681884) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141304224768237) (lf 7674638246268285353998) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 123708011454623) (lf 1134990678310223896) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819226783) (lf 1144050657881211000) (lf 12819226783) (lf 12819226783)) (node (lf 15772459235) (lf 9372080988917983051816) (lf 15772459235) (lf 15772459235)) (node (lf 141304224751857) (lf 7231970441589584003104) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 103365904662576) (lf 1597573)) (node (lf 3154452519) (lf 954870333855924252) (lf 3154452519) (lf 3154452519)) (node (lf 106115691323553) (lf 109961632350236) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 8265096202707324796972) (lf 1892455) (lf 1892455))) (node (node (lf 900812294652502148) (lf 3424565) (lf 114362497499206) (lf 900812294652502148)) (node (lf 1433647) (lf 864785695783780396) (lf 1433647) (lf 1433647)) (node (lf 14027399305) (lf 131954281152576) (lf 14027399305) (lf 14027399305)) (node (lf 140203907735727) (lf 7231754255613330292744) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5838659603) (lf 3539303) (lf 5838659603) (lf 5838659603)) (node (lf 1098981675520925844) (lf 1035930178205564986) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 64327135043605) (lf 9371702679952213475356) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114389) (lf 7231916387398939181068) (lf 16712114389) (lf 16712114389))) (node (node (lf 103364630315148) (lf 14362435670) (lf 103364630315148) (lf 103364630315148)) (node (lf 95507501207548606221221916) (lf 1035945571368353878) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 52232909938719) (lf 8855211861385427648542) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304358985967) (lf 129751902421006) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1409392645) (lf 3244301) (lf 114361021104176) (lf 1409392645)) (node (lf 3825606697) (lf 756691608145297438) (lf 3825606697) (lf 3825606697)) (node (lf 9445602264933327044768) (lf 125354929586206) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 893035) (lf 8855301942174068244526) (lf 893035) (lf 893035))) (node (node (lf 1216014782356905990) (lf 3522881) (lf 130855843250256) (lf 1216014782356905990)) (node (lf 131403384938639) (lf 1144021519279570988) (lf 131403384938639) (lf 131403384938639)) (node (lf 1053962173263921290) (lf 136354475212896) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 70926084186193) (lf 6936696422425988169736) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 18143619751945) (lf 3391859) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515577) (lf 1008913531800387648) (lf 1515577) (lf 1515577)) (node (lf 14967038163) (lf 9297942725255005323292) (lf 14967038163) (lf 14967038163)) (node (lf 16712114361) (lf 108861046964236) (lf 16712114361) (lf 16712114361))) (node (node (lf 122606218043535) (lf 17047249022) (lf 122606218043535) (lf 122606218043535)) (node (lf 103915996946589) (lf 1135030260728823904) (lf 103915996946589) (lf 103915996946589)) (node (lf 1008928926708973726) (lf 7822203205952626606120) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70927023841377) (lf 8191237155624174780436) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4764803079) (lf 3490073) (lf 8707746011679214305340) (lf 4764803079)) (node (lf 163834346553388) (lf 1080950781316562974) (lf 163834346553388) (lf 163834346553388)) (node (lf 8412634141899923931268) (lf 136350717116456) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13429788193594314407980) (lf 9298276008120105762874) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 115458788458643) (lf 3260747) (lf 130856782774366) (lf 115458788458643)) (node (lf 62125695672361) (lf 1135002772938129454) (lf 62125695672361) (lf 62125695672361)) (node (lf 7449731087) (lf 9371702677753190219800) (lf 7449731087) (lf 7449731087)) (node (lf 141303419117745) (lf 8707745983091911983112) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10268876937) (lf 3416479) (lf 10268876937) (lf 10268876937)) (node (lf 12953526425) (lf 1008916280780783688) (lf 12953526425) (lf 12953526425)) (node (lf 15101239497) (lf 8412670146501176623132) (lf 15101239497) (lf 15101239497)) (node (lf 17114816699) (lf 140746884644876) (lf 17114816699) (lf 17114816699))) (node (node (lf 53330676293661) (lf 954846693215076376) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228341791) (lf 1135033559263707238) (lf 4228341791) (lf 4228341791)) (node (lf 123710025113761) (lf 8265042157312772997160) (lf 123710025113761) (lf 123710025113761)) (node (lf 70926620958785) (lf 8781650059574266019860) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 40134926082057) (lf 3375401) (lf 114362363281476) (lf 40134926082057)) (node (lf 59927477755949) (lf 1008898684836642856) (lf 59927477755949) (lf 59927477755949)) (node (lf 1035945575395639430) (lf 123156980039726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9298226494919463764140) (lf 9298276022413756923988) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 86321931657349) (lf 3490135) (lf 86321931657349) (lf 86321931657349)) (node (lf 132504104607917) (lf 1080962875944468532) (lf 132504104607917) (lf 132504104607917)) (node (lf 131956429430988) (lf 7895918118056491204636) (lf 131956429430988) (lf 131956429430988)) (node (lf 2056403) (lf 140746616209416) (lf 2056403) (lf 2056403))) (node (node (lf 4093911069) (lf 11275427880) (lf 4093911069) (lf 4093911069)) (node (lf 35738222026797) (lf 1008922877850550356) (lf 35738222026797) (lf 35738222026797)) (node (lf 1794139) (lf 9371972895929856196636) (lf 1794139) (lf 1794139)) (node (lf 141304224719037) (lf 103363622961166) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 123708011454617) (lf 711654512359882780) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738356260913) (lf 92369177608216) (lf 35738356260913) (lf 35738356260913)) (node (lf 8634112179769926238370) (lf 8855220876281263800364) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224686273) (lf 107762877497376) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 7305793455477668479024) (lf 1597575)) (node (lf 11745435815) (lf 1008913529384468508) (lf 11745435815) (lf 11745435815)) (node (lf 106115557171361) (lf 125354795368476) (lf 106115557171361) (lf 106115557171361)) (node (lf 1612349146650951718) (lf 8265105209906579554348) (lf 1612349146650951718) (lf 1612349146650951718))) (node (node (lf 147336437276676) (lf 3408183) (lf 129755660517446) (lf 147336437276676)) (node (lf 34637904994319) (lf 1008900883859898412) (lf 34637904994319) (lf 34637904994319)) (node (lf 745539) (lf 123158724870216) (lf 745539) (lf 745539)) (node (lf 1144046262788374758) (lf 76974940848136) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10671562903) (lf 3260781) (lf 10671562903) (lf 10671562903)) (node (lf 466967) (lf 1116999922454822970) (lf 466967) (lf 466967)) (node (lf 1531287650685190164) (lf 7822194192156302082076) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16980549813) (lf 96766418878476) (lf 16980549813) (lf 16980549813))) (node (node (lf 6375612447) (lf 15301959780) (lf 6375612447) (lf 6375612447)) (node (lf 106115557187741) (lf 1135024763170685014) (lf 106115557187741) (lf 106115557187741)) (node (lf 105785658228184424664121374) (lf 9297942726354516951070) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358756543) (lf 129751902421006) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 4630683653) (lf 3162383) (lf 8781587024572645507120) (lf 4630683653)) (node (lf 97318121824393) (lf 810734803673841694) (lf 97318121824393) (lf 97318121824393)) (node (lf 811075) (lf 139648580960286) (lf 811075) (lf 811075)) (node (lf 1007723) (lf 9372080992216517935150) (lf 1007723) (lf 1007723))) (node (node (lf 96217938911367) (lf 3227973) (lf 130855843250256) (lf 96217938911367)) (node (lf 1071953480082833550) (lf 900815592314437678) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15906480325) (lf 138553766936676) (lf 15906480325) (lf 15906480325)) (node (lf 13577380161132323242032) (lf 87970057289736) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10330428896601853558792) (lf 3252619) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8120639541) (lf 1080969473014235200) (lf 8120639541) (lf 8120639541)) (node (lf 14430036119) (lf 8264979100320919928860) (lf 14430036119) (lf 14430036119)) (node (lf 8523849851) (lf 114358605185036) (lf 8523849851) (lf 8523849851))) (node (node (lf 999903581619609750) (lf 756688309610414104) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 7084401006900703232156) (lf 1035953271707844708) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1843297) (lf 7084387486198430908456) (lf 1843297) (lf 1843297)) (node (lf 70927023808577) (lf 108861583835156) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 9597689991) (lf 3244315) (lf 1540156) (lf 9597689991)) (node (lf 3288702989) (lf 1144001176099864606) (lf 3288702989) (lf 3288702989)) (node (lf 56630687899719) (lf 102266124582956) (lf 56630687899719) (lf 56630687899719)) (node (lf 139104396091627) (lf 8855446067257749012544) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46732801122323) (lf 3211601) (lf 140753327095916) (lf 46732801122323)) (node (lf 11216124826914795126824) (lf 864790093830291508) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12396716473473078771784) (lf 8855211858086892765208) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1153054011731607728) (lf 8191291192222633558024) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 12416458905) (lf 3359103) (lf 12416458905) (lf 12416458905)) (node (lf 16711622809) (lf 1035937878545055816) (lf 16711622809) (lf 16711622809)) (node (lf 14295834777) (lf 8265105201110486532124) (lf 14295834777) (lf 14295834777)) (node (lf 2072701) (lf 81373390077966) (lf 2072701) (lf 2072701))) (node (node (lf 10625756967207516225564) (lf 1008913529116033048) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341855) (lf 1117024662070427760) (lf 8523341855) (lf 8523341855)) (node (lf 17248821409) (lf 9150539916047970631720) (lf 17248821409) (lf 17248821409)) (node (lf 141304359002353) (lf 9445804903823055896596) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 9740205152083657170950) (lf 3195179) (lf 1605700) (lf 9740205152083657170950)) (node (lf 7315234829) (lf 1035920282600914984) (lf 7315234829) (lf 7315234829)) (node (lf 44535120453641) (lf 105565196386356) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574827) (lf 9150666047623862812768) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117110136316053) (lf 3277151) (lf 117110136316053) (lf 117110136316053)) (node (lf 1080961229026328744) (lf 1135006071473012788) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6107603027) (lf 9297870667660967264284) (lf 6107603027) (lf 6107603027)) (node (lf 8389599349) (lf 78074720927756) (lf 8389599349) (lf 8389599349))) (node (node (lf 18143888187405) (lf 11678081070) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860085) (lf 1035944475614822484) (lf 68723570860085) (lf 68723570860085)) (node (lf 745555) (lf 9298239962830412316700) (lf 745555) (lf 745555)) (node (lf 9445872513900345131196) (lf 107761669537806) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1008911880453079192) (lf 774704907143184412) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 70922862567457) (lf 109961363914776) (lf 70922862567457) (lf 70922862567457)) (node (lf 6778806341) (lf 8264952087519248678956) (lf 6778806341) (lf 6778806341)) (node (lf 141303956119745) (lf 114359947362336) (lf 141303956119745) (lf 141303956119745)))))) (node (node (node (node (node (lf 548871) (lf 9482770506746634698944) (lf 129753110380576) (lf 548871)) (node (lf 6778429481) (lf 878300893853155356) (lf 6778429481) (lf 6778429481)) (node (lf 96718788228421268288241696) (lf 86871887822876) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 134706081079493) (lf 9297996777246626889772) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 110512261111941) (lf 3440943) (lf 8707863109667572662340) (lf 110512261111941)) (node (lf 130304812884109) (lf 1144006673658003496) (lf 130304812884109) (lf 130304812884109)) (node (lf 110514274869385) (lf 105565599039546) (lf 110514274869385) (lf 110514274869385)) (node (lf 110621361578709332567834702) (lf 9298240002412830916708) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 7822230218758660702340) (lf 3514795) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094074901) (lf 878307492936286266) (lf 4094074901) (lf 4094074901)) (node (lf 14295916691) (lf 7084306414808068325404) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 81373255860236) (lf 8389566549) (lf 8389566549))) (node (node (lf 103914654638229) (lf 13087752250) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738221977629) (lf 1135023667417153620) (lf 35738221977629) (lf 35738221977629)) (node (lf 1826911) (lf 7379454321087469649950) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 8781541969884674048014) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597603) (lf 3211529) (lf 8707746005082144538672) (lf 1597603)) (node (lf 11745419399) (lf 1080971123422527516) (lf 11745419399) (lf 11745419399)) (node (lf 141300197695665) (lf 139648446742556) (lf 141300197695665) (lf 141300197695665)) (node (lf 130857387704486) (lf 8855464070661142249516) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 774704907278172292) (lf 3178813) (lf 129755660517446) (lf 774704907278172292)) (node (lf 7449468943) (lf 1035935128222482476) (lf 7449468943) (lf 7449468943)) (node (lf 1925325) (lf 139651399532616) (lf 1925325) (lf 1925325)) (node (lf 1974385) (lf 5903624711100845686792) (lf 1974385) (lf 1974385))) (node (node (lf 10671546503) (lf 3309935) (lf 10671546503) (lf 10671546503)) (node (lf 1564857) (lf 900825487919087680) (lf 1564857) (lf 1564857)) (node (lf 16443416725) (lf 6862972507520915324956) (lf 16443416725) (lf 16443416725)) (node (lf 2039929) (lf 7305793435686459179020) (lf 2039929) (lf 2039929))) (node (node (lf 52231030431759) (lf 16107724912) (lf 52231030431759) (lf 52231030431759)) (node (lf 139100906021021) (lf 1026943873429831776) (lf 139100906021021) (lf 139100906021021)) (node (lf 123710025162911) (lf 9150666011339979096094) (lf 123710025162911) (lf 123710025162911)) (node (lf 1153061709118554302) (lf 8191075026037589147668) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 10000375941) (lf 3326223) (lf 122057602613296) (lf 10000375941)) (node (lf 101166412513416) (lf 954870333990141982) (lf 101166412513416) (lf 101166412513416)) (node (lf 1613893) (lf 105564391079976) (lf 1613893) (lf 1613893)) (node (lf 16846282987) (lf 9298113878533520130106) (lf 16846282987) (lf 16846282987))) (node (node (lf 783713206178758790) (lf 3227975) (lf 140752387571806) (lf 783713206178758790)) (node (lf 26941189365801) (lf 1008913530592428078) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449747535) (lf 138555109113976) (lf 7449747535) (lf 7449747535)) (node (lf 132507192107185) (lf 103363220307976) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88520954929289) (lf 3473785) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120639529) (lf 1144019867797536832) (lf 8120639529) (lf 8120639529)) (node (lf 14430150809) (lf 9371783744745506291740) (lf 14430150809) (lf 14430150809)) (node (lf 8255135803) (lf 1146892) (lf 8255135803) (lf 8255135803))) (node (node (lf 35736342749213) (lf 810731505138958360) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808193998979228) (lf 1135032459752079460) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1585337444088922192) (lf 7379562412976084877352) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 70926889590881) (lf 8781587009179482718228) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 11208351879) (lf 3277089) (lf 130854501072956) (lf 11208351879)) (node (lf 4094009357) (lf 810740301231980584) (lf 4094009357) (lf 4094009357)) (node (lf 127008023060679) (lf 123156845821996) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057823917) (lf 9372026958916594040896) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 83417800140907063963435012) (lf 3391829) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751783085) (lf 954870335466537012) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085556937) (lf 9150620972045170425880) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007715) (lf 129751499767816) (lf 1007715) (lf 1007715))) (node (node (lf 6107389971) (lf 3277185) (lf 6107389971) (lf 6107389971)) (node (lf 12752224443) (lf 1135017066589290568) (lf 12752224443) (lf 12752224443)) (node (lf 16711753881) (lf 8855446047466539712540) (lf 16711753881) (lf 16711753881)) (node (lf 14020102025499227553852) (lf 87970459942926) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 123705863954589) (lf 1080971123154092056) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325103) (lf 1135043454868357240) (lf 12819325103) (lf 12819325103)) (node (lf 7181492323) (lf 9150666016837537234984) (lf 7181492323) (lf 7181492323)) (node (lf 141304358904033) (lf 96767761055776) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 129753110380576) (lf 1138821)) (node (lf 1315106070263595012) (lf 900805696709787676) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 106115691421873) (lf 98966515908636) (lf 106115691421873) (lf 106115691421873)) (node (lf 134155788370116) (lf 9150449846254446313516) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 900812293645844612) (lf 3309873) (lf 140750642741316) (lf 900812293645844612)) (node (lf 1062952877965025420) (lf 878300894926897196) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027399365) (lf 138550948364346) (lf 14027399365) (lf 14027399365)) (node (lf 140203907735787) (lf 9372081028500401651824) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1677910035) (lf 3424615) (lf 1677910035) (lf 1677910035)) (node (lf 134702859460757) (lf 963872584167505978) (lf 134702859460757) (lf 134702859460757)) (node (lf 8043744303020015894674) (lf 8855193845887406506012) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852433461) (lf 87970325725196) (lf 7852433461) (lf 7852433461))) (node (node (lf 87971467526284) (lf 13423370312) (lf 87971467526284) (lf 87971467526284)) (node (lf 68723570810925) (lf 1008923977362178134) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701911) (lf 7822194193255813709854) (lf 69825498701911) (lf 69825498701911)) (node (lf 14093889002893577273406) (lf 8781587005880947834894) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 1409359877) (lf 3326217) (lf 108863462883376) (lf 1409359877)) (node (lf 1384489) (lf 1135014318951071772) (lf 1384489) (lf 1384489)) (node (lf 9445602264933595545776) (lf 105563719991326) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925227) (lf 9372062976718496792620) (lf 1925227) (lf 1925227))) (node (node (lf 7527046286980775231620) (lf 3375425) (lf 122059750096976) (lf 7527046286980775231620)) (node (lf 105015240155279) (lf 1116999921515298860) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925339) (lf 139652339056726) (lf 1925339) (lf 1925339)) (node (lf 70926084202577) (lf 8191020976244990836744) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1253401) (lf 3457393) (lf 1253401) (lf 1253401)) (node (lf 1564823) (lf 963875882702389312) (lf 1564823) (lf 1564823)) (node (lf 1540282755446358038) (lf 7895990175650529263644) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 206716307144760) (lf 107761535320076) (lf 206716307144760) (lf 206716307144760))) (node (node (lf 105014166282383) (lf 16912449603) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557073053) (lf 1080987068958376032) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202699612319) (lf 7084324435803647606824) (lf 140202699612319) (lf 140202699612319)) (node (lf 2105473) (lf 103364025614356) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1006706695) (lf 3375385) (lf 8781713125362212110384) (lf 1006706695)) (node (lf 163831125229612) (lf 1026907585788018718) (lf 163831125229612) (lf 163831125229612)) (node (lf 11953940565910645915652) (lf 123156577386536) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930605) (lf 9150666026733141884986) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 679955) (lf 3162443) (lf 130857722298476) (lf 679955)) (node (lf 62125695688745) (lf 1080959577409585198) (lf 62125695688745) (lf 62125695688745)) (node (lf 5302181903) (lf 6346436649659320827928) (lf 5302181903) (lf 5302181903)) (node (lf 141303419347153) (lf 107761266884616) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 101715631349909) (lf 3219847) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416622745) (lf 963880280748900424) (lf 12416622745) (lf 12416622745)) (node (lf 16711868617) (lf 8855301932278463594524) (lf 16711868617) (lf 16711868617)) (node (lf 16980598971) (lf 122055186694156) (lf 16980598971) (lf 16980598971))) (node (node (lf 53330676293663) (lf 878307490654584856) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592287) (lf 1080990363735162982) (lf 4362592287) (lf 4362592287)) (node (lf 17248821471) (lf 9298023796645367906344) (lf 17248821471) (lf 17248821471)) (node (lf 70926889394241) (lf 130851816718356) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 7305658333200028598407) (lf 3227941) (lf 8191246189211708604484) (lf 7305658333200028598407)) (node (lf 3288702989) (lf 900827139132686376) (lf 3288702989) (lf 3288702989)) (node (lf 963880284776317062) (lf 138550008840236) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9298240007368016167084) (lf 9372026963314640552008) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 99516071190675) (lf 3408215) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607919) (lf 1026919680415924276) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080987069898653896) (lf 6420178592157042720796) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2007267) (lf 8707863076682223829000) (lf 2007267) (lf 2007267))) (node (node (lf 1286173) (lf 13087506460) (lf 1286173) (lf 1286173)) (node (lf 16778772667) (lf 963886877818667092) (lf 16778772667) (lf 16778772667)) (node (lf 1117010369560772760) (lf 8855464061865049227292) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 141304224768189) (lf 96766553096206) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 106113677893785) (lf 1135014318682636312) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325167) (lf 1144052853146370172) (lf 17114325167) (lf 17114325167)) (node (lf 15772475619) (lf 6862972516317008347180) (lf 15772475619) (lf 15772475619)) (node (lf 141304224751841) (lf 103364830920736) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 8191201142220318539824) (lf 1138823)) (node (lf 6912548903) (lf 963856091493089308) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744817) (lf 116558702215196) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029808365639) (lf 9150539918246993887276) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1155211) (lf 3506485) (lf 8781587036667273412678) (lf 1155211)) (node (lf 3288719375) (lf 900827139401121836) (lf 3288719375) (lf 3288719375)) (node (lf 936859236700815496) (lf 136352327729216) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407411994799) (lf 7305541231908302716936) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5838725143) (lf 3178861) (lf 5838725143) (lf 5838725143)) (node (lf 134152768102548) (lf 1080966174479351866) (lf 134152768102548) (lf 134152768102548)) (node (lf 1531287650685304900) (lf 6641602571436743295004) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16712114357) (lf 7674638245168773726220) (lf 16712114357) (lf 16712114357))) (node (node (lf 846764701413179532) (lf 14362894422) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 95509714816837451367415836) (lf 1080981567642140758) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 69825364451359) (lf 9371720695450234617886) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304358985951) (lf 130851414065166) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 106501) (lf 3260685) (lf 8191291214212866113584) (lf 106501)) (node (lf 3288670217) (lf 774706006654812190) (lf 3288670217) (lf 3288670217)) (node (lf 9445602263833815416992) (lf 131951999451166) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8255299691) (lf 8855446057362144362542) (lf 8255299691) (lf 8255299691))) (node (node (lf 1216014783430647814) (lf 3547567) (lf 122059750096976) (lf 1216014783430647814)) (node (lf 131404458745999) (lf 810743599766863918) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432133) (lf 138553498501216) (lf 14027432133) (lf 14027432133)) (node (lf 70926084186161) (lf 7674566185375712411656) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 31338296188937) (lf 3473779) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362543157) (lf 1026926277485690944) (lf 4362543157) (lf 4362543157)) (node (lf 14430134471) (lf 9371729701549977747484) (lf 14430134471) (lf 14430134471)) (node (lf 17249018041) (lf 8707754992490189996044) (lf 17249018041) (lf 17249018041))) (node (node (lf 122608365592719) (lf 702645114081869848) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905971885) (lf 1135030264486920288) (lf 139100905971885) (lf 139100905971885)) (node (lf 1144037465621479582) (lf 8264925063722461151272) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70927023841345) (lf 107762072190996) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1543626759) (lf 3522841) (lf 108864268189756) (lf 1543626759)) (node (lf 1417261) (lf 1080971123556745246) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 138549740404776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13429788191944845590572) (lf 9372062984415078187066) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1220629) (lf 3293515) (lf 140752387571806) (lf 1220629)) (node (lf 62126769446957) (lf 1144009972192886830) (lf 62126769446957) (lf 62126769446957)) (node (lf 1712209) (lf 7084324427007554584600) (lf 1712209) (lf 1712209)) (node (lf 1153054011731837136) (lf 108860778528776) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12416393365) (lf 3441021) (lf 12416393365) (lf 12416393365)) (node (lf 16711688377) (lf 1026930675532202056) (lf 16711688377) (lf 16711688377)) (node (lf 16711950549) (lf 8855392004271011168284) (lf 16711950549) (lf 16711950549)) (node (lf 16846250171) (lf 8781713105571002810380) (lf 16846250171) (lf 16846250171))) (node (node (lf 53330676293657) (lf 954870333587488792) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341883) (lf 1135033563021803622) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490593) (lf 9150485872852442087464) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926084087873) (lf 129752305074196) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 9740061028098481635332) (lf 3424553) (lf 8191291225207982391364) (lf 9740061028098481635332)) (node (lf 59926672416781) (lf 1008913530189774888) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646665) (lf 131953073193006) (lf 1646665) (lf 1646665)) (node (lf 9298240007367613317292) (lf 9372062998708729348180) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 99516339658901) (lf 3539287) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607913) (lf 1080971125033140276) (lf 132504104607913) (lf 132504104607913)) (node (lf 131956429430984) (lf 8264852999531353325596) (lf 131956429430984) (lf 131956429430984)) (node (lf 1859795) (lf 9445804897225986129928) (lf 1859795) (lf 1859795))) (node (node (lf 1946329101) (lf 13087604776) (lf 1946329101) (lf 1946329101)) (node (lf 68723839311931) (lf 1026937272601968724) (lf 68723839311931) (lf 68723839311931)) (node (lf 6376087635) (lf 9150620974244193681436) (lf 6376087635) (lf 6376087635)) (node (lf 141304224653501) (lf 7674728318260832927758) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 864779649745649816) (lf 878288799225069596) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 35738356260897) (lf 94568200896536) (lf 35738356260897) (lf 35738356260897)) (node (lf 1876069) (lf 6862999537914772619308) (lf 1876069) (lf 1876069)) (node (lf 141304224555201) (lf 8707745996286051516448) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 7674728336952530599984) (lf 1204363)) (node (lf 11342766215) (lf 1026906486276390940) (lf 11342766215) (lf 11342766215)) (node (lf 106115557105825) (lf 126454307012636) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143526599) (lf 9371909854331165917228) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 147337511018500) (lf 3424567) (lf 130855172161606) (lf 147337511018500)) (node (lf 61026184060943) (lf 1008913530458210348) (lf 61026184060943) (lf 61026184060943)) (node (lf 876635) (lf 125357748158536) (lf 876635) (lf 876635)) (node (lf 1080995317913796782) (lf 5460875831733246869512) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10268893319) (lf 3309933) (lf 10268893319) (lf 10268893319)) (node (lf 516135) (lf 1135009370007896122) (lf 516135) (lf 516135)) (node (lf 14295916741) (lf 8264916049926136627228) (lf 14295916741) (lf 14295916741)) (node (lf 16443547861) (lf 8707655913298387664908) (lf 16443547861) (lf 16443547861))) (node (node (lf 18144022421519) (lf 15302418532) (lf 18144022421519) (lf 18144022421519)) (node (lf 139101174472891) (lf 1135024766928781398) (lf 139101174472891) (lf 139101174472891)) (node (lf 105785658228184424395685918) (lf 9371729702649489375262) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 140204578824415) (lf 130851414065166) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 565253) (lf 3211535) (lf 122057602613296) (lf 565253)) (node (lf 101716705222793) (lf 878300893987373086) (lf 101716705222793) (lf 101716705222793)) (node (lf 1614019) (lf 94569274638376) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 9372026952319524274228) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206178758790) (lf 3293509) (lf 140751448047696) (lf 783713206178758790)) (node (lf 1071961176731410574) (lf 954858787842981934) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 13758931085) (lf 138553901154406) (lf 13758931085) (lf 13758931085)) (node (lf 13577312605488510795824) (lf 7231916385199915925512) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10330428900450345598984) (lf 3375481) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4362543145) (lf 1116998270033264704) (lf 4362543145) (lf 4362543145)) (node (lf 999917328870719638) (lf 8412553052910864777244) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615707) (lf 8191291194421656813580) (lf 8389615707) (lf 8389615707))) (node (node (lf 999903581619609742) (lf 774702708119928856) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 9298023808194401697964) (lf 1080989264223535204) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329681) (lf 7822257249148155150376) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023743073) (lf 108861583835156) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 10134560903) (lf 3277083) (lf 129754989428796) (lf 10134560903)) (node (lf 7315267629) (lf 1144021518340046878) (lf 7315267629) (lf 7315267629)) (node (lf 98531217821735768226848834) (lf 105564659515436) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 132507057873069) (lf 9150593972437638709312) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 29139004497941) (lf 3244369) (lf 140753461313646) (lf 29139004497941)) (node (lf 11216124835161333678124) (lf 878307492533633076) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1513262256791076936) (lf 9371720692151699734552) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1153054011597390000) (lf 114358336749576) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 12416393353) (lf 3383707) (lf 12416393353) (lf 12416393353)) (node (lf 9150449853405299277976) (lf 1080973871060746312) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16711852185) (lf 8855401011470265925660) (lf 16711852185) (lf 16711852185)) (node (lf 70926889492541) (lf 6493974567954688507918) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10625756967207516225560) (lf 1026904287253135384) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575611) (lf 1135039056821846128) (lf 12953575611) (lf 12953575611)) (node (lf 141302345375905) (lf 9298113868637915480104) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304359002337) (lf 6936768493214165762080) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 9740205152083657170948) (lf 3244331) (lf 129755526299716) (lf 9740205152083657170948)) (node (lf 59927477723149) (lf 1080956278874701864) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535120437257) (lf 109963242962996) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574823) (lf 9298240000213807661152) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136348821) (lf 3318163) (lf 117110136348821) (lf 117110136348821)) (node (lf 1080969475564880044) (lf 1135014320561684532) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5704933395) (lf 9371657643955939688476) (lf 5704933395) (lf 5704933395)) (node (lf 8121131109) (lf 9445372553860781031436) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537319477269) (lf 13087653934) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064438813) (lf 1080980468130512980) (lf 33539064438813) (lf 33539064438813)) (node (lf 1007707) (lf 9372026939125384740892) (lf 1007707) (lf 1007707)) (node (lf 1153060609606975676) (lf 8781532962685419290638) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1008911880453062808) (lf 878296495806578716) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 35737953509409) (lf 125354526933016) (lf 35737953509409) (lf 35737953509409)) (node (lf 64328745918533) (lf 9297969755648862617644) (lf 64328745918533) (lf 64328745918533)) (node (lf 141303419248833) (lf 114359947362336) (lf 141303419248833) (lf 141303419248833)))))))
set_option maxRecDepth 524288 in
private def p35609 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x153c2a9809115c2271c03a8ee497231c5c00787130e2a25d400f80171722153c2a98b578122041c5ab820716ed2d5e10389df16ae463607191b6972b008400b87a70f521a54348853b23192e463898975040e2e42309c975064e0cd41ab835d172a184c2ad85450aae2d3c59789d923862e3403a83cb06e61f5c3e787c303ae2e5c5ce8ba1027e1d2442987a7103a1a5445991bba3762b0a309c975172a0d741ab8335064e184c4ea8b6f1656153c2a58b4b16e601d43eb87cf0f86075c5bf8b85171204fc3a4885306de1e9c40e8b0d0d2a22cc1e58373157e46ee1668402972b0d441ae8357066a0c9c4e38add15d2153c2a58ae115d601d43eb87cf0f86075c57a8afd160204fc3a4884f06de1e9c4118ad90d2a226c1e58ab7158b0854192461386ae0ca4193897501322e545628b2f2386184c10a8ac305861a4c34d8b970f822e82562c97523764714071801f001e0d441ae810706ae005c2a780912372003c00b835d0a9e02442a58975172a46ec8e280e30e1e007c1a88107066a0cac19483270132008c56286f30c52189c8af81c1237e1f5c3e791970e921a445ef51bf96a6470452551978f9e1f0c8e3874f17dd2e568dd801f001e0d441ae810706560c9c04c91bf03822e52562c32706de152c4ba91bb238a038c3878335065202648cb91c717722c443e08613175a085456286930585471e3e181d7164604ec1b988550612207c44b5197864e0dbc2a583510e6a25d43d387a90d221a6c29a86f90bd6465c3eb8b17159e085430951c586ba0d5c19389cd13c627642a591bd93b645ec3eb87c313ca27c43a486910f4d46ee00f800f06a20d740838357064e085c8dd8613237a470e1938b0f06de1d543a78ba10f6e2e725cac017001e278c5ca8a5301c6153c0488b5b238301d474f51bf803e003c1a8835d020e005c8df89e3172a038c2a78091236e2d6a8dfc01f001e0d441ae810706ae0c9c10b91bb0c2646fc8dec54b237a272c8bd874f06dd46f607191bca37f0cac19384b101322c3c1b787550b6616ec2e881b8a37b0d741938017001e153c2a58091236e2d4c58487c306de1d545b551bb86ba0d5c00b800f165e27342a780e3012246e659391b780ea3ac2309c70f06ba1cd41ab83350952008c00783cb06e60c9444d882311220c240718203040e27644df89df0a9e152c229917b0cd6184a88cc13b064a4464427512389f6448c87b51b584521a4c31551b3880646c64298945116546be3888738925f24c449751ad87ca1d248d187a8a3570ecc0c951a9a1c2208448a51a7803e005c29d81ad025946963a486f8a34712c404c80230042005c00785b5023607a40dc51a18e420c5a8cfc097003e003c1d58107031d3a860d28ea09d5f22bc2014e9f81323a7c0d28eaea33b0fbc3d582ad0665466e2b289a8a333056c0485197974a081c57551958aa616d28c9d1930fae1f2c5a1519396661f345da51918e921dec141877ea31f2cfc3eb8bb0a31b08b4199518b9e06461e0b98fa49d4f025c8c38ea6a313117430e518782e63a4a8c2c7cf1759460e40f885497cf2f9c8b68b1aa30316c40e0517f8eaa1be2546ca8d040a080c5774a8d9542081c546517d966e081454a517b93b627b43e789cca2f301d44b4517784c6099478f50f38eaa43ca8bac7cf17cd45ce03a898ca2e3242c4af884ea2df257c4764e978e921e9a15fce991d2a11e474b42bd857a0cb415f47858f0a1bb43c0516d8e9e0db28b5c6f30c15374638d87829b9b4464457460d844a17c431344378c1a1bbc3094433886e0c9c2194dc99ba237243dd8dcc9d170c9c19682469cc7398c74587b71d1945a63f583e50f51459e0c29162a2cb03e48b1c097008e02a28b0c427082e0cca8afc53908dd246e48d88bd927a22f2877c32d085d221e02490ee85530aa41928887128a227a238c44108e1457604b8049097e02aa8adcbeb17621f0c59f515986a60d640fe5157844218aa122c2450652092a08dc11d023616d42588028a2ab02640615153845245462f58626a29f00dc137809f229b0b748a5c833129e222a8a4c0990182030c047808d02520fb41ac90f4a28f12ec04b844100d211bc01484f10152030c060812307da169c8a2c1e7037943fe04b90fea287253443d4813813e20d440988bd0899450621c8601089944fe21c8601007e1132441c22504461a7a40bc817110544f631f84b4a2771b4c27a5139807e10e4226820f226f22fc438c8ff10e144d62c086f8a2671b1431f867090fb253c43e5131853e02da897d10b10d544b605b9103a20621f287ec03721fa027a895c03f046e11ec894c05500f5449e31c829904a144961ac8242a2471bac477912192aa24d2461c94d1185447e3568652a23b18d4329511b864a224488cc95f1135445e14a86a705f9445643d894d1061444e02d80b6a22312e436284f281eb0fc43a480f4a21f02dc24d8250a21b20c4885c94d107944260a38332a20f253442c510590b6440e4a7883ea203247c47f8838a1ff12ec05550fd841a20d4437c93d10dd43ee25384f0a1f31c1c3b24905920e241287bc4fb0a5d03d62d487df0f5103b607680f5005143d61108332a1e70fac1b750f187d61d541b550ef897e1152876c3cf039e102a875c69b21d308a431650e78442189a872c53f024215ca871c33706e61012870c5e50c31) (ReplayFast.packedGroup 6 0x2244309832312ea2d5c5758b730e261ce41ab8add237e1f5c3e18af5160219945c2c7490ef52dce4488aeb15ca14ac011801f0962143c259802115de2dcc2b389c702262e1439c832706ae2b748df87d70f862bd458087490df21e9c34885f4970b1bb438891bf15fa1f2c3da8af516020f943d387a90cf21a442c38af316ff43dc10b90e111e723cc488c93112212dce4488aef004612a4007845915ca2b845afc44920f92d5e4488ae50a5612a40118017001e15942b0809108de114c4e38ae100ea2c245798b53158a2bba5a9c7131b9a0ca439c4ac588923b4a448c71706a21ce2309c975003e005c00783050c261ce43898715112215942b08b5693a346a444c489192ea0c8c30987390e261c44010830516be2244376852b002e081c5e387cb0f6a2efc5e583e50f4e1ea43488695234608b419991a7151a0bd421a489196be2ea43e78207178d184e4ba83050646007c00783570e6a0d7430985610ab6041c4e888911656273455fc0e31f9522462958023003e12c4287800f060a041c1958327157e044c5628b7309f61c3c0718b530de62244588874f22fe2ed43db8bb891231c3c19c809906e60c247ae8891104623b487b8587034a07045254b5386720dbc37c8b110bc60dcc184889106ca24ce41189330dd52b160898329064e0ce429581d70fae1f0c5a98b8506de2f3c5bf8b890d222b125e7c1d702261c3c071813b238e213c3d488230b0e23b487b4b8582261bcc5c2862909f6038c22d813b0a622d6e8b7884e96a71f0c011801f0962143c19c8b530de62e1438780e316b645fc8cb4b85970a1d245c44b5b8f9e075c19c870f01c604ec8e3884f0e92208c5ea8b1f1136085c5e74b538046005c23a801f0962143c25980210df217d43e78071135a12a43bd86050cca2c3627a8496957f008c00f84b10a1e12cc010917b13b646f458649d1864614ac011801f0962184c2ad850f0ac20d7439a835712ea0ce42598021002e274423a8b5b157e45ec4ed8b0d8fae1f0c4f289f10e922b0e37c85f50cca1dea55fc329064e0ce40898b5316e62afc5618b850f8604fc5c4884f0e92208c1b7889b161a2f3e1e5832496b72cac4e68b5389f61c3c0718113027a2af6428881b11ce14624e8c6130ab615841ae873506ae0ca4193897506462af44e8848d0c521bcc1b78ba9067246f40898b5b16a62d7c3e18b890e1e038c8e34b5b96b62d7e1038ba496b71f5c5ad4abd9b9a17ac242860e93a314ac011801f0962143c0078305020e0cac1938ba913a246f455e8ac50c3e1a4437c8749232646145ef4ac586520c9c3d386f30c4d2af625880990b66070456287c316e62af45254ac59712297455ec0e31d3d274630a8329064e18a4379836f13a2276c3eb87c313ca2d4c4f849d18672044c1038b77174a1c3c07187d7238e2b145df461386ba0d5c1948327064614ac4ba8023002e003c048846f0c26155c4e88113157a01d45848b5f167637345d4c207166d2d7e03a8017004611bc1958329064e12c404c8b5f158a16cc0e08bcf1b9a2ea43e18bd89b9b17ac3144bcf81323a9477681a516cf081c5274b5f8952008c00784ef16be1f5c5d48ed91dbe18a423c85eb08aa3b4a5afcbcf0c5217ac5adc207177d2b16194832706722d4c5d481d70f9e04fc5ea884f0e92208c1b787a711362c5434a83cb158a2b2a5a9c6910c552c2622e8ed8957b0ce45938b530f9e1f5c3e181d716ce2d7c5b5874906de1e9c58486910d2a0f2c1b98b5b157a085c16683251b9a100a4e8c52b002e008c23789cd22f6276c4e887d70f8627944f887490f4e1a444f1845d22f23b62309c3230a56005c007835d01220d5c4ba8305003e041c2b5861312d122c64588b9792aa224a5c8c32b064e02640dc85d10381184e011852b002e11bc19483270672044c3098b4b165601d455f8ac3027e213c411889b064a0f441e583cf17122c3452285a916f71d543d44ac386560c9c04c81c3039606e45224abf842e08545bd8abf0c5646d434d8b7f0f822e22309c0e3236e263219ac82311360c92191c975003e005c0078b910e720d741a883230aae152c2b0810716de2ba44ec8b4f01224632191cb910e72184c190835106ba0d5c19a832712ea0c8c2ad854f16de2ba459789d9171a1c3c07191c30f9e1f5c3e181d706e62e745cb8ba106121d2444987a710361a5445891ba86472e4439c861306460c841a8835d06ae0cd41938975002e003c04891b90a8a2ba459789d9171a2d3c8e187cf0fae1f0c0eb807506e62e745cb8ba10e921e9c34a8ac3059a100c11d91c1916621de4a28876a3731ce41a8835d003e003c08391b915d62dcc4ed918d16a546e639c835d0ad60d441ab832b064e02648dc91c115ba271c3e181111602460451e51c1801e007c39c835106ba041c1ab91c1165627348c68b26a383003c00f873906a20d74083832306420cac19380990f86471408891c1148a46045c451c58f861f5c1ae8335064e47144f289f10e920dbc3d387a9139619e434a85350b62270c37c89bb06e60b342f181cf0806186445791c992be242a8e0c11101c647048db8b6aa3831d243d485b1236e290a8dcc01f001e041c04c917b022246fc5c280e323722d0c52d87c3038216c45f751b98f9e46e25c2cb850f9e2caa8dfcafd0f9e2b725c8c975002e003c38b8b9115d2)) (q (ReplayFast.packedGroup 6 0x1c643c08a6514e229f453c8a6701c608642f2813b22e218623c0c71d151a1e040fb83bb15df47644bc4a8d8e321c743348a8c958b2b2c25984b10952008c010801f002e003c3bd866508b217d437c850f0a9202444c689751322267403a8ac49597008c00b800f0aaa1504048846f131a26544ba8969134201d458449cb8e922bd44e586fb0dfe1c0c3bf877b0cca293c57783b90742287c0b18b1293b302647ac81a51f4d272e58a8af50e921c9c4e583c907de2f7c3d285870b4a27644de8a6d14ca28d41a491bf0396473c431889b03520a8419249d98e921c9c4e58bdf0f4a16941f783c915ea0d1c397893f1046226c56589bb1386276410a811706492b2e3a487a50b4a2bd48df8aca97bf0cbc3a480170f461a442f084ed0d8a11c43bd86f10e3614fc2b74acb868e0fbc1e4872f127e208c44d8325042a25f24e5cb1515ea1d2456c87a70f5219e434886950b0e16944e58349237e2b2c04b8a6d14d6299451a8a7d0796072c10c83251136208c427813b01ae058c0c7896c962b2bd43a48bdf12ea45a42d291f307ca2b642c387a70d22272c8df83490cf22b2e5878acb23f62c52587c2170e5e24fc411889b11da242c19286190dd214bc58783d5149147ee10a83d323b946f64af893e97bf1bec37f87030efe1dec1d6866515dd272e4de89bb1386272c4ec8347042a0f4c08b83251136228c411881f127e23d439786e50a5d29d653a91bc97ab2f543e487c516792f565ef87d316852b5604c8213042e08545ea8ad50d220fbc16151d1868e47428dec323150726b43e4898890f324c443c4a7594ea25e41918a83237a47cc4be51f9886a0ca415c51f581c245ea8dec3e515b245ce126898495eb02642d481ba95b31d541b74a7592d229d41d483af06e228dc191834915b22bd43818afd01be0c24449881b128226948de897495fb28b43e28a2495eb2bf43e28af495b3003c00f83a9075e04041cd83e523e60bd44ba9173086a2e448f38ad9147a058c50251e786921c0c8e18a01141227d410a83d302224776192889b239f208c49f872ea387037c8bd5173801e007c08083e5002e10742e881ed0f56022c8f8833312da26044b8812d01be3a7c2a4917294eb29d419151bf822604445244a7594ea2a0a8dec3470f8a2bf458fc7030e5d2a0e4d687c5134929d604b82f5051128de4cc8a7506461f443e387bb163e2a0c51b91e123ea2acc1d891ce95072a0c5308a7f07622a463348784946f0c8c3e389ad163e0c8c3e88a750e9228dc55483b10f0a1dfc335871d177e081c57a4a37963e1d241918727146e15b438d8b570efe1dec1d88a90946f2c7c3a48a7506462dcc51b83e506962e5251bca370f0a45f63348a918cca2a3251bd1bd073e0ec44fe8a9102c628da58fc3230faa1eec3e88a750e4e469c54a8b3d14da2d1c33483470e921e043bd83bb237e1c6c2b691c316e607ea53ac323163e475c53a8b11968e1f545dc4a7586462c7c8d3874922fa29d44ed8b330fa62eb4169834704062bac38e877f0ef60dc41d083b90cca2c4450d8ba50796074437f91dca3a722cc8dcc945128545f619191a704ae1f443ea8b3d14da45f41018adca2fb1d2438e877b0cca45f258fc32323a646ec8f391b923ee0e6458f51f7a3ea2ee43d88bb4a3eb1f1c3dd8bee963f47b44cc87c7163e47cc1268ad4a3e7026417791d4a3e3008400b86910d2a08b28f6d1ed175a1f1c5ef51ed8f8a1f445da51d38646479c1d6839f23a647c48f6820315b147c68f887bb04062baa8f8c203160147be50d87bb146147b61f287490f4e2ade1018aeb0fa22adc57a51d38646479c1cf8a750fa21eec54383e50e92474a8f3c25713321f443e387bb23ce47b45418a870f0a1d24332877f14f21c741048a66a3db095c4cc87d10f8e1eec8f391eb135a095c3c287490cca1dfc38e8a8ca3d72fbc3c28665040a2f2a8f4c01f001e1d243bf871b0e3a041a8f3c4b309522f8c5ef87850e9219c48f2c7190efd478e5d687b9177147863e887bb17c60bd455951bd87660eec8de51df839a29028eec403116620744a1872ea3b7460c4a451d9840626028ebc7bb0f7a2cca8e3c33d0e06471a8eac6950579474e5358a7f150e1e9c34a824d14c9474611d872f10f224c44a351cf812e2f8c8e58ab2a39b0d2c18a51cb8cd20a3a8e3c3091126206c8e2c9410e5d470e1b8809915ba2a545a389cd141a1c0c1d280df03a62c14184889302c6206c520885107e206e4086813aa37f0eb41db91bd952a1f5454e4ab78d2a093455b51bb94ea1f1c54151b9840646c657587c715f946a65cb8940a34f469c5da87c91665469e3e387d516852ac654e87c71561465e08e83f1037106fe1f181b8837706ec19781bea3271c6433286090de61dea5b9c3f116e52f9e5148af923260e441bd8be6a32728a457c801f001e27a408080df1f5d463638e877ea3171d243bf518591ee100c8c0c821116945ee04b918aa2f3025c78781771f493a960078017011d2f667a3817320092f3e20191b1027d214e4a28852978f0f7c1b34ba98e460eb43bf4b73813204a48c04b5786961c8c5794323864626a2579c3ad0625184e0458496864725d40118017001e0c8c295861311222d5c2ad855f0e2a155c2378ae1138e024439c8aeb00ea0ca41ab8b0915ba2bcc3eb87c30c562bd43488b0096af) (ReplayFast.packedGroup 6 0x27e45098a17068e1c04397893f104623b408685870ba243dc546811713e9043644d8a370742156415f8a130a9a285c27d83230e0227e41a38563141e1cbc4a0881b11ce146c49f882311da250c0868151156629c45168afd13ca11743d88a2314621a443c0c3e50f5504362a68a170ab2284c086878091370c8c15f89f9068e0e842ac8a130e02158c507872f127e208c476854d142e05741aa8ab313c904360868149023a43dc4fa819d13b11e062b18a0f0a9a005c011846f0f02226a4a1c3a10ac63a9244dc1611d3e07ac4fa478180e211ec23f81610bb63eea15fc3a10a9a158c2ac8323057e17440f581f515061e044ba8971132a26244c8898d068e045c27d87bd0e0226cc3978b15127e1a4441189a111da117429847819286262215fca37074215342b185590646007c007889b159645ec0aa81090e3a1e0415f85e116262c3a58ac7490f492c4e38e8a35161226cc2cc900c961f2cbc3de8ba116131d243d291110ef50afe011801708de161c2e68995057e25d251ac1c713110afe00784a90046114c4c682bf13211e061d083230ab2158c2a6917b02aa003c254802308a61e042e68a3512e216a45368b09165e1ef45d04a6d97121ef45954a35946a29b42d487bd150d2c262c38017004611bc4b885a9057e2dac3de8b26857f0d1c27d8701012e1cbc49f89411046206c47688e70a5a146c23d8479057e05cc75b4781813206ec51a8a45148629245208781068e1c043de872f14ba24fc3a488230f521e9448583ef0cf21a4451d8a53042a4622579c95512812b2e51b8acb22f52b5604b89d9033a05cc7824acb9596226a535ca6b02c628d2565c01f001e0e842ac810906aa275638e8af2913728dc1d0855913220c8c1d08975068e153438089d511361f245848b2e91372f543808347173a2d0c3de872f161e24fc57a8ad51046296c44d8117079e0c924eac323074225d42a68acb13aa2c3e380834717422c2627d872f0a322504570c95511cd2b2e1f28ad915ea25c4562c163130928de1d08a3712d92ace27d8a7108ba288c54689f5022e43dc2c3859914621d243d291690d2228343e98a24951b02640dd811d0b5206e451883e30f7a2832538c0990a6214b408b8587037627d251bc9b70ab2003c25480230ac6114c2a6801708de025c0ad8a3702ee3cac799847b131928de04b81771d35279651687c9141926de06b817122f10e861d089b71365278e8ed813c93bf080c55949b7864626dc4eac7b1135926de4b48a3713c62954191834913be29f44db81c303da2604381896d12e2270e06f811113ca04ea4dbca3713c629544b689df14fa26dc8e189c2936f278c4ef8a7d13aa28dc52a85110aaa26dc03a8ae12386283a4efca3713c6295400f800f13be040252ac1f314e1277e4f18a37003e003c52a81f313bd29564f1801f001e29c44efcb5702052756191834913c628dc00f800f14aa2a3453889d501ae0404081813d075a0d2c2a0843107c646fa4eaca3713c60c8c1a48a55151a29c404c8a7d13aa04f4086811122f606fc4fa49d5946e278c191834914aa2a345388099158a2e441f181b9086204341d889d5027e05c44ef8a04958b0d244b680df147a04440e2813e951b070c0f981ed028204fc06b811114fa27d406f8a3c94ab0c8c1a48855103e252452a8a798e021cba52ac9e314aa29e4538801f002e003c0818a1314fa2b9406f808b1d4d29f61d6834b0e3a0c5253cca37002e003c2aa80911dc929c604b91aa936f278c04b801f001e29c44ea8b57032626da52aca3713c60e8452a832294eb1ee44d94a5590aa207c4a4884f104623b41a48a550e5e07b40f9801f001e1b9437d870314ea040c57283ad239929d62a08b57237e28f457485990a5d29565c489e516ae1c0c58049e590aa207c4a4872e93c726241d08323137b1ef44d9481d812e007c0078103020e0ee40c94403812e063c3de89f1146207448bc43a1864628dc53a8403012e20742e88943074226f453683e513aa47a42188193069627e48e18a6693ab26f400f800f07660eb44dbc9f914ce04048e143a1864628dc53a8403103a17442d485870b4a250c4db8781139a272c1d091e89397025c0c78a0d038a45e21d0c9cb15ba0ee41d08a0d02c62c124e5c01f001e0c14101810107762a524dbc749003e003c4db91bf139526de3a483e5012e278c8f4843103261dfc1a589b70e36271c8bd80e513a9278e1d683b1138e080c4df49cb93961c6c5d4877f07660ec408089812386277e10189fc93971d241f287a70cf22b641a3801f001e277c1d983ad0206270c4e5870323861a6c5878a2293bf0f943a4809723d210c40c9877f06961bec397893f104623b44e191c3142643dc50b49cb812e063c1d691e713872b948fa8a0492871f4c4d2481d8e9245a43d483c907d60fc41f78781128620744e687d313c9250e53687d314fd20760888349103a1c643bd866b12861f4c58b8acf049a2aa24a1cb051576093454a481d92861f4c55d881d166d250e5678bbf103b085437f91dc8f0329043e98a5488071d244e581c30ba245a43d487a507920fc41f786790d222b2c2018ac50f021c7438c8a3516ce28f2201c9bd139a270c4ea89e3068e085416687010e5e24fc4a18823103a242c45990e10806277c1b886650f091e06565867903860d240888ac50e3a))) (q (q (ReplayFast.packedGroup 6 0x92c2a085550e3604344e380990b9a2a0c3348aad15d643cc4bc917312f92ab608689c70496150454e84b10b762e445568ad385ee26f64c489bd13512ab64d489b30f7a2c444c44a83804612cc00b846f0ef61bcc3a48a82952b2a543de8aac95071b7c36b82ed0d4a29661108628945319943bd86df0dae1d2417689f10d49271e4d2824b021a12cc25480990046005c19189c70aae1c6c2aa854108de29645144a1f87c2287a53ac101128529663a483e50efe1dec50f8e97076219c434f89f1844237324e3c10d06460d4c1258a55003e003c4e3874907ca45a42e8843113ab0eb408489cb928625b24e3c10d06460d4c1258a9d13aa007c0078a55021227c42598099128617440fa81ed13962e0c5f38a590822271c50f86a0939707d452a87b9139528a653a89a893e328a43dc8a3093d316ec2f049cb97121c04518801f001e040c4f88a7d06920384580872f1282206c449830906e20dec8b68b22938f271c56a85db13d206944e549e99faa1abc7e149c781c203944e349cb81323d6a191c323049604342548023003e003c54e8b3f0f722d1c3a480f51482272c37786fb0e361c7438c8b2b15ba116459b833d0e5e24fc41188ed13d21ea4541832d0c52116c5658b2f0a92153459389cd020e11240718fb69597045c27d853093d3161c2d28a23165d272e07a8a4121e62c143a48a9d167e272c19389e90f51272e8798b050e922a7459f84b30952272c4f487a915060cb45ab49e9812e17443bf837102c628340c783b901ae471c56e49d9a3520c224e5c5550ac627344ec85d1103a272a4ecc5550046007c25885490a1e1d2425984a90f522b2c5414323849604342588023003e1f4c191874921e62a7458d83cb13b215542b18549170627a45cd850f0682044c27d89df0f522a0c19683f107de296456981cb15fa0b44377871d0c522be422d8373230a14c24efc0970ba220744ef4afd8e9212cc25487a915060c9c565c32d0df217ac3a48b670ef5276654e8749096612a457e822113b217443d4832707e229645658b578ef62d5c5b3c6712322090a5abc023002e17ac6e686f90a6e11ba565cb6309520264011800f0e361c645c18453178611247be81a52109276657e90f316361d24011801f002e003c57a8a591596457c2378b150a82153429b861f170627a437c81cb0e3a2be408380e313b12b2e3148dcd0dde2b2c25984a9012e064c3bd83bb0ce12bf654185d10b4a16a400b847101322d8c5e98b9b14b211747fd819b1f09277e4a189de95071d242598a82944b16943d4832f0a7d277e0c78a2886471f043e9810d153a2faa125c10d04960c8c54e89de943f087417582b88647092c191810c937f005c00783a182b60232191c353134a46bc1d089a884970c8c51283ad07660ec408682f706a62d5c332824304960cb410e843515fa056c50f8981133a026410489bf1512037c7ae82971f55287e50289fd0412287a5abca25021a0bdc36f8245167b12a458bc49509e12c4e29c85b4961f15442784a25944a2c3c0864b1187c610d2587ca9d13512bf600f800f15df05440804aeb87de1a5410e82c295af1bd43bf4acb82c628a2191c10d06462ade1a68ab18e3a0c4a191c10d06462a761ad91ae95071ea458a8a2d87de1a7a191c9a9021a2a0c4ef8353145a0f9421782f10645277e4ef8bad17b61f5459e49dfa31e2a743e88b3286472a0c8b6810d064626a438c918b14590c8e19189df0fa21f545588b3d06a610bc1f28a2c93bf277c57c4ab186462a743e88b17167a2aa4175824d159d0c8e1918aea953b1f4c3ea8bac951b0cb4193824895072a0c0868a87135228965128998950f0d4c1f282f7085d2a0e08689f906a62a0a4fcc9f922b52a0e17b842f146f0cb41214a2da3c61f443dd8be293bf2f0c1048aac92eb0d6c39c43a18fa22662191cba504122a7215fc37b01ca3eba086c323021a2894516410d864628b43dd87d112ea226c08683a106aa0afc53f8be307ca1d2456c87a708622c5c1d883ad156e2aa215fc323145a1eec4ba889b0eba04341d082bf150e277c1d6843323d647824efc7bb150e28dc58083b113bd29c638090f70e5e29ae8de88ec857f0d548d683e50e922dcc3d38435057e299e363877a946f45b43dd8355086610c41f283e1164647841268ad692eb25d4516c10d133125d61918975144b1f544c44a23822e43da4fcd1d7162125d61d08151113629f40f781e912ea0e7c1d8896d15de29aa4bac3a103d207bc0ae889b021a0c8c4ba8a1b23de1f441f28749144a0afc3bf4975978e0e840f4889b02a229f408683230f0a29ac8be89990fa2269244dc10d07420c8c8d391f706aa0f9444d897513f20ccc086832323da47dc1d091a707ca28b40f491f30962008400b8a22945b0e84191810d113625d44fc91a723da47dc1f291f306aa12c404c8021002e06e41998a23845a47c43d587a70b6a1bcc29c862493f305240a2894293cb12a4011800f0a8e1544229497594361f1c5164943936e45ea44dc323021a469c1d091bb012e07bc0c983ab075e46c41018ab0857f12c437687a9172a16d2086c3a10646025c08681f1031e07c42ac80d701ee0afc380870315c9226604b8898857f0afc4c080970e5e250440d889991260c241b881929043208444c42bf868e0cf4533410d874215342ac8323057e) (ReplayFast.packedGroup 6 0x25a42a985b2821b28144c48a3b13fa28a450b81c30962043421a83e50b762914527843312da15048cf4a4f838a25a2522ca17096228ec4fe8a290386043421a83e5148715342dd4a3d93521ec44d9410d945241341a9810c9477285c4b84a3581320f848fc4a29940a28a44c44a0d812e2832514c7fd0fd61ebc50b81c3012e25c44d989a9033a0f7439e86fd0f1e25744af89511452064c5e38ac512d928a61b88764942f070c04c81bb0b9e070c50289bf1311284e04c832b064e06e24dfc099137d28160e18a13209a1edc5028af5136528165028970942728140e1809912e2173c0dd4a0d82e63c62504c95f12b928161f981c3012e06641e78a050f5e239c1248193031e0dc406b80f701f226044c883370e1e0c244588404940b41343e481992336239a500c97113fb02640ce819b1ee127d68d38b3e93db15ec0d2816893bf07cc21949d58e7227e24e5c0cb02d1271e4ca809e938720fc45dc94f117526fe1f18435065606e24dec0cb013a26ee0b489b7a20e20c24d0c09d0896265641d88ad1181250e1f682b9066206e2485c8c7127a210245ac09923a9046e45a88b712b500860e180230042003c00b809911da06ec2d883f10372046c4cc81d712d123b64b881cf1331239e4b881cb12d122660078017112b0554046489381c63f6a411c9451129207607183088a5b073c4dd44038396075c525424b976a075c4f641eb83d62634086824b138e07c420185d103862a742b185490a5a26f4162874901ea2c543d486c707921e141b88e8b00e225a44c48341237e2f3a296c24b021a07c42e8852d0e921ea440dc327146d14b60f8824b138e0434201881a89f30fb415c44038bb61744259835305ee1b7436f8243065a0874110842f0d4a1dc48b441f183d6271c12581f109da26320f8c1eb09f204344e3824b080612c452a835305ee10d41f283e30bc207c42dd8549141d100e08681eb09f22a74125852d0b0e100c40e8b2716c62d2c3de834316d616945a7881f822e29c240ec0970ac620740c789ca8807025c40f8563103a063c201481f964e2d8c52187bd01ea2daa201c81d13be250c50689f501ea100a296c5e1049509264b68a3512e107ae0868a9d03d626a20f8c01f001e10cc4a183ad021107ae08689c709f2003c125801f03d60d241a1833d03e2262452a82f708660eb40848943140907c64c481f512d107ae27c89c70496043400f800f03d615340f8824914aa0d4c17b810314fa14b40e181ed132226044b8896d0e02270a296c4350866250c1f083df076214b2124c24b03d6153427c810d138e2a7404b8249103a250c0c78a0d08061d242d287a917be2c52124c24b03d6271c086824910372a744de42498ba211dc00b87490f522c54193832d065e1a44238853f0de2299c4df824883e3092c0f5854d12d107ae23b84f9021a271c54e824b003e003c2b781eb038607c440d89bd05ee2754219481b88ee005c011846f003e12c4287800f0f0e1d245148a79127e206c411810911da250c5098ab3142d206e259802300421c7456141f1821a092c4e384f9153a11dc2b781eb0386026404b8a550326063c1dd83a7028a07c447380f5037229b41f6881b0f7a2a54582824d1575206e3808097031e035c0c983b914f2224c58041f18386025c0c780d703260ee44ca81f10f7a29e44c8898112821c0440d889883e3045c04b818f01ae064c1dc8b2b15ba1c0444c881b11de250487b859914f107ae23b84f9021a271c54e856f0496025c0f58a5503e2064c0c783710772035c0aa890b11ce207c5978b6f15d21ef43808309235229e2485c0f51379239e04b818f01ae064c1dc8a41148a28f43de870114f2224e5798898903f11dc00b802308de003c25484530962066408b88e7103e16ec3c38a79128229c440d8ae511261c0c18448e78132239c485847b034a3d8a485c099034a3d82473c0991d41207e7f98ff908f63aea0f5c10d09f2271c54e84770ade0d64125801f001e07ac17b81f5086a10cc1f083df075a0ec408489430a5b2804504824d13f907ae23b8017004611bc27c810d153a15bc00784a908a6092c4738b2f16561c044858b3b0e5e11744a4881f11ea13ec04c8acb0a5a29042c381eb0375242e1108dcd16be2cda473c47709f204344e38a9d0ade092c3de8a79127e2504411881b1216239c4d08a3b17122e845188a5d0e0213ec0f589b70a3128ee23b8017004611bc00f84b10a1e02643a48aeb01ea28a451d89f514922a0c529877b08ba086438c861b0bca293a53cca790e921cbc37d86ff0e021dec3328b7694f329e45c449a1801e12a4011847708a626845c4919316be2f2a4d0c8ed08ee005c011846f145226444ca89a108ba2b2a541c749001e12a4011847708a612cc010801f0cca19a42fa8a83162a17444a186f90e3a0422541c6790d8e1b1453a8a83154a2a8454485e504321862541c2c912f929d681c902f08f24092514c69122ad13e608689c7153a092c2598023002e1c6c2ac85550a8211bc53a81c30bb628a4254800f004611544d4898d132a25a44ce834902261bfc397893f1292208c40f88ed10aa04fc09d80d70a5213e4298847d08f641e2533c74914ce2c5253ac24b0aaa156438d810d138e2a7454185e116122b4c2f08b09153a007c00789a913661ef44c48a5508660eb453a896c9507)) (q (ReplayFast.packedGroup 6 0x402a595c15b03f92c9e0ae81fc921f25144874b2382f63cf258dc5030df12c3e39b8804926b24d43754b09823a0fb40dc4a6782ea2b72415c9251055246648c894f11b901fe4038a670d4101f603f800100f9212e49e884a960b2174580c0cb02d92bf68dc890295f3253445c48f1928a23c257ac21d057507660ec885990b225344324a358f3228d2579c05d0082023a434c8ad10d12ba625a86458c8e191437c49f5836227d2572c09901892b761fc81dc95ab15144024ad3887e01142498454958b2b0c84b84d121252b0e26384c5214927d62eb89f495770d9c7024ab38f321a82556c7110f052a963a783689543111437c48a9929e22a254ac35508592a0e4d681fc94f3450c48b49cb8932272a536c14d0119299e14a83f305bd296e02e915494ab174c27a483b915a20ea522c12f00f129064928866947b21ec4a68888947708bc0454a358b9e16da50dc097143528c604c8a1b80ba0302509c02d013d283644788e0940b126c4d449bd82ee26f2500c02d00f527f60b98981019626ea42fc92510bd27e636586a093eb1e642db49db808a02424eac76f0eea1be24e6c063090e11c24dfc7370ae126a64d4809e9367149408149ad883210a419949a9a20219524d0c80b0d2a20124c8c7370ad9223e47f888e931300e44d04981806a05f404e497d835606bc1994969842e43824aed1010ca5247e47f891e928712fc057468f8d1e12d2476c3eb16f5236639e87b30d061e3245ac0f711330d3c18a48558d9213d241ec83d129a2092414c9f5234e45d45d8472d86560c9c0e0440391b21282144c8bb11b9092601c81f1813e137c086c83b115a238a010c3e906cd007e1f2842e801f043401081f303ea07b40f8897112da025c007801f1e3205dc0b182891f5100864d68021209a043404b800f003e266412487b50f960d5c4d989a521e60f9445a8985085e25f4396896d1e3205dc12684031f5225e40f483a902011cb61d7824d12f10a264c283990201092e49e8828849326a43e38998804304342118bc7012e26b44c2824903ca00841c0828912f100864b8842303e212c404c8f69004206944d490170fca16da124c9ad12da0e0c80a40218dfa108c5e389850f5e008404b816312da07bc4b4811106921cb44a4890710aa04ec06b819483e32f1c4c281f303da25b40b18970821b12cc04c81f10492092c3ff810d057a0f843c9c2b904521a72086c02101323d7c25986a10219092e82689bf086628d4125843507be100e4b8897d130a058c126896d075e25e2125c1f104920d5c51e89ac849343cc57a824912e107c601080991ebe07c40d28fe5148a43cc124c021012e3c244c2836302c63f7c4b683af04c625e20f8c02101323d7c4b881bb137e09245228799021b25f41538fea804300844d68a05021a070c1d9843303e204340e187e1148a28020f8c021135a07c408681c30fee26fc4b841f1940a27f4086802103e2070c52289ad07661f8421941f1821a008452a89ac821b00840e184b1013204340f881bb080616cc3c98b43176a092c5f787c313aa41323c9c1f10386026425881bb021a100c2d9812903720fa41e4832d0492161c25981eb209a14e44c488990cf21a8435287ed1b9a26744d9898513521bfc3a1879306861cb4473d1bd12b922660e181f1049222644be48b1907e226e4a78918913302644e641eb8f5e07aa201c1c3013207c40dd8021135a173c0f5904c849302644a141f1821a00840e18249209a100c44c81f1168522668268021096222644fe85bb0a9a239a44cc1c303e2296a201c249209a043425885b713fa292c52087c314b9092608684b1049216dc50042499312239c3d780210386025c4b88249135a0f3c0c78193074e1fbc06b80f901ee0dc44c289a9132226041a1870121c60c8e45883088497092c5a1410d821a008447689a5135a1f7c191904c821b00840e18099021a1f743f38b43176a073c125919714b50436826802103d626b2010c10d1132226c59980211132043444d8b330386100c3ae84b101322ee44fc87b70376276c82649f9913204342588a4b0b6e27f244cc403038622644fc8355086a0f9451d49f98386100c44c904d0f9e1ed44fc810d0eba12c452089f5232a27f24fcc099023a26fc0dc83f1168d2266201810d0eba070c2588099113206ec08e81b90f3a0f8c4edc5b313ab154c402489992e2100c44c810d096227f42da84a9161d27367b9852d854e412a201c10d0386025c007801f1136100c509852d139a41344ea89f90e2a1c5c0838a0d031e286c3da8a30939b1d74258852d021a226c20181c3013206ec2d98899095220142a784f08a5b043444d88ec880714b4599840313b514b6533852d1399299e0eb91de94a715c42b587e3149f1c544ba48ed8042262244dc1c3021a2264476875d140229143f48a29209a0d4c44d4a45896202642db85b30a7606fa51dc10d038612c482689bf0b6e27f452587b514b928a61f287e9086923b625484f4913304340e18099133223b4502889912d207344b88a1307c610b40dc83af073a0cc44bc898505722796126897c9133280450288ed021a025c0e18a170aa227944c6818f113240d4810847f1d81285e25891a307ca16ca500c1c3013206ec5004a05941a25b2476c10d0132070c4cc875d096226243e7802111da075c82688050376) (q (ReplayFast.packedGroup 6 0x48de2bd8168a3b305f48ec9214a46b18e4128523380ca019c199457f8afa15fc28c88d591d22352477c4fb0a5e146457088eea46312f48a4522f897a1494229485990b2076a916c153176121d619a8875047505160ab8145066548ae220913ca4534884913c1db244b2904421522380da0cca910c4d32441272e0cd89cb016948860d180b4a43f14d4287521d80b6133c0cd8173243702d4886809ca433013c03c5217932a027290ac13500f1443e14b910ea42701040545211902e2052907c4c1050a02b2906c26f013d24c60d28930a41747fc5f3520986a6090a903c4d3034a02e2902c1b11461480e061897d1461480604f8995932a11328ffc83f1066027a8fec64323f7190437c51f98202040c3918312a3ef1c8418c51f5819605dc4f651f388c60a5430a869ea3e3098c702c6391c0947be12e8a12a3db17dc22651eb919e23ea8f4c43f097a12d28f3cdcd0d3d26ce02589b2a3af3a8441e8076a3ab134c8ea4ba984de08dc8eb8ba88217118c4858be6820b042c0088104a3c709bc11b91e194262dcc50051df82ba07fa8eec3e7154947665b9809ca25709bc89591d796e6284a8add15b142547560d280b4a39f20c4885918ea38710fc22a8453096a181430385050b061be28dfc35b0485444e0229112a37b124c04651bb80ba078c0d781ab127a022a8d8c7730df146b601b80a3222a449a8d4c04502b6444a8d3d18f107e20cc05051a3901a466a8cfc28522b9466e41880a2a32b44242285193901620243a487ac87d70fac3aa87aca2f71134353917aa31f0a5c5f3518b89aa0a9c4a95189a22a09428c3c0c100ca0cca8c2c52508b145f631f86c70ce13a8626a8ea08943217c250517b8bee19c28bcc43900aa11ec40c88c1089545d60ad808aa2e7190c32091098a3e148c37c415982b244228b8c8c1107602728adc03908f62ea48a5c2050899452602285251f75448638d877e8a0f141c06a5113890e018c04650e3902e0942852c485110d424e3cc85b291a3180406584390c6a128420188d110be21cc45e8169041e039422741278246049c0145017a21602d280ac0e300ed3fe605d8feba20609427f2c01901193f7e2298fd58e3e182a7ddc49308a53e9e2a3846e9ed314e42364f638c6a0a5c1284f5f8c6a20642014bd397a611327acc15b01253c1600680c09d4f3a9c1284eb79762022a426c84d12413a9e44284029d4b12fc02480a89d43013c8984e9f92122432702c2a704a1119629584649bdb01a414a80c69bd710ac36583009bcb012c22c46eba3021baa5f7c14712792fae4938688978701140318487011d2efe20a8bc2964f00b404e4ac585664552561c57b126126ee02780b492cf09dc509495f85662b924aac92f113d254e02780b68237046c3b2494f80d2031a4a6c29f17cd25160d289ed000a02d249ec23d127708fc199493980d2030249bc425164d24d602e9148902700e44094931806a26ea04ac4c30129249621c8bbe920f05dc8c3444b8872112a227c439089d113621c844c88cb10ec232445f8876117a231c43b08c5118621d8460916f0f2c87148ad958a130c5614857916e215a407c945101d20664568818910b22b44424873915a21ca426c8ad1099211e4568846919f253c467400b929e002a436c94f10d923d648388f491d3241c47448cd92622332484c955126923fe4aa895290c7257c43145e991fe17a2455c8ff115523e64928966902324f440848c7927a231a450c94d114120364a6880c91af253447c46eb92761baa46ac9390dd5234e49b86ea8bd324242f444a191aa1282468c8d30941233e46884a09147235c25048a1919e1282192c8a30649227e4508324901f227c192400b901e002a40cc8190015205640a800a90232044005480d901a002a5f3c4cf22252f8e0228454967b176c59e4943812e250a46cc3db11b12a1e3f48a8688eb110423a446d888211b2063c099018d143e221850e815b025c05640af812e02ba053c097014d114e21f845288e71104239446f888211ba2fac4450be9114621f845088b310fc22c4457887e115a22ac43f08a9030604c80c08157025c05540a9812e02a25efc7ed1539221e21f888691fb249447e49bb82ee032c4dd80a297b7018c0a6804317ab12340464bd39176209a05fc14d169608fc11e897d017e07da5e7c2ab0665249e47f892697971e2434540bf92fa026420a82eb0666019405f4bc3884a2ec25dfc03904fa18044094bb5904e20fc03c80b5025e06640fc4bb180be01841994bad9236194a417c8ad105d025623e84e08127024c006809497530154500489d864a1bac890889c8187026403382b501852e9638c8782973b0d340804ac5958a132c26690b8973721940ee4b958326302a556c81710c1229619288b71149219e4038aad1011216e4a7885a905720ac4334b9192c62e268dc8728970710fc25b845296f73c8c5bbc1731fdd2dce4138833929e20ca5b7c5cd09dd2dae200906896cf05e47ad4b63966a2d243dd8b4096bf05ec7a24b578ea61ea259fc4b7091e13c2171d14b05c52be66f58de50f7637b243dcaf910f527d64fa84a5167d2d3e083819496970174021808a968f1e6c15b86a086d70fa41b54b4382ea05ec7874b3f8ba6215259dc6f30c8e18a43524b37897613d2599cc9b19261eec64b40c5818a1a542db4b2f8ebe) (ReplayFast.packedGroup 6 0x4cce461910b00b64c5405a852b26652806027820514014ec624484f0a75f015423153ad84ee027a502c27714094eae06081fd00ca019c4d653a98bb213da9d3c6ef0a514e9688d881ca74712dc2418452a74312ec24584f0a73f12e42e986cf09dd4e760d88938a2bf1104242915e936f26dc04e539b80d24e66220915ea5b71ddc33742a98552095228ec33b25b50506383851c8273050418e8138a72f12ec909522380d6488a9cac4bf08a54e4e4a28830a72342ec9c7c479214d4e3623f804f099220c441a910b049602dc05a807b26ce04441ec821527170d1488c538982f6251222cc04908b14aee95d8078a70f05542b9538580aa11ec03c405380a60cd228cc4fb0a314e0e35d84e4a703110425a537f8bca22729bec17310914dee956807c9a9b01a42374d4b88fe3bc26a4cd491a9611246a6537986aa10c29bbc47f09bd4dd626386b309c14dce0228458a6e3133c98a536f8992137a9b6c1a513754d860c1809c9953305460b84491839327664e8ca9089232c2792c7010e553c4e2d48e1987e21eaa703cf7d0c023e72700c04f257201ea6ffcdff26c23c926ffcdfb04d609a47894dfba0363c7a6fccdf91c321c246fd4df98e1e1c1c6ff4df784c237dc7088dff06e6381a6fbcdf71c020df46fc4df786ee0e246fb536b8b2223ba9b4c03317a64d9a9abc0fd26ad4d9e23f803300f14d9601c809ea6c7132405b536184ee406a4a2d1072216134c4a2535f8d864b4a9aec86f10b9485e01c9216a6b7049401453598c3e11d29abc723062d406e137827920353c96138826d1e494d560918028a6a718047a840b3809e02ca9a8c73d25ce1d949a7c8ff12c147061e682cd042a470287bc58f21ed4d3626480b8a69713242705349895e1294361866ca68f1c0c9315345a37224b29a1c039138e112a9a0c4c309c14cfe027807a902710e440949c393862f9a4f6d10513d94cf6008800d02594cee418809e88cf14fc2338572a6731b2427753378c62131c45053358d72138a80bc04f202e20c24fcc79913f14cce0cc85b4a6630104046527b8af649ea92dc57b033a496c4185329a6522372997c54508dd4cb602d8462a65719dc611532990664b2a993c3ed05754c9625d80a8a647097c14b82df111621f4936525182e24942990c17304ee028298fc4bb09e54c76046808f043a449298dc08d011e08748e153198082496298bc359048d4c5602d8460a62701142439266a623134431c8bcaa61f177421181fea61b06cc0fe414f829e10940ff530b821a138a984c8db09bd4c1e1858100a60b20e4422809f000202d2981c63504a94c0602a846093970a24225484980720272074c13502e2032c07488492216441c4e551c1867e470292cc4c124b119de37f87288cdf19bc2538676a5ff1a4c97ec2290c4d4bee03a91d08b4b1d242d29168a5f3087412152f78052088c19951c184764704205474d8e961d3425a52f58c1e182c917c04b090a48ba979c3db0f194bc615b92ef835e2b92129c29904a54bb623c84dea5d707cc1d58430a5d301a48aa52e78e7a1e3240ec70706820e2440e52e580c611bc2a6808ca5c71f741f786951d2d476e380813b23b61caa970c7b7080f0f4420352df879e101a347c68f0f4d4b7625b8be2916b0ee445a52db81c604ea96cc3cf25af1f241a1872b23a6101a96ac49b11be1382969c63f0ce54b463a487a8a59f12e42775293834a15ec94980b4a59b00dc965c27d013d4b26363869ea4c349844ab51fb8a1e47ea963c50f23f94b1674f8968931301548ec80330872209c46288dd00f2118426f81330b82074c04e8989106a23bc45e870b08994b0e0d881fca58312bc33852bf80ca458290ac02f24294af62959092a5774ab426f414982ba052419952b9a02e20928fdc6770ce21d2c8fd51a384c6468a95bc1b101814ad6886918aa567405c46d52b1908e238a957c0cb001521ce4398920a55b20bc47152ab8f3216e2954c26321f94a9e02a91d9805a4762952c0cb10194a8e46388dea3cf18fc36382b30186479c33852a1a202027a94fc10d013d257e0d8895ea53b0b7405c8889a216222294dc4d3034602e2574c44115d121ee01f887b22814a668859278a52f006404852958c7e1a82949c84708054a4601984cf08f626ec4e1844ca51f1c841894beb97d6228a89bd137089905b6250816ca51b17dc443528b82aa2d2a944c6351d4d44de89b820c85530f4c1545287845e0bf2942cbcf036b06d406052838bd61be2940c5830b02495293fc8a5129549f601f8601089d49ee31a88a0a4f3016c26780b4a4ef14f423752758c6a233a926c525249949ce50d83ed14b549c60db8a1aa4df0a7c05c526d8c6a097c128526b8c6a0942934c48d24cf018c238893508dd49960318441091a457a898c4d52261498e19e872aa4c321dc11d525f86620aea92ec0cb2471496e46b859aa4b30a140555257854e3fe292ac6050c0e1be2929c689124e21124e5c04f13954946017804f242a209c412885b2216272a927c19b137549362428452a49708942f88200a493180488f415380ba2f3c49e8152a48f0ccc0a9c1531695447e318911ea387057c0a58332a2e745cc8e152458e32182a921c57b09a222825e7c0c1179e4552920c50f0df148fe0da81b706652f3e1f68bcea47b06742bd89fca4770c9c0de5239833a))))) (q (q (q (ReplayFast.packedGroup 6 0x183611f92e9055e0aac49c844128d2017493394d908ea18349aa550788f23feaa82d3991dd9540e771939b1dad54062669300a9ff1b44159863f15655306a609474a9fb18e492154fb898a53e62bd88a0a9ef11dc76f847b27364252a7ac4c70986427aa79c155169608fc942c05d250905ae2bd819d02d553c62e085c5218d53be23c84e0a9db11e49a054eba422093aa74c05d14d94f4e2e093d28513112c14484e4a9cf1294a72c4af0ce9538e23b9398910b221447154e1a6160272a6fc5370df153760d88ae4a9b70f7c55251878dda1bcc307497d92fa461aa6cc12906652f2e2688bcaa6ab017404c893d010e4d52a6bc143169553563c48cc4a9a753049a054d1892a52a2a23c03f226d468e01b91a2a527134c9495179806645e249ac0411269031604c80c4a21f09648874e0189a638029b4c47f26d124c62bd8930a3b70d248ed52d98dfa4b62972c48d25c946b612e91aca62b133c98a541b8bae506a9ddc7c5288d4d8601e9360a5d700b49dd40e9805e03a22f4c34b25d510f621e85e8a9571304a555487896e521a8eec3e323b950f61e8943ca65b133c996542b87ae50aaa67c4bb01592c7e19e8b1ea43f160490f524d809649325d6cbad089947361d591cca8870eb4a21539580924e5222cc4bf08b14d5e1a79356916b1c7445a54cd8e2625d2a65c63904a953266648c9b0f92332aa63d4c109c1531620f8302a9872034412807aa9830a2422654bf907218e49ef54bd8baa44eaa5dc7890b3d52e61f082c0a96f1ab434454b582ae4c1a516ca2d0d3952ce2f590e6928701244a154b1890e2f8a96ec49125b952be02a9366a95b130c23e93aea49309c49244befa95a02345f7808ea95b018402f8159127a024aa55c287015552a625c86d309e529b60218a6ca94f28c49938a5a88cb185423285b4a94b0a7c8a754a3a38602421d0c05d074152860318bd4a93f0a2c8ae549d88f244faa4dc8dd293321f414b926c90df21bc43f549789a22faa89dc4b922755256886936ca9272dcc03e4bb5809e2ed2a48c0ef005151d62629474a91f013c910548d926625443b24aa188862a828a3c4bb0156122403492e9228e24e4279847104460fb41748693057549760b8925ca9174edc04a5489806208dc9f45487890613caa42c48f110d223614c820d05ba21bc446548380d2457aa40c4c70d561382943c295250d51fe2a0846ca8fb1b34279547b8b521ea28c2c04b230945ce8b98452a8f301142438452a8ef22e446088bd221620bc46f80b700f60b3c27054758b82137a98ac47b262951ce24494718a7215aaa37c4772779443e412910b104e21f4887546d8bb613daa35c6cd092212dc279546980ba2b1280ad015042148a60d19228a6370174518931b14b547760f49378874b0e948ee5467898202ba0b6c3630c7205b234cc699096951963a087648e1b1c341844b7b96862deaa31c5911445226639180fd1131508607b9420a8c3086434090e0a8bf19443b1545d8dfe516e1a3872aa8b30d247925457868e1cc25c4cb8912ad51560388246a8a746e43955451a2de254293fc11124fd1e4e25980990f260af2a27c129038151362ed84f4a897157c0805449822604ea931c4050e06498aa23c6fd0e5551163848308a8870d2c558544181ee0632584c099161150fe1f787aaa87b1edca1dc73d0f1d0dbe1f3836ea4c7474c9315017a02e2c9aa1cca090f1950de8a1824ea86b1caca19c765286323fc4a053f789aa4fda96bc6fd25ad50be4ea8804a85b0fbc968542b8e861e3aa14c34d2341203e02b8059101d509e1a88314a84b0d4438b8312a3e7133c8f951cd8e4603fc8e651b3a36604e2a11c9190ca9508604b8194a34f09748d34a498b1e164c524541f93362664014541d891213da98dc3ed263522560218894a8371e740d985b6a8330d641995417875e10ca444c0b911120b7a9ecc04127b1505616e833f05bd504e01b920c80a7014402954118a7a188c199540d9d420a7ca06536d89a64db2a07d3d5281b222416e540b8976459aa04c4ad0d49501e03382ba84a718e412953e980aa11f49f4540580d224e423781990a56166aa01c5db09e150062ea84f0a7d34fa404a53ff869e0c429fbd3f7016d4e2e4a98215009e02d4016807902220f649c553fd895a00a29fdc2b325d1067e02b819f01694fe60aa8092a5734ae403c50559e62099c82a53f7908a249c34553f58036183423853f38f861a2a9f8c6891253221449453ef89164fb60318470a7d7132402784e127d34ab403d53e7808243fa9f2c05d047e08f49f1c97d018d45368a680a0a7c321849efc81704a94f760c48281014d4f6e1a68310a7b3062405353d7830e108c1e353d5852e02da9e9c4c509c54f46211841f0db94f3e26384c5211126262618988a583129496053cd808a115a9e5c3d5114938060d18e00834306844dd53c980d2187c23853c7898e1aac2715333899e4cca595c5db16554f1626384e0a3e7016c88588c323e602da9e1c63504d20d8c45193c1902e4c0a1b0c03f228222fc40b891f0c02099431a91392606195c18283610eba0f129dfc4c1050e02b29dec5cd09e14e8624a804125ca4e827ddc041097e3eea9ddc18101454ee612f86b90c6a138c9dbc9190ca54ed6019847f08954ece52d927326353a7e01c844a8c6717943198e9f21c1) (ReplayFast.packedGroup 6 0x173c955407f80fe42c231bc6370af2228229dc1732471136629d933c80ff01fc23f84d91d8a017426c807f08ee1bac01c9049271e499482384c504d619145368a311f560664468464584d6499482384c500ba11bc29580391fce170492d809e89b301fc23f86450d723bc432286b900fe136426d84770dd610e46a5926521a6504c41888d7280a127cab84d4b8c8a1ae49a0469b91ce1e32322c6eb00fe11e423f8477007210e475e929f29ea01a423893990c2a352c9d68839106220cc49388dd0c8a3bcc77684c70c624cdcaca93c68c8b11dc034846f0a7a4e642388eed0c46131427185bd0b7e3bd44d692e90d361a4c32288089a9711dc23c929f1a9553d6375807f08fe11dc23c8ebd1db24a7e0ad8093045e4a7c9748295229d4a7e117805d0072429c13b93ad1072223c16e829522a93af6375807f00724a7c9d6883311ba53d475e9598a15b131c8565599a9ea01fcac7c47908fe3b62a7ad38f0dd600e494f93ad106210e4a7a958eab2b162c343558fa4ca565480654f58dd600e494f93ad106623749e9938f292f4994860538faa1201fa9a0d38f00fd4a7e03f847908fe1bac01c8ef104ba027c41988dd214e499486993d3201d2d1e2639266940b4a7c9a046458a6e14f4034854f0e6e1ccc23886450c462d1c199407fa0821bac8648039275a20cc46e937521961ae401c93ad10662374272827709c228143ae85bd098a4d0441c888f213601a4974829505be1f3c860853908ea1a4c34d869700fe4332a17c423285d4d9e1a58332a64f1714272527b8af6525a53cc06908e224d69748229264d094e1b182528dd742c449a8f470dd611dc23f8a7924f60104762527b87423b12856c6310d1129e623f90ad0d7211dc93d800d14f149ee1d08ee4a15b11dc778804107411bae49a86eb2b1d2dfe35595568dd71bac8204a45830a029a375ca450dd61ae4262927a8dd729145bf86b90066070c21c90ad218a543431a825f26ea2eb446e88e111b617fc2fc889b10fa22ec44789270dd64ed2856c1b1273a174495b94dd29ea013403384e10576237c1f0824b03fa04bc9b34a45a0922dfc5229541098a10e427088db219e18e4a7c4a4596fe00cc861954103624e742e892b729ba42b40268067057613841f088df03fa092c52248d18af62342acbc63517592dfe82090c916fe1ae421c90c1098a138446d95958c6a53ea5bfc6790b0e4e7495b804d21361ae401984c3012a237446d88df1176230c12593b516fe1132541c5dd1505563eac79040ab2710dc65d559181864bc41a5897c94f329e48aa558fa192563c7724a79852a29e2ac7ca5b052a1ae453c558d853218e4753558b8af6233c491558980d214e40d885d10b7211d434d80c696ff00cc5bf807aa4f7138446d843924f5244e28c891312d12dfe9808463295e044c5bf4e978fc23a5aac3c187083a0c2c0ff8555020955a61f082ba926b24d4858491b889a246c32b482ba24e28f4ab441e1905607820ecc19d03b24972ac2c631099a2282ac1c631099a233aac0c60104e208dca23557991ea288aabbc7ff086514862909578926b24d4abb55478d5618c43009546aaef55dc820557f896a1d5e3ab836caafb188c23a557b82ea0d8c0b5557981a6487aabbd2d5219155d64069573819a23baab8d4fb21a555be034853908e955b627d88d591aa1462ab5c6310ca955a614c956784b60b7a06dc0db101955964888946a5ab1ae496a46eb8c62097c14c82531142195416f94150d161d041bb84fd0dd64b82489c8e91225558e25285b2aaab18c43569554aac31ab485e487b90f6552292fc32f24bd49b68a1926caabf1804a23555d87c60ebc216555b8af605b2aacc6011759555e3009544aaab00fc30082711759554e1a683b5062155462e090c0aa9f138446e88bb227d42b626384c3215955360c580a6aa97047419941438286034409655498c6a0994128554784ca2eb296ad13f007e180413888bd25aa2eb2aa2c63117594ece24693b2aa871aac82555418d66436aa9fc4c50b8213729dbc639276d54f62d888049bdb06646f642b7836e0adc4a7553b8c02083288ec25f22393af6034847f08ee54147788ebd1d8a1ae49e9553988f23cd2a9bc5bb0a9a16daa9ac2990d1529e6138863514f154c620085c303b929e6a988a7904a154ce0ce857b0b3512862bd84a124b954c630082710ca54c9e49c932725d14ede14c8688926b24d423b93b71e824ecca97d09508f63b7a9dbc47708fe11e476c8f352767017402093b2926b11dc034846f08e24edc7a08935048a111c21b90bb20723b7c9dcc601046e31429dbc06908ee11fc9db8ef11d7a3b14a82860127714ede034847108de24d47888f1d1ea24d4c9328265276d4ee626285c127714ede35c86351e9e4edc9e9552d83020772a95c3fd03b954a62d6847496ef026c5a18b76836b01940da5527a46a42d2a92c441092e263aa91c4a5095e19caa90d51112f9547e1988bcf80ce2f3aa8ec2af15c9546e034893903562f3aa8ccfef03063e92a8bd4692152544e2469512aa2b00e4a5fc17b06c652fc051551382b6543aa88c2af035e031aa87c0870125543626384c52189542e35790ccaa1311e484d5355829a2d2a933c0390c1b4a7c2704153810e4ba415794d702a5021e97482af1272017411f860d010e11c4237812921e9)) (q (ReplayFast.packedGroup 6 0xb0a5b9c835049620c402780da821f098c0878f9316e6534488c549780c6122c53654718bb6125427b5119a23242c49c6c039013e20cc46e936f200a426ca3a9496a40325d42b9511997b642c49b7909a96e7098c01c92011f26043c13180d7271a3b9436984b900722dcc509804f106220d49a1910b1186092c88c95cd2af20a0cae393e328e1571e2e6900524424302abcc6d309725734027917d2af2122427785cd2b8e48848c590d4ab9b176c89d538d9dca035c1318f93271a42c2a38c039013e20d412588311186442c41c881726862dcc88c8ffb28e24162abcd18b215151c6927836328e1446601c933f068a013c2679315275e49e45f38113042e0f6488c8325244255e2161c327058544661a2804f12a602d410a9118ab433b8c2df8eeaa9433e6c9328f84a8e3126c12a52db830e107c0ff4df38ba251c227fc28325b5043e13189250072043c02184ff02aa528485d849527f202340268063214e133c6f9900f013e2ff4630883105e2442c64881cb016937ce2ed84f70d9a0bcc17690db054e37caa50c92526de5284853536f8072027c41a88bd089a20cc46e88311186442c9a192b511e64dbaa39c3df06012af631c95a089ff24947ce410f84c6035c492803908723e747788b731426013c0978831106a4d0c885824b117a144499f844d068a1c2c406810f271a42ec27f813b2442493c86984cf0b9a51cc85344ff89fe2af29c6ca1300724b0c9c6511982220f6488c55cb852a0942ae4c4d32571571e8c59010a3f74b048fd55c5a4ca426a479d5af11e54a1e0e481d32571445e9a586a7267e4a1c4a940b7809e4cfc264934b016e08bc88b55c380724872916c043011e48b404948f3a65a4dc493c8be7043243844799462ab830ccc15683012b7f0f9435055b385560abc8e142ad855a56caadec49509e54aae9558a5aab77103c5d855a180725682adcc421060556de36a93a8a7f312549fc55b5892a4ef2ad9c2b1066556be5f3868126594aae89f88bf102e4aaaacbc5cd09ed562e1089004aa8b044c47755178bb213d29f1c48909dd4c9e2de84f6a587027c41988dd1062442c2648b7324f726ec0e6936ea4330d8c98142fb88420bea0e2c4c911ba236c46f88332216092c59389bb038a4862713c6b5264d224e08e81608daf1e1c59987bd0f8632d2108c211124a11dc93d86d700ba544406381ab1c4d1b5e108927b25d2249423b86d72b1e54bc8e08892a4f70a54135927aa5431804aa4886f041949ee01c959a9f63161425a4e8988ee28c40d5805d2a22389e49e8f5897ff11ec84d495d8d522ffa36bc2110dae1ebc4ae82b301864bc436692e929ba56ac253869f0d4218a437987a89a97418c99e8fb097ff1344ac58bca92bb56bc135803912ba027a5a3c6012b2d1b5e3d782110c92111c5a3826b17fe11dc6a5805d28d21b5cad684370c02389c7ac823d047e0b949f14d4b97fe11dc5a387af04221924a9792e900d211c415991530dae56b43008cba97ff09ac5a382111a9651a45ff4d4b84d62d1c1088e8905664ba46a54e89968e09ac5ffc0390c0254ec85e4b478f5e084432484470d6a2d1c23c8bff00ba4814a3495132a2e544436b90a1086e18047444bff88fe11e423b84391db2396c974806908e218d477682950566185493d8ef2968f09ac35a8211168e0acc97494dd17fe499c26190a0968f2d1c35a821117fe396c86a4b478d6a2d1a77ac75f2a89396e95b85d129ba019c157814912fa1094961491b8c02246a5ffc4c524cd224e77a847b21550846492847704d608442ed84f70d9a1a9c01c889302b63d6417b81ff02de028c4aec839123e432c31886010ca5224e492847704d608442ed84f70d9a1a9c77288932195196695086589127284c318895c842342c4135892508ee396c324844708f211fc21b82110c023b64855815b0d6a31a404982f3197508461358039013e20d445e883910e219242238437124a11fc23b8e5b0c0249f4772815b17b631a40498bff05e608bc65d82110d6a224a4aec60112b9004e00d80129d131e243d58e888027004c04655b180c611caad7c6a9219556b635490bca573013c95c55ab8d9a5132ad4c5bd26dd569e2ea84f6aa8b1aa4ab5553b8d5255125b9ca1316e64862900c5f72401396e13e89251cb6056c21584770072024c11785dd03fe05bc051883910e200e4a9d5599a1624ad6264860c9cb73e4c72d95990daa3b7c36a86cb04d642f495a8a12ab333e4c72d9598a54300e495055a59016201c39b879b2823488c237941108e156661359598ab3b488c9cc5599ab3211dc8e090b0ab3310ac85885df1dca00e4509804f106220d4885824b00f201ec097822f2b31470636a959c9cb709f401c8649088e10dc21587af0386249423f86010bba027c41c8871123e18d4acd820d0ca6470426d8e5a8cab18c43558654ab4718c43558652ab430a9cacfd189013d56762ef84f6ab37027c41c881724d5272e4e584e0ab3307f41808199052a02caacac36302f650dc8cd55718196556aa7ac4a309e9524e021931aa80b490c850538f8d5655129a0c6ab098e183299ec1772486466a99bc2372926504a955c2952a914a7e06881bc873f0e7c55240db81b601e275ecfc5158642da6a5d52f0c02204a4dbc4cb29f123460b989b70a751bae1468c6883bf170c20081de8c8b) (q (ReplayFast.packedGroup 6 0x11c95044fda1624a147a34115a54a0454858804724b211ec06b84cd087613f431c803320be520446e88bb0caa233a27ec0d709fa432208ad2a5022a4a14791847b01ae133421d82610c7200cc44d4115822a3cf244dc363299621fc40b88bd11464ed477a844c8cab4ed432a844c89fb09a427e46558bfe17e42bf44fd806611ec21d938f290217fc2fc88dd11b6226c45d9583118619549da95010e7e13f446a52a5a00a42c47ec8fcb006211f402a9215254a2092953d30302ce002a952c43b25493bd630185fd0afd2476140819091f314449ca47d987fa1d7c77a87d911f224722ddc5b70a8216ea923d24710694a1623c803f087601549538989106622ec8ad93b5089a209412586031186237c406950128ea55ca8d1c0cb234548f68dc867691f7067492e857b11f5470e2e286af09c9227623e92a68e8f11f483c42a588f64a9a151c26101960d8c408887f299504de13091ba822b015423d803f099a10ec33c82630c724d0c04f8839106220d440b88c31142203412588bd2a4e532c9d7950109fa045403c844d054a0a8c3a38617026e180c44e51bb86c6532a7ecc0bf1dc93c0605f8eda8cfb1c7418c44dd86c641920a9c04509260e8205fc05d02a6470c0a980bf00ba19f205fc4dd02a602fca34926b1e9513760a9805d09ba19f6a888bee89bb054c05f84dd00ba51a486a928506520c9ca8a44dd817e51a47ec9469017e48f48044153817e021ca34908c817f3c0405f8153010e017426e8895092641c20a1c57b033a05cc26888d1013a0024418883311ae53ec46e859d0cfa4f4a05fc04300ba54440a68a6d26aa02fc49e93e523760bac0a1854903f91376780805d09ba470e249889489bb3c0426e8f01010e017444a94f308ee133421d8ff520f242142e08639136e4c22780c05d2386544478080412a1e524c0455513955a2c0299ec26315853c0602e91c32a22021ca898bef1e023cbc7db90710876481404390850c72098c99e547183322b0a5f7c04509262fba8e1d4710082470c24a931aa38751c48e1926ba2ba0a040c88ea4a38751c40209319010e017483c8ff521161aac1329155010e017414a82ab055e49ac8e1881701160234470823f08ee54fc9429084a8e351c402e9155010e551c797554d8b8a138aa38c26328e2296caa3c05d05560abca8ac04509265452a38c08728e2296a9f8c63927e248d2a9cc04509224c6aa8ad1c30119535e13e8f2ea8e30a547978fb728e23fd2a68ca8f040e2a8aa49c1590556296a9f0c57b02f20d8c31c826127c22c02955c307041d3c0601b803b1e01246648c95a2a5430a04aa64d4b84ca08320b6c0cb02d9063623c90a8810f0634020805d255611dc047808727ce0b9452d4087831a010402e92ab08ee023c043822f1a964e4452d829525414aae9558d4b2191063652d829529260634acc8477012608bc950c03f04ca4a820c6cd4b031a3d42a49cd4b031a296c14a887b1ea150169768f5096ff00fc5bf52ed807e551a47dc85b11f61672250c4d10941491e45e844ea23354e47a04e898aea2faa6a5c18d172b4c647a344dd892a524a0c6ce89124a4324a688e89124a432426e818d172a061c05f4b9584c651a4865951520b9137613190b1031a51a4902911900ba54442238b95083e0a0c92390cb031a51a49029513115a542c744815b2a26481401c863909ba07fc0b780a31072205c6a552478da256ca5cacb9528d2432a6a5d235052a4f9417c44dd887216f426e88db280a26dc8604ad78de22b5a5cac18d240a18e401c84392a2a352a5bbc19503fd24eea6b9246831b063474492ec831b098c52d82af055655440da818d050656e449d928a831b296c15594692232123431590051d12026c038818d25160b945bb8b94831b00e404d82c502e606340518835117a11342258c0b05ca1c2c6048c1f042e47446118207284a303aaa8d00514b60a5488c8e89007251a424688ad2aa2027c41c88172a4d56e604d8907031e302aad9c77709fe461c3d688070ac2200aaccd5b314b5541e1419506aaa35544124523b865648eaa90c11d0379543e11e823f00ba548288cc2632231541e36895b8a233296c15782ab1d1244641728c60a71b0f8c0de534b8b823f4a744c4771d124d2c52d82af05560a54a54805d28d2225423b8039200a098c9c68fd72542470c1178092a71b05f401c80a31072205c91a954921b54d2e744847700ba51a444a8a5b052a0aac157934b00724e3423c82632a0e3efc8549471a22a26029c6cfc51ffe42f4131817d0146445688a9234a697470ca874bfda616027a500cc2118261f046134255893e09520fbc17b20bd043e1da810681cf043c97681f71f26098c04d8a01200a3f2c073817d1dca4e34858849518c23054141819694034d0c7e580e71dca28040ad936f213612347ac8bfd18c208fc0718283062231fa500d471216107de97680390d4e1b4c7c99599021e4bb43698f930d4e280485880392696237446d8833221602740fb8906a6c305f47e541f7807220cc04e816f1176112c7e5936101c2417420f815b03ee2ff40cc848d24f2426a500cf93216200e49a588dd11be22ec125844d14023b92ae3c5bf201955e6031848b08dd4bb649290c8a233470c0494b7389864bb2073c03908722dcc9a140738416001403980e696e72dcc04f42c38652) (ReplayFast.packedGroup 6 0x180482955eb82fa3eba42cc19d10b1477e2ee91de9ccb1e1c73248d386fa234a08ac1c3022956b635a95ac936f10ec4db55618d725582aa0c6b92a81550e35c9542aa5f563ca97555d83ca5572af4c259224d4e661ab9398abcf12eca3e54cb8982532a27fc6d109fd10f631d843ca7770d1c9dd55e580762032319c5ff0c65223612c888cabc7566452d55e18ea212d299cd41d0d2216ca897c5d92671443e8c7912f221d526611b90fca6ef123444a52b38992013c9599376a5131644831410b80b61e64350869d052a185408540bb852e134c0d29499251220fc00380baabbf3f948fc558581864bc44be4859a4ba17040b8813510b1477e21491dea15b1aac85654b78c621344a5b5503887656129cdc48927354f3625b9502a6df11e49b74a05807211e45024fa79f4e4f32887d10f046e096423b928d0419479e562806923cd452e019824b117a452c99f52c3805a4b0a95fcac501864afa765c2371d954aee261847d2575182e37b860aabbb28b415c55db8d3a28b45ab55d9892a575e36785d9259d55fe23d91f28097012cabf55d5896e560a937c4d524dd46f602291bc9fcb00447f255d3a116409435b908eaba31a541f787a6a03709f480d55cf8c624a4aadcd36105753a467478e631cd33a3c7484e659cd2398c7478e649cd31ee43e087b31cd13a463e68e909d1f1f4c3de8e8e9ccb1ee43d88e649d1f1f2474755b38f82398aacdc3ed29b156660ad84950bb6024c27b959b06560d6c2b985710a0613c425b9599240a0174536853f08e214a437792feab33176c24a815b012613dc176821d2b320ae2923c039248e028a8b8c03922e2113aacdc15b092a024c2ed92f909ed56661f083ed16554be617692f8aaff123cabf558d83164efaac1c48f280555fe2928b82aae710740ff46978d2e08a42f749bd806a26f2aa8c5472225036e01780daaa8f00b4965553f856637aaa93c04517c6114c38f85ed8bda182aa8ac5eb2211543e13b82972b35541644782deaa071244a0054fb8cce13caa7bc18b22c54d7ea1588e7163d4a0e2c08583095e1e64361935f0ce21a743b99282a9e70a5c05c54e3a9361382a65c2870eee4d7aa49c5d32671522e24484f2a8d31b1427a54058d66131c27153f586da1d64abf53e9805a028a453c363286e229c1ca45f1844a17c431453e5833649e29dbc2592b194e663fd8738a58b17949624d679afe35ec3dd8d66823f047408f80c0a71f1ec464c532f8dae32e2283c55b265d03ce09180f30a0d4d868aa83ed01814d2e80293611e8d4d062d084b48a17061490941c5805a11f40e2825725850496285812501a94ca6252944ca613314c62382d118814ad601b92b4a5d701a423852c990b605a2955c4bf22cd4a9630a93b6a46b440c91a510f846e443a950d37511ba21f489349538992254a043c08701cd443e027910f267d4a7e2609166a53306249df528784ba2af2942c0bf00fd28f651e82dca47301a4a7151c388f2485a8ddc47925a9454e02080aaa22f0104a55505f80b63fe27e2c23704b230fa780d1032a913bd609a8bf49d971ae49f44c7d98fa321c1be8c98964f484498148f18a4a4e520e2c4c9005a11f40e288f109be4a1c5934ea980764aaa48ec4bf22ba3a948a4891c9d2b4a6441848f1805a132441888351066442c12588dd222d1d1623f80e682d720cc45d882f22b5033e2bd819d0b821314016814311a205cc00480cf019a2c9c41888371066441c46b94f9148223740b595330b3a1d140ee947527a60f2c3e0878d08fa258c478853091ab0acc31f92c891a71c24a3244a1850e519a0edc4fd21363d1c0ed80690942457c4698069017e4e6423b89251d9d234e6f6907c83b712840ed867911a6235405f8e9d1d52236c7a78f2b0c6210e492148d38cf2235405f88d31d9623744198e949d971aac9e98eec91a737b401688d30b824212754c6ab27a6520423f8f2c9d2b4b2c01c8ece9bdb11fc49244a189fa42542508f0091ab012c0348441013237b2250cf4100d223548af84a1273137b6292848508ae11c49fa915122a600a4196929f129d23560b9802d0c6202744189107216e490c0049238894311dc492907883b7076c27e909a83b7076c85884a109fa02fc75680bf1d36121435580bf130220cc46e93d32a05076e03484a122be076c8588f03005a4d2c469d329278d076e03484a122be128485888d3026a01a424284710c2a23540b886ab278e23844718869124e076c6f690ac91ab17047a248d380d21aac4c0883311ba4f4c8af90c08bdf17bc31348cd919a234a451c7210df1128627e80bf09421aac45188d51d2a3aa4765898100d220cc46e93d32902538c76848d5817e3ac405f8ed90d5602fc0348e9d124a260423b88332a0a23749e948a391463edc45184fd20e2228c25086ab098e3cbc4c0883311ba13849e9847727364212451c4a10c9211fc492940489433d0483c8631017e10e449294f71f8a128485b489ba2c2464a27ed005022b3f6495284fd008e496408a84bf22ba461412b85f721624324318889a89fb4a9426690b108fa04547a388a3097a461430384fd20ba0a0c46a88dd106605cc59348d5a3861384a3a90cd0d4e43043bb852123fa19ca451c47d005a432413e934091371aaca454115822a41f227ec26725d620e440b91ba822b4a9408a84fd0cab)))) (q (q (ReplayFast.packedGroup 6 0x354469c83811a354b1e3399523258d545e2dc8cf520c5526e21f94918cca1822a43c3e526cd51ce3e390c69e430f8411493669b2310545bd4d0184d23c820c1c18302f23c0a0c1c1831f950dfe1bf8d051a260e04680437f8b722d7c6c8839306fe3712691c5b919ea348c6a1838120c50c5618a86f101a951a669e8d430f76351a5a1cb43283335cc69f83811a41358e1128d62a7eb0d3c22092232689358e11593449abb54bc76941c5a1623d1c77290051f26071484d4cff8d56432a67bc5cf100133d667a8cf71aba16646b64cf78b2616446b14cf599ee33d42c78cfea78f019c060538b80ce0aac0635387822e29c61a38a70a6fb1544238853ea68b03eca48421b843e086a967c8ff0dfa1d0495dc2650ec523e623b88f8a5670694959527f906a092c418910b2715294e52985b2a4af056c249809297ab018c0ad8bd4973b024c7f28b9d2bbd491e0ad8063091a4cc290cc6950575484632384b4a3ff068cae4510da21a48828fac03923fe48828b5c6cf20c919ee33d93ae932b00cc4ca8a1291ab18fc06182b311aa373457286a101ea19b28b4c4c929364cd289ec1a324dd417e02e80c3011a023c9b0811f28313fe626488b9117a442c46188df24f24dc42c884de8437086c0144fb18dfe1caa7acc6830f720f6c39588e70f213bc63a887a49d17572c3504dab8a4a4e1a530c60114c1367e36292ce858308741604d9d88f224925dfc0992279136624784f2835b3d6426c81b3035a24f226ccf5902b607f45df8415011a136449e4d9b8f3a0fb42db4d9987661e1203bc03100ed32f682082371dc93016300907c965f21f490c4aad892a4ea2066cc05019a32f43af940b008e496487f8257165e2ab436a90cc955b12ec27a85cd0bb2431c1b1957b155a4c0a65fc63924ad32f6023925921912cbe597900699570a9c0d28ff8965f12ec5978c798daa545a602c65520b926be0ce8c34925b0d8c829492b8dda45aa48dc6f70de61612459c6d5228d21de300900e8ed700fc48d4703a2d213d2371c6ed0de6184235fcda91b3a1a0c6d543e7804e080437b86f30be63ec21e9c0b103760f4c0cd90cb054e367c6cc867f1b350f4e807900d20223fec31a81a5054e417a0dcc7430f1903360668655008e49643c286d503720f4c1f387df166d0f9e2ec880887a71e1425d87ef09e906e632a804724b21e1436a84bb0fee13d2078c8e7268d033635f8cc7008e12ec05490ff058a025c38181b91986033462b82e505e231e464c83430fa6330c4d884d701e232fc11083d3128e24bc36086790d0618ac31385ef1996122c37984b51d1613d42d087ac87a71cac9a38701190a03fc65540f184321a041e940cd8e0606e466186bf198e011c25d80a921fe195492c82c52816135c04b834701e232fc10b80cd05ce31e434083d30f5e1ee43e88ccb196e0f942f492ba87a71b04496890f23721864371872a819b195402384bb0e0606e411783d3191e025ca05925921fe02a435f8cc701e232fc6618347135e095c1628c9906021f4c14a83cb06c641942028635116622bc43b80cc87a70d9c1f3947281e324ac07841b98d7e331c4d884bb0caa025c8fa93f5191d03c69258347045e26c416284d7198632f43b5833106520cb4115822906ce03b40148c79060245546478c0501e20f4c21881b9190a1ebc61d927f268d1dae3b58628997b26c4a438469086e00a465e80f1040e32123b5c9b10dde17ac65e8207190a03c41898029069611a464c87d30ed524ae23b82c509ae084c10a8c7905d20b9c6618c990fa608c43b5848b290e3bc443d8ed28ed737343158cbd0cf21daca2e47038d7e331c25d870309e51afe02384bb21fe195492c9425190a1afc9238c5705e613ca35fc655284a321402390ff24b20b14a0584d701ae4d1462b82f305ca0bc42ad8cc318f2326419b937d197e1a049088cbd08b2518448691c9172e24ac38686c10d7e0ff43008ff4a6fb0d6c1108495048d4d16a1292bb990a491e1038cbd2423012c21b51f5808e43fc17a8c990daa195438184ed196e1f548b2c36320d11c0e02390ff05d231e425d80a905e6315c10a9259058a32948fa8c850e06081c97d8cbd180a10dc8b28b82a3eb03fc07b8cab180a1c0497d51478ba62cda887c28b21fd352e018910e90e7352c439911ca20b12ecada4e8f8c7e47a270fc6a10d3a08a43144e1d897a51e26f3c047228d365e0b98d968287170401c81429b2f2514418937c9b2712448884bb9a3ea44149b64ba1896e123c9de4b8d801a2e0a48cc919278d2b3e02a92ba955312bc8f94a8984ca381253fc4bb2801299625c946894c309f49234a5d8b6a16e42c195d08ed74d1436040cd842e08ec19a803104a2014c06692108ecf4374300908e8dc30874acd440d8ece1b843b54409869a0cca203c40d06361022191c3370646101a4ecc70313b24d1a525c7bd0f82379a524ca4917722e342cc8a4a949329245d0859114b90b2e5308a8914ca0b2c53f4a8985aa0b1c5674a61955229841678a889b23364470e8d930b3238926c8ce1f1b22163c6cb4e1f8b22164c70f4e639cca398c7478e66abf3099483255f780c6121c0229113011e151ca5995b0abeb51d49589220a98710ec02a847d298557ce91092b127a557c625f9212a25300c411b9128abdf0114243806301213b2611b8ec8abdb) (ReplayFast.packedGroup 6 0xeaca33834f045e1a9c1f983150112115c67884350d8632a48208f4700720b8a678c08901020eb41d4866f05ee0cb41a78c31029a0c5c3788cf101aa2f1a678ccf10cdd0c5604083ad07520c543374cf18cea13c431f93d099d711fc93342e3a41a09741714ca9a10240847958299229d30c60fa87ff086926661319118862b0bdc122408181020d3c18a832d133210b25e3c4a90946086a586c4b3095a086a57ec9a712fe0b3c4bb4a1182c630a2507d45312ad0f762c983dd287527a61c19464934b2bf42e54985944226740144459941e284401443c9a372515a18ac081062a29f44c283c908b232a44d28899182e1c0461149858fe233d23fec05d018d0f2604083150ffa0f2422c8ca9134a4d9c1f19487178e306c5af898518211ff60fa87f708650f264d284591952308a18ac459195226949b383e3290e2f1c44c834f251e0c54a1283c91a7e33e46ba8d551ae235942c98cad12d90f26a12831508b232a44d2936707c6521c5e3889918621ff4a3483c913d22c346b447fd9132269422c8ca9284a1ff4618c6ff0e1635625c8cd150b2633aa3fec899178e521c9b383e3134a11646548315284a1ff46088b5f184626164b68c268ffb354c3858b5f13090f266c28cf11ad625b46c0431588b232a44d29367062a521c0408bc703ea30c421987af0ffa30341a7889907924a3c68e8d1f1aea35546b78d7111b232b45c84d1f98420d3c1e4928f1a3a309c46c896323724caa68ecd451b0a34d46b98d7d1b021d0c3418d1d0f1925b63dd896c9a3b48f44b14cfd984a309c3d88c2299eb05442194cad8e021c1c6c04ca983de510261ec3471e4911660408459133210ca4f4c7c70f6a360a22cd367135a0d3c9ff80fb113227a422c89a507c6521c61e8cad195227a438180a899530d3c44c89e908b232a2678cd6b19fa164c6c24ca99952154467a90c0995f360467e8d131ac24e1c6ad4cad8ac632a6654907c987b0d3c9474c3183ea55da5afcc1b180e164c6134b439fe2170483a49e581520a3a4c2cd691a7a35b44b6c72911cf239ca154883898219b222cd28f08b1200685792d521851c0e25285b687a732b41e98c3d0b1e30c220bcb5f20c50f4e2c88593195d0c561f09366838b030415c4081838a0f849b381c50e06020425184a9044626120e2c703094a0f4c2a8896d19e20c5420b81bf0b6a128c254834f0102159c2538b43065a4ffc189944301f64d140a881551ac61bb410d937908ea071417a880111061eb20e2c9e505fa13a40e24b438e06020425184a9069e4ffc18993450dde08024c2d34527fd105e040915507c20aac9b3437f84ce5652113c1e9271902061a78313043e1bb49ff815128860f4c2b3855112da1c0c25384a501020bd4113832d0456019c9bc869f037e20042da87ac844f087c04082f528860f4c2b3855112da1c0c2528cf1134a521c8b085b31ace477467a90d6843f0f84113936681032f1c3818cf113ca25b4a21834f27fe0544947821f07a602042b389a505fa0dfc274841722c2488c03381c4843f0f4c040834f043e091a18ac34f01de0c520dfc1e9037d1c0e1e985630e060bdc17782f5069e4ffc44c928f1bca510ca128cf1130a26941e98477178e15440a8815506fe1b543f4849725d206fc67a85b91a72039c7a7437fa3ba15440a8937907ca545c5a1837f1a46347469e83811a3d348e1028d249a3b16e467a94731a452c363d88d6c8e070d3c1898d1d22c2105c37693ff11324a3c6f29443284a0f4c2b1855102aa200458687ad1aa21c0c24b4d5180da55f2586d3ff069e0c4c3778d1d082e4584a21942507a6158c40087990aa2285c6a8815511324a3c6f28d7f27ea2c326bfc01b09ea11d424b4d51844a4fd43124d1da7fe510ca128cf1134a0f4c8ee85630aa205449bc83e51ace33d42dc90d69a3755ec3e287b11afd23be38388ee99e307bc4f4c0f70321279605380fb27fd26966ae899982a24ffa4c6c151030526168b193fe92db158c1e9c3d30952508404b8bc7131a25b44c289e509e626944f4899909b62c8e591905a93d30f4ca10896d012e27a24f2c2f505de27944bc43d3869e0f4c1894a238ff622421e9d05d07a61c7439093ff178e03dc44c80fb08ae0bd40538a2302a22dea511cd1b1446302c1318f2e8307060c82e4a23a832112468e8d3b0702356a4f4c1f516f513762cc8a2288db4d4c79743d3a7fe05446ae8d510e421c5c44c834f178e1c749ff80fb01ee0f4c2368417245a458427b8457182a1d1c9fa822509ee30543a392eb19e111b627b845726f20cb41f2846d05e227a48b18285094e3574ae08d6709ba1d9c69f49e9a6f20f946c88d672b6a423a236c3e508ae19bc0538d91195256b21e9c1f527fe03dc07d95c922c6029c14280cd09461294253825705ce15344f4937926ce1fac2e78d630d4206f42368ae5115a0f4c7c949e987c60f9420b89e8ab933544390889927fe03ec22b907d1aa21c849ff81f5113203dcadacb7b195148b649e922c99e306fc6784cad997232b42cc8c3299e332a48298ff519e23df2ad6c785210655ecacdd0510ebe41faabdcd7d1b021ee46c24d679ace55ec3e587b31ad955ee6c087d11ad5357682e8175200913768b28d672b5a13726a8c34f06251d1ea978d5d0e8e41c2678c363033633c269cd0531e5e0d8c1338d189a37)) (q (ReplayFast.packedGroup 6 0x50ca4d7c241062a1fac3ff87af0ab206fc0408371096639c473b864f081a25445048163285616446d044b381021ebc1b883470dfa283ca324241815e1fac3ff87af0ab206fc0408399075a0dc42598ddd1bc2376c6df8ddf07ae1bf49a8867f0d0637647908db4815f0c54040842100360ea41d5834f285203ec07789af04822f1c05782fc89670c5404081bf07320eb41b884b2935f2e4417e4979a85616462c3822689671ffc3d785cf0966058c1138d8b1b1a1c0454644b39b8a370c6e0864f0e0e1ca4254d43108190f4e3808a4328b50c561a783152342006a18ac08101de03ec21083a9069e0c540aa824112f225ec10d4315810210841d48155197a30fa0dfc565037d0bf61318cf8837f17ec07780fb069e06fc2c8831501020eb41d4801b0e424e642fd80fd01de154c2598151075603ec2b3834f135e12a425285b514920f4ca43846b04360bf2524c0a719e1285e23d9098935f0eb4390939907524b1c371c453086d164618a8081075a0ea400d8721273217ec07e80ef0aa612cc0a880fb0ace0d3c1f0821f012e12a450b8b0919e24b1c2298a490dc61f943d44315810217ec07e8553062a035c2c848efab1a250c21b459187560eb46038c17184a306460d81170b2223ba10fc3e1043e4bda259c43f088a128c9638610862b17ec07780fb069e06fe1f19367037e019c2a981510966089c23585b309560c522fdc01b069e4682235c3e50fca10d222bc7931e55006e9ab801a82831f1c633408587c60f94209846a803702142fd80fb08ae0204077814107520eac1a7801b014e3cac0a88f0f1876029c22b8f2b135e089c0df923f277a019c2518314935f30cc64e85cd135e3d1261dcf3d02aa3a6c23f8c9e803702142fd80fb08ae02040a0801b07520eac053846c9873132423f92b88bf7050404083a907560d3c2fd816117223d1a619cc35039230725e7c40f20992d7e12f91768bf72d7c132808103d20ea41d583990bf52d7e00d808107520eac1cc8bcf03d217ec20f8b5e979f050400d808107520eac1a781611e922e4602080a696bf09648214b17a7ce3d1a546c729148750c4a3248e58e0e1d041a387b128691e4e7d9817d1fe119de0b990068a2f09ac864422588f624920a0c085044a0d3c0408371075a0e641d4814104c607d46368c6118d231bc63186ff08921e4c3d887c518e231ac2a68a2918ca0bdc27d8c3f0a2e0d1c57091c4844b050404083a907320eb41b8826318da31a46378c670f8e0894a188676828302041a78a430282058421188908bf7317460581631855050604083ad010a154c00d83a90732035c07d845704c631846328c6918de317463184fb0e0a1d04224814120fe23942fd893294870d3c38b8155062d02162b380848be70f5c33f9350896720049c54085810212cc20f80850aa2158c040834f07520eac207801b07320eb41b89367014e20042f9826304ca3d22400cbcf037d12ce04083ad0732158c1d584b326ce0f8c2098c3a896702041d683ab2082006c1d4839906e20d3c19684b3010a10d405387af096231a43c9cc6f18da08943828b8889670cb404083ad0756158c820855108ee006c1d4839906e20d3c0f4842302a212cc25885f398ca31bc62e8c6d18c6319c61587410f8e43e4a28946289673a940568317094a12ec37685b50f520f4c400907a810b0d3c07d808502c112c613782cb84e23d22112cc6f18ba31b437e9464801f003c3c982ca82b3020418780ef01f60ea41cc83ad1e424d9c112815909621d6c5508d630596003a258c4b327f9056625884ab0051020e12e917680df2a3421a401b81020eac1d4801b00de0104a33406f80de0d3c04083ad07320eac1d48083290e006c0ac94e706e217cc5218c0716be30946088c1d1816309c60d874107aa1c143da945f269e1e3a521c0810106006c0ac8bd88be70f8ca6c85b3037901be04083ad075219bc3ff834f0756020ca43801b02b2539c0aa806f07c6103c23593e70486347a287c4b9162d056620881588037020c040801b08224d9a171cc331871006e00d8081069e058407e83a9061e03bc0419487075a539c33787ff0a9a143c03783e323fa11ac25c867480df020c9b3401b80de02041d683a9069e0584ac68083290e4d9c00d83e307c2103c54682e30402492c37b85f314864df435283d3218a33c48d6903e94873a6c7e28f1888d7290c2f0406f810602041a78161191209041d683a919ea32a49a2839929ce03f4187958d01de521c33783ab26ce0f8c1f0841300de12e433a91fd243e143c2a68cbd21822f645c88d0a80df1b74572863f00de1a943ad846b0c3e4902644c0810106288e2079366810702041d483ab14464efc20f808317b23472618c1731fe1288e0418081075a0ea4654866f07560e641a78a231a4630c407d80ef191206fc0338314991332f4508cc0914223112618c66f065a30c40b081e9084630ee61c90cd186730cc61d816318361f1c6124c3b991e1f1c6444c3398661f1c61d4c39984632340b18c389a731f1c6114d2381020ea41d593bf0106056c0aa8d1fa69634766048c1d040a302a67cc2591e3133d625484b30ce90c56196831499e3400c0b98f449953128c2568674862b026497b915485c71c0ca7285b6810702041d683a90cde0bdc171808304890b8e9ab8081075a0ea433782f7065a) (q (ReplayFast.packedGroup 6 0x1354201476ba6963082134c2690c0218d489f876b227222fc1be93c090f3098c55e481f854e00dc131959e900347cc41846f5892a565a371c4952bcd1b062ea84f48d7f1e2447d40e9a4a223e4074416584ca3d7c0538811107e21fc05a816526051a0e9c9809e8c3b12ecade45fb9cca3a4473645f383da03022f6c48525d5178e8f89103231516466e48af90f6e1f243e78e848a37122497544b39426440488f44a9abd2205c422894c88cf0a7c26a940e889f36ec6de837d1b9d104e88e88b127a9103e4da83d98f7a26aa1e9d10326c50f262948466862b062475242e3990a0dcc64741bf852e3c048c741678c6a180423c8bac81fb16c41f881290f521bd429f40fb87b2044419a40af809e132404f92c324fe4782053c87d254e49d2040c1672605006e0279368801f02bc00781bf01020ea41d58399075a0d3c00d816101f6029c07e8421081e4d9c18a880105c63d3218ac081075a0eac1d481bf001e006c07e842104c6302c0a08173201503f604083a9075602bc1a7801b02c203ec05380fd001e06fc1cc83ad05fa318c6058c6f18ba31b40a08701171227a20a0cc6f028231b200dc01b069e05448d0424d8f8e1cc211dc25f04d63c5210fc43f088a183a0ecc039138e113a077c443087e14a2057c01b069e05548d040858cb617b2037c75b1541003e00d80af28520554042801b015e50a407780fb0ac615640078bc70dc5003e1a780af010207d40078a2300dd021604083ad075207d41a7801b001e02bc0dc9523285203bc07d81d909722f1c042936683b302041d683a903ea0d3c00d800f015e06e4a91942901de03ec2b1867309e60214586936683730bdc51b8434815f087c13180ae82b31ec462c40af815e07d400d808107520eac1a7815902c22e4478881711e0d05664778bd8815f02bc04083ab037e308a057c1bf01020eac1a781f5001e08ec113821f0ab20e641d68371062a02bc6898d051a1e1f145c48158815f02041d683ab037e07d42ac8315069e003c11d8227043e0e640578d451afa076468d8d8528b606e449f41d983ea0f8421a854d03b246742c38cae815f0d1c04083ad075606fc0fa8559062a0d3c00783e1086a089c1d4839906e202bc2a681d9233a0ab42c387a70e7609343e28d571abe207c67d424d86e2516c4a088ff257502be18a8d1b28b602bc96789408477087c04083ab049a340c11d85631a5508ee04083ad075634d41cc8d270e8206fc69986fd03ea003c1b8834f0476250447f83c9058a10d41f28d3704be1ec43b143c983ea156404083ab1a5a06fc69983ad1a6a1bf411d894111fe2b8449f916f0732349c3a0800f00361c841b8834f0792474403881610a9a035c69784fb1266146c2f1844708f61844565864919de1d8c0ec87b11a6d0f261d683ab1a6a084ca438d370f622f3c9b3424d843e02041d5839904990c5665686fd1ab509361268c10848324fc11d421f81020ea41d5821f1815089e1f082ef0869087e04083a9075a31bc10f81bf01020ea4636421f81020ea41cc8c5d043e02041d48c3f02c6089a11dc3470e5d089e04083a906e2089c4728c70844f02041d481d91855087e2ac81bf01020ea46d88e17044e386c3d8821e844f156404083990752380c0ec81631b1d087e2ac808107320ea470181bf1c2e1bf44f483c912ad07662d4822683731d0c1eb8a09049a1e3469a867f1e4235e20acc7410c9e1d8c65686fd1ab102be68c8d411a8a351c69d8d430c9e1cf46568b890ec5003e3ff87af037e02041d58399075a0dc418a80af001e05646a08d451a86341432784a92775056600780af0ffe1ebc2ac81bf01020eac1d6837102b235ec6ab8d7d07a6343a0acc00f015e0c543f587ff0102104c21081f507560fcc09781b91e424d9c11581590b9e087c16a8fa91fc6076481f421f849a340a0dcc00f015e1fac3d78559037e02041d583ad06e206e46888d0d1a12345468987010be506e600787eb0f5e15640df808107560eb41b881b9195a35642598d5a8373087ca2d893f1282282447f94651af2361433f83d70371087e6bb8d810be6360a007c315010210843d783a907560dc41208591001e1c1c10f946512ae25448dc8a0902c608ec3f587ff0f5e06fc2fd8da712f23a322fdc7af28b508ee16a864f0bf603ec821946705f9087e2c8800f048202bc18a87eb0ffe020420984210f5e06fc00d839906e20d3c10f9367045605648d0421f8e0e087c72b8e5328b6193c254421f8e0e1cf487c895712b246e4497945b1c96393c33f82d50c9e1af2007c59104820c543f587ff01021ebc0df8399075a003c7288e551cb20b541a38c3d127e251c8e48879125e087c7198f211c9a085c33f861d04761b0423e85631c81087e16a868304ca1af2007c3150fd61ffc04087af075a26bc50486bf001e093471e400f81020eb43f587ff17e20ea42098421015e003c00d834f234203ec077821e8d7f02041d683d70e86058ca15878d0b0e089c35f8da91e4219fc6d249af8b2209043d7801b069e24fc61e91a1037e02041d68be907521ffc3f58413084202bc0078315069e03ec077821f049a38ea2c8c2410fd602043d78559037e0e641d689af1c8e39e473a8591127e515a2c8ca0902c650ac2c88da2935f09043f587ff0f5e15640df808107320dc44d78e451c86392437e93bb0e7a) (ReplayFast.packedGroup 6 0x494a287c3fb04b620aa204c277052e543c31a800104a2440c9ea436b807e08320a0c0831fe904fe52d821d294d020e0a0815b0bb61254049813f22b213dc1b58a4f17624cc40fe82f70a1e10240418f508a1f176c287440982b6125404985db027e456427b81fd05ee0dac5278bb1028246f499886a7045e578c21b908b051a31a47039353195e41220a0c15b0bb61254049813f22b213dc1b58a4f176246f499881fd05ee19245af814086d7176c24a84f702b6024c09f81fd05ee45649f782210485050632485db02b604fc0fc849509ee024c0fe82f722b208bc5278bb114da0234998802b051a0dac364856b085e0eac1d984090a8a0502204c6a70c920a3462d8c630c9210dc1468c0519b621cc0718faa8283192421b8c6902821d9a1b5c5db092a13dc0ad8093027e293c1b5849502b6176c09f81f9012645645d88a6d266206521b5c15b012607f417b862a827f176c24a84f71a16056c04995e3027e32342b591c114a60da4121832d03810da61988242827f06642ed849509ee43ec0ad80932b3204a409f86f10dde13c428784bb08120da4146836b0a7e29642d886a50db21ccc2b987230e36149c40281e5084637fc8328183182234941be8d1686d7056c24a8093025204fc37886ef0812206c1b544098bb6125427b815b012606b4366853f21ce4fba1b4c5db092a056c04984f7027e1bc4094850f0dde43ecacc881b06d20dac29f8a590b621a9436c8733285d0daeaf19265289d0da609f86ed02b6176c24a81290a1e13c425d809309ee0da41468b5f0dde0dac9f78bdb21ce1a4487a93db0d920d6c1a987851bee31921b5c5db025204fc378850f092a056c04984f72baa566487d86ef0a7e29642d886a50db20dac83e436996560da21b5c4950bb604a409f86f109e212ec28786ef09ee056c04986c923821ccc873857327de1c7c38d85270a7e16c4402860103ca108c0c182931bfe348209fc1990bb6125427b815b2bc60dac36486cf2382102439b85450ff607fc0b7813f0a6a1884429901b1262426c01c80a31062442c93c8f92926305bc8369021234e3de2429c045170518860ad849501264fbc8738621048514d609f85db092a13dc1b584090ff614d42fad40b1e8d14d60ad85db03fe176c24a8195097613c205dc57b017504fe09f815b0bb60dac24a84f708121fec0ff91c10d9e578c0c4818706463d1c7c990c112623f2a09fc15b0bb60dac24a84f708121fec0ff87e30fda151439b91c10d9e1b243d790fb1a16004c04981c309ae01c42c393cd14fe4994a0d853522ae2ec421b8a6d0bea0c5c0ca86f906e21cec3ad83a3027e0c8e0418b5f1ea104fe6fc8c710646172c481890110a628243c7831b06420f4409f8cd6864733646fe8e0b1c2a038c1914409892a0dac8e085db09ee1b3c3d781291a16056c0498fe52b322cf40e184d700e215cc28195d509e22a0c29484a3097614fc06b8043112a161ca0d85b104362ec44d691df100a061c1d382931ba21cec6ff840918e21e3ca1583db1bdd10264b1896510a6241409c85cb19b10dae09485db092a13dc0ad80931fca566459e95d512ea15cc281850f150613c407e853f0a52128c25d81ad0366010c44a821b17621b642048353167604043bd818706d60a4c6fb8dff18cb41a46428c6495072f6c2944a4f8bb6342c196832f03fa2a0c1f2856b149e1bc42819200949f16dc29f456b8ad6293c2b84b2b87be0fa45954d0b894a13c24d7c21d135d342601c93ac97fb13245fe4d059cfa39fc3e48e5c99f3123430f93ec99eb4c2ca094cf18d222012677c4c50b7e04369d6810d266918ae21186d8845718ac8da822b22a933b64be81492ae532be14b914e995b09bca4c4c9d8d8e4b4a647c0e5061132361ac835b0ae132261959144990b321470887b11c1d32163de87b71c5931967188e130f9238ba087c10f020521369408e8e81d709ec183803b2b4621340754c5d85b2511a61ec4ad09460a1c61dcc2b0ce5194e31a82650ca530ce3b68773154130ae3b887791541308635c84c929c5306623f8033226d305e23f8b9122f64faa546c259151920f611b80311079304667680211a31301e10c868521c12f4e07b93fe824304849be4bcf879a4b5a460c3fb2acd20be25b8450816f22f446f88c1105e22e488580b6978f173489d4bad801a0ba48aa4b0d8076032c0b241ad8ba206b2554c8b915522c32524c271046e29225d4c47d17512be6153936315f248d25c8c04f099200cc23f947697131f943d34b5ba6da06942bd80cb259220fa586c479117222f499988df0b7a2dca584c58109692be623f804f229621049b14a6b807229aa570d36103792af625c9132956700cc5e9933e954b01b43118470951b0a649f84a6ba3e64cea51eca3d2bd120f6027933f107a44c2524c6ad2819235636984b922760acc97488d4948709748934a378d862aca511cc0918420b646094a0f8686071c96f41d183a24b5a26ec70109ba29ac39549e983a203843e492d70642476a4e3c3570e71046e0ea811b25c126be1f6954a92f3160c2d94959877246324a8c113027d251e3f083ad085d24ce38b9426925f1c5c1a88316825704ac9ad4531875a1fc4217413d822613ec071853116b604f21d3c3a7154923e67788b150ce523be23d93ae91cb18e42668402916303e40b0487f8c62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ce42248b2881fb359486683f301fa1e1c3db8b3517d215842ab8d6916d22e1c2248bc881fb03f44d8411391222f246b28449170e1c544ba8d8481fb43343e78d7701fa044c6bd8db52ba21bb44ba8650822703f46bb8d650aae35a40e585611b020cdc2a583ef0d2a574478987ab0dda1cec3aa85870aca25d41c58a47079e0c945398b7d13ae044c5b84325889229ec5de89e11726044e19f821702261174192438b94de2d345ac89d316a22c2c5ae833f042e1c1c08984fb07964dfa0e5cd69219a1f346b28dbd1b9103f66bb8d65039603f42ab838b079a15846b48336879b43343e68d650a963c4c6e0873b0aca15846b48679079a2d845378b4d16b22d44348870709f64b145ae43cd8ad611245648a7b13c20f345c9456b958229cc4eb8b71079b0b3403a81130ad50e2e6b294cd0ac20cdc6e086ed12e90cde5b68bcd08922e2a07ed0cd0f9e359422284411af62b1c07e83cd171e1944a66889112ea29645d38aed0e2a2eac19b8b75043211245aa856713ba044c9d241cb9aee43343e781cb158e29341c586518ca235a45d3465194ee22441038aec87170f3486687cf1aca111422094cd112225d452c8ba715da1c545d5833716ea08642248b550ace20744ee41cb9aee0fcc6b284450882072c2b08dc504ae0e2c6b48ca90aae295c4488a590aca29443289065077e2b442249391171617344764ad184122b8a528cb79159229445de8af113c20f3410c8337103b2074088911a94af072c6e282571aee35a4654838b0ac20fcc6b284a3002a007422085651122155c0488a570ca241941df8ad1089254bc5c593bd11d92b46537820315c5295e53d820315e1072e6bb90cd0f9a11142218d5715a2295c2ab83cd1702373c5e094cd0e262a042b2917f067e085416689e71632072c1bb8b831d5d373e86687cd1aca11246e4c56116c137166bb8561131e155c6b2897b132611244cf86671b61291e5288449148d03ee1a0844508822e0c07d8215134629644bb4dc3874643c26e0c3f128f536fe2248ba69b7b2f042248b809aef35dc8664b4995da03945ba496592ca2b9c06f89d6968b2e040728af6966b35ec5a48b450f6a2cd26ddd44b021136d66da8be10fae2eda6dac7cd0f9e2eba5d9c71d1add2d8e5d98b6297e300dc5fe4be997d21f243de8bf097db28fc0728a4697672fb45dd87bd17652fb63ea87c317d9184639086109b63111421f87130c212e163888b849b531c540774da7a19a00540128101021207d42af8d5a9b4b12b4590c3e12b7d2c7658e87c51641368e25180150151368625180151a6602ac6c8c2f50865363e00a8025020215640844d8da9ae422a6c5c4a329ea15842794d75888a11046ba4d01a0aa09ac6804d85950a2f241038afe9b0710fc21b4d25a2ea34922f9c01d0be5360622284410d2643a26bfd4d1040608145784d7d842e47426bdcd7b17e21f0c5db4d7b8f9e1edc5dd4be997da1edc5f44d179a2e0a9c14c8f6a9af335e480984011fd935e61fd83fd1fc135de3e489aa9aeb1a443124d73865243ba6b8c44508822ef452c8a7a9adf1d245504d6d895a31941a982270d4935ae24b8563011535a6222843f0e26183a6b3c5670115359621f907c9ac712b425191af0e721c4c3364d6184c62ff26aacd55134d356e6ad8bb3176e1f145d74d5f945e289c3e28a2a9ab7356c5f087d117d1356e3e587c717b935665aa8b690f962d826abcd570f821f345f84d5797ca1edc5f04d5593561f144d84d5384ba00e414b920a9a8f133c2044d45804e005400e8025283d350e25595369a831acc3064d3fa216230cad7462d80b647d2110c2210c5934f64d1867f136934ee2518015015602a492c94169a6f128c00a80aa960f2b7c1be8b069a6b0dd41b98a8e9a67128c00a80ab075e02a2697c98b13620e244c14d2d8d6653ba61dc4ad09460a0c61d4d2b846e530a693c43f088234963a395249a471acc86f4d2183124c9268fc0990b0648424f1c1130692278c3954d1d91b6442c608c2a726992b7625395268d7f170c35f4a558d9e295205ac4cb00b6068c05a922515b92e767748ea3158a3b020c0cc11173a06040bf8f029a37206c6e6869c9a33176c8024d17a0520a5c7bf4d15865a18a45164d13909a12f422a4d11a19241f492490ca9a1b44344c04cdb89ee13d42a7956299b319a43f68784935f0d644d7477d8e921c443ed877c8643163c504916f28760c8487b4caf8dfa1cf43b24c8587c607942164c6981c627ea632c35305ee28a2631c7b10e7a43e2202c3431f62474c20249d98692037c4ec4c5b87e61a9c16c9308982354647874ba58e9e1e0a5cecb9d2bd63c8a5ced5191e152e261f183e115c92e0e08883cf06692d7e3f889c6967b044c28e4b3ba3d61672595c7f315210fa63358ba4874f0fa41d34a95876e2ada541c3a30041294e0218b9c949f07bc54a49db86a60bc42164405879a1012205c3430816474c7d848f58926276a372c3490f76044ca24884f10ae45bc4a5852f0dca1caa299c715138d0c9619288f50a651a3eaf0868e944348cc06349fb867651124b2c0e501c22722498c9fb140e081c510487597121bb44e340fb843203ea439c111279520ae1a583a9085d206e34e82290d4118ae14093e68c4312f422945f18be218a422280288ad70f3410a833f10e914d6750829f09aa) (ReplayFast.packedGroup 6 0x37c2b18113136a03f40dc812d01be3194276843f002a0074220861281bf037c0dcd0cd00de355206fc0fd025a037c1a981b881bf01bc07e812d02c625dc4c78d7507ca3594013801d01be0d542a68227145208b41628333023a26ac37e855903d20b1c8b78240858f474423d899712e62b2c4c940df9aea26ac37e834705e208541928a2908660d2c4b592fb0e5e0b1c4a08b9706e2260c4bd89fb075e037c4b74325858a4bec4b542f18dfa0bc416282ef138a2b3410b92fa85e30d1c37e8a2908660d2c1b882f115722714397820312822a2c5cb83af13f6037c50142f194520ca41f2921880df35940378557042735a42b081ec83eb35fc53d8a690412298a0f6c99f131e11244c9406f81fa14cc866806f03da356409680fd06ae044c410846b07ca10c461d8db11aca43346de87cb1b7e2dd20f6c5670ab6433403781ed11222bb43e58af683db0c1409680fd06ae4334089806f10420f942188371002a009408381ed16ea2afc4ee41ed8e121f2c5c089e718d2038c44b88e90a9e14645cc406f81fa04b408990cd09560054012806f03da0c140fa8bbb194e159c2ad89f30a9e2e2c08380e30b663e942e18fc883eb0d5c5148c65131e0f9421f8015003a11042b3808b138e125c37686cd0f4d07b607e8357025a35a408982f103da07d4089821285e33194109c891160507b64488a6880df03f41ab812d1ad211dc0f6806f18ca07d44bb406f9ad203f409681131aca12b4255833716061c54192806e83eb03f40968a2905ea267c102897a83db11dc07e8357025a35a40898d6503da144422483371452319417a8a7b04062a8a0f6c0fd025a044c0f6830508ee35a41ab8d650e2a0cdc5148c6505ea35fc53941ed938e03f20f4c215042e2b32096c0fd0ca207a42ab82f1025a058e08989b4825b10441b881f3004a155c0fa81ed06ae00742a5812d0666084c56c898711220e0451f8163140d0e061c0816312e50e0650a89f713720f5419d8111223631a2178c1f3004a00540fa8103094602a42de8183079907a632881130956110c22081e9065e0f941f183df039610445dd8b2514be16dc38b853f16062e8c1be928883d30bc43288357085e0054012838107320ebc4158dbb075e0bc400a81e90942348436f41e9875e19446d48025073635a41b882f11aca009c00a801d051a19240f48a07130a282c50a87090e8211243b4845912ae159c4118c69137107a612b86a7094611041e284f10eaa05dc4b28f3d1e6607a423c8bed02c62c2a3aacfbd1e0628147e043c58ace25947e543998ca20bc469b8d691952359400e839902de07bc0f283ab030e03041918a9f151e2a8c4e08a390e1204446d48a9901c6112421f844108da00e4051883111864dac7ad93711f790e66089865105e235a4654839911220f121cccd3706460e6455a438185e20e0469b90cd0eaa12b4251867306451d5654f87cb15550e06178865106ae10bc1d7882b1b4e36a41ab90cd138e358c38983810f96289c5a28fca87032ebc50e8b49174e192c7e642f19aca433421f8015003a110420f8755070234dc6d1925905e207bca7a808b0eb6125c6ac4381a19a044c3aa8821082a194443a87550ca212b4251844107020b9c34f8b530cda0e0420f829090432f943e58bba8eb71d6c3af8ee7103b11ec84e475bab1e416a1c0c41f0ca250941c081ef0a6600540128b4e8703107c08984ad09461d543398651284a20748788da707011d5620f84150ca20d5c0898027002a00740128d6905ea0bbc17b8ca91a6e50943ad875503ca20746ba822d066604b42a28b4e903b2ad4581838f2bf11d5600a802523f20e048788ab514660e4cafc438187021d523adc6511ad2107c17a94251a6e32a420a81e903de194400a802503f20d9c2af838102121d56afc818313fd0e061c089ff07062a4a1c0c3930702282a07ec0fd1315194607e898b219a26ac3e38113004e005400e8025283e43343e383cd03da25cc4da81630732261a2b5c21912fd0f366a281f312dd0e661f28ad88717169c0de4113822626c486687b113550c961a583df073210c20e5c4ad09560f7c03741138f0e43340e58113064a155c1e6838b0ca22bfc6b284410a9615842b28b9f16d227bc224833b179253345a98a850ad62f5a1c5c5570715194686687b302260c942ab83cd1aca110457b854b0ac215945cc8b6113ce36f419d94cd16a62a045e8856b80ea117409e43cd970e1ecc5c04325864a1ecc3da8bae864b2f843df8bb682271e1c2558015004a0c9408985670ac2156c4f7854f176e22445c38b9f0b662bfc083858f01c63f22089cd69064a044c5b443259ad2072c3c390cd0f6a0c945d38557071615946b48af10ac2155c00a8025020e155c5bc89e101c62d64220854b17260f346b8845d1f7d0f3600a801d045e02448db4325a19a1ed400a8025064a159c2b0855b13ba22445ba8aed020e2afa192d0cd0f6a072c19283cd0a662dd21e6c1cb0f0e155c1c585650aae2b9c00a801d0412081c54c8a7305ea02341224325a19a1ed40e58d6508920c945aa438b895a12ac00a80250aca1c5c550875b07be0e642f4810312650c966b284490e0a1594448854b13a62b8c5a880e3064a23ac28c43259aca11244108857041231a459e8a9706e2070c6c841cb8f0e03f46b290cd166a155c5968d690ac2)) (q (ReplayFast.packedGroup 6 0x1eca09cc089095a128c1e3866d0c9604e41a6928e8273128c04484ad078e26c403786a50cda35a4401864b21e21c84325818d203226c404484ad09460f1c3368d6902721a94089806f10060fbc33982570bee1ebc10e8445087e0054221801d038a2bd42e388210f2a1be4122931d0e3e01c423b859906423174829464b822602244d8806f0d4a12b425183c70cda35a440183ef10161ebc10e818d003a0dc40e28af50f2a192c37085c71356260c4b589d912dd1b8622284431145192e2d48c8904850c864e78adf16822cc41908b2c878f1a944d8806f02260874044818d0946005400e86e10f660cac193835b069a200c40581c50b521f94055864b078d1f960c6875b051a0f040c481bc8c9705bc04486a50f660d34325818d131610fc22089a712f6260c16b82092062409c78f91c320751ece089821d031a090a3adc4a3002a0e8c054828c8dc3063414586e08e431d6c58346e189460054055869b12f51a96089821d031a482234dd06504da37ea340cd3d134d171e10e801d0b8d192e4d8806f01121c5a2e3c9af038916665ee8b9913ce2bdc1908b808ab7267c32589a68a671a6c9a3445d8b32105a089c089095a044c3508221136226d44bf89a713461ecc46c8963121e46e4a30899f1ad226ac9a389830e42087a089c45d07ca03f43cd811312fd1176044818d136201bc22e87eb0fca14ca2a7c299054e3db2299c06f0f5e00740138015004a25fc4d3941f13561bf42a782210a66268c2c3868104321ca449f89411292472447f89050c321b9c2ad95430ec1156e03787af0b8d153e25684450882074a299c6fd00de1ebc21f87ad0442268c394893f239251848c3899e84431114220822083a7296434f4113931602244d382d1031a044c0e9445d92fe262c04489a705a2063425681130d3e074e4d18681208902264d8806f011217640e9432181c6278a0e9c4a3011213c424a818d048906e62218441025214fa09cc7090dfa2bea044c06f0f5e009c00a801d004a04e43c381d3037202240e185dd100a156c2a7941f1326265c2c78320838307041cec21d22a90c8619089010b9102260dc808903a604e43c3806f0956009c00a801d004a0e74402941f10ea153c4cb85b30b1e400a1cec13903a6262c1e881b9011225ac21f8441092e01c403787af031a12b425187f90a9215544d5899713261bf4a2c853313c624fc4b780d701c628244c192e72aa650a433c86750db506e609c8445088229643c384ad087e005400e84411346263c693808d073a26bc352897f0d0a06e4846439d93461e1c221801d088225cc6a18121132e11742cc90a083a704e439e806f0f5e11142208a59004e005400e80250ff61ffc0e98d27011a268c4d5941f0dfa1ca449f8a0907ba214c4b989af12fd09362518015015234cc52741d380de1ffc3fd835302721cf43d78445088229640c6843f004e005400e8025092e022403889a31356507c4b58349049a24fc4a48a0923060f74429897312fe0f8c37089970b1e2544a1581c303a6261c216839d12dd214e34292f2827301bc429889700de04e44da87e710ea262c0e18027002a0074012941f039e465c4b94089887e11040444875804e005400e802510e9022604484968273225c4da806f087e11043f187e715d6239424b808900e2009c00a801d004a26ac4c5941f12fe25ac1a18bcf049a0dc41c489491306460c1a6831101ae04e2472caeb00de1f8c00a801d1a4e02344d5898b12fe2f3c1b8838d071225bc5e98982912f063400e9155043a1c3c4da48759316507c0eb896a90a71fa44da482b864625ea411d5b90579208607e8443088204a429f85cf2a791f1e251844108ee13cca974755887e11043aa42158bbe53d20c6c215136201bc3b4818d05cb1c5c693418d842a26c403787690e2e02fc10a8441088a29644d8806f0ed2269c25684a3087e00540c682e512f602ac339864f21163d449c880e6831b268c4d384ad087e0054220897f0d3e1a0484690bd031a039c7a99259086e436c325899e8ed3128c21f8015003a110436886d505da0bcc8aa897b0156363421b8999133e039c2364215936201bc10a89ab05ce349c36a8d8a85cf005400e82e6842b26c410a806f12ee0b1439386fd084e202c40185d9042e349c03891d0884f25dc162844508821b2c36a86251a4e268c0388d7c842b01bc21382151355109e00a801d0ff6362c69382e79ace023a10ac06f084e10843d78977058a1bf4a2d893f14121da417a82e7134e25fc10a88d923a226d403887eb29ea349a3b4c97712f6080c1028983251e267a10bc4450882085410b897f21d6268a3adc38906ee2b6a3aac4970e2f1764a7a471588f62622387c3ef2431072e1f281ca8ca300cc9c243218f6a0c8209fc0bf027d094e12d82528c6f1c3c647463388862c22309c3e5128d14c61a885308a670e344f4451988762392235c4931b5508b63e0822c88b300e422643dd8f6a0f72218c3bb165510461ab846a87bf1fdc6cc43d58e222d7a1e2c49110a50e661f28e9680df1d74037410b899e042a039c00100e50e060f38190864b1344aad42f18c6218ca163c3f32b6509062529282845b1a9c73441db8386076a0f4c4d10c6d06e60c690bc825b0544ac34113888a110452c40df936201be866806f01be009c00a801d004a26ac3e3941e81bf) (q (ReplayFast.packedGroup 6 0x433400787bb01fb0f544d540df80de003c0138015003a00943fa87e10fee1fc44d389b5283e26ac1a3870101123d644b6897f130e0f841cf408981fa1662037c511001e111421f8027002a0074012897700de0e6411089b50112269c69e80df0f5e1fdc3f8941f13561c04394893f23922824089899f0e3230cc30441138442268c0078399136a007460390e112fe0c7c17583e105821e4407e80c081bf003c86687b9153a26aa044c00f073226d417b87f517be02248668d65135607b43dd899b09da1b72037c977001e111422080df14b21fd45ef8d6d219a26ac089806f1add044e4da94090f76287c2f9899a81bf25dc0118da501be0d4c00784ad088a007422087e125a210d495b8a1f03a5037e256844508820bdc17581d28113199436c406f801e1c7438c82f7088a110452c8399150e4b8c33c83711a660ecc1d88c2b06462a9c5478a8b13fe2a8c19e821913a218da00fc01f2072558485d401faa82550c824400f803e02240378015003a023c00785f7092a11dc353843f088242c483e909b007e534a007c089002a0074037808b011e15744c9823313621c1c0448015003a01bc045814b01be1ebc089800f02c61ca449f8941239223fc4cf801f011201bc00a801d0116023c2b1856701be20146ba815b092a26c43d78477031a10fc8589005208241f44c589a3042e08141fc90e116fe1032089c9b10e0e022400a801d00de022c047815502be056c2b3855d031a1c94089811b0396093409c842c82c7022400a801d00de022c0478567135504e69a58d7f075e24c208dcb39040e2b7a089c089002a0074037808f0116159c2ae87250ac612544d880df0f5e007c0c6844508860fcc19f880522fe1be4390873b0f2a1b6c324876312ae46e43958bc5040e2bea037c0df027201bc00f8089031a009c00a801d004a1ebc4bb89b1038a25fc6c089a302261fe43f187fb1b62507c4da898b133e0b4c19f870512f606e44b1890f12d219e408d838d06ee0b544b7411b8372258447f8b970e7a046c0b1896e83730f740dc943c82c743e44c98da901ae03fca2289828227007c037808912ee26c40e2897f0f5e04e40138015003a00944d583470dfa1cac4a08949129623fc482918102c6262c089896f071a283c4b983ed03a2507c4d0880503aa1d942e4873b0b0e1eb20e8c38d0f5e1bf4395894111fe1f9c4da83d118c607444c9855912d5044e044897700de04e400f89b1038a25fc0b1898b05a625ec3d789ab0dfa0d1c395893f1412063400e811313361f9c4da873d07a21e3433c821506ee0b564c38a8301820af210ac99b0fce26d43d78214822702244bb806f0272007c4d881c512fe058c4c582d312f61ebc4d586fd068e1cac4a088ff031a16f44d0880505aa370c2de898b1356261c3a083cb21f24b5c089925f1326070c43a832911610b561b8837721e2261a0b1c7af135626c437e808912ee0d1c395893f1412007c0c68027002a007401287e90ffe26d4a0f83dd12e603f4a15898702c625ec10a839306e20e3c4b78c850696260a10ac6fd068e1cac4a088ff195d058e251801502c507163d78027002a007401282cd13161fa43ff87fb136a507c4d583db068e1bf4395893f14120f74a1d81b981fa25ca0b1c39b1506279209cc01f01be1b3c693406f803e06344d8806f1a4e1b3c09c4147a09218048124139887e41248128601086e267a07ec5870b1e06e44cb401f8272349c00f80fd0112005400e808f01160b9c3274139803e1c5c07e401f894612b409c801f075219cc1d58d33038a06340a389b1078e25bc7f481731e3d051e21180de803f04e41a5818d05aa007c10a8146803f007c0b142d582720d2c0c68433085a0cbc0078610828f022409c8d27002a00740458147001d08ce0448976838b02244bb89b100de1ebc09c8089038a0d2c0c684ad0946005400e89a715fa0b541f0897b07524a3c336855b133e0d9c8328705130e0e0c3a0896f2aba293c4b9808b12d60d147738761046621cc4ad41398b8e26c40378139072202240e28015003a0b94045835506f606342f8842d07c22bf22f8c3af0be10e460448015003a0b94045837b094602a40aa934b12dd0dee21f8015003a110410a8d24827317dc09c818d094610fc00a84410be2095c1bd80a90c9640941c8871714ea204a325c18d1e390dee1bd85f1031a17dc0b78d83187a3c7412b8089031a10fc8128015003a00e40518835117a116423b808f0f8d17c625684a30ce6360a1c8d0cd01fa357c0bb8fab02e6369c7f3437b8272063480c8391219a01bc0b185f117c22bfc517837b21e22c721c8c18d2032184432589b113060e444b7464f8ac6202a325c18d203211046978a4f065a36948258dcd149e0f9434046118112128c00a801d01161d542798d268be3433407e89df1ab5171e04489771306081c4cf45998b2625ca011c4ad002a008c00e80250882206c2f8869c838b25dc4d382d9131504e64d8808900de1c5c1738d26822700744114089822604e432489b1011206340e28293078d071608981390c9206342518015051602aa089c6a5027226c404481131ad2156a089c7b3065616640e283bf022602244d8806f10060fbc40581390c9208740c6801d057203042d487e48b3302244d881390c9206343ad83c7934e193c4bd4321888a10fc30841c5869a) (ReplayFast.packedGroup 6 0x265c4b5855121c903be06f811101fa003c2518015015202ac0a587dd136a01bc4c583bb19b226ac3d78669004e009400e941f0e3a22d4077878312d6264c39d815f28b103f60138025002a0074a0f84a3015602a400794f501fa260c45a8a950116349a07ec06f1316269c3eb90cd001e005425180ab01520eec07e81210e22044a07ec00f002a128c05580a9077603d41b980fd20b5044e037898b001e111422190190df20dcc3a78986822301bc4c5800f002a128c06f80ab01520eec1629259027250943c2877d0e2233644c187af136a2e943c194f5134e0f444c3873b0221037e037800f088a110c06f82c5131604e43888113219a1fb43ed94f5134e26d41e886f91866275439d874f130e04444c18351062506e6190899e8273009c0128015003a507c037898b058a003c222843f13561f54866812113061c746b788090da218244cf87690dfe109a090c06f131626ac1a187d5001e4d1c4a5918121da22dc4b98987074e25bc0ea8387080d04461b988b720b6419445786ab2871037e03780df131503f635c8c3320c903d60078987134e0e94168897e81bf03d4866800f1866003c06f80fd07760a4a07ec0f5219a03f40078445088607144ea8c3302221c745d281b8822303f40e2844301ea4334007844513aa406461981110386037c69a81210e2236c45d281cb152504860e2844300de4334007844513aa406469a8c33101235bc38c812103962a8c09c83cf0815072e1c2869b15ee1934578413995260e9c51c412195f60e1455740fd81ea433408880df001e111422087ed0fba058c09c8a59039601bc00784ab0886007404483a703fa16dc07e8121135626d44b9899303a6265a044c027002a0074012941f135626d44c3808926be260a0e5c00f07722ada09cc1cb02c603d409c800f0e3a43343ee87ed088a110c0e88c330df20c8c39d8aaf14c62ad454f8aa302be517209cc1cb001e111421f813903e9074e1a184dc83a31114a4d41cb801e037c1dd91ca81df03fc077415f87a224fc50480890f1d03d6037815f131603d44cd415f801e1c44089414b87762a42088c14b0222044e089899a8223003c2228443219a27540a5800f088a110c088874f0df104468668111001e057c3f689aa82bf057c0b181b9038b25ec16b89a6837340644bd8375130d057e866800f18660a3a088c14b001e0444866815f0296044486681b9001e07144bd814b022243340378727001e35bc8e58808838b07147849019186609fc7f441c584ba3c2c6198275201d044639381108373003c06f806f10ea03f445a899b13161ebc0078343039e264c4c18f2512e61c044a083a7172e261c1b9830901ae065c1dd87771055052e0078711029626ac4cd90cd00de1f544c5414b81be052c007818d8e3a260a0a5c00f0eea065c38889ab01ae003c3b987750f5e1c6437d806f268e0cf44a08b9705260c240a58aa3070a2ce20a5c20912f5037e0a5806f01be07fc007896f088a110c4ea8b7a8297266c866806f01be07fc0078015004a058c3ea818d0206052c3e1800f1ade4d2c519418da19a003c38d811282c701bc4c5411180de003c6b78b6281bf037c0138025002a0074a0f811102264334007815f888a110c4ea411380de262c00787c302750446037898b001e1dd438890cd01eb1f544d540df822226344b7406f81ea01bc0078027002a007401289930226070c0b1815f113229f41a5861312d6035c4da80df0a6210bc4d587af0fea1fdc1a489a7283e022437289970a86263c26d89a50e61037e07a800f02be0d2c30989b502c601bc4c980df12de128c00a80a90956110c220832f07c616ec4b9853f08ba265a0afc113001e01bc4c9871b01be057a0b1c113001e01bc4c9871b01be0eb40afc43f002a110c0128aef0a51044e00780df12de03d4251801501522dec1d8897b18560c8a07ac4a3002a037c05480f508561084088cb7b12dd03d600781110e3635bc4da80f502260bdc17a800f219a1eec4d58d69288607d207ac0f51335044e0af80f5219a044c4cd415f801e044438d813b9ade26d207ac0df001e10fc22181110e3614a4a218d8e81bf003c06f813b01ea0f7c69d91aa81eb03d44cd413b81ea003c3fb899a81eb03d406f91ab001d03f607c80fc82271efc4d340f581be003c1d984a3002a02ac08891cd0e36044c09d94db01ea26d209dc7e1232210ca07ac0f5134d044e00787f51b4103d63df89830112261c47380f4822301bc4c940fd8e3603ba06fc0df03ca07bc0e1800f076605bc0378993079a25ac4b989a7239a1c6c07781111306035c19d813b10ae252c07a87af0f7e44843a489b481eb003c86693470fe226aa06fc1e503e6003c1d9816f00de12ac3fa8993079a25cc89091cd0e9e1d244c18a91130e26d42db897b0b260de48314023888a1104011862480df01bc0078445004e0054221801d004a037c86680fd0e920e6407a941f0226269c3e886f902971c444d541138cf2003c3a4844508861a4437c89a30e321c4438e899f1356260c4b49565163d03d600780fd01ea25cc2d28997022e0f9406f92d10b0e1d24037844508861be43888a71135503f606f90cd001e26d408989a70f7203f2089c00f088a10fc08981398e325242089c51101be044c4cd8d6500de08bc21f8015003a11040f684ed1ad5046e1098d648227)))) (q (q (ReplayFast.packedGroup 6 0x8e4452891511ee14bc37485012a0618621c6c13523fd084e31e88ce839b433c27e8f948267135c03f8f9523763dba07ec011252d00860108b9500423d1c1628649200a025c14284c101fa19e431f86c722fa17dc10281cd20fa3b947c980311286213423e838d042605bc860905d0b823804a4791ff0346139411c8231108604cc52081dd07fa0fdc4aa86bc839b3b947c9838f2522006c0e68b72840b130414291e681fb0a1480284d701fa081483e90cb1dca3e4c02a838d042e41721c7cf9311b6442c9f2438dab1a03a47e5420589fa457484040fd850a401426b844708f203f47c990cb1dca125c02d95f5007e0834a768b730d4e542c69f85bd104a22e499f94af276a1134102812f03ae14442fb8e090ae61fc43374379842e3ba2106c03300aa11e426188dd11b6237c45d88c304964ed42269301295e4854301954481fb11e421d84d709fa3ba492c803f00aa011c7e79215255e209a05ac3f916d5008601083791e8e401426080fd016a0a1c8a940b5898241f424991490082025c820905d1f960e14689817f1f2643042e080b481fb401407e94cb1dca32f482090cd08fa0154018807b0b8a4ab49c140fda0fa13047728cbd2082417401880fd04da209c436820d041617dc18391851f950e1e1678df086f744d419b437980420de47a384c120fa432c820849322922f8c3598fcb0bee00ecaf4888d102e08bc4228af3129a3e4a1bccee521964104172c6b303950086802837906f63d1c1c6863f08f241040108f9300b657d486082e523e60e1c86640218082130402e8a1b22a6484ca5580c326c200840c8905d12760fe41b189db190d0e3635386c329da236c471910b10d2410486685c5071a4f947c9438d8082286ca55819914ce41721c3c8db0d7653b21c2c04120bd0dee22384d7092e091423c8cbd18910de6865847906f24dd4820437991ba21f4af4904086eb3ba43598ec086e74fcc16f436d8d8e0db20fac1f513f10db6141877125a50d2e24981551fca26ca1a4c33d0b09003e0078d1e868f003c3474127801e049a095c00f0255086e007821a868b003c5df4343801e4d0219fc00f0d310cf6007874c866f003c25a40ed801e03b2014c00f00510cbe35c860c86432cbc41f431f84c23812189c05b16190c264f691d485ef0a5c175424d860e124c7dd824d18fd087e23c949d05ce09a410f42f58b7e230450684e285d70d8c903883f10fa093a173c47909865274300803f15521a9ca6342e58c7e1b0c08542d5898611e401f9447298e113416789c285831d641b642a986c6237446d886d115250dc10582cd07290a4eaf488851a5909fe46e827590fa57a2126c523063108ce31a929284431ad43af94230129087e7fc906282d723140b588c881b700c446e88db11be22ec12580db0895085e13081ec842b0984754421388fa47cc46d4209a47e28820fac4af146907be1328635055255220f6c2a707a638120e9c6f10b0907463b691b083970a6411b825914790716391834d062d06e61db8ab0831b3f7c5f141638e3e2c6a040c635227e22fc45c881711420204406415f8f6e1ef4663413b8c621ab429a4139a56244f2090c17d0b82538208dcd732971044e3e984048223003c5ab95e10f5103f623e912881f712dc247912e81eb33c440540f1846e411a077c4891a9903962618b732546118a06fc2631e91022682086ad219501be82090cb0d5a4322012d425030e24ba011c29f003b00e4905401580b609dc8fa400f802a00940118993001e1c6c6b78163003a103c86640258aae046a011c5111aca008c00a80250aca01bc0f6402580460054012854b011201bc2888163003a3594866899f066e11243de8b648113007400a800f088611043a48a2480df058c00e90cd07b2003c38c813a804b008c2888015023615ba011c163002a15842a4856300460d041a189ea8047003c01280230e32267a011c16300460074866800f088a10fc03787bd29222f12037c00f1ade087c5e6402580460054007802500de039407189b9086208244e0406f804a035c007806f15f627ac38e80e114560ee418c406f82c6007486687bd0112007486681630f7a01ba044c00f13922ecc4f9406f803a003c07089b512de260c3a48958804b003c01289ab00de06346b7406f803a43340b187bd1369009e1db8a90804b26ac3858163004600748668015001e1cbc4a08949172e460c104870d06e20ff41c38025143210c454d4025804600740078b3d15222702011c01d219a01bc007898b134e008c3e989ab0e2235ba011c01d219a01bc4c589a70f8226d200ec015001e111422187af0fe61f7c0b1801d0c2a008c1a180250e3a269c4da8d3d07a230cc37c873b0f1a258c8dc8fb10371009600a800f0fbe26d4011801d0c2a058c00a800f0fbe1fcc3d783d1004a071407a8743134e260c69e8532804b008c3d78025130603c40b183d100460d0c00e8615002a003c3ef87f30f5e269c69e89870f1a4d1c93186e7127e0e148e4897b0c320e942b5402582c60f4401187af13060d0c1b992628047005400787ef1355007600a800f0fbe1fcc01189a2802b003c00a84a301be02ac05483bb00de12ac0138443003a0094220898b283e044407e866919b2052c4d587af0fba03bc4c18089268e1d3c1d383a5127e37444b985b712fe45bc4c9946301f6) (ReplayFast.packedGroup 6 0xaa61268239208109d62df8bfc84ab18fc51b424d80f23d1a11cd1cf282508c61468c0a844309dc19741318b7e408a05bc845052e541203cc07908f241f405b8131233e4322098c09b08b601e4010847d1dca3a940c4804908ee0e4c82e90411f960e840858f92816f01e423e8393026202dc7e5413188b6026c098802083df209432840798136116c03c8020826319240b240b7840a130c21d831280f30de405b8ea50312417403c80b71d4a06241c9824c80f302dc02482a904aa0b149ee915d04ae088405b827500aa00ec261843b0196029c58694c3102a209c46e82390462205c03c9481026207ba13ac03b08763b1c065836326062c9c149804d00b62e72110c0b704aa457412b804927ba0aa41c984c308763ab47d7805506c600c431a93c3014e4c0c11085750af623141498fd11f924c047e785d72579095615480b704ea3b9418a825484eb0e4c7d482751d590aa605b8049072610ec15493dd24b245748328ee71f9a095c02a802f01960d8c1da82e7902a127c9ef42a986f2432405b8049097e0e4c261843b05460b9c1548049054609560178055019610ec695825485533b047638ea302f2096c01d830705520e3c1ba84e0871f0c1c01d8363068a4bc42ba8367076a31ec0268319256e1bc4376858485cf01241518ee5005e016c065843b1a96095640a9019102e0d8c1da826104a9042e01d843b00b6042c24f83b4816f02dc83e42d582924eaa151c1890941086601d800a82cb0c54a4f40b78136116c05b80208267010426094ab01b7064405440b7816e059409984d70c92116c06d82059fb23e4a0b2c0b707263f2c01e80cb00b6130c21d816482671924976813318420b9c82240db80e20e3a05bc397043200cc02a8393087608147e680cb01b62dcc05b8f951cb6430c2bd85bf1032530c8688519045e54fc86740b7887601541c98fcd01b62dcc01982a3016e0eaa151c43b00aa0e4c7e680db16e600cc12b828120ca0c1c8bc800b05aa44e2102c39704320de41d2805506f200cc94c9259001a10ec1d38f93040a4adc86282a320c50e9e0659299087615ec1d38205075a206428c43ad876a41821d3c3b51ee90e960658285006602dc22693b500aa10ec06d83a716e50e5e10c837901960e5c1d69042872f08641d283790982032c02a803308760ebc1d6903f1ede4a6495b94dd2032003414a80ab04ae0e5a1d7c43b00aa00cc2bd83af253240641dac17901960d8c4088b04875f032c1d6c0331a550e961bc83a50196015421d80db29da2dcc35383ad11722e4469f903f155241121d6c03300aa10ec1d5d3b5089a0e9e00582d4874b032c01983091ff206949da80e118710de61c98fca85ab20fc46288dd11e653b210cc21905aa4c6486442d587260b54065803d1dce130492c8285241e4a64006816f1d8e0e947718e5b1d46016c1bc86c722fa2aa48f643a5858a10ec184832517390c2602d830885ab3f3498c8eac843341041c984d708760b5403f92990982086490292b729ba003402682950156095c7568ec7007e032c1cbc36329d5086626b82d500fe130494c839304320104909805d22a605bc8ba8257045e3f2c01e90c120ba15ec1b1830716024d74105421989ae01fc260929907263ab4763830702f209b401f8ee30af608641b182a91dd244e45808b73068a17dc43095a1269222ac3ae839685ab3e4c772804105aa032c01e805b0876463c005883e85ab0e4c7e684c10156095c16a439f8e1655b21c9c09b08b6011c1c98477004206141cf814d14da294c0498fe500c252d432a8242873f11dc26b845b11e21d1a1c9c39320fa026c22d92ab00410e4e26b839f074a4a147c983930caa0e94864826920b90e4e1d2839321910e961cf809b08b613042858020873f0e7c26b845b071e43221d1cc211f250e7e22d809b253e008216ad18f021600fc41f88410c7618f416a88bb118e180c225956d26e10b9ea4e82e71ff240fa1cdc583066d0e66840826920c10e56acd90828727308482043918b06191c19b4385a1021acc810410b8216463a190c07f1f390bee42d925c8527205c8a188e1122e5204ad18477251909d60188eca843f09d441f421989860a4a106c299114d02d605a904d07fa40620dfc03b054506864948bca81cb00c402a847d09862b3c0728b73026a237446d88df041a22ec461824b29824ed4980807b0c06244a04ac2e52119008601080951e8d029e13280a68217096414b8fea812b401404a90c9034241f40df904122ba095c140810b20b9068623c91bb25da068486586a70d6a099402d847910f60b9c10f95f52abe0a5481f90c7050208bc17d41a1898611e4aa7410b86424f9204ac095200a3e4c26b928520fa4574af890c9017e410435c84c308760a2c085837107460eec1d783b521961b6c6458cc319064edc5468c950e821c242be861708025232085ca5b070a0a5423b9549110a138204ac4c3200a4324772847d00aa0e447c981a12bea0254a4084df1c4e430435390cb0b7a433408584af2126086451a43919dca43240188ecb2082015423e84d709fa432c15982650c6a0e3c83e915d0502417411090cd0d964afc180822f00f62cbc413438f888e180421b8497193d086629581992602242c93c41a188fa016cafa80310986236c46f910b1186092c5f3819f034252b4980933f0432)) (q (ReplayFast.packedGroup 6 0x10140b990c105fa11fc1bf42fd809e478c17e837f802e41f217ec0b10e8a41020b9c0e5080a3d1c2218f9321824ba414a82fd142620e4447837f247205ca1bfc5bd06fe10ae65e9041085643321bfc0370d861e6465e904106fe0b6c82e83f30eee201a0b9cf9302e64ba2221c6c7088241f425e8f9321820acc1a2894f0b5e4a52220d3fb0e8910be00b902488571aec8a74173852a05ca15ac5370a7a07420b9c03704c6284c0f88173107106ae349915482e7126c8714017a2be121400680171a25039685880e507ba05cc26080412426454c50d8a5b24e606ac14382b51506459c217926908564012217c0bf24d240ba215c0bf20b224ec1fc836304860d4c64341739e8e10ac072840500ba4994246846f0a5605cca09883111ae430426285c12a6505ce20280e500ba3d1c215848d08de14ac01b80bf085e13142e0817324b60272217d265207d10ae20292651e8e0394202842b085e4012218cae1018110be02e848d08de14f429b8cf904de28c45ed815b03a245540498199052a08bc8a786bb21ae2b0c7ed442b9e8e039420280bf1fce02fc5188bdb0332411c99e8faa882b123497540e5a16203947c9440fa2161102072c42b081e1014072841524ca111c020931900c6066c2178d5d20ba43042189040885f130404b842e88830a5c9a6442f850e10ba21fc48d08dd10c62e0894510ca299a215c40f080a10ac83e442f8c7e4e041e98675067a09d2216c4c9034617042cd442b812e010421584871a2510ae31f84c1012e4e040208063090e11bc55288f10a7a0352207c40f1f25109e0319376881f1014932840f082a3d1c210cd972181103e207907c882b0394802440f880a018c246846f097a5544a3c440d84c2096480c440b852e068c44440e581ca101e923840487b3056c24983fd24ae46f4030805f048614fc64642b18d8618fc9c083d30cda1db413ac3d90b0a14246a840e581ca42c20fdcf8d216e069475e40e59f260ac47a3840501ca09d42468cf900c611bc29e853703a2499401c90412182433413781fa81cb039483e427580c61b1c13a42b19e8e10140728f9320fa49941319365106241749c490c083a32a9436185dd135a0744ad2427585065314158893d091a49da0fdc6bb04e9058e13786bb17f903960728405097a52c4302860728f2121c552806308de2734022816324ca4bd4283815b0a7a23d42a0824306a61cb40fd81950ee203d420388292199101e31f80d5270110161ee909a87ff121c8898bc3154a4492072d1a901c90ff602284930a3e1882158c2b1082a0bfa1fbc15b261d090631f8241066d0eae8c383ab0f52346a072c045097a1b1c249925702322fbc22989f10c0a039488442e7897a0c64391860726e5039615880e48437086c121403b80760d8c13083b501960b9a184c5c32a550bde18489450006466a12dc25b05ed0f8e11a83ff05b50f7e1c8837a835704cc02082a3098206ac1a243dd804242c2070c0e11d3d0f6e0c4920e816f0fec05b93d487a7461c1e943d98b0a0f9c286802887a7246c2c286f10c1d034e069858487a3246c19b43cfabba1a7a1e6c88303a70cf40e9877e8797176442a43c79d9240621dcc401188d0df662b8c4306fa31120d5c09900ba296c50d804124260ad40c89205035603561f380290a1a03521d7c3af1dbd0ede260804701550ebe11b9038875b00847c643ab865a373451643a78982454a1d2cd531d810e8682086bb219907d686081f521990e6e812807f1ee50e5e12e92a0872705f47e7438f817e3e4a1bcd5b922a90d9635d908e8627354c82442a98c7e1b0c34e42138af2084a126d1090f3e25e20d6c643073505ae31c9534823312f456941158bee1162072c7a10d4502be0ad91bc8043008412640878d5e32ca010c021015e11e407380390986135c21d8119022a021c02a816b0e2a039444e8461106622ec2e08e9f08b2456c30195751049021e0578119035a008426b80af08f2039c08a8d9d010e20cc46e8b7328ea17147718ee71dd253fc7754119a00a008408c80ae835b098c9b2411988f2039c0588118815f098c83e80af006e487401b80af0042027c41988dd1062230c26184d7040a3e4c23e84e1275e04540f894750d4e185486585c521820acc3518799219902be0108263200a046402d8037013e20c488580af1dca124c0d691d52181046601b82051f26396c860826300aa11f4261809f03e2478430688310b7e08bc46190cd260254fc2c48119219502be23e80ae8443119434f412d8d5e4352057c05b006e10ec05781772345046621d82a880434104126831300420de4261847900720884a09826f107220c441993430c1a4dbc40988171186237435386bb0bfa180c1c7812d200a51d486590cd218218fc3cc82550d3a0a5430a824f08c6117c1b28118825b11e49b784c30492432c7c9805d22aa0a540608199240a4d0c28885bd0072056c90190cd21821cdc1bf8ac30ae641740968fca82330464891438f89ae0c821bcc4c3004211e401c826f1a810086010904085532284461867a80430084a098839102e57a415490ca80f321f4521402180f23cbc22d8021055201e41bc8f530d66054ca448e9c86f30aa403c8efd09523d4a154c2a920f90cbe35a954c85530934154904106260cbc7c94375a4ba4302197c493008a417a189cba91dc9) (q (ReplayFast.packedGroup 6 0x1b5c99787d5199109562e18ffc8483309460d87cf182508b669c8c24841740fc2df903484133f8c2e0903e83e3330466287b1198507866098c230f7a309a071c0e303c21f4c3e08cc883c333043de8cc483a7330c66087c91929074609a8faa824b0494014417382e6353c68782cd1a6105ce0b982d1059e341a0b9cd0305b234a20afcd0502be3a0c3e98e6082bf1f343e587c51cbd0566a64815f271e325a098cc5702b23152093c3f10221045e65187b1194d014602890be81cb04c482640e3992a325c3dc8c9a81b753c4ae340d598fa0b8c1bb838918f5033e1f883ed0d41029638d91a480fb39942fd8e63045a1f147354051a9e2402a007d0b1080a003c0728ee4801f003c03e80d500a101f601880a500a2003ca6582872b1a130407280db197a18fc7e590cd20fa410423f8c171f265624067900500fa1714200817103c1036e02884c10c7e025c05283370722003c143958d0d8e0f6c8be8c9d0bee1de41bd861f0d3a16ac9ac804d06fe033c9b440a581ca3b941ee909b00a2003c05280d5809252aa067cfcb026a4012052c051001e532c052958d01ca32f494c907d074211fc86084c509c23f2c802813526f5029604b84c12456532c143863f0d8e0db48be8c9d2bb61de430f860f0df20124282827508d24e52007c3dd001e426a035c29705e9005e0348016801f03940078ee4802f4bac2a48474801f01ac00b80e500a2025c260922b019e003c06a86c3197a091435380a500d60e4429c8d5101b605cc08b877f22421c442b680e3032202b208bc051019e003c06a86a70d8603942608cbd02e618fc33a85f720fa103460c40db858217442d181911421035631f80510982025c91580cf001e01ac1c880db056a0b042c080e50a72091465e8d5101aa0f3c2fb861f11061be48908711055217442b680e3829202de0d987a30b710296035801700a202941db8669019e003c035853900a2025c260922b0582039405286c3197a09143538047006218fc05b80e3030a049ca3340e38866311462b8c47189e1f3c1bb9068816f0b0402380d70062130404b85bd0ba2168c1a184330156038c6268c4718b230a405b84770ac2158c08b80b502be0a2462a91db17e9036e31f8097098248ac2c0839104aa1e6434e881b0c3e0ae437c83e10ee6200c3898882814b014404b84c124560b0431f80cf001e01ac2c0839101ca14e41228d51079e187c37c8527014a0ad465e80d50bee220c38882a90ba205442b640d584ae306405b8365085d029612a84f90c8901ce438884b00e501ae02880a503e2039402884c1019e003c0528049245e036c0e1863f012e48ac48d90a50c0e0c6412280d500d601b41e78469272a14142c287530eb21a8414a82b909f20c9c1f0833d03a219cc39c825703a60df462b8c29188e4b6462a41d3846e03c41e382eb1ee5035613a8753090a1a7440d846f249604ac06a40a5801e033c0288097098248ac07280a50d4e1b0c0e983d329ce32f40b9c031024f02dc23f93eb1f2502960b9863f001e033c0288097098248ac07283d311064b0419e916d03a616143b985050632049c12280a5057d05ce00780cf00a203940238127812e1304915863f048a0f4c441833d22da09d403683cf08d232f4071cc45189211fc496400f801e520c028800f01c607c40288097098248ac034804904ea1d4c31f881b07ce035409584851a99038e917800f80a2025c260922b04160904007820b0d8603940678051012e13049158069048a074c093817301c64bc49748c5706ce1a4c62292eb08ea0e0c2a4906320d216fc627412780a2130431f8097245601a41e9820b0d86074c33a800f01ca033c1228cbd024e56140618c090656029406a412783223022007c20b0d8603940678051012e13049158245253e10cc09382b7001e1604ab786230c3e1a4c10486f9061a055c39a835e848301a497489390d2654a2093c051253e011c04b84c100d2030c49c843107ce049a105c0e5019e014404b84c12456091431f82b104164e74120420b812e1304915863f07a6082c44192c1014a0cf48b685850de2141418c82bf85fa05cc6228c4b057e310a17ecc0f183a081c60442b180a2011c94f80cf012e130491580e50c7e082c120c2b7001e0d9c12082b1056b19c48f295228563091465e82a984ae10cc15485f71832311c6228d7922c90aa6441877f0e22314c6238c4518aa1f4c8b2424180a2025c260863f0f320aa430f83df0ee6220c3898cf6841701a404b84c1245618fc1e982b1079907c68ae8667214905ce11b9040816f095c7be908f20a64094264804f016d038e82e8fcb02fe4012067c051012e1304915863f0d8e0a14a91833d0ce21c643bf82410b0a14141e984852729014e1f892d080a342c40728ee502e63d1c202805100a641f49178bb91f95014e027847f0882478c820405182e63d1c20280e50c7e01447c9809900d2014c23b93c91a9a41f491791e91f9615d406789bd200a066456282b5129e0a5421540539f26014c04c84c5006e18fc65e904120fa09bc30684bd23d21aec87e90cd0bee4d24242876d27924652029d3fb1f2501467c984051e8e05cc22080e500d211fc2628037197a4104a09826f266e478c4ca883903e24d0c028888f10e21704105833b01c61474427885100a62e5c8aa870d052a0fd416d41739e8e) (ReplayFast.packedGroup 6 0x11420683ec800742c400386b92182131480285c127a6043446e800310b614ea003d0c121620dfc0038417014b00847994007882e001c13893130d720a3471085dd22d23bfa003c04501b6056c24384170d7213142de84b11e9a001c1938429191a1cdc29b8573101620248c98cf901490f9e8b48efa800f4c4c77d804501b608bc1f38f4b0c62119c14f800705ba4a74445858d119d105e8d48153004213142048f8287cf124c2de806319f211bca08853708321e6c1f395a510ce0a3c3a58e2b019e164c6ca440d8b823c3a1fac5c120090dfe85882450d720dfa1f8c02121350fb69728cb287cf2754ad243e1876e3e321efc6f10c150f766fa82cd1c190f3625f947929620ffcafb405180a232ca1dbc4d3081107169ab81c501210ed61b9908487431214443939525d617ac7ea43738c02564a1b6cf9b068313242044307851a31aa16fd26f0563211c43f4279806e09e4a5f4267827a42c2106c4bd296257dc70e41d387fa495408c413d82361e242df86af0f5e003c09e8b15198904f6357800f1966008404384bd0f5e04f4662878103a504f61b688910aca155c2b0820d0a9638fc6748e731cde533473d8de900ea04f2106c5570ac211420afc03308fe531a043c15f216e057c03587af00a21784007808721a9057e0af90b084173bc43d28753066d058e007904a82bf16fc03587af001e178408d87890d5e3a043c08b1506da057a096c9451f3d01ae0b190af02c601ac007812d20c6082c13383fb218a3d1494f8fc902f20c1c12c820c84cf003c0358163025a082c83190c50d5e40fc7a2828524b200341b182612a222aea105d0630136105c10586bb07f609cc01080a11072223c16f829525d24262105d06320f6431435784c704ce33ac81f80bf1dc504b60b192991e9e058c007812d20f600e435d825d241a20e4419888f124e237486a84c70c720a641b99404825b0e8409681630f5e003c1da903f0506107c1e6820b098e1e2c1b881c30f7a1f0c158817704c633ac1db8e291c42159466e834123650f361318e0d076f0a0c81f43b5a0460a0c1318c6a8743058c161c00f218904b60b1800f0259085e14c8216849301e44914163a1620e8408d86af0b7e01ac3d7800f05861eac7788b15287e09240d7894f02c6008476b4163929e1344019847f0042531c2fb88830cde095c0b18f32874301ac3d7800f05861eaca1f81af129e0df6010906c8633123453c42c3876e046a124c7ab287e06bc3fe420b998a1e04a1f82fe837f02fc812416388fe0922039c30704c215ec1da836302f22c04430807310b9046e00790ca80d706fc035811b02c640dc831800f063242e20b1c06b0236058c94c8f3e82c701ac08d800f217206fc81b8f8b250e41da08dc06b037e058c10582c30d621e242a787af001e4a6482d83fb06fa50fc08d8e6686fb38e43c08e34858701ac0df9034841701ac1e7416380d606fc0b1878909a2082c358854f042f18e41e695e8841706fc0358f171eda058c43c901e82c701ac0df800f207a3e3c7a194131062442c14b920680d701ac7c88163001e06fc03590c50d5e0a7c15e8c7682c7003c0df816300d64314357820b20463dc4263802109c640b446f92471d8611fc027914b03d901ae03582170d5e13142df837c842f06fc10b8f6e834318e415381a1063d085e0df816300d61abc26285bf09c6237443e9299063e4062035c163037e003c7cf90450d76131494c806b20c1058e0df800f042e058c8628f9105864a1c7a242c3807e1abc1058d611e35058e2df84c5037e085c0b186af05863dbc67a8efa8587085c0df81630d5e13142df82c306fb09fc27142c3842e00fc0df81630d5e16fc6b08f1882c7003c7cb8f53007e16fc0b19044842f06fc007837d279e420435784e311ba20cc10b902328263cb210bc37d001e420435793cf09c6238449381bf001e345c98841bf801e0e8426083db2632459c10b905b20ea10e416190b91f163f0c76e804f037d0b0e00790b51f120b0c76d432581960c92161c4d1009e18e41308caa842f0e8426087af001e0a1447c931907b6085c1619063218a1abc1308c6a858713043d7800f050a23e490793190b7e0f7435787891d0207cc18182ff043a0b0c12343dd8b7e3e5c98c92b31dd1085e1ee8f7b20c6422410b8ed087bb0edc8404217809e085a1e7c00f21790e861d090b0879b24a434543a1801e0f341d08f4f076e3d4a1e6c00f07420f3486a907b10f23e421e6d0cb076f1abca6a43a18f5e1e043d28b15287e1bb40e9897506010e263a28f468707372c5258de8847308e47c6437f997a314a1bbc37721610df62df907a86f7537c23a42e3a6120dec62d82e286f732541668c7686ef1aec357904a86cf0d9c661436d8f561e9419386ed0e710d9e64a838919050d9611b8ef2868711fc559411385a2044a163c787058d02ee12f80ba8677173466d43198d62143a09ec33b02790c3643b8ff485eb135465f42c78f7a0b1a175d099128a3e0a171c2cf18e50afe79981771f7d0ae637786f30efd0ade9a58cfc856b389470587b71c450ac601c94e0822f045c652412b825614fa12acf3501ce41c206dc063091a4662028c05101b6095485742a985523dec0cd8ff2855306940ce8f608513018c2468aa52945074e0e982890f9a1f4c6634289992e1f1464c42759666))))) (q (q (q (ReplayFast.packedGroup 6 0x42c007805682171b6c349841481eb42c41be807900fe003c02b840480f303d47958f79021601e4840410ba16203d47bc84c91e56003c204908a81eb3d1c07a8f93250e432a07ac00f1f2600e4a8790c881233e0c0108091213d0396046809300c2090a04fc789042d01ae36f800f0db9015e902815b000212349748d4d25d6109c04992f925fe14dc29e86dd0e6e1bbc2ee83c88047018c246846f0a7a2a944d685dd0a6e11c467c815b13aa03d439b824301250006000802300d6015c04f9265027a40fa035c09f00d60004011800f00ae0ddc98983cd008a499406d813d218a08bc7a7914f053e3e4204fc0230002015c932810a80d7008c000805724ca01aa011c023085640e4011c09f02a6008a04fc001013e003c02b837701c9027e04f802302a63e3204fc0b10002003c02b8023021a4aac18a905b057a027a086cf41079e42544a6883f1066504a085c267216d008e000800f00ae01ac90280230d76039601082bd18ee0a5c14c8f86812309bc95a84770121008e011800100ae01ac902800f00821304151850b20b60af47c4809f813e0a7c3588c76813f425c0858fc68047000402b806b240a003c7a083ad20f2425401190bc800300048d480e5013e0432072d0b3013f00040b280012352039404f842a81cb40e404fc0570d6e09c41834001813e412404f90252162015c35a809f0002491c07293d904ae40ac01f816681cb1ad43d790190f0a1d7c0c1409f80ae42c4000907d248e1aec0b54001832a41240ca81a72162015c35a87af000206fc7b540019e2a1324010901d24ca408c07284e311ba236c419910b0476027c00091d4834f065478e90b1073600e402b80210d6a40bc93290470b7e09ac5fe4195832a42c402b86bb034e3cc4010907324ca06bc84341a7832a069c7a841af898a16fc67a41a7a162065402b8321021a499435d826f00722ff42df90d2832b069c0ca8f2e834f42c40ca8057034e008435d907124ca06bc93483b5005633ba0d7cf7b006e33ba0d3c341216106560ca92852162015c0d392651e9e16fc1f341a7832a4a1485891190042308477c4195a1624a1402b803919de02ac932836c8157008405541838c0210dc743416b86e60432048c29f0d66504c8a78831045e442c048804d2261053635990a8804b053402184930a4a11ac1a58fe5004a041a096d265205d02ae1a08f8280af42c402b809d8042571202bc057248e110402b84c1242606240b7850b001e02740559018818f0d8ca8940ab915a40ac21d903f208a55c47d4409d8882015c260850b2426062404e82e721620104055800f002604641ec8d2320d219ac0f98366813b110400788ad2162015c04e84c124260624285905d02de031c010906d213210e419240c79f663f2421c857b276d0276010909e80f30a7c31c825d00f2567c41f83ec80af11040ad805702a6031c8268f55001e42fc01090ab2bde08bc04e90de818f054c007812d018e029479e40c78232181c30284bd22920ff406380210df247f415f876d0ce6095c05082eb106104b6249815b023257bca5993ec818f12f48a481190c0e18141fe86f923fa1db4339825703f5027635994a51f31015e02b80c71eaa1234220904d001e29e4007908f21be4a1c7d040579e8e410422080c721621774246800f00ae108c3bb880b100e1ccc39b878707d62f6c0d78a79057a05bc04e908d1a2e1acc63b409d909220e4493812d21aa131c04e412d909220e44938831098a04b404ec6b302d5015e22080c72162003c18c80c7088241f40078bdb2196430401c845b0d66131c0c1809d29c220e4418888f124e442c82e8f93226249bc139829f00b2015c0d38593282a1a34345889f0bce244430d40c787e2110406390be804709bc01140c78bba056c063819508463d0481c815b03fa066412e8ebc832b06540fc81991e7a40e482d82731d7906be18b83c0818f42dc063818707ed031e00781c105ee4a2c02e81af0832079457a80c6835f017494585dd02b607f40d791930e6e0e7412141c1808617740ad81f903fe477c20c8bb11d6e0da40e089ac85ef416c5918447203e3ca48358f7704e60bda223cb231f123d049c98848888b3a54050443f80c610fa095c91b15d1004e1e68041012e17740ad9257092646f40098061237e04aa1dec07f2049030e211935500ba061c061828d0486455418593d7077a1dbc1b7444384fa2fc2220c003208110be23f8bb488570084815441f88ee18549754417a92a259a09cc5c102711036885936c87eb49b448b43ad875a3e02001c003219104e609c940487db0004898437f859e0072001c00320fa42c4860807f06fe3e4c1fa916886ff01fc858837f07da3b942068f9287db0084923909a825715cc0958570856310e41588ea087c310e4158913c8257140c095437f9e8e0f841bf90c1098a01fc2048f9287c3000c79583e106fe1ae486084c5000609dc01b8cf50c1a2d0c23b83ed29d228c4a388fb287db10247bc43e186fe43041f0807f07da3a6c77d840d88fe30821f6c6b9098a09dc6758ee487c3000c83e437f8006430483c807f07c23d02193c60118a1043601090a68007000c8644007831e1daa001d0b107e2000c0868007216104361d08002800f121444385f70d72097c88e891722863d8c7c94003a162000c0528003000e0dfc85886b92182) (ReplayFast.packedGroup 6 0x1cc1ed90c880e702040198439016e433c83090c5253e01cc7e740b7a5d20a54a8d842500d2544449c80812a1a025c019847f087203ac08c84c1241e079c31c80b72a1650fc9e289cb02be2374470870b119e249c2ba8689066e18542f286410c860dec2bf873504ea431c9f090688233430c83293e11f9903ae94f815b2186095c31c80af8af63a9a040c0212136020486592e905560a5404b8439098e4324260956f0c7218548a885ef09fe0cdca858e8881030084040806b219102069ce92b7213a003492c4061803604cc01d90cb08fe4bb200dc061002e00ec7c98081015e135c007847f0036401c9288fcc8037006c80240af80da1324019804f08fe180489f8343298e22e411786b522164d8c14a8deb2199020626b800f219202bc23f80810502062c1b040818102006e264847f0c0244fc00d88b9117a442c46f927a8103013c264803308fe10e47f7827b010102be26b800f030a02bc864847f00664502057c4c9006611fc45e88bb11be56a4217406180763e4c865804f15f1005e01d80171e8e37b40364017815e018401d8f472192432c00b80eb08fe17dc5ec921681d7131c07584ff2a16098c67540eb84f24172061c26323124d9200bd0cb0042426c263847f00d24e74a8d92e92a22109414a815d016e542c27088dd11c220cc493884902de07fc00b86150c721a2205bc3290656177439b813c815f0e2401d4061807601846f680a480c300ec03080af1bda3d4a057cded08fe10e426b863103b6520446d8f0f273a490c7a24061807637b47a9803b1bda11fca4088db22160182055c649074100ee820803b1dc902a62e0844280770fc405b803b015641f2036c4d7001e432201dc0b700da02a41be84d7015e467c8ae828120ca02c484e843b00aa0734955803b1f9902be8ae828104ae008484f9057052604da054c0b700da02a483e406d87e202dc83e806d1f26013c08c815280db121444385f7097e01242298511249a01b47cb80af1eca49347ad885901863e42057cf5b062a3dd40658b6701d501b603684bf249a02bc80480e91f9d02be036804f090a221c35580c3025501b624288870bee12fc926915d00da095c752816f015e3f3c5ad90c4815f568c057891682cf066c0b2d227249d056e0238a4482a7467c8674119a2ba095c0f640b7816e0464099c02127f6426a08cd07d1e8e02dc08c8f9309ae003c28b84d7001e43242648a131062442c4dd819912a60a5441988dd200a523c19781f482330fc47c984d7001e4324135806d142620c420690c0816f41f41f88119026602da09ec6d1113502de974829529063d1c05b90cf01be44545094133a1963d1c01692e9052a4b2c41c8833124e2374856841f290104ae86095f3200904667a38f930bc6432a030cf5300c23bf2086c6a70d5e1102081c93508e9009636d84410f5e009207ec48514f1039626b86a70d6a110205bc0e50bd902ae26b800f015501b605b806c806f00dc6b040f38c72207a054c4850151036e49c80690132036a072d2e901324bf434b80e481b7036c21840e5923647a206dc331025211d431385ef07a1030e24280c322bd01b6242915f0a7217447b4800d00da454431384550de6129458985b303661e9cace8149137d02be885806081534bac0348099097e01249ca80a9249602bc49c40b7890a2a942e885391ed202dc30f8149049a37ca055c4bf012e1214443939507be1c7c7ea80ab0255030e7b4806d22a102ae2429395110e12fc04b8f6907225452048c0690a7a14e4218406b850a130492c80ad008e0642030c04f054e4d8a028c601086e30d2012c06b0bc20142011c05d013213049388a5b242604cc15d8af51696088c076401381fa0402000c00100ae004c9328061012203ca000c0ab00ae121c0318025002600040358423008a177406d8023001e1ddc70e8119038a199ca59810d077d008e000806b0026008c36d40ab80ae0184079801301230c540524025800200940354061800202ac36d806b0026015c0728061000201ac00980ab0db61ddc02b84bd084601140488063090e3874a5881c50cce18142ee813c8123030c000806b002602ac36d877700ae12f4211804502ca0242072c5d70eee108c022815b0926074c3cb88050e6e0392048c0f3000202ac02b86a702a601140ad809080c3015c00080610157004c000806b004602ac061d02f004203ca055c0f30042003c137800100d6015c0098315008a1a9c055805d01860a348aa8a31057e302c14a81e314764532055c0f3001e008485380ab01e70004035801302061b6c3bb8057097a03cc2118045212a059603184871c3a48bc0e294b10cce18142ee9265027b036c1df90e7021b0fac56a95b08207000403580f30026008c84a40f380ae004c18a8f4100ae054c11c903881a7161406985050205031e0bc82530af6031a057c0f30051018691886da804b177401280568027015c0228bd50002015c03080af00260464333915d0149004e0578061000201ac2ee80570926056c02286db014a025c25f8887002603948ae839107d21e642148b0e815f018402b8001015e0464333915d1e8102be02b949f1e7a018602b800100d6026c030409180420242030c15b0bba02bc012806100be26b45bb405780ae4102085c2991f3d03d600790a880f309dc0ec4057880e01e400080f525d2)) (q (ReplayFast.packedGroup 6 0x1b402b80210992005c07a80f300c612347a5813d218a025c020803f03460a5c12c80b9107e2114421887d0426223c47e8251049e127c216859d0a560f5c239878d2496258c01480c900160f8c40740f589ae014400d806d02c503ce26b8051001e0534819401b814a015c00d84d700a20274036800f1b2e435204ec06d0139029603681388037005c0289319003601b6079843900da00dc35980a500ae132481f81a30c72304441f857b119d03ce01b80a509ae01440078003070902960798017172a0142036c0f3006e1acc0108051002e49940529319025900de02b806d01ea04f4264803709c604cc46d415389ae0b0c0284133a216132426b8051001e04cc862413d89ae014400785c1218904e626b8051001e000c8404133834653ca01bc06d006e135c0b1805081eb01b404ec01724ca03d2036c05700da04e404e90c080db015c01b81c3099204cc10484e311b6442c0368037207e04ce010812d825a005a01bc13d0266005c02b815324ca135c028800f006e43520a9c13301e904f6099801700a24c6400d413381e6005c028931900ae132409e84e311b6442c099926500ae01b47a741338266005a09ec01700a24c642e080a524ca3d3a01bc5c1006d015e02b84d700a2003c0af40f58042135c07a80508267014498c80a480af401400b80510006135c5ca80568153365c86940a18ba24c32028d0c9027a1ae409980510152342441988dd27a6008400b84d7250a0284a50413d802e135c050800300e208141cd4133802e0144054813309ae4a140508f668267000c00b84d70422015a054c133002e02a435c80030156499409e813300a24c84054413d9066237409e413382a602a2072c0031ef902a6001801709ae02a405f83bc8153000c7be80a180a2132420480a10152135c00b800100a23f9c966883324ca237407293d3208d046600190248153014408c84c90422005c0388601259a20cc46e9005065e4b3441c881710e2247c13e80390c6a030c150816a81430144010800309ae028480e8a751249028600b80510042000c0388263014205e480280a90d6a41c485080390c024d948fa86351072016448f8871102e05aa050c0510042000c21b82630162026c0bc900501421ad483882552156180426d85cf1961028601080a1026618043294133800641c2054c021015200e409990a08153008400180a920dd04ce13e813282f30084001821120e105b62bd82de80db068c6084051802e135c08c92851f2601b404e81191e8e014486085c122d24102036c09d02323d1c26b801700da014600b84d7250a05b40bc8071037640141028003034601420bcc16d201a005c26b92851f36000c0dd819b00a105b600b804127ba417400b804117aa54241344153802e000c26b82c500023fd208cc00320f9027604e8016821b0fbc38140ab86fa000e00183f080db000480240038006005c1ff80ab00da000a055c15b01560434264801709ae000c007804507e2121c031846f200a09f49668635107220cc40b88dd065e4334365811902a505ae32b92a92606083c19c926111a502862648921123e20ec470930501420724271415395ba3a2a08cc79b0a7a0462099c5c117f9046649e8288821b02ac00b891d1e8d02ae00b804517aa0fc204ac095063d000e0108003213502564378214804b106cadd4003802e000c10681328007000c1068016800704640a980950156005c012904f21b2000c98993d31f46236c0d1840e804b02540a9802509ae0432012c095023200940a9c15302b6057e07990ca82b70e3c00b4153802e054c7a34133823202ac8074119a352005a055c0950156005c0a98119218a3d2c7cb900919fe02a208cd0050232025413e90c10b8204ca08cc6ab002e054c04a80ab1e8a3c3c08c8efa82a7121c44395f7272904ce00b89190bee444c03184871f4d009626b802481574c4c00b4095a4ca005a01dc29707ea447200bcee5002e41f41f8815302b611dc05580170076025435c864909ae0b149758069026606ac36d415b8156005c01d80950d723d1c13b802d0c1a1314a4190c082a702ac0a9802d1e8d054e7c980ab002e00ec04a950f1e8d02ae1f8801720fa02ac0a980ab02b6013c7c9415b815611dc44385f71f26025400b803b0d7213242094153812a005c1d1803a8157005c055907c827b4f4c84240ab8156025209bc07517e5025601080951db2008404a90a709ae003c01080952152005c172803a812b0254772412b849204aa04ad0c9002e00ec162809509ae003c15e8237048a3104085c2970215025604a90c882670b14191828d046e09146d940fd906647ba04ac01700760b1404a84d7001e03f2095c4c70d6604ac1cb4095802e422c00b803b09ae003c04a411b8396423200bcee5002e04cc23f811b18424322099c0170236135c162807f1f25000e16284d70d4e1aec001411b82363b92095c477254a4baa08dc12b0235006e26b801a8257005c23f827f26e9046e26b811a8233068c68e93d281d73b1c0ba8eb881b71b6c22040b7a4be10c200bc017208102060bf830880e70abc9774061809e10e4119401b801e3d4a00bc01b09ae00840308017001e4fec84e401780c2005c00d803b0042426c03980812192130406d407381025434010843900e6427484f9099253e483c1ed857b1f7a05bc0b6905680e7) (q (ReplayFast.packedGroup 6 0x1c007815b0106018c74941df81b2077c7e48d971f49077e06c81df01b23ac20efc00702b6003c24a931f1e0d036606c800703be056c00784b90106176c9f1913b074a3b5a0efc0d9000e003c0ad808300c63a6a0edc5bd08ee05e206cc007001e03640e2c5cd02d50366003800f01b2058c24a84891dad050670f8629065a044206cc007001e03640bc8125892a3b9206cc00700b6116c007815b0c7e17640b18477092a47cc43281db08723b047718eb91dd648840d18113107e077c06c821880c712eca26403b807604942578062800f001c83e40afa04241ec7f881412105001e00390c880f3430c821900702824342003cfcb038a02bc10880070066013c82093ad107220d4438824b00f102be0558007038a02bc2e681f5042b122429c823283eb013c5ff81c7a3b240120e2c0ab015e001c0e281c7042a3d1a0f7c6cd09ed071e2e681c71e8e07d4ac09040838f11dc23d8a7f1e69071605780ab000e07149289004838b173423b8f47200a12ec0fa8b6f2926410435390cd08024c8a057cfcb015e43020dfd57f03dd02be003804f09a602bc686958b08124102057c0ab000e3d1c0df80af208106fe25d80330d9a579c23b84f5071a346203cc2770066180411b901500f1050609a81a3291e48940ef4007800e3b9201dc5cd266611dc09240078076001c845406388ee47ca003c007007606fc0a081c5013a125479784bb220a13cc89786a720da4f9c12b84cf20f6420c0319020837f001c01d809d0cf21b340e38fb920e6125404186f500b6579c7fb90871a1a06fa0e3c007007602740e38141828202720e3c1c70d9a1bd483881c30f26016c1108fb5034609ac22242219a1a42120e3c6e31e5500ee7e580070076426a043c6c9275100ee01d8007010e071c106cd53208104962e68b6f094a129c09241c7838e562c100c083201d071e84d805b1a1a1b3437a90c0810f021c01d8007038e000401b8029130220c48858be7052e015a0e3c03b0162039c00393910422039601b95c3005100ee86480ab1e8e039401d419f8106401201dc4bb092a13cc35390410c0200ea092c05b099e442c461927917ce066414a822081cb1b8c7a340dd85f620fa031c401081501661328601007a10e443688bb0432083c06e927c800f3b9483e90c900c604940038fcb010649943009005259a20c4885892504fa116c82090c101ca134c686929b1196067c02c829d21fa08d419a4113834654c2003c4372af2122c04d86cd28fa13dc25385410402020c29e854d0a96024c11f893d055a2c8406782ff052219dc0c783711a92401c04d818f038e001c60e81131845080621b809b0c020844483818f183905f621b8003048a3142092c021013a032421b8063024a180404d827d0dd5049603180b101ce021c1088037091a4fb430a860108b626040be883922e2247c40b85130a2a09f431a843d2606195c3a088cd01c9018e031820d1dc9018e010809d086e03242468aa519f20804300899d087e018c00d8041024908e620484d3218108ce7b48d0b2671085625d82138bb64ec2106d3a11e8d02be12f82970c6a10e405741db82b618fc0ed83ab030a0a0c15c8e1f1a2a4b42104c75705820cda0ffc4cf0876228431791f2838b071481041fb9d7e0edc76840fd8066013c03d80fd104d061e0c3930683eb1b3459b41f388724a4a0f6c285299d07961a4833683b7003c25c815b0c7e0eac33640b989a6056c88588d70172167414a8787252907661668c4e838f30b460681c718e5074e3009084839b0a5c31a80af89a602ba0e4cc3718520b6461741c59a8e41b20e0d0a11a8e3d3a0dfcf3128d63d5a0c4c49913f904660c48281299d02960528118836708dc6204023a632008a005c03f001504e62418138835f12bcaed41ab9b26003a0d3c3292a3d05360a692d2832b23540074185957a003a0c1c14d068905e66cf800e82d729940074163a222003a0adc6c5001d04ce26a813281e74264a4b8ee2814b03cc10880a482a7027410880c8829b12e4007414387f209b416d413d8062013c11b91d6827311c4a3f800d274504ce153912d151104b613082f48007000c1d7412b8006416a090c003200104660018e9881eb000c2e540f380063b82072c0030901032600190b28157000c85840a580063b3204ec00320f1021e0018fc080db000c85a4057800640e2028c003216d00de0018ffe8053000c848402180063b6a00dc0031e81005e0018f888017180413d953a8007006c26b8051001e00dc7a9801700163e7c05f8001202200848548003211a015c9b2883124ca123446b90d51a9a13142e0802880af006c26b8051001e00dc7a9800b1f3e005c05f825d209500de00d84d700a2003c00b800b1f3e00849d990a8803700dc00d805702560fc202bc03700ae00e400d802109ae005c16280010d66131c0058f671f0a109c9328f5d02423e6a02bc01b006e002c0018f7d025602aa00dc03709ae005c00d8057017e00047f38021205e49940a1904680af002c7b9800b02b500de00b8f47006e4ecc1f8403780163e4a014c52b2a65006e00b801b017e046200dc0e5001700dc07a805700da006c00584d700a2003c00b9413106220dc8858a410052499421381530b82068c9a682d107260772014c02101e5002e26b800300a200dc353809d010e029421c801b001e) (ReplayFast.packedGroup 6 0x123ca3595e7000e3d1200ac0791f99004ea4788431482068c26985c3022607440b240078346134c7818f4d1d36170c09a81648003005400080af00490006000801d002a009424485db02f241fc00090850026001c00e80250bb6005424481ef0002105c8104007800e007401285db002a12240bc81ef0026525c00081fb1da9009604e8001802a000405780aa8003007400a8001004a12242ed81792191009600982390026005400e80010912176c0f78025207e4db441f883325990096003801d0002005424485db02f2525c77380070026005400e80010912176c0f794971d8209dc21c845b039a03ca000c00f0192004c000802500a2105c02b40258026003c0a9801c8003003c00e80150026026c003802500020082012cbdb0149007600a801d004a02bc04e4025802600740128ff120f6068c2698c31202d00960128ecf003b004c00a80ab015e0072012c015084e001a00ec4212009005600e90710026007400a815b211600946a386cd2049009604e801da136005400e80130d9a083200ec01502b61a9c0098679004a054c000874700ae03242678039087209dc9d6934310260074418870b0bf20a6c4619371265a13ec87082f1121a26a4450873f1211009601b8012802b41f484d80150026009423b8162804b18fc08a4015a0fa0094009801500c200ec18990a68077426c04d80a91a1220c488588c3007649e405981ff26e216540e040b388f6069477640a9844a3b12030c013092e1d1c65080290192008402b80fd04ee0dfa00ac025002a017e0418000802b004c012805f002a1bd47fd8d972141005600a8061007620c433b884880c3005402d84cf0072430c33b81a524350056135801526ca00ec4184015a082430400a900480bf009400980290192351c02b4025802602c4012805f20e2009403080b30bb613d425384f708ee001c0a892db0162004c02f80a91da6200450940b382a6004a030c013004a020c0a9405f8422039c23b946d27210096009802500be018404e80b3106200ec83840b3a0fe551c767406180be009437a809c80bf004c02f909b0162039c23d8ee480bf004c01286f501c900de01c921d006d0096009802500be018483f40a981363402030d06d1fea4214009826b034630c4222405f8162039c059826b00c10096009809b000e010c0aa8025015612549fc8fe5047e064c8fc4025800e05540218013015612549fc88951fca08fc02f82ad004a0bfc12b810f0a2202a48368c3101620aa422240a981362f6453080a9040102ce33b88491062442c05989451ddd02ce9b6847b214501869b28831221601849b68a1680c33b8c75c862d1dad004e00980ab0bea001a009c01320f900ce25d94f68027004c0708013000e01847a3804701d601c405d8437048a41049dc910f046e025c25d83910066011c0c580d3103a4cfc412910b201e066c05940bb819203ac03880ba81670a5c05940eb819e02aa069c521091214e42378f690032187c37c8527061e0422067d1051dc902ee300817c815f173410a4061815e3d1a009c00700c2004c31f800f0972025c19b958d02b60f4c053c88303ca0f2c56b401380c2003c25c815b002602c40dd83cb29163c4400784b902b618fc0cd8971066e06bc30a8f4f09a6523c42088c711de3cd2030c013014e403c030900c814f3d1c00980af016210dc0dd80a721a603c4038824503a6066c6c440a7809e134ca47883f219200cc21c80a6815f001c06680aa8027001c057800f02b6004c066958d0c3a02ec007800702b61874ac680eb1dc618fc00784b9012e0cdc48d80072b1a03341e5863f001e12e419b857502b606bc05a80b90912050205dcebb1d66096c75a4013815e3a74787800f092a52a400395d901623c740098433016a06ec0cd8b7b032633ca05cc1790b7a068c05c8b9a80273d140cd800f092a05e42de815b02aa010caec84b90c7e3d342bd80b910ca21aca98816f0176053433682570bee0dac01f820f045e0c1400940bb83d61dc40698336815f02ac06780bb1dce02ec003818508723b8c2bd80ae830b033476040af9dc6134c05740bb8976001c0668495272e4f9c8979417219202c400381bb097653dc06681851fce02ec8064185816a066c61740cf819e3d247a784d30872036478c40cf81563a743668007092a0554a3e8093112a129c11e823f00be0ccc9a98437019e3c440cd8c3481b315ec057c63504be0a5c7534007800e003c0e280d9000e003c0ad80af00c606140e38fb7177206fa0e3c0d92109061606c8f2e815f03647db81bf015e026c06c8457030a2ee47f94185837e0364003907b026a00b4027838d03b648a2057c0d91f6e03647958ff5037e03640038185001e00bc83d80af071a11dcaeb41bf81b2001c00781bf092a3b3a0dfc163000d036600380d901c3071400740d99f9603640ef8007001e12e40ad81c70bb605e49f184772136056c31f91f3037e20c445c80e11091071e027816308ee071a0efc007001e056c0ef81f580c63d1a0efc1df2009061600784b902b618fcaf3828509120f2c1d5818483bf001c00780d9026a06fc0b1803308ee12241c69098837f056c31f81be81b303640ef8007001e12e40ad8b6f092a3ab20efc0d9000e077c0fa800f0972056c31f80830bb605e49f184771d56045653591f304ae22e408a818483eb)))) (q (q (ReplayFast.packedGroup 6 0x3444aaa892108ee20ec98d8d0900823d1a005cee500164324055801700ba0054162867914b64d8414a82bb045254e49f78035007631aa01ac4b9002a00d433395bc806b19e4162803514b601749b082bb04524fbca9c8329052a04fc25c803900771b3c33c907d213643342668639013e030c8608f47240a008a01ccc530cda32ec0dc8207190500d652d9539052a18bc32f861d1e8e030c83e4015858a19e400a806f0d4e02ac012c4b909e9005e0008f92802b1ac400a80c90bb2434200ac0ab0d4e12e4ade4013aa7202aa005c00104ae3b94005801727ce097477d400b8016097412b801327ce0b2a009c257058a01fc064809d04ee457400d400b84ba095c1d38b1700350006055800b058a00540098001011200d4012804f219644c486086310276020c15888410b9a18543c38575118e01e42d980a5213500960128ee4806b02ac00a90c1005f2e8483e4025815603a400a91052181002e00090cb00c23d1c00a90c1004a02ac01791051d8212ec00986310b9a22cc5d093bd166e11dc353800b006241f482e827b2ab1002e0098ec71dd6002c767402f805e02ac00a91050c5640fa017c015004a3b8c0678020804b03740094015802a00d401784d3002600040258025210210e406c4025805e02cc0124035800201b4012802f002618c435680830f120b142c380010c92036a017c061005e006c00a802f006a01840258f2a806b00bc00080611ea6004c21c8025009e573a017c015015603340258025009e004c0009045204218c40f94025815603a400a80cd2082005403080250096006c292804b1f760082012c0e9004a008404e81a5005e004c000803b00d900be0098439058a017c000816d0241009683e800121960054a0590050076004a00ac035005e02ac0128015002629248204015802a401201ac02f01d202ac7e580352b6e123c0098001200a432c6028119012a417201ac02f200a02ac07480130002046486690cb20ba1aa40d0402f815600d401e802f00723b92017c035015600f436a80e91f96013c017948f01ce014441f403d815603a401a8fcb007a013c09a948f107e014491485c321990146009816f02fe533c752828100b2414201ec0e9015600d40128ee527ce18ac12b90cd0026170c3c486a90fb2417201ad041006a00f47e540359f9600048228297006900f614f8034807715ec1f04013815600ec0cf80128077070c00090c901d202ac058803d0da61b3c00993e7272e445ca0b82bd016a00ea009c0131dc900f60098ee50386000486480e9015602c498c8aad222e0af405a84330077016c6394013800202a403b803101a6004c23b838d1f95004e06980af015201dca47884311fa29040d185872196014486480e9015602e407280eb209a00f42e18013010200ec0b790190a560382075c031219203a405581ed0da605bc07340e58156575c864403da04200f481540d3815e02a403b81a32196013c86480e901560334ac6812d203102e62c384bb1f523ecc14286d32b6e522c47c8fd101e63ef2057c0a900ee523c41f887d2bd2432a03bd0cb0152432407480ab00ee02bc11b829f027a3a8409a8845111e034c05c80e51f9102e616284bb273e2dbc35382e1080203ac05a40afa19601dc86480e9015602e48204077a19202ac23b883d20822f1c86040518152432405580e90976025c0248077015e04f441e813508ee4e5422a871f0c0a012c28f80511f9102be05580e92192467c25d903f091e02ba03bc0ab01d243248cf8071197a02a4027948f1082092c03b813501f6012c7d440fb8152087ca4740a980e2432405580b101f602a400095cd057a411414b8245036503ee0599005219202acae6904081e71e2423d8ca681e31ac404f40ebab1a3f42074c0611e8d00f601e847b0719039e027838d026a11dc993922881cb563483140e188de003425040dd809e04ca069c237028502ee2c18751066d02e6369931e8167087c75040af812e01248b940a980024042052c52b2629020e027829f27ed01e62448f6880c300040af405b8162042c2964051897206b437c403b89aa40fc82681a3297500e624a95b6806f1b4c864403581ba4a6a012c00121950076055801581063b92002d16b025500060008005000f57540554005800a00045d080aa800b001c04d80010156012c9a580052006001400080ab000e00540258fa51fc600d412e8682800b430400080ab000e005407d804b000a3f4400e8fa8800b00d4686800511a1005680280ab0002001c04d804b016206ec0c78001096e123c36684ef0b7a51ac02580151f923b8c0cd81350312059a00ac001096e123c36684ef0b7a51ac07d804b09a6068c00a8cfb202e134c7568eeb1dce23ec2bd87c1017100563248001096e123c36684ef0b7a51ac07d804b09a6068c80b8ead1dd626046868831106e013402d88d714823b5c0ee81390c3e11bc29585410a96167c4179245058d001e8028001015603ec025848f000e009401c803700a200ec0b789430092523c41f887d01d2095c0b78fa902ea3ebc2508f63002901460b88eac8073012c9a54025abce4d2a003c001015603ec025848f000e009401b80391dc600ee0748fc8807300e400980e91fa100e6775801d1d8100de0248097096e06ac56e83d1031900967a28f191e9a0076089894510c9001e00080fb0096) (ReplayFast.packedGroup 6 0x14402f81a7084a25f2035c01701562b94028804f0d4e02fc77282f904ae3d1c25d80cd02320224018838109e211dc5a3907c80cb005c05f8ee50062420caab839880bf01cc00b404f815607d40284035802e1b341598ac52b0a00640068425006a0d64ad584b70976013c0c3806a809f005c56280650d9a561497893fb0002069ca2684a700be027c31486f70de6013c29f87a90bbe01ea048c017012203ba04fc01705661a8204ec789167501467a380ab013a4c7c23b80cd0026014404f8ff10042003402880a501410086066802121fd029600b8051019a004c8aa82952a92220442f925d20f502860668fb2813f005c132887b2abe0a54117915506022b94032938c813b02ac00b8089019a004c0c8828121fe00348aa82952a92220442f8fcb06ea401204cc017017e08947724097802e0304572800d05d243fa04acc15026e3022041c43917d501f62b0807c80d70a4417f402f8ac2038a015c00100264d2c0c78437183a1d9c00b85d300020c3421b80132696063c0da8c1b005602fc0d3806b0666458460981d717e64c5c1a782fc805711b40a3826f0461004e017801f002e12ec00080030016020c1b88191002610cc1049325015a0354006802a805f005c9cd84bb28de00bc21c90c91f96426c88280cb227e3b9445c80552bc900de43d80368113005c25d9325175a02b201ac017056600d202fc01705661b3434f402b80be00ac1884083802e12e4000800b06e2064499280ad001a198c33480c1001e168c59b408198022fec16c8bf480ff4e6c00b402185020644992401f8132005a00dc277096500563008658801f026419b40078bb22cfa001c4b914a9000600b8e5b015653742ea8001000e06c4040810d0029000603f8e5b001e14e404185d70f5e48140d881c30b0e022400d8003048a125c3a38dd71b0e37546e980f5120624048dc88631e4a0c6c18e80008037396c0078539010606c42eb8007003612f400f87028037020c72d9205001e06c42eb801b0aa24eaa00dd39508a217dc010801b195a015a044c00f0362175c2a993aa810706c42eb94dd275602246cd83ef010616e2044c5d703624f1c16a40838aa2342a040d4dd03624f1c00382ba80ff003c2a381b10bae4eaa03dc1491321003e72d92b70bae06c42dc879d000e501ca6e4007800e01ec007807e80f701ec25292b7001a00644af81b113ea175427a84f129ba05ac52e85510a8656140fe8083083a443a03dd2b7001a00640d8807b010217540628b372b0a0574041c1f903fa564420e8b4e80f717440d885b50a8601ec040c18300ff257c03f809c80f706c406295a680f31c443bd406980d224e46a6936102520e2a03bc33100ca0de2036d20f24b2079c782406b836e5472030c4bb29ee011c066910e80231e9c0db801080b712dc26c403b856a38443e18e30806b1b34180402b86520de2014c4c10156521424794fb22b9002e002804929560014095915d001604ac00284c109b1008e1f781108017199ca4240058982192404b800b0c8606b40119063067a00ac33a8883050a00140ad8029203100ae8c3800a8047190c26082870ee2461c33a4013a97a01aa005c00b20b900461f78ae48017005c05580130c8218fc94c94ab001a45549b080c1001610c43d6832b0662047492f86d3227652a497e93bf222e563494c8287048e541c1818561076617a48028011218a00d47e9813500b6435a008d0cb1f9600ec866400b8026005c05594ab001a03048aa836f26c2445cac69299050e18fc25784c1012e002c5e3837915ea008c194801111261b3c32e8347044e0efc497946f208a40141b28061080200ac2c840619fba3bd477b400b8156005ca55800d22aa004c1b78bc70015016e02d81f100c219fc3dc8ce680c3337c1018ce28017005ca55800d22aa18fc0609361222e563494c8287095e130404b837915ea0ca4449802300221b3c32e8347044e0efc497800a805713b46e3400b801632f48028ef502623f42008c017295600340608011050e130459b84f30cde169c3bc855523f5008e00b863f295600341bc83290182563494c82870cb619848d0914716220efa009c0ab0982025c01186f10dee18cc030802b00ee004c30780a68027130404b8337004618cc37886f700c200ac03b84f3166e004c12283c700d901de80c90630d9e056c014d0690052419a030c017253252ac0068431066201dc369806080ef0a1c260860f0ce101860ad83788057130404b83370da64ca403540238982025c19b806100564172009c0172632017452d8013004602da036d01909da4ca42e685d90ac21e94219906907061ac4833402b802e4a6488b94ab001a00ac2c2915501820a542d185ad227601b4820913b098213c459b86cf0d4e11dc8028cbd213601dc0058ee880ef015403d882d111e0b8420090cc80db040c00b406182d6130404b83370b9a161202fc15b0c7e0a1c33e91f71105016e66a8cd10cfe334a02cc23705b90146066926a809f1bdc9d34009801212740b44001800206a2014c4d101e1007e3c3806d003e015c01484cd042d00f662a82d318d900ee3c484d10b8623ea01cc019001a0402005c00b208200d60008204802b06c436085d5280253749e38a5d057655a42a880a0802728c402e93970082078c09f808a80173b9400580010c9219e47c9801320fa)) (q (ReplayFast.packedGroup 6 0x10741df8c5f069a0d443e4803c81731e1c05c85db015502ee000818e8173319c63887bb0f861ed46368c5f07aa31ba05ac05d00be08dc5fa4099aa4248ec97c809280db08dc0984063843a5152030c0a100c1017e050805e800b007402e85db0002001425c816b00c6432c86091670016031c7e54005a192192403680051e8d022ea5b90ca80db007402e89670002430441884390c6a176c92189b72196426c05a941c80c73d1c02e80630972176c109816b225642a2031c1cb09721a9ca2640559ea219240188f46807f00d4a2a40318156001602a8063219212ec0038033002600c41e58005009a017411b8437064e00fa002c04f008201140448005037900fe0108437046e01347db8ff51dea3144048807106aa0ee43b34031800e432425d80b700da4c7c59b8477024a176402e8031017200fc04c406d800e02dc353806d0bb2022c278805d006211dc05cc6352ab2046a031d0c90976001c05b801d00c6500c35384770c6a00c4aac907c80ab02dc02a90ff0082017411b804d187d023e092808e816f096402e408b824a13c2002c32b02460474002808a816b020c34980ae8167337466b82d9199d02c6027803a80e301c40b0404d80e20132046c08d1dc9023e0478ee48117022c772409381263b92054c1551dc901060208ee48087010c772404f809e3b92007c00f09e9004600880a881371f6c5c2408d809e0232047c04f011d022e027808a806700cc0554085813602aa01fc87b04ca1804a23803f0c6a5564167805c80fb0f9402fc35300c1007e03281588033006406880a68023007c00840578b4216a4042804a80933864a1f804a8043017c0038056802f00241e1400f80fa13ca003c0071e8e123c02484b7001e114a003c05d000e3b9401085f7195900460088016815f146c00b401f803e02ea056c01f0411001600f8005043502a600f820a814f10c400b40a5800a1c3a037c00500dd028e00f834681432e2400b409f800a104204ed3c7002d026e6f3801681330014ae94097ab0a005a048c11f002d02269b08016810b007c19f4083a5d2005a03dc005282d01de00f833c80e74bc400b406d800a1b62035c01f066d01a600f80ec80cf02f400b4065800a10ca030c0050869017e002902480af001402b405d800a410202dc005051d0156002828a80a30014121404f80ba005a026c0050489012e5728016808b030400b403ba2aa005a014cbfb192201d4623400f802e12dc010871f09e602140078505005224ac2c280610025001e2488006806f005c0028076806b005c033839c805b0014194832d0869008e00f8017024e008c5724021800a123c4178b3f0ab212dca42804b2b064b7477282452696063c04a4009800a0a32003c017008a017425b83c509e215640464005800a026c00380ab2b9a0024010821101bd0086004800504d60082004c005001205ec00b802d000a00240bb816f000e00ec10880ab034e57542ed805f00a23eb2016c017009a002600b804f000e001401d82110156573401a81a72baa176c02f80bf1dca00b40518831211a1344318897d006e441c00494f8809f001c002803b042202acaea8001210900ee05580072b9a000486980070156573402780350076436a027c00701565734002804f03ed01460a7897c809f005c026c16f000e02ac0d385db00be33b201dc017004210e400280bf1dca00b405194fd106100de0cc89368043001c05595cd2baa422a003c0ab003e005c002809b017e3b940488037004212dc02d8b3f091e001c025947d041608ac9a5818f183e309c8658685181a0bb404a811f0ab22e34218402180760244010403b806e024484d8017032a432ca5490c108ee401400b84cb017e3b9402a843b007620c441a88c3049622f49d79501242a185c83e80051d3e11640f4839e8077001404d8bd9109241f201bcba1002e02ac5e3939b0043426c83e800501324322002c017007600140ca8f51002e02ac0028ac5001a065401a8020800b00dc0028f4f01562f1c002803b1ea100160558005019a00dc01d801321a5001600b80cd000900de00b80ab009e033401b8005a27600a400281ed00da0dc40c84037809e02ac25d803b00a22cdc2788089012e11dc0b78199091e422c01b804d002e10e405580cd007602fc77280311fae032c91b881110b900de00b80370155014600b8051009e02ac066803b017e3b940328089012e079c93580212116003440e8037a2aa0a5401b40658076433c055804f019a12ec01d84d100c631e48028fd70d7e4372028c04f015612ec028948b002e24e404484ed03ce01a2028c04f015612ec9d8404f802e00ec055804f00a213440328f370af6146c97480910912185414a85db2baa18e427b8f310d4e020a032c04f00a202ac89d85bd29521b4c25c84d1091231e4a26805b1e763c34793857b0c721e240ce84391675014601d80ab1eae3ce4ae68090809f3d4c265843b007602ac7a884b9227657342bd8c790b7a3c447aa8639033a027201dc0ab00a25754055805100be192401a8001009e1a9c36a87ab00d60a5417782e900e612ec08c8089012e1e140f384f108ee0194132803b10f60e52032d06904c20192039c0ab009e1b547aa806b0156192402880350c6a0a540008f2f08723d4c4ae8f4e80d7005c055804f22aa0034039806b05e643fc7a34073802e) (q (ReplayFast.packedGroup 6 0x669d480aa802b01fc055400f80025232001c0032a59001e003907c8017122405540098bb202aa003c0070155000e0558001219a002436790c900160a54001802500120174353800f04ee259c0178838801f003c00180090d9e01741fc801500a9002e0078003004a0024367805d07f2001c005801521923d1c0418967106a092c83e865121350056012800700660052005c00b001e075c00180250bb231d401f81d88017003c09780090d9e000c012800707e61cdc005835f061601741fc801480171cdc1a6805d0006003c0eb85d901ae0fe400f40098006017400c82d905ae17641f980090e6e202c0ab800f07f22cdc06b8023004207546018027199a002c0594027869a471c5fc40218046000c0ab800f07f2035c0108ce5069a471c6704023801e0fe400180d703ae00841a6801f996a471c6404019800600240ab800f0bb230040eb8cb28013000c012804d0032000c02e83f30bb2003c011880900120fbc01081d503ae007c0148067004e0202014c00f039e0fcc0e4402780d2088c0a2401f87e6288a004c00f00ba176459b83f30011002e1dd80268013007c0ea8173004e0eec00582d30011009e0e181928047017400785d907e6008a00cc003004a017400c806307e61764405800f004700840eb93a90ace0202010cc4f05b232ca00fc01f05b20b446db401f9c6e0b346f14019816200fc1f982e300b9002616482d71b71000e00885d9001e0044001800900ba01cc0e18017269643247a38fcb10920a9441c909b124e02bc244808300fe185404382950116430200bc4b90d9e13d2004c00f00ba0fe40044015a0ca01740268437046e57b462840038006013c02280890162004400781c30bb2049404c84f68007004400080030027001c015401180024332007c08d2009003609280aa8017002c1ee82d9070d002e6d98dad05a236ba004c00b0061000605b80ab00fa000405587af001212e40088013001a19a400f400d80261ebc055800909720044006800f09da0142009c7af0156002425c80110026009402e800100be010401e806c801300c40048000801b004c00080ab0f5e003425d8085263e4ef48b1801501ee03fc00b81630cbe224403580370ade142429f40178062003200ac0ab001a12ec27887af277a008c009801900024c7c0218a9100ca011c0ac85650aae041a006c0ab002600043d78017008200840168019002a02442b2855f00a213dc0a580270212003405340158156000400a807109e5005600980ab004a017400b87af008200840168001000e1a9c01a802908023c4400a80510aae224400980ab0032009402e8105020e05bc00693e9007620e414a802f911e016200ac6a70eba052c33480950cee0054618402d8026000405587af0b9a0cec0288d0b0296009c2d985450aa60412010c7af0156000402b8076802f02ac00087af005e01dc0178013000202ac3d785cd0042014c00b807b014200b41d48145007215c42d88044802f004c3d780ab005e008402985cd09ee000402490f3002e012c2d8857101f215a2025c09d014a012a029c05b0001012602b8052805f00043d7802f007a038c3348008807b0ec4032402f8156004c01287af022e0564050802d00be05140308130804b049401e4013805e0004009804301561ebc03b8049004a00040098043011a1ebc0ac807b056d018603a80b4809300940008013008602343d7804100c201e40c7804880f31ebc055802f0002004c0218077804601c625c800880c300040098043011a4d2a020c35700c100be01280010026010c04680ab0f5e173405d934b0082306c03083570459009600080130086023405587af07620eec01285cd2696304c60d87c30faa309c611802101350096009800107760ec4021808d0f5e014c012802f26962802017c7af0156014c01784eb09d209d401a807701220d740384077a6960252017c0ab009e0494022808926960784a9080350125009603b87af0002023400983b100a6007c334807907760784021934a803f02ac00f84f48027023400080ab0f5e0194009802515221e142e684b900a6007e01784f2802702ac3d7801f011e12ec0098022811f007c3d7808d00ca00040558181032e010401184b900b5010605585cd0481007e3d7808d00ca007c0c081970091007e3d7808d00ca007c4998035006202ac020805d0976002c1fd80ad046e113a00fc7af011a007a020c041011d0236055807d800a01ce003907c804b2a44012878480af00840044053a85a014c025405180a2326c64c87b5192501460288ccb0f9e32e2028c7b70f8632da024cc2718261edc6124043850e00c201ec0a90086023201ac03506b60142000c0ab009231c40008c5f0f821edc3e187bd18d631bc6338c6d17be1594276803c80030124638800101561ebc030805f06aa0d5c01e8c6d0f721eec63584ed18cd012605587af0092004600880228093000405587af009231ac274805718be01f403083550079015e055804918d613ac63384b90faa1f3c02b4049815612e40248c5f0fa61f3402bcc6d013631ba024c00101561ebc04f807d00c20d54636803d0fa2139c633403d97ee30fc63080750125004600880570f4613d405186950b5e012a010c4b90022015c0b540018156001c3d78001000a008405c8c7111da01240118073012e12e49688c6f2b36) (ReplayFast.packedGroup 3 0x28003000e002c0048011001a005c00e801900020262002c0050111002e0028044800f000c0584005809e000e0098025000e0174011896704ee426c0088839106220dc41d800b0042005448f892714821854860801b0bfe17e400f8005200a10e4324806f219655ac31884d103d2100c34385770b2e162c001800e8037017400980230022009484d800b0036007c865402380463d1a012c00700ba004c23d95808047004c324803080274324004c0110012004a00bc0250155004e00b80aa800b001405540018002004c0554021815e02aa00fc0870155)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35609 : (runProg 6 (evenMask 217) (s35609,get4 s35609 0) p35609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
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
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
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
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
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
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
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
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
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
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h21 h38 h46 h52 h72 h77 h82 h85 h103 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6657 u46 46) u52 52) u110 110) u116 116)
  have u89 := (R (R (R (R Z6658 u46 46) u52 52) u110 110) u116 116)
  have u59 := (R (R (R (R Z6659 u46 46) u52 52) u110 110) u116 116)
  have u123 := (R (R (R (R Z6660 u46 46) u52 52) u110 110) u116 116)
  have u18 := (R (R (R (R (R Z7553 u46 46) u52 52) u82 82) u110 110) u116 116)
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have good : Claims4 f s35609 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3311,Z7466,(R u1 Z3 1)⟩,⟨(R (R (R Z878 u82 82) u85 85) u89 89),Z4134,(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨Z1626,(R (R Z4747 u8 8) u72 72),Z1626,Z1626⟩,⟨(R u18 Z2560 18),Z5443,(R u18 Z2560 18),(R u18 Z2560 18)⟩⟩,⟨⟨Z176,Z3522,(R (R Z7757 u46 46) u110 110),Z176⟩,⟨Z1135,Z4300,Z1135,Z1135⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z4831 u8 8) u72 72),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2813,Z5849,Z2813,Z2813⟩⟩,⟨⟨Z506,Z3758,Z506,Z506⟩,⟨(R Z1252 u72 72),Z4466,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u57 Z2076 57),Z5073,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2949 57),Z6907,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z685,(R (R Z3998 u8 8) u72 72),Z685,Z685⟩,⟨Z1509,Z4608,Z1509,Z1509⟩,⟨(R u101 Z2313 101),Z5190,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3208 u110 110),Z7137,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3339,(R (R Z7646 u46 46) u110 110),(R u65 Z29 65)⟩,⟨(R u91 Z971 91),Z4168,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1647,(R (R Z4764 u8 8) u72 72),Z1647,Z1647⟩,⟨Z2636,Z5490,Z2636,Z2636⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3577,(R (R Z7787 u52 52) u116 116),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1160 21),Z4346,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z4864 u8 8) u72 72),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2856 u103 103),Z6733,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u91 Z548 91),Z3817,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1372 27),Z4508,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2147 108),Z5096,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2981 121),Z6982,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z732,(R (R Z4030 u8 8) u72 72),Z732,Z732⟩,⟨Z1533,Z4646,Z1533,Z1533⟩,⟨Z2411,Z5282,Z2411,Z2411⟩,⟨Z3252,(R (R Z7169 u52 52) u116 116),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3385,(R (R (R (R Z7674 u46 46) u52 52) u110 110) u116 116),(R u65 Z62 65)⟩,⟨(R Z1036 u82 82),Z4210,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4785 u8 8) u72 72),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2732 101),Z5670,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3641,(R (R (R (R Z7833 u46 46) u52 52) u110 110) u116 116),(R (R Z348 u72 72) u103 103)⟩,⟨Z1199,Z4388,Z1199,Z1199⟩,⟨(R u101 Z1941 101),(R (R Z4898 u8 8) u72 72),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2884 u52 52),(R (R Z6823 u46 46) u110 110),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R Z591 u44 44),Z3859,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u27 Z1400 27),Z4544,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2250 108),Z5134,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z3112 57),(R (R Z7012 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z776 u77 77),Z4064,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1549,Z4680,Z1549,Z1549⟩,⟨Z2444,Z5359,Z2444,Z2444⟩,⟨Z3273,(R (R Z7266 u46 46) u110 110),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3447,(R (R Z7721 u46 46) u110 110),(R u65 Z117 65)⟩,⟨(R u21 (R u18 Z1100 18) 21),Z4254,(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨Z1787,(R (R Z4803 u8 8) u72 72),Z1787,Z1787⟩,⟨Z2784,Z5736,Z2784,Z2784⟩⟩,⟨⟨Z472,Z3694,Z472,Z472⟩,⟨(R Z1226 u8 8),Z4430,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R Z2034 u8 8) u38 38),Z4984,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u57 Z2915 57),Z6860,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z612,Z3882,Z612,Z612⟩,⟨Z1447,Z4576,Z1447,Z1447⟩,⟨(R u108 Z2266 108),Z5170,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R Z3179 u46 46),Z7072,(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨(R Z803 u8 8),Z4100,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1584 91),Z4716,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2485 u110 110),Z5389,(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3294,Z7424,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3315,(R (R Z7477 u46 46) u110 110),(R u1 Z16 1)⟩,⟨(R u18 Z901 18),Z4142,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1630,(R (R Z4752 u8 8) u72 72),Z1630,Z1630⟩,⟨(R Z2588 u116 116),Z5454,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z187,Z3545,Z7761,Z187⟩,⟨(R (R Z1142 u82 82) u85 85),Z4314,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u108 Z1849 108),(R (R Z4842 u8 8) u72 72),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2829,Z5859,Z2829,Z2829⟩⟩,⟨⟨Z510,Z3773,Z510,Z510⟩,⟨(R Z1330 u25 25),Z4474,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u121 Z2102 121),Z5079,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2953 57),Z6934,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z711,(R (R Z4006 u8 8) u72 72),Z711,Z711⟩,⟨Z1513,Z4618,Z1513,Z1513⟩,⟨Z2383,Z5202,Z2383,Z2383⟩,⟨Z3219,(R (R Z7146 u46 46) u110 110),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3353,Z7650,(R u65 Z34 65)⟩,⟨(R u91 Z980 91),Z4178,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1651,(R (R Z4768 u8 8) u72 72),Z1651,Z1651⟩,⟨(R (R Z2644 u116 116) u123 123),Z5503,(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨(R Z295 u72 72),Z3599,(R (R Z7792 u52 52) u116 116),(R Z295 u72 72)⟩,⟨Z1173,Z4354,Z1173,Z1173⟩,⟨(R u101 Z1893 101),(R (R Z4869 u8 8) u72 72),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2861,Z6754,Z2861,Z2861⟩⟩,⟨⟨(R u91 Z557 91),Z3825,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),Z4516,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2168 u110 110),Z5104,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u59 59),Z6993,(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R (R Z3073 u44 44) u52 52) u59 59)⟩⟩,⟨⟨Z749,(R (R Z4038 u8 8) u72 72),Z749,Z749⟩,⟨Z1537,Z4654,Z1537,Z1537⟩,⟨Z2418,Z5308,Z2418,Z2418⟩,⟨(R Z3260 u123 123),(R (R Z7232 u46 46) u110 110),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3412,(R (R Z7682 u52 52) u116 116),(R u65 Z68 65)⟩,⟨(R Z1040 u116 116),Z4222,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1726,(R (R Z4789 u8 8) u72 72),Z1726,Z1726⟩,⟨Z2753,Z5679,Z2753,Z2753⟩⟩,⟨⟨Z406,Z3651,(R (R (R (R Z7837 u46 46) u52 52) u110 110) u116 116),Z406⟩,⟨Z1203,Z4400,Z1203,Z1203⟩,⟨(R u37 Z1962 37),(R (R Z4902 u8 8) u72 72),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2893,(R (R Z6835 u52 52) u116 116),Z2893,Z2893⟩⟩,⟨⟨(R u108 Z598 108),Z3863,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1404 27),Z4552,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2254 108),Z5138,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z3132 121),(R (R Z7024 u46 46) u110 110),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z781,Z4072,Z781,Z781⟩,⟨Z1553,Z4688,Z1553,Z1553⟩,⟨(R (R Z2458 u44 44) u46 46),Z5366,(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,⟨Z3277,(R (R Z7278 u46 46) u110 110),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3475,(R (R Z7729 u52 52) u116 116),(R u65 Z127 65)⟩,⟨(R u21 Z1104 21),Z4264,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1801,(R (R Z4807 u8 8) u72 72),Z1801,Z1801⟩,⟨Z2794,Z5750,Z2794,Z2794⟩⟩,⟨⟨Z481,Z3713,Z481,Z481⟩,⟨Z1231,Z4438,Z1231,Z1231⟩,⟨Z2049,Z5053,Z2049,Z2049⟩,⟨(R u57 Z2926 57),(R (R Z6872 u46 46) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u13 (R Z640 u5 5) 13),(R (R Z3974 u8 8) u72 72),(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,⟨(R (R Z1495 u85 85) u89 89),Z4584,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u108 Z2270 108),Z5175,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3183 u46 46),Z7107,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z809,Z4110,Z809,Z809⟩,⟨(R u91 Z1591 91),Z4724,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2511 u17 17),Z5414,(R Z2511 u17 17),(R Z2511 u17 17)⟩,⟨Z3299,Z7431,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,(R (R Z7484 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R u18 Z909 18),Z4152,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨Z1635,(R (R Z4756 u8 8) u72 72),Z1635,Z1635⟩,⟨(R Z2592 u82 82),Z5462,(R Z2592 u82 82),(R Z2592 u82 82)⟩⟩,⟨⟨Z191,Z3563,(R (R Z7770 u46 46) u110 110),Z191⟩,⟨(R (R Z1146 u82 82) u85 85),Z4322,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1857,(R (R Z4849 u8 8) u72 72),Z1857,Z1857⟩,⟨Z2837,Z5872,Z2837,Z2837⟩⟩,⟨⟨(R u27 Z518 27),Z3789,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1354 u82 82) u89 89),Z4486,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2117,Z5085,Z2117,Z2117⟩,⟨(R u121 Z2973 121),(R (R Z6942 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z720 u77 77) u110 110),(R (R Z4014 u8 8) u72 72),(R (R Z720 u77 77) u110 110),(R (R Z720 u77 77) u110 110)⟩,⟨Z1519,Z4626,Z1519,Z1519⟩,⟨Z2389,Z5214,Z2389,Z2389⟩,⟨(R Z3236 u59 59),(R (R Z7158 u46 46) u110 110),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3372,Z7657,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z992 18),Z4186,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1655,(R (R Z4776 u8 8) u72 72),Z1655,Z1655⟩,⟨(R u37 Z2703 37),Z5508,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z300,Z3615,(R (R (R (R Z7804 u46 46) u52 52) u110 110) u116 116),Z300⟩,⟨Z1183,Z4362,Z1183,Z1183⟩,⟨(R u101 Z1902 101),(R (R Z4883 u8 8) u72 72),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2868,(R (R Z6760 u52 52) u116 116),Z2868,Z2868⟩⟩,⟨⟨Z567,Z3830,Z567,Z567⟩,⟨(R u91 Z1390 91),Z4524,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2194 u44 44) u59 59),Z5111,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u59 59),Z6998,(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R (R Z3077 u44 44) u52 52) u59 59)⟩⟩,⟨⟨Z759,(R (R Z4044 u8 8) u72 72),Z759,Z759⟩,⟨Z1541,Z4662,Z1541,Z1541⟩,⟨Z2427,Z5318,Z2427,Z2427⟩,⟨Z3265,(R (R Z7244 u52 52) u116 116),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3433,(R (R Z7691 u46 46) u110 110),(R u1 Z90 1)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z4232,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨Z1759,(R (R Z4793 u8 8) u72 72),Z1759,Z1759⟩,⟨Z2771,Z5703,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z434 65),Z3663,(R (R Z7841 u46 46) u110 110),(R u65 Z434 65)⟩,⟨Z1210,Z4408,Z1210,Z1210⟩,⟨(R u37 Z1972 37),Z4947,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2900,Z6843,Z2900,Z2900⟩⟩,⟨⟨(R u108 Z604 108),Z3873,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1424 91),Z4560,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2258 108),Z5155,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3142 121),(R (R Z7031 u52 52) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z789,Z4082,Z789,Z789⟩,⟨(R u27 Z1560 27),Z4696,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2468 108),Z5372,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3281,(R (R Z7282 u46 46) u110 110),Z3281,Z3281⟩⟩⟩,⟨⟨⟨Z141,Z3495,(R (R Z7737 u52 52) u116 116),Z141⟩,⟨(R u18 Z1108 18),Z4278,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R Z1814 u103 103),(R (R Z4812 u8 8) u72 72),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2802,Z5811,Z2802,Z2802⟩⟩,⟨⟨Z491,Z3719,Z491,Z491⟩,⟨Z1238,Z4448,Z1238,Z1238⟩,⟨(R (R Z2059 u72 72) u103 103),Z5061,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨(R u121 Z2933 121),(R (R Z6878 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u13 Z672 13),(R (R Z3982 u8 8) u72 72),(R u13 Z672 13),(R u13 Z672 13)⟩,⟨Z1500,Z4592,Z1500,Z1500⟩,⟨(R u108 Z2274 108),Z5180,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3193,Z7113,Z3193,Z3193⟩⟩,⟨⟨Z816,Z4118,Z816,Z816⟩,⟨(R u91 Z1598 91),Z4732,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2529 121),Z5420,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3303,(R (R Z7447 u46 46) u110 110),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3327,(R (R Z7639 u52 52) u116 116),(R u65 Z25 65)⟩,⟨(R u27 Z954 27),Z4160,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1642,(R (R Z4760 u8 8) u72 72),Z1642,Z1642⟩,⟨(R (R Z2616 u52 52) u59 59),Z5479,(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3570,(R (R Z7782 u46 46) u110 110),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1152 21),Z4336,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1879 37),(R (R Z4857 u8 8) u72 72),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2847,Z6723,Z2847,Z2847⟩⟩,⟨⟨(R u27 Z532 27),Z3811,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R (R Z1358 u82 82) u89 89),Z4500,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R (R Z2140 u44 44) u46 46),Z5090,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u121 Z2977 121),(R (R Z6976 u46 46) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z724,(R (R Z4022 u8 8) u72 72),Z724,Z724⟩,⟨Z1527,Z4636,Z1527,Z1527⟩,⟨Z2401,Z5230,Z2401,Z2401⟩,⟨Z3245,(R (R Z7162 u46 46) u110 110),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3378,(R (R Z7663 u52 52) u116 116),(R u1 Z42 1)⟩,⟨(R u18 Z1003 18),Z4196,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z4781 u8 8) u72 72),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z5583,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3632,Z7810,(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1195 u85 85),Z4372,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1934 101),(R (R Z4888 u8 8) u72 72),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2875,(R (R Z6787 u46 46) u110 110),Z2875,Z2875⟩⟩,⟨⟨(R Z587 u44 44),Z3840,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u27 Z1396 27),Z4532,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2201 108),Z5128,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R (R Z3100 u116 116) u123 123),Z7007,(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨(R Z771 u77 77),Z4052,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1545,Z4670,Z1545,Z1545⟩,⟨(R Z2433 u103 103),Z5336,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3269,Z7254,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3441,(R (R Z7701 u52 52) u116 116),(R u1 Z100 1)⟩,⟨(R u21 (R u18 Z1096 18) 21),Z4242,(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨Z1763,(R (R Z4798 u8 8) u72 72),Z1763,Z1763⟩,⟨(R Z2779 u38 38),Z5707,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z460,Z3670,Z7846,Z460⟩,⟨Z1219,Z4422,Z1219,Z1219⟩,⟨Z2017,Z4959,Z2017,Z2017⟩,⟨(R Z2907 u116 116),(R (R Z6852 u52 52) u116 116),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z608,Z3877,Z608,Z608⟩,⟨(R u91 Z1428 91),Z4568,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2262 108),Z5162,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3150 121),Z7038,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4090,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1570 27),Z4706,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u108 Z2478 108),Z5385,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3288,(R (R Z7288 u52 52) u116 116),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3512,(R (R Z7744 u52 52) u116 116),(R Z163 u8 8)⟩,⟨(R u18 Z1112 18),Z4290,(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨Z1819,(R (R Z4824 u8 8) u72 72),Z1819,Z1819⟩,⟨Z2806,Z5816,Z2806,Z2806⟩⟩,⟨⟨Z498,Z3750,Z498,Z498⟩,⟨(R Z1248 u72 72),Z4458,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2064,Z5067,Z2064,Z2064⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z6892,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u13 Z677 13),(R (R Z3990 u8 8) u72 72),(R u13 Z677 13),(R u13 Z677 13)⟩,⟨Z1505,Z4600,Z1505,Z1505⟩,⟨(R u37 Z2290 37),Z5185,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3202,(R (R Z7131 u46 46) u110 110),Z3202,Z3202⟩⟩,⟨⟨(R Z825 u72 72),Z4126,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1620,(R (R Z4738 u8 8) u72 72),Z1620,Z1620⟩,⟨Z2547,Z5432,Z2547,Z2547⟩,⟨Z3307,Z7456,Z3307,Z3307⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3312,(R (R Z7474 u46 46) u110 110),(R u1 Z5 1)⟩,⟨(R u18 Z894 18),Z4136,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1627,(R (R Z4748 u8 8) u72 72),Z1627,Z1627⟩,⟨(R u18 Z2561 18),Z5445,(R u18 Z2561 18),(R u18 Z2561 18)⟩⟩,⟨⟨Z181,Z3524,(R (R Z7758 u46 46) u110 110),Z181⟩,⟨Z1136,Z4306,Z1136,Z1136⟩,⟨Z1845,(R (R Z4834 u8 8) u72 72),Z1845,Z1845⟩,⟨Z2815,Z5850,Z2815,Z2815⟩⟩,⟨⟨Z507,Z3760,Z507,Z507⟩,⟨(R Z1253 u72 72),Z4468,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u121 Z2093 121),Z5074,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2950 57),(R (R Z6911 u46 46) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z688,(R (R Z4000 u8 8) u72 72),Z688,Z688⟩,⟨Z1510,Z4610,Z1510,Z1510⟩,⟨(R u101 Z2316 101),Z5191,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3209 u110 110),(R (R Z7139 u46 46) u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3341,Z7647,(R u65 Z30 65)⟩,⟨(R u91 Z973 91),Z4170,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1648,(R (R Z4765 u8 8) u72 72),Z1648,Z1648⟩,⟨Z2639,Z5492,Z2639,Z2639⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3578,Z7788,(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1161 21),Z4348,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1890 101),(R (R Z4865 u8 8) u72 72),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2857 u103 103),(R (R Z6742 u46 46) u110 110),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u91 Z550 91),Z3820,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1374 27),Z4510,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2157 108),Z5099,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2982 121),(R (R Z6986 u46 46) u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z733,(R (R Z4032 u8 8) u72 72),Z733,Z733⟩,⟨Z1534,Z4648,Z1534,Z1534⟩,⟨Z2412,Z5283,Z2412,Z2412⟩,⟨Z3257,Z7170,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3386,(R (R Z7675 u46 46) u110 110),(R u65 Z63 65)⟩,⟨(R (R Z1037 u82 82) u116 116),Z4214,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z4786 u8 8) u72 72),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2734 101),Z5676,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3642,(R (R Z7834 u46 46) u110 110),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1200 u85 85),Z4390,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1959 37),(R (R Z4899 u8 8) u72 72),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2887,Z6824,Z2887,Z2887⟩⟩,⟨⟨Z593,Z3860,Z593,Z593⟩,⟨(R u27 Z1401 27),Z4546,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2251 108),Z5135,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z3118 57),Z7014,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z777,Z4066,Z777,Z777⟩,⟨Z1550,Z4682,Z1550,Z1550⟩,⟨Z2445,Z5360,Z2445,Z2445⟩,⟨Z3274,Z7267,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3460,(R (R Z7723 u52 52) u116 116),(R u65 Z118 65)⟩,⟨(R u21 (R u18 Z1101 18) 21),Z4256,(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨Z1788,(R (R Z4804 u8 8) u72 72),Z1788,Z1788⟩,⟨Z2788,Z5747,Z2788,Z2788⟩⟩,⟨⟨Z475,Z3696,Z475,Z475⟩,⟨(R Z1227 u8 8),Z4432,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2035 u8 8) u38 38),Z4990,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z2916 57),(R (R Z6869 u46 46) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u13 Z621 13),Z3883,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u21 (R u13 Z1455 13) 21),Z4578,(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨(R u108 Z2267 108),Z5171,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3180,Z7073,Z3180,Z3180⟩⟩,⟨⟨Z804,Z4102,Z804,Z804⟩,⟨(R u91 Z1585 91),Z4718,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2488,Z5399,Z2488,Z2488⟩,⟨Z3295,(R (R Z7428 u46 46) u110 110),Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3316,(R (R Z7478 u46 46) u110 110),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u18 (R Z904 u17 17) 18),Z4144,(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,⟨Z1631,(R (R Z4753 u8 8) u72 72),Z1631,Z1631⟩,⟨(R (R Z2589 u82 82) u116 116),Z5457,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩⟩,⟨⟨(R Z188 u72 72),Z3546,(R (R Z7763 u52 52) u116 116),(R Z188 u72 72)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4316,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1851,(R (R Z4845 u8 8) u72 72),Z1851,Z1851⟩,⟨Z2830,Z5869,Z2830,Z2830⟩⟩,⟨⟨Z511,Z3784,Z511,Z511⟩,⟨Z1345,Z4476,Z1345,Z1345⟩,⟨(R u121 Z2106 121),Z5081,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2954 57),Z6935,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z714,(R (R Z4008 u8 8) u72 72),Z714,Z714⟩,⟨Z1515,Z4620,Z1515,Z1515⟩,⟨Z2385,Z5205,Z2385,Z2385⟩,⟨Z3220,Z7147,Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z35,Z3355,(R (R Z7654 u46 46) u110 110),Z35⟩,⟨(R u91 Z982 91),Z4180,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1652,(R (R Z4769 u8 8) u72 72),Z1652,Z1652⟩,⟨(R (R Z2645 u116 116) u123 123),Z5505,(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨(R Z296 u72 72),Z3603,(R (R Z7793 u52 52) u116 116),(R Z296 u72 72)⟩,⟨Z1180,Z4356,Z1180,Z1180⟩,⟨(R u101 Z1898 101),(R (R Z4874 u8 8) u72 72),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2862,Z6755,Z2862,Z2862⟩⟩,⟨⟨(R u91 Z558 91),Z3826,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1381 91),Z4518,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2170,Z5105,Z2170,Z2170⟩,⟨(R (R Z3074 u52 52) u59 59),(R (R Z6995 u46 46) u110 110),(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩,⟨⟨Z755,(R (R Z4040 u8 8) u72 72),Z755,Z755⟩,⟨Z1538,Z4656,Z1538,Z1538⟩,⟨Z2420,Z5312,Z2420,Z2420⟩,⟨(R Z3262 u123 123),(R (R Z7234 u52 52) u116 116),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3415,(R (R Z7683 u52 52) u116 116),(R u65 Z70 65)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4226,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R Z1734 u38 38),(R (R Z4790 u8 8) u72 72),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2764,Z5699,Z2764,Z2764⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z3652,(R (R (R (R Z7838 u46 46) u52 52) u110 110) u116 116),(R u13 (R u1 Z411 1) 13)⟩,⟨Z1205,Z4402,Z1205,Z1205⟩,⟨(R u37 Z1969 37),(R (R Z4903 u8 8) u72 72),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2894,Z6839,Z2894,Z2894⟩⟩,⟨⟨(R u108 Z600 108),Z3864,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1421 91),Z4554,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2255 108),Z5139,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3136 121),(R (R Z7025 u46 46) u110 110),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z783,Z4074,Z783,Z783⟩,⟨(R u27 Z1554 27),Z4690,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2460 u44 44),Z5369,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3278,(R (R (R (R Z7279 u46 46) u52 52) u110 110) u116 116),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3488,Z7733,(R u65 Z129 65)⟩,⟨(R u21 Z1105 21),Z4266,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1811,(R (R Z4809 u8 8) u72 72),Z1811,Z1811⟩,⟨Z2797,Z5751,Z2797,Z2797⟩⟩,⟨⟨Z484,Z3715,Z484,Z484⟩,⟨Z1232,Z4442,Z1232,Z1232⟩,⟨Z2051,Z5057,Z2051,Z2051⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z6873 u46 46) u110 110),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R u13 (R Z642 u5 5) 13),(R (R Z3976 u8 8) u72 72),(R u13 (R Z642 u5 5) 13),(R u13 (R Z642 u5 5) 13)⟩,⟨(R (R Z1496 u77 77) u89 89),Z4586,(R (R Z1496 u77 77) u89 89),(R (R Z1496 u77 77) u89 89)⟩,⟨(R u108 Z2271 108),Z5176,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3184 u46 46),Z7108,(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨Z810,Z4112,Z810,Z810⟩,⟨(R u91 Z1592 91),Z4726,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2516 121),Z5415,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3300,Z7432,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3322,Z7633,(R u65 Z22 65)⟩,⟨Z936,Z4154,Z936,Z936⟩,⟨Z1636,(R (R Z4757 u8 8) u72 72),Z1636,Z1636⟩,⟨(R (R Z2593 u82 82) u116 116),Z5463,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨(R Z192 u72 72),Z3564,Z7771,(R Z192 u72 72)⟩,⟨(R Z1147 u82 82),Z4324,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u108 Z1859 108),(R (R Z4852 u8 8) u72 72),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2839,Z6714,Z2839,Z2839⟩⟩,⟨⟨(R u27 Z522 27),Z3791,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4490,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2126,Z5086,Z2126,Z2126⟩,⟨(R u121 Z2974 121),Z6971,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z721 u77 77) u110 110),(R (R Z4016 u8 8) u72 72),(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨Z1520,Z4628,Z1520,Z1520⟩,⟨Z2392,Z5215,Z2392,Z2392⟩,⟨(R Z3237 u59 59),(R (R (R (R Z7159 u46 46) u52 52) u110 110) u116 116),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3373,Z7658,(R u1 Z39 1)⟩,⟨Z995,Z4188,Z995,Z995⟩,⟨Z1656,(R (R Z4777 u8 8) u72 72),Z1656,Z1656⟩,⟨(R u37 Z2708 37),Z5530,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3616,(R (R Z7805 u46 46) u110 110),(R (R Z321 u5 5) u8 8)⟩,⟨Z1184,Z4366,Z1184,Z1184⟩,⟨(R u101 Z1903 101),(R (R Z4885 u8 8) u72 72),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2869,Z6781,Z2869,Z2869⟩⟩,⟨⟨Z570,Z3833,Z570,Z570⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4526,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R (R Z2195 u44 44) u59 59),Z5112,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R u108 Z3090 108),(R (R Z7003 u46 46) u110 110),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z760,(R (R Z4046 u8 8) u72 72),Z760,Z760⟩,⟨Z1542,Z4664,Z1542,Z1542⟩,⟨(R Z2429 u103 103),Z5323,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3266,(R (R Z7251 u46 46) u110 110),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3434,(R (R Z7693 u52 52) u116 116),(R u1 Z91 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4234,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1760,(R (R Z4795 u8 8) u72 72),Z1760,Z1760⟩,⟨(R Z2776 u38 38),Z5704,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z441 65),Z3665,(R (R Z7843 u52 52) u116 116),(R u65 Z441 65)⟩,⟨Z1212,Z4410,Z1212,Z1212⟩,⟨(R u37 Z1973 37),Z4948,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2901,(R (R Z6844 u52 52) u116 116),Z2901,Z2901⟩⟩,⟨⟨Z605,Z3874,Z605,Z605⟩,⟨(R u91 Z1425 91),Z4562,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2259 108),Z5158,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3143 121),(R (R Z7032 u52 52) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z790,Z4084,Z790,Z790⟩,⟨(R u27 Z1564 27),Z4698,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2469,Z5373,Z2469,Z2469⟩,⟨Z3282,(R (R Z7283 u52 52) u116 116),Z3282,Z3282⟩⟩⟩,⟨⟨⟨Z149,Z3496,Z7738,Z149⟩,⟨Z1109,Z4280,Z1109,Z1109⟩,⟨Z1815,(R (R Z4815 u8 8) u72 72),Z1815,Z1815⟩,⟨Z2803,Z5813,Z2803,Z2803⟩⟩,⟨⟨Z492,Z3721,Z492,Z492⟩,⟨Z1240,Z4450,Z1240,Z1240⟩,⟨(R (R Z2060 u72 72) u103 103),Z5062,(R (R Z2060 u72 72) u103 103),(R (R Z2060 u72 72) u103 103)⟩,⟨(R u121 Z2939 121),(R (R Z6879 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u13 Z673 13),(R (R Z3984 u8 8) u72 72),(R u13 Z673 13),(R u13 Z673 13)⟩,⟨Z1501,Z4594,Z1501,Z1501⟩,⟨(R u108 Z2275 108),Z5181,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3195,(R (R Z7114 u52 52) u116 116),Z3195,Z3195⟩⟩,⟨⟨Z819,Z4120,Z819,Z819⟩,⟨Z1606,(R (R Z4733 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u121 Z2532 121),Z5421,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3304,Z7448,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3331,Z7640,(R u65 Z26 65)⟩,⟨(R u91 Z964 91),Z4162,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1643,(R (R Z4761 u8 8) u72 72),Z1643,Z1643⟩,⟨(R (R Z2618 u52 52) u59 59),Z5480,(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨Z247,Z3572,(R (R (R (R Z7783 u46 46) u52 52) u110 110) u116 116),Z247⟩,⟨Z1154,Z4340,Z1154,Z1154⟩,⟨(R u37 Z1880 37),(R (R Z4858 u8 8) u72 72),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2850,(R (R Z6725 u46 46) u110 110),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z541 91),Z3813,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1363 27),Z4502,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2141 u44 44),Z5092,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2978 121),Z6977,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u13 Z726 13),(R (R Z4024 u8 8) u72 72),(R u13 Z726 13),(R u13 Z726 13)⟩,⟨Z1528,Z4638,Z1528,Z1528⟩,⟨Z2404,Z5231,Z2404,Z2404⟩,⟨Z3246,(R (R Z7163 u52 52) u116 116),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3380,Z7664,(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1014 u52 52),Z4198,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z4782 u8 8) u72 72),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z5584,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R Z326 u5 5),Z3633,(R (R Z7812 u52 52) u116 116),(R Z326 u5 5)⟩,⟨(R Z1196 u85 85),Z4378,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1935 101),(R (R Z4890 u8 8) u72 72),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2879,Z6788,Z2879,Z2879⟩⟩,⟨⟨(R Z588 u44 44),Z3841,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1397 27),Z4534,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2203 108),Z5129,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3105,Z7008,Z3105,Z3105⟩⟩,⟨⟨(R Z772 u77 77),Z4054,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1546,Z4672,Z1546,Z1546⟩,⟨(R Z2434 u103 103),Z5341,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3270,Z7257,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3443,(R (R Z7708 u52 52) u116 116),(R u1 Z101 1)⟩,⟨(R u21 Z1097 21),Z4246,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1765,(R (R Z4800 u8 8) u72 72),Z1765,Z1765⟩,⟨Z2780,Z5732,Z2780,Z2780⟩⟩,⟨⟨Z463,Z3689,(R (R Z7849 u52 52) u116 116),Z463⟩,⟨(R Z1222 u8 8),Z4424,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2028,Z4960,Z2028,Z2028⟩,⟨(R Z2908 u116 116),(R (R Z6857 u46 46) u110 110),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u108 Z609 108),Z3879,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1429 91),Z4570,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2263 108),Z5163,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3155,(R (R Z7047 u46 46) u110 110),Z3155,Z3155⟩⟩,⟨⟨(R Z799 u8 8),Z4094,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1571 27),Z4710,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2479 108),Z5386,(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3291,(R (R Z7289 u52 52) u116 116),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3517,(R (R Z7754 u46 46) u110 110),(R Z164 u8 8)⟩,⟨(R u18 Z1113 18),Z4292,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨Z1822,(R (R Z4826 u8 8) u72 72),Z1822,Z1822⟩,⟨Z2807,Z5834,Z2807,Z2807⟩⟩,⟨⟨Z499,Z3752,Z499,Z499⟩,⟨Z1249,Z4460,Z1249,Z1249⟩,⟨(R u57 Z2067 57),Z5069,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2946,(R (R Z6895 u46 46) u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u13 Z679 13),(R (R Z3992 u8 8) u72 72),(R u13 Z679 13),(R u13 Z679 13)⟩,⟨Z1506,Z4602,Z1506,Z1506⟩,⟨(R u37 (R u13 Z2291 13) 37),Z5187,(R u37 (R u13 Z2291 13) 37),(R u37 (R u13 Z2291 13) 37)⟩,⟨(R Z3205 u110 110),Z7132,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z826,Z4128,Z826,Z826⟩,⟨Z1621,(R (R Z4740 u8 8) u72 72),Z1621,Z1621⟩,⟨(R u18 Z2548 18),Z5434,(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3308,(R (R Z7457 u52 52) u116 116),Z3308,Z3308⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3313,(R (R (R (R Z7475 u46 46) u52 52) u110 110) u116 116),(R u1 Z9 1)⟩,⟨(R u18 Z896 18),Z4138,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1628,(R (R Z4749 u8 8) u72 72),Z1628,Z1628⟩,⟨Z2573,Z5450,Z2573,Z2573⟩⟩,⟨⟨Z182,Z3525,(R (R Z7759 u52 52) u116 116),Z182⟩,⟨Z1137,Z4308,Z1137,Z1137⟩,⟨(R u108 Z1846 108),(R (R Z4836 u8 8) u72 72),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2824,Z5851,Z2824,Z2824⟩⟩,⟨⟨Z508,Z3762,Z508,Z508⟩,⟨Z1307,Z4470,Z1307,Z1307⟩,⟨(R u121 Z2096 121),Z5076,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2951 57),Z6912,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z708,(R (R Z4002 u8 8) u72 72),Z708,Z708⟩,⟨Z1511,Z4614,Z1511,Z1511⟩,⟨(R (R Z2325 u77 77) u110 110),Z5192,(R (R Z2325 u77 77) u110 110),(R (R Z2325 u77 77) u110 110)⟩,⟨(R Z3210 u110 110),(R (R Z7141 u52 52) u116 116),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,(R (R Z7648 u52 52) u116 116),(R u65 Z32 65)⟩,⟨(R u91 Z977 91),Z4174,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1649,(R (R Z4766 u8 8) u72 72),Z1649,Z1649⟩,⟨(R (R Z2641 u116 116) u123 123),Z5493,(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨Z290,Z3579,Z7789,Z290⟩,⟨(R u21 Z1163 21),Z4350,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1891 101),(R (R Z4866 u8 8) u72 72),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2858 u103 103),(R (R Z6744 u52 52) u116 116),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u91 Z554 91),Z3823,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4512,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u108 Z2158 108),Z5100,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2998,Z6989,Z2998,Z2998⟩⟩,⟨⟨(R u13 Z739 13),(R (R Z4034 u8 8) u72 72),(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1535,Z4650,Z1535,Z1535⟩,⟨Z2414,Z5305,Z2414,Z2414⟩,⟨(R Z3258 u123 123),(R (R Z7196 u46 46) u110 110),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3388,(R (R Z7676 u46 46) u110 110),(R u65 Z65 65)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4218,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z4787 u8 8) u72 72),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2738 101),Z5677,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3644,(R (R Z7835 u46 46) u110 110),(R (R Z350 u72 72) u103 103)⟩,⟨Z1201,Z4394,Z1201,Z1201⟩,⟨(R u37 Z1960 37),(R (R Z4900 u8 8) u72 72),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2888,(R (R Z6825 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u108 Z595 108),Z3861,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1402 27),Z4548,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2252 108),Z5136,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z3123 57),(R (R Z7022 u46 46) u110 110),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z778,Z4068,Z778,Z778⟩,⟨Z1551,Z4684,Z1551,Z1551⟩,⟨Z2455,Z5361,Z2455,Z2455⟩,⟨Z3275,(R (R Z7268 u52 52) u116 116),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3469,(R (R Z7727 u52 52) u116 116),(R u65 Z125 65)⟩,⟨(R u21 (R u18 Z1102 18) 21),Z4258,(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨Z1791,(R (R Z4805 u8 8) u72 72),Z1791,Z1791⟩,⟨Z2790,Z5748,Z2790,Z2790⟩⟩,⟨⟨Z478,Z3707,Z478,Z478⟩,⟨Z1228,Z4434,Z1228,Z1228⟩,⟨(R (R Z2037 u8 8) u38 38),Z5039,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u57 Z2917 57),(R (R (R (R Z6870 u46 46) u52 52) u110 110) u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u13 Z634 13),Z3885,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u21 (R u13 Z1467 13) 21),Z4580,(R u21 (R u13 Z1467 13) 21),(R u21 (R u13 Z1467 13) 21)⟩,⟨(R u108 Z2268 108),Z5172,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R Z3181 u46 46),(R (R Z7076 u46 46) u110 110),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z806,Z4106,Z806,Z806⟩,⟨(R u91 Z1586 91),Z4720,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2490 57),Z5401,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3297,Z7429,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,(R (R Z7479 u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R u18 (R Z906 u17 17) 18),Z4146,(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,⟨Z1632,(R (R Z4754 u8 8) u72 72),Z1632,Z1632⟩,⟨(R (R Z2590 u82 82) u116 116),Z5460,(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩⟩,⟨⟨(R Z189 u72 72),Z3547,(R (R Z7764 u52 52) u116 116),(R Z189 u72 72)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4318,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u108 Z1853 108),(R (R Z4846 u8 8) u72 72),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2831,Z5870,Z2831,Z2831⟩⟩,⟨⟨Z512,Z3786,Z512,Z512⟩,⟨Z1349,Z4478,Z1349,Z1349⟩,⟨(R u121 Z2109 121),Z5083,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2955 57),Z6937,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z718 u77 77),(R (R Z4010 u8 8) u72 72),(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1516,Z4622,Z1516,Z1516⟩,⟨Z2386,Z5206,Z2386,Z2386⟩,⟨(R Z3233 u59 59),(R (R Z7148 u52 52) u116 116),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3357,Z7655,(R u1 Z36 1)⟩,⟨Z985,Z4182,Z985,Z985⟩,⟨Z1653,(R (R Z4770 u8 8) u72 72),Z1653,Z1653⟩,⟨(R Z2646 u123 123),Z5506,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R Z297 u72 72),Z3613,Z7794,(R Z297 u72 72)⟩,⟨Z1181,Z4358,Z1181,Z1181⟩,⟨(R u101 Z1899 101),(R (R Z4876 u8 8) u72 72),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2863,(R (R Z6758 u46 46) u110 110),Z2863,Z2863⟩⟩,⟨⟨Z560,Z3828,Z560,Z560⟩,⟨(R u91 Z1387 91),Z4520,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2191 u44 44) u59 59),Z5106,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,⟨(R (R Z3075 u44 44) u59 59),Z6996,(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨Z757,(R (R Z4042 u8 8) u72 72),Z757,Z757⟩,⟨Z1539,Z4658,Z1539,Z1539⟩,⟨Z2421,Z5313,Z2421,Z2421⟩,⟨(R Z3263 u123 123),Z7238,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨Z88,Z3420,(R (R Z7684 u52 52) u116 116),Z88⟩,⟨(R u21 Z1044 21),Z4228,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1735 u38 38),(R (R Z4791 u8 8) u72 72),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2766,Z5700,Z2766,Z2766⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z3656,(R (R (R (R Z7839 u46 46) u52 52) u110 110) u116 116),(R u13 (R u1 Z417 1) 13)⟩,⟨Z1206,Z4404,Z1206,Z1206⟩,⟨(R u37 Z1970 37),Z4905,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2895,Z6840,Z2895,Z2895⟩⟩,⟨⟨Z602,Z3866,Z602,Z602⟩,⟨(R u91 Z1422 91),Z4556,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2256 108),Z5142,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3137 121),(R (R Z7026 u46 46) u110 110),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z784,Z4078,Z784,Z784⟩,⟨(R u27 Z1558 27),Z4692,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2466 108),Z5370,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3279,(R (R Z7280 u46 46) u110 110),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3489,(R (R Z7735 u46 46) u110 110),(R u65 Z130 65)⟩,⟨(R u18 Z1106 18),Z4270,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R Z1812 u103 103),(R (R Z4810 u8 8) u72 72),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2800,Z5752,Z2800,Z2800⟩⟩,⟨⟨Z486,Z3716,Z486,Z486⟩,⟨Z1234,Z4444,Z1234,Z1234⟩,⟨Z2054,Z5058,Z2054,Z2054⟩,⟨(R u121 Z2931 121),(R (R Z6874 u52 52) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u13 (R Z643 u5 5) 13),(R (R Z3978 u8 8) u72 72),(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u89 89),Z4588,(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R Z1498 u77 77) u85 85) u89 89)⟩,⟨(R u108 Z2272 108),Z5177,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3186,Z7110,Z3186,Z3186⟩⟩,⟨⟨Z813,Z4114,Z813,Z813⟩,⟨(R u91 Z1596 91),Z4728,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2519 121),Z5417,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3301,Z7434,Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R (R Z7637 u46 46) u110 110),(R u65 Z23 65)⟩,⟨(R u27 Z941 27),Z4156,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1640,(R (R Z4758 u8 8) u72 72),Z1640,Z1640⟩,⟨Z2594,Z5474,Z2594,Z2594⟩⟩,⟨⟨(R Z193 u72 72),Z3566,(R (R Z7772 u52 52) u116 116),(R Z193 u72 72)⟩,⟨Z1148,Z4326,Z1148,Z1148⟩,⟨(R u108 Z1862 108),(R (R Z4855 u8 8) u72 72),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2841,Z6721,Z2841,Z2841⟩⟩,⟨⟨(R u27 Z528 27),Z3792,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R Z1356 u89 89),Z4494,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2137,Z5087,Z2137,Z2137⟩,⟨(R u121 Z2975 121),Z6972,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z722 u77 77) u110 110),(R (R Z4018 u8 8) u72 72),(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,⟨Z1521,Z4630,Z1521,Z1521⟩,⟨Z2395,Z5218,Z2395,Z2395⟩,⟨Z3239,(R (R Z7160 u46 46) u110 110),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3375,(R (R Z7661 u46 46) u110 110),(R u1 Z40 1)⟩,⟨(R u18 Z1000 18),Z4190,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1657,(R (R Z4778 u8 8) u72 72),Z1657,Z1657⟩,⟨(R u37 (R u21 Z2710 21) 37),Z5538,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3619,(R (R Z7806 u46 46) u110 110),(R (R Z322 u5 5) u8 8)⟩,⟨Z1193,Z4368,Z1193,Z1193⟩,⟨(R (R u101 Z1904 101) u103 103),(R (R Z4886 u8 8) u72 72),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2873,Z6782,Z2873,Z2873⟩⟩,⟨⟨Z576,Z3835,Z576,Z576⟩,⟨Z1394,Z4528,Z1394,Z1394⟩,⟨(R u108 Z2197 108),Z5113,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u108 Z3094 108),(R (R Z7005 u52 52) u116 116),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z768,(R (R Z4048 u8 8) u72 72),Z768,Z768⟩,⟨Z1543,Z4666,Z1543,Z1543⟩,⟨(R Z2430 u103 103),Z5331,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3267,Z7252,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3437,Z7694,(R u1 Z92 1)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z4238,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨Z1761,(R (R Z4796 u8 8) u72 72),Z1761,Z1761⟩,⟨(R Z2777 u38 38),Z5705,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z3666,(R (R Z7844 u52 52) u116 116),(R (R Z455 u77 77) u89 89)⟩,⟨Z1214,Z4414,Z1214,Z1214⟩,⟨(R u37 Z1974 37),Z4951,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2905,Z6845,Z2905,Z2905⟩⟩,⟨⟨(R u108 Z606 108),Z3875,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1426 91),Z4564,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2260 108),Z5159,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3144 121),(R (R Z7033 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z793,Z4086,Z793,Z793⟩,⟨(R u27 Z1565 27),Z4702,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2470,Z5375,Z2470,Z2470⟩,⟨Z3283,Z7285,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z161,Z3508,(R (R Z7742 u46 46) u110 110),Z161⟩,⟨Z1110,Z4286,Z1110,Z1110⟩,⟨(R Z1817 u103 103),(R (R Z4819 u8 8) u72 72),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2804,Z5814,Z2804,Z2804⟩⟩,⟨⟨Z496,Z3722,Z496,Z496⟩,⟨Z1242,Z4454,Z1242,Z1242⟩,⟨(R (R Z2061 u72 72) u103 103),Z5065,(R (R Z2061 u72 72) u103 103),(R (R Z2061 u72 72) u103 103)⟩,⟨(R u121 Z2940 121),(R (R Z6880 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u13 Z674 13),(R (R Z3986 u8 8) u72 72),(R u13 Z674 13),(R u13 Z674 13)⟩,⟨Z1502,Z4596,Z1502,Z1502⟩,⟨Z2276,Z5182,Z2276,Z2276⟩,⟨Z3197,(R (R Z7122 u46 46) u110 110),Z3197,Z3197⟩⟩,⟨⟨Z822,Z4122,Z822,Z822⟩,⟨Z1608,(R (R Z4735 u8 8) u72 72),Z1608,Z1608⟩,⟨Z2537,Z5427,Z2537,Z2537⟩,⟨Z3305,(R (R Z7449 u52 52) u116 116),Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3333,Z7643,(R u65 Z27 65)⟩,⟨(R u91 Z967 91),Z4164,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1644,(R (R Z4762 u8 8) u72 72),Z1644,Z1644⟩,⟨(R (R Z2619 u52 52) u59 59),Z5481,(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3574,(R (R Z7784 u46 46) u110 110),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1156,Z4342,Z1156,Z1156⟩,⟨(R u37 Z1882 37),(R (R Z4861 u8 8) u72 72),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2853 u103 103),(R (R Z6727 u52 52) u116 116),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u91 Z544 91),Z3814,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1365 27),Z4504,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2143 u44 44) u46 46),Z5093,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u121 Z2979 121),(R (R Z6978 u52 52) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u13 Z728 13),(R (R Z4026 u8 8) u72 72),(R u13 Z728 13),(R u13 Z728 13)⟩,⟨Z1529,Z4642,Z1529,Z1529⟩,⟨Z2406,Z5233,Z2406,Z2406⟩,⟨Z3247,(R (R Z7167 u52 52) u116 116),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3382,Z7665,(R u1 Z44 1)⟩,⟨Z1021,Z4202,Z1021,Z1021⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z4783 u8 8) u72 72),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z5586,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z343,Z3635,(R (R Z7813 u52 52) u116 116),Z343⟩,⟨(R Z1197 u85 85),Z4382,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1937 101),(R (R Z4892 u8 8) u72 72),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2881 u52 52),(R (R Z6789 u52 52) u116 116),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R Z589 u44 44),Z3854,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1398 27),Z4538,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2205 108),Z5131,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z3106 57),(R (R Z7010 u46 46) u110 110),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z773 u77 77),Z4058,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1547,Z4676,Z1547,Z1547⟩,⟨Z2435,Z5352,Z2435,Z2435⟩,⟨Z3271,(R (R Z7259 u46 46) u110 110),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3445,(R (R (R (R Z7719 u46 46) u52 52) u110 110) u116 116),(R u65 Z115 65)⟩,⟨(R u21 Z1098 21),Z4250,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1773,(R (R Z4801 u8 8) u72 72),Z1773,Z1773⟩,⟨Z2781,Z5734,Z2781,Z2781⟩⟩,⟨⟨Z469,Z3690,(R (R Z7850 u52 52) u116 116),Z469⟩,⟨(R Z1224 u8 8),Z4426,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2032 u38 38),Z4962,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R Z2910 u116 116),Z6858,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u108 Z610 108),Z3880,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1430 91),Z4572,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2264 108),Z5165,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3158,(R (R Z7049 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨(R Z801 u8 8),Z4096,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1572 27),Z4712,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 Z2480 108),Z5387,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3292,Z7292,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3519,(R (R (R (R Z7755 u46 46) u52 52) u110 110) u116 116),(R Z166 u8 8)⟩,⟨(R u18 Z1114 18),Z4294,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨Z1825,(R (R Z4827 u8 8) u72 72),Z1825,Z1825⟩,⟨Z2808,Z5847,Z2808,Z2808⟩⟩,⟨⟨Z501,Z3754,Z501,Z501⟩,⟨(R Z1250 u72 72),Z4462,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u57 Z2070 57),Z5071,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2947 57),(R (R Z6897 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z682,(R (R Z3994 u8 8) u72 72),Z682,Z682⟩,⟨Z1507,Z4604,Z1507,Z1507⟩,⟨(R u37 (R u13 Z2294 13) 37),Z5188,(R u37 (R u13 Z2294 13) 37),(R u37 (R u13 Z2294 13) 37)⟩,⟨Z3206,(R (R Z7133 u52 52) u116 116),Z3206,Z3206⟩⟩,⟨⟨(R Z828 u72 72),Z4130,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1622,(R (R Z4741 u8 8) u72 72),Z1622,Z1622⟩,⟨(R u18 Z2551 18),Z5436,(R u18 Z2551 18),(R u18 Z2551 18)⟩,⟨Z3309,(R (R Z7462 u46 46) u110 110),Z3309,Z3309⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3314,(R (R Z7476 u46 46) u110 110),(R u1 Z11 1)⟩,⟨(R u18 Z898 18),Z4140,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1629,(R (R Z4751 u8 8) u72 72),Z1629,Z1629⟩,⟨Z2584,Z5452,Z2584,Z2584⟩⟩,⟨⟨Z183,Z3539,Z7760,Z183⟩,⟨Z1141,Z4310,Z1141,Z1141⟩,⟨Z1848,(R (R Z4838 u8 8) u72 72),Z1848,Z1848⟩,⟨Z2827,Z5858,Z2827,Z2827⟩⟩,⟨⟨Z509,Z3763,Z509,Z509⟩,⟨(R u18 Z1324 18),Z4472,(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R u121 Z2100 121),Z5077,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2952 57),(R (R Z6913 u52 52) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z709,(R (R Z4004 u8 8) u72 72),Z709,Z709⟩,⟨Z1512,Z4616,Z1512,Z1512⟩,⟨Z2382,Z5198,Z2382,Z2382⟩,⟨Z3211,Z7143,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3352,Z7649,(R u65 Z33 65)⟩,⟨(R u91 Z979 91),Z4176,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1650,(R (R Z4767 u8 8) u72 72),Z1650,Z1650⟩,⟨(R (R Z2642 u116 116) u123 123),Z5495,(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨(R Z294 u72 72),Z3598,(R (R Z7791 u52 52) u116 116),(R Z294 u72 72)⟩,⟨(R u21 Z1164 21),Z4352,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1892 101),(R (R Z4867 u8 8) u72 72),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2859,Z6749,Z2859,Z2859⟩⟩,⟨⟨(R u91 Z555 91),Z3824,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1379 91),Z4514,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2159 108),Z5103,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3052,Z6992,Z3052,Z3052⟩⟩,⟨⟨Z744,(R (R Z4036 u8 8) u72 72),Z744,Z744⟩,⟨Z1536,Z4652,Z1536,Z1536⟩,⟨Z2415,Z5307,Z2415,Z2415⟩,⟨(R Z3259 u123 123),Z7197,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3390,(R (R Z7678 u52 52) u116 116),(R u65 Z66 65)⟩,⟨(R (R Z1039 u82 82) u116 116),Z4220,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1712,(R (R Z4788 u8 8) u72 72),Z1712,Z1712⟩,⟨(R u101 Z2740 101),Z5678,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z352 u103 103),Z3645,(R (R Z7836 u46 46) u110 110),(R Z352 u103 103)⟩,⟨Z1202,Z4396,Z1202,Z1202⟩,⟨(R u37 Z1961 37),(R (R Z4901 u8 8) u72 72),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2889,(R (R Z6833 u46 46) u110 110),Z2889,Z2889⟩⟩,⟨⟨Z596,Z3862,Z596,Z596⟩,⟨(R u27 Z1403 27),Z4550,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2253 108),Z5137,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3124 57),(R (R (R (R Z7023 u46 46) u52 52) u110 110) u116 116),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z780,Z4070,Z780,Z780⟩,⟨Z1552,Z4686,Z1552,Z1552⟩,⟨(R (R Z2456 u44 44) u46 46),Z5363,(R (R Z2456 u44 44) u46 46),(R (R Z2456 u44 44) u46 46)⟩,⟨Z3276,Z7270,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3472,(R (R Z7728 u52 52) u116 116),(R u65 Z126 65)⟩,⟨(R u21 Z1103 21),Z4262,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1799,(R (R Z4806 u8 8) u72 72),Z1799,Z1799⟩,⟨Z2792,Z5749,Z2792,Z2792⟩⟩,⟨⟨Z480,Z3708,Z480,Z480⟩,⟨Z1229,Z4436,Z1229,Z1229⟩,⟨Z2048,Z5048,Z2048,Z2048⟩,⟨(R u57 Z2923 57),(R (R Z6871 u46 46) u110 110),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u13 Z637 13),Z3890,(R u13 Z637 13),(R u13 Z637 13)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u89 89),Z4582,(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R (R Z1494 u77 77) u85 85) u89 89)⟩,⟨(R u108 Z2269 108),Z5174,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3182 u46 46),(R (R Z7078 u52 52) u116 116),(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨Z807,Z4108,Z807,Z807⟩,⟨(R u91 Z1590 91),Z4722,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2499 57),Z5412,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3298,(R (R Z7430 u52 52) u116 116),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,(R (R Z7483 u52 52) u116 116),(R u65 Z20 65)⟩,⟨(R u18 (R Z908 u17 17) 18),Z4150,(R u18 (R Z908 u17 17) 18),(R u18 (R Z908 u17 17) 18)⟩,⟨Z1634,(R (R Z4755 u8 8) u72 72),Z1634,Z1634⟩,⟨(R (R Z2591 u82 82) u116 116),Z5461,(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩⟩,⟨⟨(R Z190 u72 72),Z3550,(R (R Z7765 u52 52) u116 116),(R Z190 u72 72)⟩,⟨(R Z1145 u85 85),Z4320,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u108 Z1855 108),(R (R Z4847 u8 8) u72 72),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2834,Z5871,Z2834,Z2834⟩⟩,⟨⟨(R u27 Z515 27),Z3787,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1352,Z4482,Z1352,Z1352⟩,⟨Z2112,Z5084,Z2112,Z2112⟩,⟨(R u57 Z2956 57),(R (R Z6940 u46 46) u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z719 u77 77) u110 110),(R (R Z4012 u8 8) u72 72),(R (R Z719 u77 77) u110 110),(R (R Z719 u77 77) u110 110)⟩,⟨Z1518,Z4624,Z1518,Z1518⟩,⟨Z2388,Z5213,Z2388,Z2388⟩,⟨(R Z3234 u59 59),Z7150,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3359,(R (R Z7656 u52 52) u116 116),(R u1 Z37 1)⟩,⟨Z989,Z4184,Z989,Z989⟩,⟨Z1654,(R (R Z4773 u8 8) u72 72),Z1654,Z1654⟩,⟨Z2700,Z5507,Z2700,Z2700⟩⟩,⟨⟨Z298,Z3614,(R (R Z7803 u46 46) u110 110),Z298⟩,⟨Z1182,Z4360,Z1182,Z1182⟩,⟨(R u101 Z1901 101),(R (R Z4882 u8 8) u72 72),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2867,Z6759,Z2867,Z2867⟩⟩,⟨⟨Z565,Z3829,Z565,Z565⟩,⟨(R u91 Z1388 91),Z4522,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2193 u44 44) u59 59),Z5107,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R Z6997 u52 52) u116 116),(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩,⟨⟨Z758,(R (R Z4043 u8 8) u72 72),Z758,Z758⟩,⟨Z1540,Z4660,Z1540,Z1540⟩,⟨Z2424,Z5316,Z2424,Z2424⟩,⟨Z3264,(R (R Z7242 u46 46) u110 110),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3432,Z7685,(R u1 Z89 1)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4230,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R Z1737 u38 38),(R (R Z4792 u8 8) u72 72),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2768,Z5702,Z2768,Z2768⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z3661,(R (R Z7840 u46 46) u110 110),(R u13 (R u1 Z424 1) 13)⟩,⟨Z1208,Z4406,Z1208,Z1208⟩,⟨(R u37 Z1971 37),Z4937,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2899,(R (R Z6842 u46 46) u110 110),Z2899,Z2899⟩⟩,⟨⟨Z603,Z3868,Z603,Z603⟩,⟨(R u91 Z1423 91),Z4558,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2257 108),Z5144,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3138 121),(R (R Z7027 u52 52) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z787,Z4080,Z787,Z787⟩,⟨(R u27 Z1559 27),Z4694,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2467 108),Z5371,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3280,(R (R Z7281 u46 46) u110 110),Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z139,Z3491,Z7736,Z139⟩,⟨(R u18 Z1107 18),Z4276,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R Z1813 u103 103),(R (R Z4811 u8 8) u72 72),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2801,Z5785,Z2801,Z2801⟩⟩,⟨⟨Z488,Z3718,Z488,Z488⟩,⟨Z1236,Z4446,Z1236,Z1236⟩,⟨(R Z2058 u103 103),Z5059,(R Z2058 u103 103),(R Z2058 u103 103)⟩,⟨(R u121 Z2932 121),Z6875,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z671,(R (R Z3980 u8 8) u72 72),Z671,Z671⟩,⟨(R (R (R Z1499 u77 77) u85 85) u89 89),Z4590,(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R (R Z1499 u77 77) u85 85) u89 89)⟩,⟨(R u108 Z2273 108),Z5179,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3188,(R (R Z7112 u46 46) u110 110),Z3188,Z3188⟩⟩,⟨⟨Z815,Z4116,Z815,Z815⟩,⟨(R u91 Z1597 91),Z4730,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2525 121),Z5419,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3302,(R (R Z7438 u46 46) u110 110),Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3326,Z7638,(R u65 Z24 65)⟩,⟨(R u27 Z945 27),Z4158,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1641,(R (R Z4759 u8 8) u72 72),Z1641,Z1641⟩,⟨Z2606,Z5478,Z2606,Z2606⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3569,Z7774,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1151 21),Z4332,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z1867 u116 116),(R (R Z4856 u8 8) u72 72),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2845,Z6722,Z2845,Z2845⟩⟩,⟨⟨(R u27 Z531 27),Z3810,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1357 u82 82) u89 89),Z4498,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R (R Z2138 u44 44) u46 46),Z5089,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u121 Z2976 121),Z6974,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z4020 u8 8) u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1525,Z4634,Z1525,Z1525⟩,⟨Z2398,Z5221,Z2398,Z2398⟩,⟨Z3240,(R (R Z7161 u46 46) u110 110),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3376,Z7662,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1001 18),Z4194,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1658,(R (R Z4780 u8 8) u72 72),Z1658,Z1658⟩,⟨(R u37 Z2714 37),Z5568,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3620,(R (R Z7808 u52 52) u116 116),(R (R Z323 u5 5) u8 8)⟩,⟨Z1194,Z4370,Z1194,Z1194⟩,⟨(R u101 Z1932 101),(R (R Z4887 u8 8) u72 72),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2874,Z6785,Z2874,Z2874⟩⟩,⟨⟨Z582,Z3839,Z582,Z582⟩,⟨(R u27 Z1395 27),Z4530,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2198 108),Z5114,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u108 Z3097 108),Z7006,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z770,Z4050,Z770,Z770⟩,⟨Z1544,Z4668,Z1544,Z1544⟩,⟨(R Z2432 u103 103),Z5333,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3268,(R (R Z7253 u52 52) u116 116),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3439,(R (R Z7699 u46 46) u110 110),(R u1 Z99 1)⟩,⟨Z1095,Z4240,Z1095,Z1095⟩,⟨Z1762,(R (R Z4797 u8 8) u72 72),Z1762,Z1762⟩,⟨(R Z2778 u38 38),Z5706,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z459,Z3668,(R (R Z7845 u52 52) u116 116),Z459⟩,⟨Z1216,Z4418,Z1216,Z1216⟩,⟨Z2011,Z4955,Z2011,Z2011⟩,⟨(R Z2906 u116 116),(R (R Z6850 u46 46) u110 110),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u108 Z607 108),Z3876,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1427 91),Z4566,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2261 108),Z5161,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3149 121),Z7034,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z796,Z4088,Z796,Z796⟩,⟨(R u27 Z1566 27),Z4704,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2471,Z5379,Z2471,Z2471⟩,⟨Z3284,(R (R Z7287 u52 52) u116 116),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3510,Z7743,(R Z162 u8 8)⟩,⟨Z1111,Z4288,Z1111,Z1111⟩,⟨Z1818,(R (R Z4822 u8 8) u72 72),Z1818,Z1818⟩,⟨Z2805,Z5815,Z2805,Z2805⟩⟩,⟨⟨Z497,Z3724,Z497,Z497⟩,⟨Z1245,Z4456,Z1245,Z1245⟩,⟨(R (R Z2062 u72 72) u103 103),Z5066,(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,⟨(R u121 Z2942 121),Z6883,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u13 Z676 13),(R (R Z3988 u8 8) u72 72),(R u13 Z676 13),(R u13 Z676 13)⟩,⟨Z1504,Z4598,Z1504,Z1504⟩,⟨(R u37 Z2287 37),Z5184,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3199,Z7129,Z3199,Z3199⟩⟩,⟨⟨(R Z824 u72 72),Z4124,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1609,(R (R Z4736 u8 8) u72 72),Z1609,Z1609⟩,⟨Z2541,Z5431,Z2541,Z2541⟩,⟨Z3306,Z7450,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3337,Z7644,(R u65 Z28 65)⟩,⟨(R u91 Z970 91),Z4166,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1646,(R (R Z4763 u8 8) u72 72),Z1646,Z1646⟩,⟨Z2632,Z5487,Z2632,Z2632⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3575,(R (R Z7785 u46 46) u110 110),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1158,Z4344,Z1158,Z1158⟩,⟨(R u37 Z1885 37),(R (R Z4862 u8 8) u72 72),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2855 u103 103),Z6731,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u91 Z546 91),Z3816,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1371 27),Z4506,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2145 108),Z5095,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2980 121),Z6979,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z729,(R (R Z4028 u8 8) u72 72),Z729,Z729⟩,⟨Z1530,Z4644,Z1530,Z1530⟩,⟨Z2407,Z5234,Z2407,Z2407⟩,⟨Z3251,(R (R Z7168 u52 52) u116 116),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3384,(R (R Z7673 u46 46) u110 110),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1032,Z4204,Z1032,Z1032⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z4784 u8 8) u72 72),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2729 101),Z5649,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z347 u72 72),Z3639,(R (R Z7814 u52 52) u116 116),(R Z347 u72 72)⟩,⟨(R Z1198 u85 85),Z4386,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1938 101),(R (R Z4896 u8 8) u72 72),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2882 u52 52),Z6819,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R Z590 u44 44),Z3858,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1399 27),Z4542,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2222 u123 123),Z5132,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u57 Z3111 57),Z7011,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z774 u77 77),Z4062,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1548,Z4678,Z1548,Z1548⟩,⟨Z2443,Z5354,Z2443,Z2443⟩,⟨Z3272,(R (R Z7261 u52 52) u116 116),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3446,(R (R Z7720 u46 46) u110 110),(R u65 Z116 65)⟩,⟨(R u21 Z1099 21),Z4252,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1786,(R (R Z4802 u8 8) u72 72),Z1786,Z1786⟩,⟨Z2783,Z5735,Z2783,Z2783⟩⟩,⟨⟨Z471,Z3691,(R (R Z7851 u52 52) u116 116),Z471⟩,⟨(R Z1225 u8 8),Z4428,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2033 u8 8) u38 38),Z4965,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R Z2911 u116 116),(R (R Z6859 u52 52) u116 116),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u108 Z611 108),Z3881,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1446,Z4574,Z1446,Z1446⟩,⟨(R u108 Z2265 108),Z5168,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3173,Z7070,Z3173,Z3173⟩⟩,⟨⟨(R Z802 u8 8),Z4098,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1580 91),Z4714,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2481,Z5388,Z2481,Z2481⟩,⟨Z3293,Z7423,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3521,(R (R Z7756 u46 46) u110 110),(R Z167 u8 8)⟩,⟨Z1115,Z4298,Z1115,Z1115⟩,⟨Z1831,(R (R Z4828 u8 8) u72 72),Z1831,Z1831⟩,⟨Z2811,Z5848,Z2811,Z2811⟩⟩,⟨⟨Z504,Z3756,Z504,Z504⟩,⟨(R Z1251 u72 72),Z4464,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u57 Z2074 57),Z5072,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2948 57),Z6900,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z683,(R (R Z3996 u8 8) u72 72),Z683,Z683⟩,⟨Z1508,Z4606,Z1508,Z1508⟩,⟨(R u37 (R u13 Z2296 13) 37),Z5189,(R u37 (R u13 Z2296 13) 37),(R u37 (R u13 Z2296 13) 37)⟩,⟨(R Z3207 u110 110),Z7135,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z829 u72 72),Z4132,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1623,(R (R Z4745 u8 8) u72 72),Z1623,Z1623⟩,⟨Z2558,Z5441,Z2558,Z2558⟩,⟨Z3310,(R (R Z7464 u52 52) u116 116),Z3310,Z3310⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35609 ok35609)
