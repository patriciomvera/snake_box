import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s44330 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3260685) (lf 882795691481890852) (lf 155655)) (node (lf 319523) (lf 139651064365182) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 1080969475228827712) (lf 1728707) (lf 1728707)) (node (lf 15369789637) (lf 999913478498795600) (lf 15369789637) (lf 15369789637))) (node (node (lf 7379454313395251101828) (lf 3473719) (lf 891820486949388356) (lf 7379454313395251101828)) (node (lf 828755251310133384) (lf 1035951072684589152) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1925339) (lf 1112497968739041288) (lf 1925339) (lf 1925339)) (node (lf 13429788193594314408036) (lf 7231970428395444469768) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 954862087250813074) (lf 3178861) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93696104730989123072213014) (lf 900818891184865332) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12618104422856248672278) (lf 1062947928283119636) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1728691) (lf 8707709956493916209164) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 954870333587488792) (lf 15944730714125) (lf 15944730714125)) (node (lf 11658900736126696767540) (lf 105564659515420) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1826911) (lf 103366105989168) (lf 1826911) (lf 1826911)) (node (lf 16980598973) (lf 8707583863400931000346) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 873787397950718084) (lf 3244315) (lf 7674737337554715590692) (lf 873787397950718084)) (node (lf 99517413499043) (lf 1035935128759353396) (lf 99517413499043) (lf 99517413499043)) (node (lf 56629748359175) (lf 1117015864433901664) (lf 56629748359175) (lf 56629748359175)) (node (lf 1612353544697692198) (lf 630578717843881992) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 10671497351) (lf 3227973) (lf 1062971566440939614) (lf 10671497351)) (node (lf 1433647) (lf 1144046259834699888) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 693631311851765772) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368016167084) (lf 8707800026287440527368) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14429708439) (lf 3375481) (lf 14429708439) (lf 14429708439)) (node (lf 4362543157) (lf 1008916277358231624) (lf 4362543157) (lf 4362543157)) (node (lf 15101255833) (lf 936847139119169562) (lf 15101255833) (lf 15101255833)) (node (lf 16712114357) (lf 1062926486464200716) (lf 16712114357) (lf 16712114357))) (node (node (lf 10551960982613844549654) (lf 116561319460892) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1135012671898730676) (lf 1144013269854748700) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 122610245099679) (lf 135805524607024) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114587327) (lf 7305793443383040573466) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 4764917767) (lf 3195173) (lf 936856480001851440) (lf 4764917767)) (node (lf 1368103) (lf 963877535526600768) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 9371846811632964010042) (lf 44535120453641) (lf 44535120453641)) (node (lf 16711999657) (lf 6051225685288554807304) (lf 16711999657) (lf 16711999657))) (node (node (lf 114909770817677) (lf 3178833) (lf 114909770817677) (lf 114909770817677)) (node (lf 434227) (lf 116557896908828) (lf 434227) (lf 434227)) (node (lf 1080987069898653840) (lf 1112492471449255948) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 139654084772014) (lf 693631311650439180) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 88520954929289) (lf 3383707) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711688377) (lf 756688302966538264) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867253227672) (lf 882793492458659872) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2039929) (lf 8191093040436098662420) (lf 2039929) (lf 2039929))) (node (node (lf 35736342749213) (lf 1026927928028200990) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114341567) (lf 954857689606422558) (lf 17114341567) (lf 17114341567)) (node (lf 1843423) (lf 1062952874139287612) (lf 1843423) (lf 1843423)) (node (lf 70926889525313) (lf 7305649331493499338784) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1188989886728839174) (lf 3440943) (lf 8191237177614407335996) (lf 1188989886728839174)) (node (lf 26940786663433) (lf 1144024269602144328) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490495625) (lf 630578722608611336) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664419893416) (lf 8707583853505326350344) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 29138736029715) (lf 3162463) (lf 29138736029715) (lf 29138736029715)) (node (lf 103916265447589) (lf 900812294115098664) (lf 103916265447589) (lf 103916265447589)) (node (lf 1745107) (lf 1112518859728715788) (lf 1745107) (lf 1745107)) (node (lf 958515) (lf 7231862344203410636812) (lf 958515) (lf 958515))) (node (node (lf 50031738724379) (lf 116561319952468) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844221082) (lf 8265042148516679974936) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16846151899) (lf 98417296932900) (lf 16846151899) (lf 16846151899)) (node (lf 16980599019) (lf 8707745989688981749780) (lf 16980599019) (lf 16980599019))) (node (node (lf 106113677910161) (lf 1080971124227833896) (lf 106113677910161) (lf 106113677910161)) (node (lf 35737953509409) (lf 7084387486198430908456) (lf 35737953509409) (lf 35737953509409)) (node (lf 15772475619) (lf 1112518863486812228) (lf 15772475619) (lf 15772475619)) (node (lf 3318163) (lf 846764699466301472) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3178773) (lf 1062939679261065252) (lf 548899)) (node (lf 1017911383462019235) (lf 1008913530592428078) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1459212463588810818) (lf 1008916279237279816) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 125909316706469) (lf 1062963869255565392) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155085) (lf 3391803) (lf 8707863109667572662340) (lf 1155085)) (node (lf 163834346455074) (lf 1144037463741677664) (lf 163834346455074) (lf 163834346455074)) (node (lf 15906513101) (lf 1112503466297262088) (lf 15906513101) (lf 15906513101)) (node (lf 1639378441600868452) (lf 8707709954294892953608) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1237015) (lf 3309933) (lf 1237015) (lf 1237015)) (node (lf 1515671) (lf 1008908580776837178) (lf 1515671) (lf 1515671)) (node (lf 14430134471) (lf 806232304564568090) (lf 14430134471) (lf 14430134471)) (node (lf 8121131109) (lf 8191237151226128269324) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537319477269) (lf 1116999920173121560) (lf 33537319477269) (lf 33537319477269)) (node (lf 106115557187765) (lf 136350985551900) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332689936415) (lf 107764152565808) (lf 53332689936415) (lf 53332689936415)) (node (lf 16980484285) (lf 7674584209669826576410) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 13221568645) (lf 3391773) (lf 8191291207615796346916) (lf 13221568645)) (node (lf 125905692598437) (lf 1144021519816441908) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 1144046258291196016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007367) (lf 8190984947447971807240) (lf 15504007367) (lf 15504007367))) (node (node (lf 10604380294) (lf 3162439) (lf 10604380294) (lf 10604380294)) (node (lf 1433767) (lf 83572547616792) (lf 1433767) (lf 1433767)) (node (lf 1513262256791076936) (lf 806232303625043980) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9298240007367613317292) (lf 5682263784414951669772) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 18143619768341) (lf 3473785) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362543145) (lf 1117002668415320136) (lf 4362543145) (lf 4362543145)) (node (lf 15101239497) (lf 1062947928685772826) (lf 15101239497) (lf 15101239497)) (node (lf 16443547861) (lf 7305604288900155785236) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805829783) (lf 126456924258332) (lf 10805829783) (lf 10805829783)) (node (lf 4362592315) (lf 954868679756480540) (lf 4362592315) (lf 4362592315)) (node (lf 1008928926708973726) (lf 16576938032) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70927023841377) (lf 882790197950447642) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11208302727) (lf 3326245) (lf 936857579513495600) (lf 11208302727)) (node (lf 6912532515) (lf 1080971125838446656) (lf 6912532515) (lf 6912532515)) (node (lf 13490512069) (lf 9371900862525073948744) (lf 13490512069) (lf 13490512069)) (node (lf 16175112361) (lf 7305604282303086018568) (lf 16175112361) (lf 16175112361))) (node (node (lf 1812111379) (lf 3293521) (lf 1812111379) (lf 1812111379)) (node (lf 1482931) (lf 138548129792028) (lf 1482931) (lf 1482931)) (node (lf 5704933395) (lf 1112496869495832588) (lf 5704933395) (lf 5704933395)) (node (lf 70926084186193) (lf 8707556834106585333772) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10805780629) (lf 3309953) (lf 10805780629) (lf 10805780629)) (node (lf 9150449853405299277976) (lf 900803493189877784) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1794139) (lf 891800691847618592) (lf 1794139) (lf 1794139)) (node (lf 1693423836756623416) (lf 882786895388868628) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 35736342732825) (lf 1144021518340046878) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819226783) (lf 8855301933377975222302) (lf 12819226783) (lf 12819226783)) (node (lf 15101321377) (lf 135802303545404) (lf 15101321377) (lf 15101321377)) (node (lf 70926620958785) (lf 846764694902800416) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 92918464454791) (lf 3244337) (lf 8191246184813662093372) (lf 92918464454791)) (node (lf 31339370061833) (lf 1035944475614822484) (lf 31339370061833) (lf 31339370061833)) (node (lf 14027399305) (lf 806232303356608520) (lf 14027399305) (lf 14027399305)) (node (lf 8255283307) (lf 7305649318299359805448) (lf 8255283307) (lf 8255283307))) (node (node (lf 29139004497941) (lf 3514795) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996881045) (lf 1080956279210246184) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916693) (lf 806232304161914900) (lf 14295916693) (lf 14295916693)) (node (lf 679987) (lf 738667313292935180) (lf 679987) (lf 679987))) (node (node (lf 10404368998033204142098) (lf 126456924602470) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126004372998078618) (lf 94568603435036) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101288661) (lf 1112496871106445348) (lf 15101288661) (lf 15101288661)) (node (lf 17114816731) (lf 8707754996888236507156) (lf 17114816731) (lf 17114816731))) (node (node (lf 123705863905425) (lf 107214062059566) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115557171361) (lf 837768498280611892) (lf 106115557171361) (lf 106115557171361)) (node (lf 59930162520101) (lf 135802840416324) (lf 59930162520101) (lf 59930162520101)) (node (lf 3514795) (lf 8707745996286051516448) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 7674692301558441803812) (lf 1335429)) (node (lf 55528894275619) (lf 1135014320159031342) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670172896167502018) (lf 1117002670294368328) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 1062971569863491678) (lf 16443547845) (lf 16443547845))) (node (node (lf 17985404941) (lf 3195197) (lf 8707800060372300988486) (lf 17985404941)) (node (lf 130304812884133) (lf 1135032463510175844) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758931085) (lf 1062924286836965384) (lf 13758931085) (lf 13758931085)) (node (lf 139104127639725) (lf 8191237149027105013768) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5838725143) (lf 3482023) (lf 5838725143) (lf 5838725143)) (node (lf 1466519) (lf 900825488254632000) (lf 1466519) (lf 1466519)) (node (lf 122609976631495) (lf 135800021188634) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566549) (lf 8191246158425383026700) (lf 8389566549) (lf 8389566549))) (node (node (lf 10478020867438799962124) (lf 107213658325020) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 139100906021045) (lf 1008901980485435420) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364451359) (lf 135802974158896) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023595583) (lf 999883785980215322) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 11074183301) (lf 3440927) (lf 1062939680603734052) (lf 11074183301)) (node (lf 125906229502117) (lf 1008913531397734458) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789314) (lf 9371846805035894243374) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16175128805) (lf 6051198663690790535176) (lf 16175128805) (lf 16175128805))) (node (node (lf 9731940489) (lf 3375433) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446959) (lf 900803498022076440) (lf 62126769446959) (lf 62126769446959)) (node (lf 132505178579089) (lf 806234502648332300) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114734823) (lf 7231790286609372577804) (lf 17114734823) (lf 17114734823))) (node (node (lf 31338296188949) (lf 3219847) (lf 31338296188949) (lf 31338296188949)) (node (lf 8120639529) (lf 1135024763506229334) (lf 8120639529) (lf 8120639529)) (node (lf 14295834777) (lf 738678303241830432) (lf 14295834777) (lf 14295834777)) (node (lf 991351) (lf 7305631310497920057364) (lf 991351) (lf 991351))) (node (node (lf 10671579287) (lf 139651063988252) (lf 10671579287) (lf 10671579287)) (node (lf 4228341791) (lf 1116998268757737500) (lf 4228341791) (lf 4228341791)) (node (lf 1843297) (lf 1112497972228702268) (lf 1843297) (lf 1843297)) (node (lf 70927023808577) (lf 891797397205205018) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1630343) (lf 3506473) (lf 999913472794427440) (lf 1630343)) (node (lf 11342766215) (lf 954873085252239432) (lf 11342766215) (lf 11342766215)) (node (lf 14027399367) (lf 9371972920119112007752) (lf 14027399367) (lf 14027399367)) (node (lf 16712081609) (lf 693629117995892744) (lf 16712081609) (lf 16712081609))) (node (node (lf 82814444134824463330082835) (lf 3490133) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1482805) (lf 1008893187614048286) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 936847138179645452) (lf 14295916691) (lf 14295916691)) (node (lf 1657395039200706608) (lf 7231844329804901122060) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 101715631349897) (lf 92368640958504) (lf 101715631349897) (lf 101715631349897)) (node (lf 4094124059) (lf 7379409281792660979736) (lf 4094124059) (lf 4094124059)) (node (lf 6107586587) (lf 936836688792412192) (lf 6107586587) (lf 6107586587)) (node (lf 8523849851) (lf 81372450783252) (lf 8523849851) (lf 8523849851))) (node (node (lf 10625612834976808796184) (lf 878304193193394216) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738356260897) (lf 900814494748966952) (lf 35738356260897) (lf 35738356260897)) (node (lf 15101206689) (lf 936856486645727300) (lf 15101206689) (lf 15101206689)) (node (lf 116061638510494949099438144) (lf 999887084515098656) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 110510650499205) (lf 3391797) (lf 8707800054874742849596) (lf 110510650499205)) (node (lf 10920724719606218129416) (lf 1144030866671910996) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 876623) (lf 98415417884680) (lf 876623) (lf 876623)) (node (lf 1941739) (lf 738665114269679624) (lf 1941739) (lf 1941739))) (node (node (lf 10182836931263069331474) (lf 3506533) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 6936804533563976614036) (lf 109962706681928) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443416773) (lf 846775146168942612) (lf 16443416773) (lf 16443416773)) (node (lf 2007251) (lf 936825693676109836) (lf 2007251) (lf 2007251))) (node (node (lf 102265185853586) (lf 139651064135806) (lf 102265185853586) (lf 102265185853586)) (node (lf 68723839311931) (lf 783718697226534940) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980386005) (lf 936847139790258212) (lf 16980386005) (lf 16980386005)) (node (lf 9372081034554964132026) (lf 936830094944108564) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1008894837821472912) (lf 109964250415176) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 106115624304800) (lf 864793394579767354) (lf 106115624304800) (lf 106115624304800)) (node (lf 59930162274341) (lf 1112503470458011718) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211529) (lf 8707755003485306273824) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597575) (lf 3490073) (lf 7674728330355460833316) (lf 1597575)) (node (lf 1315106070263537698) (lf 900827139937992756) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 8412670172895966150788) (lf 1135023665873649748) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307497435301) (lf 129750962987116) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112159850864772) (lf 3408193) (lf 1062958372301406278) (lf 112159850864772)) (node (lf 129754989961380) (lf 1135033563021803622) (lf 129754989961380) (lf 129754989961380)) (node (lf 5436465223) (lf 666609714087493644) (lf 5436465223) (lf 5436465223)) (node (lf 132507057627309) (lf 8191246156226359771144) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14429659287) (lf 3473779) (lf 14429659287) (lf 14429659287)) (node (lf 2023591) (lf 1116998270368809024) (lf 2023591) (lf 2023591)) (node (lf 16711868629) (lf 1112496870435356698) (lf 16711868629) (lf 16711868629)) (node (lf 7852433461) (lf 8707800028486463782924) (lf 7852433461) (lf 7852433461))) (node (node (lf 52229017165851) (lf 107214463729692) (lf 52229017165851) (lf 52229017165851)) (node (lf 139101174472877) (lf 1008905279020367900) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202833862871) (lf 135803645329456) (lf 140202833862871) (lf 140202833862871)) (node (lf 14093889002893308837950) (lf 7305757414586021543962) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 1105927) (lf 3277089) (lf 999902477677985840) (lf 1105927)) (node (lf 8412490009117514285188) (lf 1135014320964337722) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575395639430) (lf 8855446060660679245876) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712081639) (lf 7305577260705321746440) (lf 16712081639) (lf 16712081639))) (node (node (lf 14026940553) (lf 3244363) (lf 14026940553) (lf 14026940553)) (node (lf 1369155862660497448) (lf 98965710602268) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 132506252353681) (lf 98415686320140) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114685615) (lf 8707529812508821061644) (lf 17114685615) (lf 17114685615))) (node (node (lf 10330428896601853558792) (lf 3416479) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416622745) (lf 1135030261064368224) (lf 12416622745) (lf 12416622745)) (node (lf 16711950489) (lf 98417028497440) (lf 16711950489) (lf 16711950489)) (node (lf 2040055) (lf 6936714443421567451156) (lf 2040055) (lf 2040055))) (node (node (lf 14966841503) (lf 900827138461597726) (lf 14966841503) (lf 14966841503)) (node (lf 8523341855) (lf 1080989262411497500) (lf 8523341855) (lf 8523341855)) (node (lf 70925010214945) (lf 1112503469786923068) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926889590897) (lf 8707863086577828479002) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 40133852209159) (lf 3244331) (lf 122054381387824) (lf 40133852209159)) (node (lf 8486285992611741450374) (lf 1035937878545055816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399365) (lf 135799081689100) (lf 14027399365) (lf 14027399365)) (node (lf 1117024664420122824) (lf 7231844327605877866504) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 10403111059) (lf 3473751) (lf 10403111059) (lf 10403111059)) (node (lf 64325524299797) (lf 94569275457576) (lf 64325524299797) (lf 64325524299797)) (node (lf 46734814781461) (lf 1112511163147206668) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175177937) (lf 8707583855704349605900) (lf 16175177937) (lf 16175177937))) (node (node (lf 6789122479188201341064) (lf 107214464483380) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8254873627) (lf 900814493675225112) (lf 8254873627) (lf 8254873627)) (node (lf 1794259) (lf 999897534305124384) (lf 1794259) (lf 1794259)) (node (lf 8523833403) (lf 8707709960891962720276) (lf 8523833403) (lf 8523833403))) (node (node (lf 10625756967207516209176) (lf 963877533915988008) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 70922862583841) (lf 1144008874627416104) (lf 70922862583841) (lf 70922862583841)) (node (lf 6778806307) (lf 1112511166905303108) (lf 6778806307) (lf 6778806307)) (node (lf 3227907) (lf 7305757417884556427296) (lf 3227907) (lf 3227907)))) (node (node (node (lf 110512261177481) (lf 3522869) (lf 1062952874743267388) (lf 110512261177481)) (node (lf 101716168319113) (lf 1117010368419266646) (lf 101716168319113) (lf 101716168319113)) (node (lf 1794253) (lf 882803942382665736) (lf 1794253) (lf 1794253)) (node (lf 2056427) (lf 936823494652854280) (lf 2056427) (lf 2056427))) (node (node (lf 99516071190675) (lf 3424615) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 136350985748600) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443416725) (lf 936830091722645524) (lf 16443416725) (lf 16443416725)) (node (lf 2056419) (lf 7231970430594467725324) (lf 2056419) (lf 2056419))) (node (node (lf 981886983952621714) (lf 107213927677976) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738221977629) (lf 1080956277062172700) (lf 35738221977629) (lf 35738221977629)) (node (lf 138553499271380) (lf 1112511164757819428) (lf 138553499271380) (lf 138553499271380)) (node (lf 14020102025499227619388) (lf 720660605996105754) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1008911880453030032) (lf 126456924831846) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 565315) (lf 1144016571477246010) (lf 565315) (lf 565315)) (node (lf 13134568224772871192612) (lf 1062958371697426502) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3326217) (lf 936836692013875232) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 286727) (lf 3293453) (lf 891802890870849572) (lf 286727)) (node (lf 811043) (lf 878307492130979886) (lf 811043) (lf 811043)) (node (lf 1859779) (lf 1116998272247857216) (lf 1859779) (lf 1859779)) (node (lf 15369789605) (lf 1112511167710609488) (lf 15369789605) (lf 15369789605))) (node (node (lf 7379454317793297612932) (lf 3506487) (lf 8191291225207982391364) (lf 7379454317793297612932)) (node (lf 3959808035) (lf 1080987068958376032) (lf 3959808035) (lf 3959808035)) (node (lf 128657491853506) (lf 936823494652878856) (lf 128657491853506) (lf 128657491853506)) (node (lf 1639371844329750628) (lf 7305757404690416893960) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 7822230218758660702340) (lf 3195245) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515699) (lf 954862086713409588) (lf 1515699) (lf 1515699)) (node (lf 12618104419007622332438) (lf 1112518860265586708) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9224480056518695862450) (lf 846753704350023692) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537051025429) (lf 1008913529116033048) (lf 33537051025429) (lf 33537051025429)) (node (lf 11658900736126696767516) (lf 109962706092060) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 53332690034775) (lf 103362079457328) (lf 53332690034775) (lf 53332690034775)) (node (lf 16980549869) (lf 720660611364814874) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 9463472261) (lf 3277083) (lf 8191246171619522560036) (lf 9463472261)) (node (lf 125906229436579) (lf 1080971125033140276) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687948871) (lf 1135030262943416416) (lf 56630687948871) (lf 56630687948871)) (node (lf 13208400238163494748198) (lf 7231754255613330292744) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 11745239175) (lf 3260741) (lf 11745239175) (lf 11745239175)) (node (lf 3288719399) (lf 1135043458626453624) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192783) (lf 693631316415168524) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855504637150434525356) (lf 936823497874341896) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14429642887) (lf 3408249) (lf 14429642887) (lf 14429642887)) (node (lf 3825639465) (lf 1026930675867746376) (lf 3825639465) (lf 3825639465)) (node (lf 16711868617) (lf 936833392875012122) (lf 16711868617) (lf 16711868617)) (node (lf 16980549861) (lf 5903651739295679725588) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357615255) (lf 117660831105052) (lf 88521357615255) (lf 88521357615255)) (node (lf 1135012671898730668) (lf 864793387331960860) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 140202699612319) (lf 8590352432) (lf 140202699612319) (lf 140202699612319)) (node (lf 1148555360443547838) (lf 7674728324857902694426) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4765048839) (lf 3227941) (lf 999906875724562480) (lf 4765048839)) (node (lf 2751782947) (lf 1008913531800387648) (lf 2751782947) (lf 2751782947)) (node (lf 44535120437257) (lf 8265042170506912530496) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503794345) (lf 693629112627183624) (lf 15503794345) (lf 15503794345))) (node (node (lf 114909770817673) (lf 3211601) (lf 114909770817673) (lf 114909770817673)) (node (lf 483379) (lf 123154966773788) (lf 483379) (lf 483379)) (node (lf 1080987069898621072) (lf 882782497342382092) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 139654084739246) (lf 7231817308207136849932) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 10805780631) (lf 3441023) (lf 10805780631) (lf 10805780631)) (node (lf 12416524441) (lf 810731499300290584) (lf 12416524441) (lf 12416524441)) (node (lf 1117010369560772760) (lf 882803943993278496) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 1693423836756623476) (lf 8707601874500905631764) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 53328528793629) (lf 1080971123556745246) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819325103) (lf 1116987276192055326) (lf 12819325103) (lf 12819325103)) (node (lf 15101321425) (lf 103362683437107) (lf 15101321425) (lf 15101321425)) (node (lf 70926889394241) (lf 7674584212968361459744) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 9740205152083657170950) (lf 3457327) (lf 8707746011679214305340) (lf 9740205152083657170950)) (node (lf 31339370061861) (lf 963886881576763476) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490495625) (lf 1112466082901360648) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664285675688) (lf 720650715760164872) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 46730922074131) (lf 3318163) (lf 46730922074131) (lf 46730922074131)) (node (lf 103916265447573) (lf 963862688898400296) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916741) (lf 98415686975500) (lf 14295916741) (lf 14295916741)) (node (lf 974931) (lf 7305649320498383061004) (lf 974931) (lf 974931))) (node (node (lf 50031738740763) (lf 117660831580246) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004373065261234) (lf 9371846792941266337816) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14967070875) (lf 135800692277284) (lf 14967070875) (lf 14967070875)) (node (lf 16980599003) (lf 882786899415564308) (lf 16980599003) (lf 16980599003))) (node (node (lf 123705863954577) (lf 1116999921246863400) (lf 123705863954577) (lf 123705863954577)) (node (lf 70922862469153) (lf 8855337967672552390696) (lf 70922862469153) (lf 70922862469153)) (node (lf 8634112179769926238370) (lf 107760730013747) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326211) (lf 7305793446681575456800) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1161964990027153414) (lf 3195157) (lf 90168543805476) (lf 1161964990027153414)) (node (lf 1351717) (lf 1026927929101942830) (lf 1351717) (lf 1351717)) (node (lf 1459221259681833026) (lf 1026930677746794568) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16443613413) (lf 1112518864292118608) (lf 16443613413) (lf 16443613413))) (node (node (lf 17985404941) (lf 3440955) (lf 999906878006476868) (lf 17985404941)) (node (lf 163834346553390) (lf 1035953271707844708) (lf 163834346553390) (lf 163834346553390)) (node (lf 14027432077) (lf 999897532694511624) (lf 14027432077) (lf 14027432077)) (node (lf 139104396091627) (lf 846751505326768136) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1677910035) (lf 3342701) (lf 1677910035) (lf 1677910035)) (node (lf 2023609) (lf 1080966174814896186) (lf 2023609) (lf 2023609)) (node (lf 14967038151) (lf 1112477079225761818) (lf 14967038151) (lf 14967038151)) (node (lf 8121131093) (lf 8707745985290935238668) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537319477261) (lf 1135014318682636312) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115557187757) (lf 138550008840220) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825498701855) (lf 107760126033968) (lf 69825498701855) (lf 69825498701855)) (node (lf 1139548161054703804) (lf 846761396367917082) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 10000375941) (lf 3490077) (lf 8707800041680603316260) (lf 10000375941)) (node (lf 99517145063557) (lf 878307492936286266) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217821732469624815622) (lf 1135043457082949752) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892551) (lf 8707493781512778776584) (lf 1892551) (lf 1892551))) (node (node (lf 11678122118) (lf 3211591) (lf 11678122118) (lf 11678122118)) (node (lf 1564847) (lf 756688309945958424) (lf 1564847) (lf 1564847)) (node (lf 1513271052884099144) (lf 720652914179440652) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16175161575) (lf 6051198665889813790732) (lf 16175161575) (lf 16175161575))) (node (node (lf 13745439023113) (lf 3506553) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543129) (lf 1144024266179592264) (lf 4362543129) (lf 4362543129)) (node (lf 16711950549) (lf 1112518860668239898) (lf 16711950549) (lf 16711950549)) (node (lf 16443547829) (lf 7674539170375017906196) (lf 16443547829) (lf 16443547829))) (node (node (lf 12819112095) (lf 131954482479132) (lf 12819112095) (lf 12819112095)) (node (lf 4362592303) (lf 1008911876090232860) (lf 4362592303) (lf 4362592303)) (node (lf 1144037465621479582) (lf 882808893070671932) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70927023841345) (lf 7674737332057157451802) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13355786375) (lf 3375401) (lf 999907975236206640) (lf 13355786375)) (node (lf 6912598055) (lf 1116999922857476160) (lf 6912598055) (lf 6912598055)) (node (lf 13490512069) (lf 9371909869724328706120) (lf 13490512069) (lf 13490512069)) (node (lf 16711983305) (lf 7674539163777948139528) (lf 16711983305) (lf 16711983305))) (node (node (lf 5570207763) (lf 3342673) (lf 5570207763) (lf 5570207763)) (node (lf 1532083) (lf 94568604368926) (lf 1532083) (lf 1532083)) (node (lf 6107619411) (lf 891811141905858572) (lf 6107619411) (lf 6107619411)) (node (lf 70926084186161) (lf 693631317019148300) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 101715094446217) (lf 107212585435160) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 954846689523630104) (lf 1531963) (lf 1531963)) (node (lf 6376087635) (lf 891811143248035872) (lf 6376087635) (lf 6376087635)) (node (lf 2040053) (lf 936830091722620948) (lf 2040053) (lf 2040053))) (node (node (lf 53328528777241) (lf 107213927809064) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325167) (lf 9371846796239801221150) (lf 17114325167) (lf 17114325167)) (node (lf 1843409) (lf 891820490371940420) (lf 1843409) (lf 1843409)) (node (lf 70926084087873) (lf 882793492458635296) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 92919001325703) (lf 3309873) (lf 8707755018878469062716) (lf 92919001325703)) (node (lf 10920724719606218145828) (lf 1080980471888609364) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1646729) (lf 1112477078017802248) (lf 1646729) (lf 1646729)) (node (lf 893035) (lf 7674584199774221926408) (lf 893035) (lf 893035))) (node (node (lf 46731190542357) (lf 3375461) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859460773) (lf 98967590404148) (lf 134702859460773) (lf 134702859460773)) (node (lf 1745093) (lf 806234503185203220) (lf 1745093) (lf 1745093)) (node (lf 111830139851395718072385586) (lf 846753699786522636) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404369013426501156891) (lf 131954482741360) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1548349) (lf 810734797835190300) (lf 1548349) (lf 1548349)) (node (lf 16980386011) (lf 891811143516471332) (lf 16980386011) (lf 16980386011)) (node (lf 17114816699) (lf 891794098670321684) (lf 17114816699) (lf 17114816699))) (node (node (lf 123708011454617) (lf 107214464712756) (lf 123708011454617) (lf 123708011454617)) (node (lf 869299194305118368) (lf 864790096044884020) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 55531981545509) (lf 936857579513495603) (lf 55531981545509) (lf 55531981545509)) (node (lf 3547567) (lf 882793496485330976) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3375385) (lf 8191201135623248773156) (lf 1597573)) (node (lf 55528894308389) (lf 1144021519413788718) (lf 55528894308389) (lf 55528894308389)) (node (lf 7822338331541218279556) (lf 1144024268058640456) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 135804585246814) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743109) (lf 3277117) (lf 936857582734803014) (lf 95117487743109)) (node (lf 130303739076749) (lf 1144039662764933220) (lf 130303739076749) (lf 130303739076749)) (node (lf 1941709) (lf 1112518859460280328) (lf 1941709) (lf 1941709)) (node (lf 139104396091621) (lf 8707745983091911983112) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 84023517438318590189256710) (lf 3359091) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564839) (lf 1008911879311720512) (lf 1564839) (lf 1564839)) (node (lf 9076798001593970114710) (lf 846775146571595802) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566517) (lf 8707754992490189996044) (lf 8389566517) (lf 8389566517))) (node (node (lf 1302559) (lf 11543273500) (lf 1302559) (lf 1302559)) (node (lf 139100906021037) (lf 864790088797028380) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364418591) (lf 114354578415664) (lf 69825364418591) (lf 69825364418591)) (node (lf 69827243532351) (lf 1062934181702926362) (lf 69827243532351) (lf 69827243532351)))) (node (node (node (lf 13221666949) (lf 3178785) (lf 882808885621522480) (lf 13221666949)) (node (lf 125906229436549) (lf 1026927929907249210) (lf 125906229436549) (lf 125906229436549)) (node (lf 963880284776317062) (lf 7822284277342989189172) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16711999717) (lf 666607514862911496) (lf 16711999717) (lf 16711999717))) (node (node (lf 10805715085) (lf 3490121) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446953) (lf 1080947483117223960) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353737) (lf 738667312688955404) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175128751) (lf 7305577262904345001996) (lf 16175128751) (lf 16175128751))) (node (node (lf 31337759285257) (lf 3309947) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639513) (lf 1144031962760986710) (lf 8120639513) (lf 8120639513)) (node (lf 16711852185) (lf 806234503990509600) (lf 16711852185) (lf 16711852185)) (node (lf 1040503) (lf 7674566191972782178324) (lf 1040503) (lf 1040503))) (node (node (lf 12819095707) (lf 878294296917508126) (lf 12819095707) (lf 12819095707)) (node (lf 8523341883) (lf 1135012667535654940) (lf 8523341883) (lf 8523341883)) (node (lf 70925010329681) (lf 936852081955274803) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023743073) (lf 8191291202118238208026) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13355901063) (lf 3522857) (lf 1062963868517138480) (lf 13355901063)) (node (lf 15503532199) (lf 963880284506996808) (lf 15503532199) (lf 15503532199)) (node (lf 1646791) (lf 9371981927318366765128) (lf 1646791) (lf 1646791)) (node (lf 16712081577) (lf 6051252706886319079432) (lf 16712081577) (lf 16712081577))) (node (node (lf 10134659219) (lf 3359063) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286613) (lf 1116979578671136798) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134419) (lf 936825696293617676) (lf 14430134419) (lf 14430134419)) (node (lf 1974509) (lf 7305631306099873546252) (lf 1974509) (lf 1974509))) (node (node (lf 10805780617) (lf 107213659177000) (lf 10805780617) (lf 10805780617)) (node (lf 67624059232283) (lf 774711505085333528) (lf 67624059232283) (lf 67624059232283)) (node (lf 8255135771) (lf 936847139521822752) (lf 8255135771) (lf 8255135771)) (node (lf 8389615707) (lf 7231970434992514236436) (lf 8389615707) (lf 8389615707))) (node (node (lf 10625756950164884652056) (lf 878307491728326696) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 70922862583869) (lf 954857690277511208) (lf 70922862583869) (lf 70922862583869)) (node (lf 1859683) (lf 936856482619195460) (lf 1859683) (lf 1859683)) (node (lf 116061638501487749844697152) (lf 1062937480237809696) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 92919001325701) (lf 3424565) (lf 936852085176664124) (lf 92919001325701)) (node (lf 92919941079177) (lf 1008923977362178134) (lf 92919941079177) (lf 92919941079177)) (node (lf 876635) (lf 135798813229064) (lf 876635) (lf 876635)) (node (lf 15906726115) (lf 846751500763267080) (lf 15906726115) (lf 15906726115))) (node (node (lf 10182981046451145187346) (lf 3539301) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 9002857885867424759972) (lf 123156846215264) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295802005) (lf 882803943187972116) (lf 14295802005) (lf 14295802005)) (node (lf 2007219) (lf 999876089398820876) (lf 2007219) (lf 2007219))) (node (node (lf 119857371898002) (lf 83567380234264) (lf 119857371898002) (lf 119857371898002)) (node (lf 33539064504349) (lf 837761893560287260) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980385997) (lf 936838890433151012) (lf 16980385997) (lf 16980385997)) (node (lf 2072701) (lf 8707863083279293595668) (lf 2072701) (lf 2072701))) (node (node (lf 1008911880453079192) (lf 116561320181844) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115624272032) (lf 954865387127341114) (lf 106115624272032) (lf 106115624272032)) (node (lf 64328208785445) (lf 999907980940656710) (lf 64328208785445) (lf 64328208785445)) (node (lf 3227913) (lf 891800695740088352) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335443) (lf 3522841) (lf 8191237164420267802660) (lf 1335443)) (node (lf 1315106070263562277) (lf 954870335466537012) (lf 1315106070263562277) (lf 1315106070263562277)) (node (lf 1630279) (lf 1144030865128407124) (lf 1630279) (lf 1630279)) (node (lf 134705543946405) (lf 135805524770924) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 918828891648401540) (lf 3547567) (lf 8707863116264642429008) (lf 918828891648401540)) (node (lf 129753983254668) (lf 1144040762276560998) (lf 129753983254668) (lf 129753983254668)) (node (lf 6376005711) (lf 806225706555179020) (lf 6376005711) (lf 6376005711)) (node (lf 139104127590573) (lf 8707754990291166740488) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671546515) (lf 3506547) (lf 10671546515) (lf 10671546515)) (node (lf 2023575) (lf 1135012668878323776) (lf 2023575) (lf 2023575)) (node (lf 14430150809) (lf 891811142845382682) (lf 14430150809) (lf 14430150809)) (node (lf 16980582645) (lf 936825696897597452) (lf 16980582645) (lf 16980582645))) (node (node (lf 52228882915351) (lf 107214866432028) (lf 52228882915351) (lf 52228882915351)) (node (lf 139100905971885) (lf 1026919677798285340) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025162911) (lf 122057803939888) (lf 123710025162911) (lf 123710025162911)) (node (lf 14093884496544902398014) (lf 7674692296060883664922) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1543577607) (lf 3293473) (lf 1062952873400696880) (lf 1543577607)) (node (lf 8412526037914533249156) (lf 1144021520219095098) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 9371954894725486215220) (lf 1646665) (lf 1646665)) (node (lf 16175128777) (lf 7674512142180183867400) (lf 16175128777) (lf 16175128777))) (node (node (lf 14027071633) (lf 3260747) (lf 14027071633) (lf 14027071633)) (node (lf 1369155863667154990) (lf 102264245534748) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1080987069898653896) (lf 76973800292364) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114652847) (lf 666609719254876172) (lf 17114652847) (lf 17114652847))) (node (node (lf 10330428900450345598984) (lf 3441021) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16711622837) (lf 1144037460319125600) (lf 16711622837) (lf 16711622837)) (node (lf 16711753881) (lf 87968916570144) (lf 16711753881) (lf 16711753881)) (node (lf 2089207) (lf 7231862348601457147924) (lf 2089207) (lf 2089207))) (node (node (lf 8191210140627843104918) (lf 954870333990141982) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575611) (lf 774711505487986718) (lf 12953575611) (lf 12953575611)) (node (lf 1585337444088922144) (lf 999902483382517820) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 70926889590881) (lf 1062934183045595162) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 40134926082057) (lf 3260715) (lf 129750962896944) (lf 40134926082057)) (node (lf 1384489) (lf 1080973874818842696) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 98415686901772) (lf 14027399365) (lf 14027399365)) (node (lf 1117024664420122792) (lf 7305631303900850290696) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 14161240211) (lf 3490135) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 810740301567524904) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 1062926485121556492) (lf 64327135043605) (lf 64327135043605)) (node (lf 974965) (lf 720652914783420428) (lf 974965) (lf 974965))) (node (node (lf 1269787) (lf 107214867136570) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 7084360455804573614104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056411) (lf 1062947929088426016) (lf 2056411) (lf 2056411)) (node (lf 8255266875) (lf 846758102396534804) (lf 8255266875) (lf 8255266875))) (node (node (lf 88521357598865) (lf 1008913530189774888) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738221944865) (lf 6862999535715749363752) (lf 35738221944865) (lf 35738221944865)) (node (lf 6913024035) (lf 1062957271447273523) (lf 6913024035) (lf 6913024035)) (node (lf 3252619) (lf 7674692299359418548256) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110512261243017) (lf 3359031) (lf 7674737355146901635140) (lf 110512261243017)) (node (lf 12416524453) (lf 1135024766928781398) (lf 12416524453) (lf 12416524453)) (node (lf 1925325) (lf 1112496869227397128) (lf 1925325) (lf 1925325)) (node (lf 1941613) (lf 999873890375565320) (lf 1941613) (lf 1941613))) (node (node (lf 117110136316053) (lf 3457383) (lf 117110136316053) (lf 117110136316053)) (node (lf 466967) (lf 138550009004156) (lf 466967) (lf 466967)) (node (lf 1761367) (lf 936847138716516372) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 7305757406889440149516) (lf 2056403) (lf 2056403))) (node (node (lf 18143888236565) (lf 878300893584719896) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723839311901) (lf 95669054717980) (lf 68723839311901) (lf 68723839311901)) (node (lf 138553499271372) (lf 1062947929356861476) (lf 138553499271372) (lf 138553499271372)) (node (lf 14020088513050675347516) (lf 7231844337501482516506) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1335331) (lf 131954482970736) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 900825490133680192) (lf 581699) (lf 581699)) (node (lf 13134604253569890156580) (lf 1112518863621029958) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3178765) (lf 8707863089876363362336) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 548871) (lf 3326221) (lf 936838887815643172) (lf 548871)) (node (lf 11208532131) (lf 900827139535339566) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 1135012670757371968) (lf 1613893) (lf 1613893)) (node (lf 130307497681093) (lf 1062963868517138483) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 7379454317793767399558) (lf 3522871) (lf 8707800059272789360708) (lf 7379454317793767399558)) (node (lf 7181033507) (lf 1117015865977405536) (lf 7181033507) (lf 7181033507)) (node (lf 14027432133) (lf 936847137911209992) (lf 14027432133) (lf 14027432133)) (node (lf 1639378441600868458) (lf 7674692286165279014920) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 954862087049461892) (lf 3244397) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564857) (lf 1080962876280012852) (lf 1564857) (lf 1564857)) (node (lf 12618104422856248573974) (lf 98416223846420) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007157) (lf 7305793435686459179020) (lf 2007157) (lf 2007157))) (node (node (lf 33537051025421) (lf 1026927927625547800) (lf 33537051025421) (lf 33537051025421)) (node (lf 11658900734477227950108) (lf 125355869110300) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 69825498701911) (lf 135802302988336) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104664527037) (lf 738675004505620506) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10000343173) (lf 3293467) (lf 8707755005684329529380) (lf 10000343173)) (node (lf 99517413531813) (lf 1116999922052169780) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821735768226848834) (lf 1144037462198173792) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1612353544697462822) (lf 7305541231908302716936) (lf 1612353544697462822) (lf 1612353544697462822))) (node (node (lf 11745353873) (lf 3293509) (lf 11745353873) (lf 11745353873)) (node (lf 4228259887) (lf 1144050657881211000) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192777) (lf 1112473779751305228) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368015970476) (lf 8707863076682223829000) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7895918115861830975622) (lf 3424633) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 1035937875122503752) (lf 3825639449) (lf 3825639449)) (node (lf 14430052505) (lf 1112503467505221658) (lf 14430052505) (lf 14430052505)) (node (lf 16980549845) (lf 693635709696950292) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805829787) (lf 123158389325852) (lf 10805829787) (lf 10805829787)) (node (lf 1135011022429913260) (lf 954865381221548060) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 140202699579551) (lf 12013535280) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023841401) (lf 8191237158922709663770) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1122439) (lf 3260709) (lf 1062957271447273520) (lf 1122439)) (node (lf 3154452519) (lf 1026927930309902400) (lf 3154452519) (lf 3154452519)) (node (lf 1477224663142137864) (lf 8855446067257749012544) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16712081637) (lf 6936669400828223897608) (lf 16712081637) (lf 16712081637))) (node (node (lf 936836693155217544) (lf 3244369) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 417827) (lf 125353990062108) (lf 417827) (lf 417827)) (node (lf 5839167571) (lf 882803942651101196) (lf 5839167571) (lf 5839167571)) (node (lf 139653682086062) (lf 7305604284502109274124) (lf 139653682086062) (lf 139653682086062))) (node (node (lf 10268893321) (lf 3211649) (lf 10268893321) (lf 10268893321)) (node (lf 16711622825) (lf 837753097467166744) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867253129368) (lf 882793495881351200) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 13872528070710259515448) (lf 738671711339446292) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 35736342749209) (lf 1116999920575774750) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325087) (lf 1135001674701570078) (lf 12819325087) (lf 12819325087)) (node (lf 15101321377) (lf 103366106546236) (lf 15101321377) (lf 15101321377)) (node (lf 70926621089889) (lf 8707601881097975398432) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1188989886728962057) (lf 3178801) (lf 882808889648119868) (lf 1188989886728962057)) (node (lf 26940786647049) (lf 1008922877850550356) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712329) (lf 806225706286743560) (lf 1712329) (lf 1712329)) (node (lf 1925227) (lf 738665108900970504) (lf 1925227) (lf 1925227))) (node (node (lf 29139004465171) (lf 3440993) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 1008898685172187176) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916693) (lf 135799082319884) (lf 14295916693) (lf 14295916693)) (node (lf 1007699) (lf 7674584201973245181964) (lf 1007699) (lf 1007699))) (node (node (lf 50031738707987) (lf 123158389719136) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227824150620029082) (lf 8855446045267516456984) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14698569883) (lf 846775147242684452) (lf 14698569883) (lf 14698569883)) (node (lf 16980598971) (lf 7674737328758622568468) (lf 16980598971) (lf 16980598971))) (node (node (lf 123708011454623) (lf 1135014319756378152) (lf 123708011454623) (lf 123708011454623)) (node (lf 96718788228421268288241696) (lf 9371846801737359360040) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 107764153057348) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 7674728328156437577760) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3227925) (lf 7231970443788607258660) (lf 1106053)) (node (lf 29139809902627) (lf 1080971124630487086) (lf 29139809902627) (lf 29139809902627)) (node (lf 1459221260487139394) (lf 1035937877001551944) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15906676933) (lf 114361222824016) (lf 15906676933) (lf 15906676933))) (node (node (lf 2195469) (lf 3506491) (lf 1062957272789778500) (lf 2195469)) (node (lf 163834346553378) (lf 1080989267981631588) (lf 163834346553378) (lf 163834346553378)) (node (lf 1679557) (lf 1062924286098300936) (lf 1679557) (lf 1679557)) (node (lf 132507057873069) (lf 7305793433487435923464) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2080579607) (lf 3285391) (lf 2080579607) (lf 2080579607)) (node (lf 1564851) (lf 1116994971833925690) (lf 1564851) (lf 1564851)) (node (lf 14967038103) (lf 806234503587856410) (lf 14967038103) (lf 14967038103)) (node (lf 8121131061) (lf 882782501369053196) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537050976269) (lf 1144021517937393688) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472891) (lf 139649520484380) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825364451415) (lf 135802839924784) (lf 69825364451415) (lf 69825364451415)) (node (lf 2089087) (lf 882790193923751962) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074117765) (lf 3359007) (lf 936838891037130788) (lf 11074117765)) (node (lf 125906229469349) (lf 900827140340645946) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821735768159698950) (lf 1144050656337707128) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892519) (lf 630578723212591112) (lf 1892519) (lf 1892519))) (node (node (lf 11678236816) (lf 3227975) (lf 11678236816) (lf 11678236816)) (node (lf 35737416622121) (lf 94568201715736) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513271053890756686) (lf 1112477078286237708) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 17114734827) (lf 666609713886167052) (lf 17114734827) (lf 17114734827))) (node (node (lf 18143619768329) (lf 3539321) (lf 18143619768329) (lf 18143619768329)) (node (lf 8120705081) (lf 1008923973939626070) (lf 8120705081) (lf 8120705081)) (node (lf 15101239449) (lf 98416626499610) (lf 15101239449) (lf 15101239449)) (node (lf 16443416757) (lf 693635715065659412) (lf 16443416757) (lf 16443416757))) (node (node (lf 14966595743) (lf 136352529055772) (lf 14966595743) (lf 14966595743)) (node (lf 4362592287) (lf 1026926274868150300) (lf 4362592287) (lf 4362592287)) (node (lf 1144037465621446814) (lf 1112496872717058108) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70927023808625) (lf 8191246166121964421146) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1237127) (lf 3408169) (lf 1062958370958917680) (lf 1237127)) (node (lf 11342766243) (lf 1135014321366990912) (lf 11342766243) (lf 11342766243)) (node (lf 110514274869385) (lf 8412724213885960978504) (lf 110514274869385) (lf 110514274869385)) (node (lf 16711983273) (lf 8191047997842755108872) (lf 16711983273) (lf 16711983273))) (node (node (lf 1812127763) (lf 3375445) (lf 1812127763) (lf 1812127763)) (node (lf 1466531) (lf 864777999537930270) (lf 1466531) (lf 1466531)) (node (lf 5839151123) (lf 1112497969007476748) (lf 5839151123) (lf 5839151123)) (node (lf 62129722499121) (lf 6051252709085342334988) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268876937) (lf 13087408156) (lf 10268876937) (lf 10268876937)) (node (lf 4228358203) (lf 1026904284635299864) (lf 4228358203) (lf 4228358203)) (node (lf 8255168603) (lf 891800695136108576) (lf 8255168603) (lf 8255168603)) (node (lf 2039993) (lf 999880487445331988) (lf 2039993) (lf 2039993))) (node (node (lf 53330676293661) (lf 878297596123529256) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325151) (lf 837764099965665320) (lf 17114325151) (lf 17114325151)) (node (lf 1843361) (lf 1112497972765573188) (lf 1843361) (lf 1843361)) (node (lf 116061638510497148659695680) (lf 891800691847594016) (lf 116061638510497148659695680) (lf 116061638510497148659695680)))) (node (node (node (lf 84122371432581) (lf 3326257) (lf 891816088902877244) (lf 84122371432581)) (node (lf 10920724715757726105608) (lf 1117009268907638868) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 647235) (lf 806234502379896840) (lf 647235) (lf 647235)) (node (lf 876643) (lf 8191093033839028895752) (lf 876643) (lf 876643))) (node (node (lf 46732801155093) (lf 3391845) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859460757) (lf 102266125287482) (lf 134702859460757) (lf 134702859460757)) (node (lf 2007253) (lf 98416223191060) (lf 2007253) (lf 2007253)) (node (lf 2056437) (lf 882782497342357516) (lf 2056437) (lf 2056437))) (node (node (lf 10404369013426366930962) (lf 136352529252472) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738222026805) (lf 1008893184392282140) (lf 35738222026805) (lf 35738222026805)) (node (lf 16980336853) (lf 1112497970618089508) (lf 16980336853) (lf 16980336853)) (node (lf 16846250171) (lf 8191291198819703324692) (lf 16846250171) (lf 16846250171))) (node (node (lf 123708011454609) (lf 107214867365946) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115624304824) (lf 900818893063913524) (lf 106115624304824) (lf 106115624304824)) (node (lf 64328745918533) (lf 936857586157355078) (lf 64328745918533) (lf 64328745918533)) (node (lf 3383707) (lf 7674737335355692335136) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 846766898489557028) (lf 1204359)) (node (lf 1315079681179164706) (lf 878304193998700596) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 8412634141899923931268) (lf 963886880033259604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 129750962896947) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552868493) (lf 3309885) (lf 8707863110767084290118) (lf 112711552868493)) (node (lf 130304812884109) (lf 1080990367493259366) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679501) (lf 98415418540040) (lf 1679501) (lf 1679501)) (node (lf 132507057823917) (lf 882780302345797640) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671562903) (lf 3391859) (lf 10671562903) (lf 10671562903)) (node (lf 1564823) (lf 1026926277821235264) (lf 1564823) (lf 1564823)) (node (lf 15101255893) (lf 1112492472388780058) (lf 15101255893) (lf 15101255893)) (node (lf 7852564565) (lf 891789700623810572) (lf 7852564565) (lf 7852564565))) (node (node (lf 18144022454295) (lf 13087637532) (lf 18144022454295) (lf 18144022454295)) (node (lf 106115557138605) (lf 900818886352863260) (lf 106115557138605) (lf 106115557138605)) (node (lf 105784551419033653416149022) (lf 114361222430768) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 14093889002893577470014) (lf 84670985666586) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 13221798021) (lf 3211553) (lf 891816085010481200) (lf 13221798021)) (node (lf 6641602578041397330052) (lf 1080971125435793466) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035937878814244998) (lf 8265006135112823734324) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15504023753) (lf 6936642379230459625480) (lf 15504023753) (lf 15504023753))) (node (node (lf 14026940557) (lf 3162443) (lf 14026940557) (lf 14026940557)) (node (lf 1369129474381430824) (lf 92368640737308) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 123709085524113) (lf 1112479277309526028) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114734767) (lf 7674512144379207122956) (lf 17114734767) (lf 17114734767))) (node (node (lf 31338296188937) (lf 3375485) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953526453) (lf 1035951069262037088) (lf 12953526453) (lf 12953526453)) (node (lf 16711950537) (lf 738678307805233184) (lf 16711950537) (lf 16711950537)) (node (lf 974951) (lf 8707583860102396117012) (lf 974951) (lf 974951))) (node (node (lf 14966579355) (lf 878300893987373086) (lf 14966579355) (lf 14966579355)) (node (lf 4228243487) (lf 1144024264971190300) (lf 4228243487) (lf 4228243487)) (node (lf 53332689952801) (lf 936852088599216188) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023743041) (lf 8707800036183045177370) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13356032135) (lf 3162411) (lf 114357799878704) (lf 13356032135)) (node (lf 11745419427) (lf 1008916280780783688) (lf 11745419427) (lf 11745419427)) (node (lf 13490512009) (lf 9372081006510169096264) (lf 13490512009) (lf 13490512009)) (node (lf 16174882985) (lf 720650710391455752) (lf 16174882985) (lf 16174882985))) (node (node (lf 10403094675) (lf 3408215) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 1134993977180651550) (lf 31339638464533) (lf 31339638464533)) (node (lf 8043744303020015894674) (lf 1112503466565697548) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175177937) (lf 7674566187574735667212) (lf 16175177937) (lf 16175177937))) (node (node (lf 12416458905) (lf 13087637648) (lf 12416458905) (lf 12416458905)) (node (lf 4228341787) (lf 8412471985918548705304) (lf 4228341787) (lf 4228341787)) (node (lf 12765696389844703002650) (lf 936836691409895456) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8389615675) (lf 7305757411287486660628) (lf 8389615675) (lf 8389615675))) (node (node (lf 10625756967207516225564) (lf 900827139132686376) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738356162593) (lf 1080958479844114472) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 1112503470323793988) (lf 6913040483) (lf 6913040483)) (node (lf 3162371) (lf 87969520549920) (lf 3162371) (lf 3162371)))) (node (node (node (lf 92919001391241) (lf 3473717) (lf 8707863105269526151228) (lf 92919001391241)) (node (lf 11342766245) (lf 1026938375871692886) (lf 11342766245) (lf 11342766245)) (node (lf 1486246157188972610) (lf 846775145363636232) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16846266603) (lf 882780298319101960) (lf 16846266603) (lf 16846266603))) (node (node (lf 10182981059645553156114) (lf 3359079) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 9002857885867424759956) (lf 125355869470820) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443416773) (lf 1112496870032703508) (lf 16443416773) (lf 16443416773)) (node (lf 2056439) (lf 1062926485121531916) (lf 2056439) (lf 2056439))) (node (node (lf 119859250970779) (lf 107212584484888) (lf 119859250970779) (lf 119859250970779)) (node (lf 68723570860085) (lf 864783491727163420) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266031145164) (lf 1112503468176310308) (lf 1135030266031145164) (lf 1135030266031145164)) (node (lf 70926889607277) (lf 1062930884510711828) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1008911880453079184) (lf 123158389948512) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115490054304) (lf 1116994973712973882) (lf 106115490054304) (lf 106115490054304)) (node (lf 13134604257418382426180) (lf 1062958370958917683) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3260681) (lf 8191291205416773091360) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597587) (lf 3162395) (lf 8707745998485074772004) (lf 1597587)) (node (lf 95119098552483) (lf 1008913530995081268) (lf 95119098552483) (lf 95119098552483)) (node (lf 56630151028807) (lf 1117010366875762774) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003074083391570215076) (lf 5903588682303826657288) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112161729937549) (lf 3178821) (lf 999913475076243536) (lf 112161729937549)) (node (lf 129754989961356) (lf 1117024662070427760) (lf 129754989961356) (lf 129754989961356)) (node (lf 6375989319) (lf 666609718650896396) (lf 6375989319) (lf 6375989319)) (node (lf 139104127393965) (lf 891787501600555016) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14429642899) (lf 3539315) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361316282518) (lf 1144019868133081152) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101255881) (lf 1112497969947000858) (lf 15101255881) (lf 15101255881)) (node (lf 16712114405) (lf 8707863078881247084556) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551816850933027127318) (lf 107215269134364) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 864795044787683500) (lf 1080962874132037660) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 140202833862815) (lf 135804584968240) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114816735) (lf 8707709964190497603610) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 2617319431) (lf 3326241) (lf 103362683437104) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 900827140743299136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 8265006138411358617658) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175128745) (lf 8707529810309797806088) (lf 16175128745) (lf 16175128745))) (node (node (lf 88520417976457) (lf 3293515) (lf 88520417976457) (lf 88520417976457)) (node (lf 1369155863667154984) (lf 105562780467228) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1008921229187940496) (lf 135799081664524) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139654084772070) (lf 5903651734897633214476) (lf 139654084772070) (lf 139654084772070))) (node (node (lf 84122774184073) (lf 3539325) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526441) (lf 1080990364070707302) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867253227720) (lf 135800423841824) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2023655) (lf 7305649324896429572116) (lf 2023655) (lf 2023655))) (node (node (lf 1318945) (lf 963877533244899358) (lf 1318945) (lf 1318945)) (node (lf 12953575599) (lf 864785697058848798) (lf 12953575599) (lf 12953575599)) (node (lf 12987084341976450596896) (lf 1112511166368432188) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 70926889590849) (lf 738678303040503840) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1188972293469052934) (lf 3309867) (lf 7305793462074738245692) (lf 1188972293469052934)) (node (lf 26940786663461) (lf 1117002671837872200) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455598217) (lf 630578718045208584) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080990369708572840) (lf 7674566185375712411656) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 7748434236364146507923) (lf 3539287) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 837761899331797032) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1531287650685304900) (lf 1062947927746248716) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1007733) (lf 738667307924226060) (lf 1007733) (lf 1007733))) (node (node (lf 32437673631771) (lf 107215269789760) (lf 32437673631771) (lf 32437673631771)) (node (lf 105016045559963) (lf 7379508360984463310872) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794203) (lf 98417029152800) (lf 1794203) (lf 1794203)) (node (lf 114248139091603012690067514) (lf 7305793440084505690132) (lf 114248139091603012690067514) (lf 114248139091603012690067514))) (node (node (lf 106113677910169) (lf 1026927928699289640) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862567473) (lf 7084360464600666636328) (lf 70922862567473) (lf 70922862567473)) (node (lf 15504023779) (lf 1062957276212330564) (lf 15504023779) (lf 15504023779)) (node (lf 3260675) (lf 8191201133424225517600) (lf 3260675) (lf 3260675)))) (node (node (node (lf 6198790635083801870468) (lf 3408183) (lf 8191246189211708604484) (lf 6198790635083801870468)) (node (lf 11342749833) (lf 1144031966183538774) (lf 11342749833) (lf 11342749833)) (node (lf 1794243) (lf 891787497708085256) (lf 1794243) (lf 1794243)) (node (lf 62129722712165) (lf 1062924286098276360) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 810731505810817156) (lf 3506535) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516119) (lf 837768496401563700) (lf 516119) (lf 516119)) (node (lf 52232641470535) (lf 936830094340128788) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056371) (lf 7674692288364302270476) (lf 2056371) (lf 2056371))) (node (node (lf 18143888236557) (lf 878307490654584856) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570810909) (lf 98967589650460) (lf 68723570810909) (lf 68723570810909)) (node (lf 138553096569036) (lf 98417297588260) (lf 138553096569036) (lf 138553096569036)) (node (lf 16980599021) (lf 7305631313796454940698) (lf 16980599021) (lf 16980599021))) (node (node (lf 303139) (lf 136352529481848) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 1008911881190768704) (lf 1614019) (lf 1614019)) (node (lf 13134604257418382180388) (lf 108863664685126) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3195149) (lf 1062937481580478496) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 286739) (lf 3358995) (lf 999889283538354212) (lf 286739)) (node (lf 15235063971) (lf 954870335063883822) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 1144019870012129344) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497681061) (lf 1062963873282097232) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 7379454317793767399556) (lf 3359035) (lf 936856483223175236) (lf 7379454317793767399556)) (node (lf 163831125229602) (lf 1135030264486920288) (lf 163831125229602) (lf 163831125229602)) (node (lf 1712333) (lf 936823497270362120) (lf 1712333) (lf 1712333)) (node (lf 1639378441399517284) (lf 8191201120230085984264) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 954862087250813060) (lf 3260781) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1515687) (lf 864793392700719162) (lf 1515687) (lf 1515687)) (node (lf 14967038163) (lf 135799619190804) (lf 14967038163) (lf 14967038163)) (node (lf 8389599349) (lf 7674728317161321299980) (lf 8389599349) (lf 8389599349))) (node (node (lf 18143888187405) (lf 1080971123154092056) (lf 18143888187405) (lf 18143888187405)) (node (lf 11658900736126696718364) (lf 131952938975260) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 53332690001951) (lf 107756703342640) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980549821) (lf 7231862351899992031258) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 11074084997) (lf 3326235) (lf 891802894763343908) (lf 11074084997)) (node (lf 95119098552453) (lf 1135014320561684532) (lf 95119098552453) (lf 95119098552453)) (node (lf 98530627489893313900199942) (lf 1117024660526923888) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892579) (lf 7674476113383164837896) (lf 1892579) (lf 1892579))) (node (node (lf 95668115996806) (lf 3342661) (lf 95668115996806) (lf 95668115996806)) (node (lf 1360121175547961382) (lf 1144052856904466556) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 12396716473473078771784) (lf 720652909616037900) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 9298226494919463764140) (lf 1062924287440945160) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (node (lf 8120639541) (lf 1080973871396290632) (lf 8120639541) (lf 8120639541)) (node (lf 16711868569) (lf 1112511164086730778) (lf 16711868569) (lf 16711868569)) (node (lf 16980549813) (lf 7231817312605183361044) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014166282395) (lf 125357412614172) (lf 105014166282395) (lf 105014166282395)) (node (lf 1564735) (lf 900825483422728220) (lf 1564735) (lf 1564735)) (node (lf 1144037465621479638) (lf 8590909488) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70927023841393) (lf 8707745992987516633114) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 10134560903) (lf 3309861) (lf 107760730013744) (lf 10134560903)) (node (lf 6912548903) (lf 1035935129564659776) (lf 6912548903) (lf 6912548903)) (node (lf 114912455614661) (lf 9298239982621621616704) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175112393) (lf 7231817306008113594376) (lf 16175112393) (lf 16175112393))) (node (node (lf 1204243) (lf 3260753) (lf 1204243) (lf 1204243)) (node (lf 417811) (lf 136349106503708) (lf 417811) (lf 417811)) (node (lf 6107603027) (lf 882782500765073420) (lf 6107603027) (lf 6107603027)) (node (lf 1974385) (lf 7674539165976971395084) (lf 1974385) (lf 1974385))) (node (node (lf 88520954912905) (lf 3277185) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622809) (lf 864774695634042904) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867118911640) (lf 1112496870838009888) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1693419988264583224) (lf 846758097833033748) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 53328528793625) (lf 1135014319085289502) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325179) (lf 1144008873956327454) (lf 17114325179) (lf 17114325179)) (node (lf 15101321425) (lf 103362683920444) (lf 15101321425) (lf 15101321425)) (node (lf 70926621089857) (lf 738678308409212960) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 84122371432583) (lf 3211569) (lf 7674737350748855124028) (lf 84122371432583)) (node (lf 31338833158153) (lf 1026937276360065108) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027399305) (lf 806229004821676040) (lf 14027399305) (lf 14027399305)) (node (lf 7315742819) (lf 7231862342004387381256) (lf 7315742819) (lf 7315742819))) (node (node (lf 46732801122323) (lf 3490145) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702591025317) (lf 1026913083681701928) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916741) (lf 806229005626982420) (lf 14295916741) (lf 14295916741)) (node (lf 811091) (lf 8707601870102859120652) (lf 811091) (lf 811091))) (node (node (lf 10404224882845128286226) (lf 125357412974692) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1126003273486450842) (lf 9371954879332323426328) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16846119067) (lf 882803944261713956) (lf 16846119067) (lf 16846119067)) (node (lf 17114816747) (lf 8191246162823429537812) (lf 17114816747) (lf 17114816747))) (node (node (lf 106113677861009) (lf 1144021519011135528) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691421857) (lf 900815594529030190) (lf 106115691421857) (lf 106115691421857)) (node (lf 59930162520133) (lf 107760730431556) (lf 59930162520133) (lf 59930162520133)) (node (lf 3416479) (lf 8191237162221244547104) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 7305757420083579682852) (lf 1204357)) (node (lf 55528088969251) (lf 1116999921649516590) (lf 55528088969251) (lf 55528088969251)) (node (lf 125908377215173) (lf 1080973873275338824) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 135803645722704) (lf 15906676901) (lf 15906676901))) (node (node (lf 17985404941) (lf 3178813) (lf 8191291226307494019142) (lf 17985404941)) (node (lf 103915460010125) (lf 1117018065000661092) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480325) (lf 1062947927477813256) (lf 15906480325) (lf 15906480325)) (node (lf 139104127639781) (lf 7674728314962298044424) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 5838675991) (lf 3441009) (lf 5838675991) (lf 5838675991)) (node (lf 1466535) (lf 1135009370343440442) (lf 1466535) (lf 1466535)) (node (lf 14430036119) (lf 98416625844250) (lf 14430036119) (lf 14430036119)) (node (lf 8389566565) (lf 7674737324360576057356) (lf 8389566565) (lf 8389566565))) (node (node (lf 10478020867438799962132) (lf 107212987154460) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 103916399665325) (lf 810743593928343580) (lf 103916399665325) (lf 103916399665325)) (node (lf 52232909938719) (lf 108863664209968) (lf 52232909938719) (lf 52232909938719)) (node (lf 70927023824991) (lf 936833390257504282) (lf 70927023824991) (lf 70927023824991)))) (node (node (node (lf 13221601413) (lf 3408159) (lf 8707863092075386617892) (lf 13221601413)) (node (lf 99517413499013) (lf 954870335869190202) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 1144052855360962684) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 5682263782215928414216) (lf 15503777959) (lf 15503777959))) (node (node (lf 11678236806) (lf 3342663) (lf 11678236806) (lf 11678236806)) (node (lf 62125695688745) (lf 810731505474502680) (lf 62125695688745) (lf 62125695688745)) (node (lf 1513271053890756680) (lf 738667308125552652) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16175161519) (lf 6936642381429482881036) (lf 16175161519) (lf 16175161519))) (node (node (lf 18143619751945) (lf 3187075) (lf 18143619751945) (lf 18143619751945)) (node (lf 3825541145) (lf 1117010364996714582) (lf 3825541145) (lf 3825541145)) (node (lf 16711852233) (lf 135800021843994) (lf 16711852233) (lf 16711852233)) (node (lf 2023543) (lf 7231844334202947633172) (lf 2023543) (lf 2023543))) (node (node (lf 122608365609119) (lf 138551552344092) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228341807) (lf 1080969471201902620) (lf 4228341807) (lf 4228341807)) (node (lf 1144036915530088606) (lf 891816092325429308) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70927023808609) (lf 8707755000186771390490) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1368199) (lf 3457321) (lf 108860241657904) (lf 1368199)) (node (lf 11745435815) (lf 1144021520621748288) (lf 11745435815) (lf 11745435815)) (node (lf 14027399367) (lf 9371954905720602493000) (lf 14027399367) (lf 14027399367)) (node (lf 15369576617) (lf 8707556831907562078216) (lf 15369576617) (lf 15369576617))) (node (node (lf 5570256915) (lf 3391829) (lf 5570256915) (lf 5570256915)) (node (lf 1466515) (lf 963857191340261406) (lf 1466515) (lf 1466515)) (node (lf 14430150867) (lf 936825693676134412) (lf 14430150867) (lf 14430150867)) (node (lf 70926083956785) (lf 720652909414711308) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 12416393365) (lf 107212988088350) (lf 12416393365) (lf 12416393365)) (node (lf 34638710399003) (lf 1116976278524887064) (lf 34638710399003) (lf 34638710399003)) (node (lf 6376087579) (lf 1112497970349654048) (lf 6376087579) (lf 6376087579)) (node (lf 2056315) (lf 1062930883168043028) (lf 2056315) (lf 2056315))) (node (node (lf 53330676293657) (lf 878300894658461736) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581121) (lf 864785697729937448) (lf 1581121) (lf 1581121)) (node (lf 15101206689) (lf 936856480001851443) (lf 15101206689) (lf 15101206689)) (node (lf 116061638510497148122693696) (lf 936836688792387616) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 92918464454789) (lf 3375413) (lf 8191291220809935880252) (lf 92918464454789)) (node (lf 10920724719606218145800) (lf 1135023667417153620) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 745551) (lf 1112479277041090568) (lf 745551) (lf 745551)) (node (lf 1007723) (lf 8707601867903835865096) (lf 1007723) (lf 1007723))) (node (node (lf 46732801187861) (lf 3457381) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 105564660170816) (lf 134702322458773) (lf 134702322458773)) (node (lf 1745045) (lf 135799618535444) (lf 1745045) (lf 1745045)) (node (lf 2007267) (lf 891789696731316236) (lf 2007267) (lf 2007267))) (node (node (lf 10404369013426501148690) (lf 138551552508028) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738222026781) (lf 94569274605596) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101239501) (lf 936838887815667748) (lf 15101239501) (lf 15101239501)) (node (lf 16846119099) (lf 8707800032884510294036) (lf 16846119099) (lf 16846119099))) (node (node (lf 864779649745617040) (lf 107215270019136) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 869299194305118368) (lf 1080962878159061044) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 64328745918501) (lf 936857582130823238) (lf 64328745918501) (lf 64328745918501)) (node (lf 3178761) (lf 8191246169420499304480) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335431) (lf 3473689) (lf 7305793448880598712356) (lf 1335431)) (node (lf 1315106069458231330) (lf 878307492533633076) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 8412670170696942895236) (lf 1117009267364134996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 134706081079493) (lf 129754385612908) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 94567664820356) (lf 3350935) (lf 999907977518104646) (lf 94567664820356)) (node (lf 103365704188044) (lf 1117019164512288870) (lf 103365704188044) (lf 103365704188044)) (node (lf 15906480269) (lf 135798813884424) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091565) (lf 7674737322161552801800) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10268893319) (lf 3424627) (lf 10268893319) (lf 10268893319)) (node (lf 2023615) (lf 1080969473349779520) (lf 2023615) (lf 2023615)) (node (lf 14430150857) (lf 882803943590625306) (lf 14430150857) (lf 14430150857)) (node (lf 7852564533) (lf 8191291194421656813580) (lf 7852564533) (lf 7852564533))) (node (node (lf 34636831121435) (lf 107214061027356) (lf 34636831121435) (lf 34636831121435)) (node (lf 139101174472885) (lf 954862082686615580) (lf 139101174472885) (lf 139101174472885)) (node (lf 105785658228184424664121374) (lf 114357195898928) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 115457138711704186634616894) (lf 7231970438291049119770) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 7231862348606289805445) (lf 3244321) (lf 936852081955274800) (lf 7231862348606289805445)) (node (lf 8412526040113757855906) (lf 1116999922454822970) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486466154191170060422) (lf 9371846808334429126708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504023721) (lf 7231790284410349322248) (lf 15504023721) (lf 15504023721))) (node (node (lf 10805715081) (lf 3195211) (lf 10805715081) (lf 10805715081)) (node (lf 11216124835161333678120) (lf 11543904284) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 132505178546321) (lf 76969236889612) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114685671) (lf 8191020978444014092300) (lf 17114685671) (lf 17114685671))) (node (node (lf 10330428900450345598996) (lf 3391869) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12416622761) (lf 1117015862554853472) (lf 12416622761) (lf 12416622761)) (node (lf 15101141145) (lf 87964353167392) (lf 15101141145) (lf 15101141145)) (node (lf 974935) (lf 720657312829931540) (lf 974935) (lf 974935))) (node (node (lf 14966579351) (lf 878307491057238046) (lf 14966579351) (lf 14966579351)) (node (lf 8523341871) (lf 1026943867054456860) (lf 8523341871) (lf 8523341871)) (node (lf 70925010329633) (lf 936852084572684348) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023611969) (lf 936833393478991898) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1122313) (lf 3195179) (lf 1062971565098647600) (lf 1122313)) (node (lf 15503581351) (lf 1026930679290298440) (lf 15503581351) (lf 15503581351)) (node (lf 13490512009) (lf 9150621006130030886998) (lf 13490512009) (lf 13490512009)) (node (lf 16711753897) (lf 6936696422425988169736) (lf 16711753897) (lf 16711753897))) (node (node (lf 14161191059) (lf 3424599) (lf 14161191059) (lf 14161191059)) (node (lf 33538661720085) (lf 1144001176435408926) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 999897532962947084) (lf 1744981) (lf 1744981)) (node (lf 1974481) (lf 8191075021639542636556) (lf 1974481) (lf 1974481))) (node (node (lf 12416393353) (lf 107214061830190) (lf 12416393353) (lf 12416393353)) (node (lf 67624193450011) (lf 864785696656195608) (lf 67624193450011) (lf 67624193450011)) (node (lf 1827035) (lf 1112503467907874848) (lf 1827035) (lf 1827035)) (node (lf 8523833451) (lf 7674692292762348781588) (lf 8523833451) (lf 8523833451))) (node (node (lf 10625756967207516225560) (lf 954870334661230632) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 70922862583857) (lf 1135001675372658728) (lf 70922862583857) (lf 70922862583857)) (node (lf 7181475939) (lf 999906881429028932) (lf 7181475939) (lf 7181475939)) (node (lf 3195139) (lf 7231970441589584003104) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110511187435657) (lf 3506485) (lf 999902479959965756) (lf 110511187435657)) (node (lf 11342766217) (lf 1080981571400237142) (lf 11342766217) (lf 11342766217)) (node (lf 1679555) (lf 882780298319126536) (lf 1679555) (lf 1679555)) (node (lf 1925347) (lf 891787497708060680) (lf 1925347) (lf 1925347))) (node (node (lf 10182981059645553180693) (lf 3408231) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 9002839869819446395028) (lf 131952939237488) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295802005) (lf 891811142442729492) (lf 14295802005) (lf 14295802005)) (node (lf 2023603) (lf 76974404272140) (lf 2023603) (lf 2023603))) (node (node (lf 119859250946194) (lf 878294296514854936) (lf 119859250946194) (lf 119859250946194)) (node (lf 68723570860061) (lf 954855485616750620) (lf 68723570860061) (lf 68723570860061)) (node (lf 123159933780172) (lf 999897534573559844) (lf 123159933780172) (lf 123159933780172)) (node (lf 70926889492541) (lf 6051252716781923729434) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8265006124671624741008) (lf 125357413204068) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1597507) (lf 1135009372222488634) (lf 1597507) (lf 1597507)) (node (lf 13134604257418382426148) (lf 1062958375723958342) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3293449) (lf 8707800039481580060704) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597603) (lf 3195163) (lf 882795695508586532) (lf 1597603)) (node (lf 99517145063587) (lf 1026927929504596020) (lf 99517145063587) (lf 99517145063587)) (node (lf 56630687899719) (lf 1080987067414872160) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 6051162634893771505672) (lf 1892455) (lf 1892455))) (node (node (lf 112161729912964) (lf 3195205) (lf 1062963869859545168) (lf 112161729912964)) (node (lf 1062952877763625100) (lf 1135039060579942512) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712209) (lf 1112470481216372748) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167116) (lf 8191291192222633558024) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671546503) (lf 3252619) (lf 10671546503) (lf 10671546503)) (node (lf 1515577) (lf 954873081829687368) (lf 1515577) (lf 1515577)) (node (lf 16711950551) (lf 936833390257528858) (lf 16711950551) (lf 16711950551)) (node (lf 16712114389) (lf 999876091680899084) (lf 16712114389) (lf 16712114389))) (node (node (lf 86441664369572614550798358) (lf 109964249595932) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9298023808194401697964) (lf 1116991671687872540) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140202699612375) (lf 129754385449008) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114816703) (lf 846761400931418138) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 4764803079) (lf 3178789) (lf 891820483057057840) (lf 4764803079)) (node (lf 8412526040113757855876) (lf 954870336271843392) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 40136939708425) (lf 8855301948771138011194) (lf 40136939708425) (lf 40136939708425)) (node (lf 16711999689) (lf 5903651732698609958920) (lf 16711999689) (lf 16711999689))) (node (node (lf 114908697043081) (lf 3342667) (lf 114908697043081) (lf 114908697043081)) (node (lf 1466419) (lf 109960827043868) (lf 1466419) (lf 1466419)) (node (lf 1080978823225868432) (lf 846775145632071692) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 131957100691630) (lf 6051225687487578062860) (lf 131957100691630) (lf 131957100691630))) (node (node (lf 10268893333) (lf 3359103) (lf 10268893333) (lf 10268893333)) (node (lf 12953526425) (lf 1144046256412147824) (lf 12953526425) (lf 12953526425)) (node (lf 1008923978503880856) (lf 846775146974248992) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2023639) (lf 7674584206371291693076) (lf 2023639) (lf 2023639))) (node (node (lf 18144022470681) (lf 1008913529518686238) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575583) (lf 900814494077878302) (lf 12953575583) (lf 12953575583)) (node (lf 1585337444088807456) (lf 1062952873400696883) (lf 1585337444088807456) (lf 1585337444088807456)) (node (lf 70926889525345) (lf 7231862355198526914592) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1188989885655097350) (lf 3326251) (lf 7674728343549600366652) (lf 1188989885655097350)) (node (lf 22542605918217) (lf 1135017070347386952) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646789) (lf 806221308240166920) (lf 1646789) (lf 1646789)) (node (lf 1117019166727536808) (lf 8191075019440519381000) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 1220629) (lf 3490139) (lf 1220629) (lf 1220629)) (node (lf 93091568007182266614972436) (lf 864783497096069160) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1531287650685304852) (lf 1062926485860220940) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 958563) (lf 6936714439023520940044) (lf 958563) (lf 958563))) (node (node (lf 50029725442067) (lf 109964250185800) (lf 50029725442067) (lf 50029725442067)) (node (lf 138001394393243) (lf 7822284261949826400280) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967070931) (lf 135800424497184) (lf 14967070931) (lf 14967070931)) (node (lf 17114833147) (lf 7674728321559367811092) (lf 17114833147) (lf 17114833147))) (node (node (lf 123705863954585) (lf 1035935127954047016) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862567457) (lf 8855247895680004816936) (lf 70922862567457) (lf 70922862567457)) (node (lf 15772459235) (lf 1062957272185798724) (lf 15772459235) (lf 15772459235)) (node (lf 3293443) (lf 8707709967489032486944) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7379382255801213173892) (lf 3424567) (lf 8707755023276515573828) (lf 7379382255801213173892)) (node (lf 12416524425) (lf 1026943873429831776) (lf 12416524425) (lf 12416524425)) (node (lf 1925315) (lf 891811141637423112) (lf 1925315) (lf 1925315)) (node (lf 68727060930661) (lf 74775381016584) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 954846693886673028) (lf 3539303) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 319511) (lf 864790094165835828) (lf 319511) (lf 319511)) (node (lf 52232641372183) (lf 1112503467102568468) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 8191201122429109239820) (lf 1859763) (lf 1859763))) (node (node (lf 33537319477275) (lf 900827138058944536) (lf 33537319477275) (lf 33537319477275)) (node (lf 11658630518499585720348) (lf 102266124582940) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 138553499222220) (lf 103358119960624) (lf 138553499222220) (lf 138553499222220)) (node (lf 139105067180221) (lf 7674566195271317061658) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6644080675) (lf 138551552737404) (lf 6644080675) (lf 6644080675)) (node (lf 1630403) (lf 1035933478955040832) (lf 1630403) (lf 1630403)) (node (lf 15906676963) (lf 135802974634054) (lf 15906676963) (lf 15906676963)) (node (lf 3244301) (lf 846766893926055972) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p44330 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x332c2ab8be10b563b143d08183063a3acc0aa917ca4430314056921f85420aec1ee83e31fb1484683583dd242e484490ec0b30152486e006920aa42341ac1ee92172422126c84a83f11fe216e45898a4317fa025490cc557240d485e8358f13240a24c443382bb057a0a8412d80af002a003400b80451d36099404690251006238c44a9215030a2f847d75215870e0b44909c29d0469484624d85c12129483e0c5808ea41b11c43429094a41712540598098a41311c43428ff0a40f16ac8da8c44a40b1ff448184710d0a02347895203a3962322900c5c10b5547fe23891e4a3fb1cfc39d85aea3f7128423685b10af615e485e84d7230147e623c91f58e7e1cec2d350bda3ea11dc02890bca3ef0b4411d51f58926126424d84a3094211c42d88479091a41fc83e90810b7212547f18f05035a16ac2d487a10a1a47d405782a1207e023440188e3121221ac34287c3057547d66e58dcd001a005c01c8045009e3a3418e903f011a200c3fe88e3126224243f886850d0601843bb85e504b6099482e901705c208ea8f9c2a1051547c60d681b51ef947be0be91c101924612411c90d104547b604791eb8ff647a6497881d06a205aa173c2e70475479e22990f8a3cb476404651e389e603fa8f0c4f301aa00cc07f51df8d0a210e421808ea3bb11dc8edc2cf059a00828ecc8430d09475e1328214a3ab46fc05751d381561acc59351d18c56112c21a50bd88a642f28e7c25b057947363b98684a397238c43551c9835a16a28e3c497013d471613f814b0105470e019848d09ee104a8e0c187011546fe0d481ab063946f61238226a37702444218682a373238c48451b78922027a8dac6ad090544d639d83c722691e8e39d87a2a3670e4c3b2878aa36300a4230841686c30b2c1b051af83fa0f928d6c5c50af509663168258a3571b4c34f48bf917e11d28d4c89f1185469e04691a58952468e4028897119546862e6857a86c30f141b0519f8682455a8cec4650979466e04687ff00c2466648f87f2a32f24c448151958ca615128c9c3c106820fca1adc2c302ba0d6a8c8c2c306b524fe4a0893ea31f0c541f9518d819205a28c5d17f0119227e498889ea3131b5c25d51878ff6022a8c2c16921621fea8c0d1810115460e2778576a30310248bfc805112e229a8bec4ef01fd45ee0a6807ea2f3249c439517781da0b72443c941110d1d263988748a2eb0e4488148719e5e3ac40be8f268fcf1f9c43882dca2e717fc381517182221314281516fa28e0b728b6c73b0b321e8c18a8512a27344e416e516b8c821af28b4c4650975459e0a9807ea2930b043869148a2cb142c2d4516389c21c0a8a4c731064e45228b0c14901f9457e1e586bea2bb0cf48abc3c107d9234e398870b215a1d1c43cd15711a51fae3f5887885bb0b0416e48cf9272233a8adced31da210f476a515985920e5c19a872705e9455e4a08920a2ab1cc48aa514f86621cc48a7484f9222213a43dc2cb0ed60da23f6c30110f61fb48aac9210e8d454e11d8296924b249c49242f985920be28a8c75f0f15453e1378747229b213c4888928a2971a4c3c551498e8e0b6c8a3d1371245451627781048fd313143f488d109bd450e0e987fd126220d28a0c3c107e544fe2e58576a27b236447dc91111f544e689c813692271fb448986eaa277443c4095139902a44de49c8870a26b1dac3d151338fda21ec18048f5928223d2898c137217f0c0485f8812a25f1cac17b512d88d6054c041512b887a31fa894c2350c39449e2e584ba90331fa440c51259cd610f473350a9859642a2891c4eb08254486165873b0ed61c0a179c2c905e50bde16482f6a23f0ba411d511d829a020a854c76b2151446e14d8395047544662358082a22f23d44a08812a22b23d44a0884aa22719ac14551118cd61a12887c94111a544367138e23087a3892885c5cd029207e2884d10501e5441e1028258a20b228c407c90d101d2f862ae81728deb069c0d1817705960d8c37a831c85e30b241784bdd96ea2f741b98be0a2070b2c3b2836687eb0b2c1b043f187ea0c141f8510189ee15da87fc0d502e543f60178098a1f70f043d150f98a1610ca87bc293092e00b404d50f5920a43ce48f88a08a0b1cdc28250f1892a43be0158098a14f00bc8534861854e0c04430892710fd10d61ff8434a1db00bc248809aa1d70cf41a181f690c7244443150e9859e046c12950e7811a0ae4872c7fd1262219a871c92f10a91f963f288ae8fb702343ff87db1142102a870c3f90be2102a86fc7230e051f863f0885ca1bb19c424150db828e03f286cc3f90816086486bc8a5108f238c42350d58f061c0a42bc93110ad434e2b1848287cb0f9404650d18dae12fa867c265219b10fc865c03f00c1432619f83f2a18f140437588d5218b24e448a48a9925e22a2861c84112621fc2860c66b0d0542fe4a0887aa17b18ac21a50bb90aa24bc3fd50b984fa020285bc4890daa12fa85ac3cd0ebe42aa859c471051105060a0831ca16324bc40e48439212238c40143e5842e1ffc17ec91f10850bee17d82fd07c942be388877891cf23a447350ad898a1402855c73b0b3a1e8a129c73d04a60c72854c3c706d10d961e3876b06c9429e2488414a14b144c08c8546a14717542fb4c578e6a1cdc62b42278baa188210ec21d044e00823a1c7310e85) (q (ReplayFast.packedGroup 6 0x5fc0c4923f248b02d424580a92487003404c523f9f5648947b251e99bea0d3c8f49067016a41ac2388685120224bc42a923f1f3206d42b180a9015a0054150817906960a2a91fc47123d241ac34289031262219c480892f103a37d41a79067016a3f64237906d07c60aec15090f1015a3d540c9918ca3d337d41a78471247e064c0dc81b523d20f6c9218faf1f561a1405a848b120624c441a81d50b624672921c3db069e11c491b8685212202d41fa924186a20fc45835209816202d474b51e9a47e064c237920923d247c291fcdf524760f6c1a78471247e49043428df721223ebc05a848b0ac602a40568015003205e424183c30eda0d8a920c903120e24c4486886711260aec1c182a1069602b405780b5002a3eac2b18178a47f11c47d68685212202d405682a10576219c49888911ecd48ee6fa834f1fda482405a8903015a24c4150886705760f747f94df59bea48d47ec8efb02fa061c7cc8f55247306d49125235a46a06d491e8f7d030a3b4a91ad2351da648f40c4856321fe3aca91ac18b030a06347be92251e6137d62388df520d6477c77d4df5869e11c4237884307b637d40c981b524663c3c7628f130d0a24044818907125e24c4486881d106a219c449816903a20aec15e8387018e032415082d11d6648e491a8e24a473049c13292291dc548ce42183db069e11c4237808f10061fec3fe88e3125e24c4484886b112a207441a868505760af41c381d121223ebc15082d102d247bc0638f6924663a6c91ac045017202aa919c12704ca4094914c031247137d642183db08e24814914893110ce0aec15080af002a37d47628f130ac605e4342834b245f241c1c1922d921a224a914c84307b611c46fa8f130d0a3eb6483890d11263d9e1a883829beb47fc90b4843a412210c7694c3f912e201241cc4eb0aed0d3e61f819309360d3c0d681a520d248347d68901125e207441c92331e2120e623780b306a205ac0c190f11ecd0d3e61f8193093611c41a7906920d63f640da86851f3220e47418df51df6480601180b11bf3125404c4df582fa210a41cc4710d0a240c49888c310ce20d483685b907c620e2439c3e303a90d3e24d834f1fde48341ed8903121224c4471886710060aec15088731d32011405580b1241e3c42439c34f09363fbc9068907121a0f6c481893110ce0af444988351be6425461f819323fe09947889023092a00b4439817f0312027c7d68f67036603542ae817706c61bb43b691b309060fc4526487383a20e1c093812f05a23d9c2778106869f30fc0c98471036a48b490083db069e05fc7d78fb10d0a16e44818931106a219c461883983ae0af402d84ae869f0f6c238834f1f5e3ec434285b9120e07543cdc90d10710d3e238846f069e0d4e8f48684869f0f6c24d846f213237e46fa85b903aa20d441d893111c6207c448886b129205ac0b4838705760af43e7834f06a60324066824504d209943cd922910e548069168c3f036a48040c9846f241247c44808557092a24bc40e835102d617040c1922ea45b30fc0c981b5246a0f6c91d923f02fe48b291fc4711f5e392434280450162240c05589310542219c15d522d87b611c491b86851d36011405880ab054248b415d8855125e219291dc3db187e064c91d923d831605fc762523b88e248ec76291df1f5d48ee238846f246e1a147898e9b23de023c7b488030ff61ff401288e3125e24c444a881d106a0e1c0b481d105a2031c093923989de040a91bc46f23d347a44805235987e482472d91f1120201144978855245a02ac0588ed324670614421523189de3ca2439c87f10e60c0436d82dea45f460c798520180ae127c90280c51262219c9008ff11e260f6c0c582bb057a023c150825b04ca200c055902511c6003400b889524294806902893110ce11c434291ff1202241c7698ec5125e24341ed817f10aa224c15e922d04b609940558ee3201f003400b9214987f403c8368c3f201e4802914c9271285480690e909923fe3c5261fd00f0936425c91783db201e48a423884950aae42641f88685120624c443382bb054202bc00a8019090619e49008dfd0f4246d41b18c3f02f20d447d8522fa01e3fca916c47105420d44145522b8aae16aa914c49f1fe60f6c902893110ce0aec150921f815a02bc02280c4a433172424a85570b5615dc2bd879d24231c943c5500fa43e11c49088685120624c4433900f244e3a0c1ee82bb054202b405983f12431489e02280b10151486643383dd05760a8405680af0162005400c8e5b0b72126c74c85c12431403e90f921d243e11c49088685120624c44618867244e3f642dc83e3095e0af421d844304ca4174807922387fa12440179222a44f0fc423892110d0a240c498921f10ce0f7415e82bb04b60a840578015001a00644a288c30936125491384af0876110c90c85c1224641f290cc49517562f8490c8fef02fe3eb2913c5b10b723fbc6a58d4f0aae120c2d585a90cf219dc3c691b50d6e141c3e68c470e061d04391865aa447185420a521f88e2484434289031262219c24f9223243e48848ff8e24a44b03545f05221808a02dc054521fa442011490f80aea44711c49088685120e243444989031262219c24d849f00ae48848ff8efb1e220f7415e82bb04b609941508ee3015e00540068017009e013490a85c9199a) (ReplayFast.packedGroup 6 0x3c5c9078ff4908705fc2bd855d1f650d3e1a792051b610d3e6d885cb10863f641a787731b624a54834906d07e20f8c2db86d718894a5624385c325114a4e00c8482a523240c49888c2a51f0a8415d4db19086419c24d9069069e1dcc6d8928d8b821254944c5570af536c64219067093641a42e0884320ce3bec24d90690aae36bc6d8834f0ee64a2493d928d20b949ee246927aa51b126c8348557035a1dcc9108e83011a201444b88a708da110c945c40909ae15e2944d06d20ce3f641f883e30b724a1e14e8bfca50b1fc4405c93110151fce48f87f300c94a0e09381f6a4f70ff493d8574a50313d427392629087210c2e5927d108549fe2758574a4fb121c91b527b89ea139c932480d923e203293cc0c902d949de49288e4a4eb24bc44e527391ca235e49388d686c70b2c1b1525b808a02e40544843869e210c92d4fad892a3eb2938c12f246649be0e8926d903a24bc4195261808a02c40554fada41602cc7d6484389360d3c4219260a4d7011401180b1010149a6465883d912e20f2933c57d133a13e427492658906498e33c86770e05210e2ab8843092a0d3c3b991fb8b8215ea8fcc3db03a9210e1a791fb108647e4931925aa4b313dc2bf51f98ee646b62ab91ac90870d3c93291fb069e496c2e2847923f206b405685ab0d6a210a8fcc48d08da47e4789907f035a02dc74d808d2132110c401880507ba238c44b886b114e0aec15e840b0542096c13285e5015e4094918c00d002e49728fcc34f0eee171423c8773035a02dc78a91f9011a0dec0c2818d100615e4471886b05760a84057801502e648c28fcc34f0eee06b474e8471011e200c471890910d61a0c2f291f905760af4150825b04ca02bc006801724ba409a8fcc471011e200c47189090d0617942e28479035a0d3c3bb91f9091a0dc492c80af001a005c027804d249237f4840831d0be2409c13d925d853a08e292cc08f1006238c42e847123e547ee1a791fb24c948d61fe802908c210528fdc34f24b647ec7f883db246a031492e52359fe23c4c1a78773008a49628fdc34f0eee499c91a8557069e1dcc7f98f1507b6483c40187fd11c624c4435883505760a848fd80aca4cf0d3c3bb8773018a01147f98f1524b30f6c91a855724b2483a8fdc19323f60752932d25b069e498e24d9261a12a1ddc84b525f87b649761f8829d15dd496e8488777212549668fd88030ffa238c498886b106a495e15d81d5054249560c980aea4a70a745c04c0187e21ad414e8c00a4a3240434251518aae45442d5524f890e173c25e524d803a120a925c12701fd49263d085aaa48f121c2e7923aa48b123488052438eca0d8a91fc483247b100c381523b88ce12f291bc6d722d122464988890a41b040c8f8c2d1043537d619e83ec87030b940814353a1c624021a7c34f070237d4059835323e2419a1a9c3811bea02cc1a7835323e202cc90e81a51f56060c8788f6486a70d3c6fa8381016611c49068193034a0d4c24590ef246e1a147d78f692466207449788652476426291bc3811bea02cc1a7920d032606941a9848b21de240c4988867246e48ee05983dd0576486e150921b015548de480892f103a3dac7d8923388de46321a9c47108de42441a98faaa41b37d490e8380a413051c03f4df587020d3c6fa92058176121c2e7919c9beb42448ff8f0e90870a7457b4381869e210c1c0920520cd0e06421834f1bea48241ed9205031211c4848923f1eca1a1401580d50aba241c0bb890d0696224c1c082d1228948267f69205816a47c624580991f5b027401682989beb0d3c421847123e20f6c7d68193240a02d42458df5241224c448188910d0a0e0c7d7834b0aba02640078176a413122c05a886705760a8492180aa9beb210c1a78df523e23eb40c99205016a0f6c238846f246e4834342923b03aa20d4498881f02d203248788f68a40b0f6c23890910d0a240c4839237126224347d58835112607440ea83830b620d2c24a855d0aee05dc277800f1eca026409792089f5b47c41ed834f1086491423890910d0a240c4838fad126224347d5886711260aec1c182a1069602bc00a8170a3e30d3c4218fed016a0fc47f983dd1579210e421906b23fe3bea8f4c2a10511210e238884323d20f6c91e818b03123c4c759868501aa1574481890702ee24c4486834b10ce224c1c082bd05a2451401280311c4a099477151e99fe247fc76948439bea11c442183db23e2064c90291e9246648343428f13011e1ff4498883524760752919c3db120624c441a886703a20aec15e82a12466485e02280aaa40b0d3c90b8df510860f6c8f8819308e247a405c9205126220d443381d103aa0af4919920d0d0a48ee2db9098a467049c1ed890712122434471889310060e1c04782d11d8a3894132812f1dc63acc01880d501f9485e238909123be3c3a8f8c471240a24c443382bb057a0a84057800d002e01148f8825b120e242448688e31126200c0478e2504ca485477151e9908637d4238815b242e064c9198f1323d21a1290bc3db08e247a48f8c685242d47a648488e31006023c7888199246d37d61a78df523d247c47ec9067016a122c87780991eaa00340bd80a9036a3e628f8d1e91bea0d3c91d81b5247e02d424590ef248e47c40c48f28a48f05fc0c18f30a47f3fb40bf8faaa47747a46fa834f2476))) (q (ReplayFast.packedGroup 6 0x26e1a7849d0932026c066906f20e206b44818efd016607d605682ab0b9207d2481d1ff011a1dcc4028897114e126424e906f035a48847428db91b6a11b42e2855724f615e482f84d7188d23e67d68efc9143185411d40cd81363eb4066486d8c8e08ea3e6c92711f1033604d834f093a12640668193035a06947d98f17030a11bc8f640cd869e026c24e8499244203343e68e27030a063472592251c751f363e6886d1e2e06140c68fb3244a3db2436c8930b8a155c8fe924910da21aa449cf19030a06347da92251edd21b623887770d0a47fc4858893112e21b20fac1f503e20cfc1f6489399a20aec15e82a104b609940578ee5002a003400b804f009a05cc18e8ec7053a060c11a82e51d6921ae78d8185031a494a3e6c37b07ba3c6c8ff909e819b026c910834f093203347138ea1244211c4751877723bd03361a7809b019a126424e87cd1e2e426c8ff877721391f3624c846d0b8a155c8fe87cd1c0e3c640478803100a238c44b886b112a229c15d82bd0542096c13280af2056003400b92150ee649ec842843f0816179492e47cd893211c43e691ff0d0a240c4838931121a219c44982bb057a0a8412d8265015e403c77247cd807e126423687730eee3c6c706808f24f6200c3fe908711c624c421f886b0fe21f6c03082bb219e179412d82a1205a48c405740cd869e026c91083dd09323a8c1ee849d093242741ee849908da17142ab91fd213e3c6c70691ff011e1dcc402927b112e421c453843f2515026e066834f09321f347ed9071093a41bc238809b0aae125445087730d0a240c4988867121206d47cd817b1eae460e2e09182921312542ab8fdb20e60fc41f185c123b1228624c849d251a41ba42ec3e320e5026e3e6834f0932127483788a1036a3e6c0c980cd1fb641c4238846f092a026c3b986851202240c4978931103a20d40b49233018e3d5c01590f1013e028483983f105320f8c4ce81d10042049c11080fc8137033424a834f093a12643e6906f0aae22840da8f9b036e06e40c98fdb20e236e46da847120e60fc41f192071eae48cc40e8825125e238c480885d0d0617949388e85008a008c058926101360a841548299063a09e4144807d03f60ce411d48a1819a0d3c3e684991fb612748378557092a41cc1f883e30b822282066c34f09321f347ed849d20de3bf4066817d030e3e6c91c8f56819b0d3c24c87cd1dfa41c424e906f08de023c40187fb11c624bc40e929f032606d47cd816902d6033406784711fb6023c40188e312121a143aa86830e1e1dcc3fe8931106a21ac6d98db71b7236d42ab907307c60aec15e81d503a209141d785b1065e0c0493d887d20be24e42f38915922a1baa94fc47120e2242434185e510ba21ac90f82a105720a7412d828903f607f48088239001a009c06280a8a53b0d44447c46f111d4a6e0b6800705194a6607681d0a52f00ac06a8104a4cf0d447db51b3802e08e27b3c2d1020936c61ee8ff88f9b0d3c24e849908e21f342d88db1092a499c84e909b1fea1ddc1ee86851206241c498890d106a219c4498f67032607540bf81891f663db42ae80d5005613bc0bb809f0afa041439391b2a4cf17043e652539ee248947db5207892a499a6d8c5b11b62126494c83db24a63c640c59207241d494e24c85b11b624a641ed847124a6064c0da929b0eee1a1448189091262238c41a8803241e47e40bf8ec6a4a70fc4929818b02fe062476392251d6936c624e84991e2e3fd40c583db1b62481e40187fd11c624c44358835057607548f5c2a11803064c90f47cd8f9a0d3a421c99d09051f36600849507e2127424c84710f9a427484d8ff50eee0f7434289011206241c4978931121a207443388931ece064c8f5817f0312210c7d98f6d0aba00ac06a8577013e05dc39291b2a3d7127424c846f07060e1c16891eb0aba3ecc91981691eda031c01581050ada2eca8f5c34b1c06380424a83511f662ecc4ce81770aee120c06d872524c53d9e15d82a1015e00547b3817f17c23eca7b3d29707051f3660083f109321f347fb83db0932155c24a846f1142064c0da8fb502fe2f243b98351111f0e0c0b590b1111d2f2624a857a914316ac5e486b50d72292424147cd8aae300424a83f1093211c423687cd07b63d9c3428903120a24c448f8867114247640da91eb02fe4a542bb90f109ae13dc0588fa3188e392a8f5c3db092a2ecc4ce857709061c9433c878aa3b34a3c5e4c5ab015e006490391b517913d9e24a87730af51f362ab8c0107e212642388ff90eee0f743428903120a241c498891f121a219c4a288a111261f340da8f7f0932125423682bb05423d9c93081831cba15dc79984d709ee3f94623c43f08111f362ab84950b561e343e687410aae16ac15e82bb04b60a840578019090646d435b8c470cb61c8c8a84c019802127424c8471213a426c3bb91d91b61300624c855725320f6c6008f19241e200c471886b05760a8490f8193036a47ac7da4c0187b612642388c01032606d494d87770d0a241c484890d11c6224c401920f1d8e05fc7b3529b9e3647ac7db4c0187b6487c60085aaa53311c47fb8ff91daa1ddc342890911c6200c0478185031a3dfc91c8f32a3d705fc23791eb241d4a5e1ed82bb054202bc00a8be106a23eca94ac17f03123caa5e4cbc903862eba6d8c49d0932) (q (ReplayFast.packedGroup 6 0x14483383fb22e241bc2a7866b117d45c62ab85a909f6109c21f883920bd42b602880aea14b035407f4b6984fa020a4c9c5ab078f1dac1e38362929341c4044829d0cd6264c5bf8b6902c621f24a3c5c52455250693390369273419c49bc051126718ac498c453086924be3158434924f01448e8491f80a202a248ec0030511246e24692ca9233064c0d691850a9e41ba484c2cb1211245e39f90a4922b126494340878932021a3fec3f90ff9244601291c4921b1cdc8b848e98e6a46f2113c735044d188e39a86228c4b1cd431246218e6a1882204c3f9081110361fc840c88170fe420545018e6e140245bc73721591d1639887448e8f1cc43a345038e6e140a3cbc7330f2d1e6639987988f2b1ccc3ca442d87f610b2212c3fb084910ae1fd842a88530fec21442db85820b6a16fc2c105bd109e1fd842691370b2c92148539136214a40dc89b1035225e49388b6900f249c40347e3912e1f8a42fc89710bd212644b8848904f225c4134881926222023ebc9310fad210649888408aab23a42aa48db91d2236a468c8e911a122ce47488b2905723a441548ef922223ba476c9391229238e49c893691c324e4476488992722222414c939105103464a080d0905b2504416475d91c61d7246fc8e31291225647188948227243408948bd921a251a3ecc91f0fb122b648f88ac90fb24bc43e47d5925e1f5245dc92f11c11d76499875c8dd7247437548b992361baa45bc9170dd522d648c86ea8aab237c2aa4475917611d2441c8b908e9220645b847490ff22f423a487d916a11d2180c883060120464408300900f21fc18047dd90fa0c02089c8110225034640380d080171f7400547d78fae002a3f1c7e300151f7e3ef800a8fb31f6400547d58faa002a967c099259b11e40b952cb805210528d8c3fd236143ee39d90fa88730ffc21c443187fe10c21b4c2cb06d10d9e165836689ab100426a441387fa104a06ec2cf01b90bd616482f4886f0ffc21b443387fe10ca2f1c4030bc510461fe841088330ff420c441787fa105a20ac3fd0829082616682088a271cfc28952c387fa4b0a8e1c3fd2385315e3988c56a14f0ff485352c989ae15da8c2c1810192461404852c7913e1fc295ac3f9256a1022962c55d25814b0e01a848d09ea186c20c52c18b9a20e25e4c55b17914afe1ff8449238520e62468838a57b18043088702a5770ff42758418a573155c8e4c5c52391083610680f08fcb002c21387e50fc54ade33591baa56b03ac02f404992620122959c03104711ff62f887da80931ff40464047808e0122958c3fb084e017c27d81270b9a4abe275853ea55b02f4952404980920c72955c7730bca1a22954c7730a9215d288ad11504d54a9e87a8682a54b1254951c02301314a7621e927ba4f612aa3fcc8970ff14a1e93d8086a1fb123487e527b918649f40454087888212aa042c085001a021a481c7610e461e2a236c3fd091a13ac01a841283eb240c0fa846d20e2499e3659072a18b0c0437590c510f911b648184990d9a41aa0fac90303ea11b4951849d21361b2c84e515184f60c7211fc29d046f08fc0088236980b013c15480aa97ff06c418e4bc98ab21c0a457c00702d9224e001805c88db126424d86cd212907d644981ad08da07d2449c46d12064a8c24c8c051126062c0bf8189240e4a1c8788f2a9127240c9518499180a0fc423683db1579223e235807e910b09fc18e486b85161f84412481f8602226c44248059262207a35cc01b020511b648186c70aae223c0d680b3016e17148fe85ab0b524a8c24c886b1c0e3c64449808f100a1ff444b8931114e22bc3f886b909323a8401f84fb08da2f24842486b92064a8c24c85570b5216ac8fe86c70d963c6c706886b011e20143fe88971262229c45787f117fe1ae61fe848d24f6120c8a886b90e4a1c8c057800d08312ffe24c8ea3007e13ec2369087179310fc205842b00c2179430f825b0cb6148c32e488f92062ffc9518499180a170424c83db0aae2f243b992a5032606d4447817f1f6a1b2c7db488f911e1b2c94e488f9f6e499c44752a5892a155c8a892a18e4a15da5ffc903254a12646028bff03164a1e78c8c078d963c6a5ffc5c117fd30167fb8c038d963fe25ffc3f1254a12644818bff1fee427c1ed92870f661efc3e2829d180a301c601879d25131c6c3c5528787b64a1a5ffc3f1254a12642ab89030d963c6c7fc808f07b6200c471889517fe4a241c1829d13de499c24181b50b561ae490f52898ee64a225ffc4991e36023c40188e3112a03142ab86c708f612348438bff0bca19fc2f88387205a0b449504bff89323c6c843808f0ffa24c441a8805112e229c7fc83f108da102c206843b083a135c5ff8193014a074436081270b4a14fa5ffc5ab243e1aec14e8bfea53b4a747da52a592064a8e95190910d9e4262951c6cb0d9a424a891c3fd091a118c0149122a543009c13e829d047d4a7e1f18842a40f158c0da9206a5171fc493ec9310ff949d66e28dc9063949c62008482a4a70ff401a841486cb0b2c1b252319486293c3d78a4aa42b155c2bb520782e647b600a80a8a3b30694912500f8ed21e8a42ad27510a93eb63a68546988f0114012807c9213490c2bd49038136172c93e809a903b02b435a85aa90131c0c931840309050d3e40e80f3125e2022066c3db0575) (ReplayFast.packedGroup 6 0xc406a90ff01fe05dc08281b30362053c177831d009e08140108401080611dc38187650af94dde01f83fb00123f6c8c0808b09ae1ffc8cc810700be3d5c093803121494c5677e803f07f600247ed8db31b6e05f48c0808b0ff61ffc61f88a9233243cc865810700be102c197812d0e2a4c5483893770bce13149b8938309be127446688bf0cd2244a9c4cefd00123f6c8e18f57260b061c98281068703053c1c05387885210ac24e8500a70b0aac90f533d809a013c18e4bff83662ffa0cbc19726794e0e2a885532703137c9bfc8d111714de633a8482832f3a1477e80091fb64de4249819702fa061c7cd8f5726fb15749bdc0d521fe13bc9a141979d0a4de401f83fb08763bf40048fdb1b6636dc22f905f2302022c3fd87ff2162466487981072196017c205832f025a1c5498a85eb04be083c3ea84c909be233448980d12266154c0cb835702d54de621d80091fb63bf46da8db920e24de40be81871f363d5c2ae80d521fe13bc0d981b126f6417c3fe9011006203fc0a78537063a15dc027820508ee00829bdc4ef006620e429b80fea6f33bf4838803f07f610ec0048fdb1b6636dc04587fb0ffe30fc454919921e6041c865805f065e04b422f905f0ffa460420587150bce4ddc262937109be127446689130cd2153445f53778836109c21581f526eb091c9b9d11511d14dc6262850109be233c46a536f8e421d34179536d89e6104a936d26d03a54dae899884b04dd4da693190d2a6cf053c09f831ca6cb05e41a593638cd60a3485d808ea6c30ffc86e535582fa061c9aa8f9aa6bf009488e535d8262074419080f0a6b7015418e5359819203ca9abc48d09d6104c006892ea6ab3d5c9a9c0d526a300949a7c4ef029a03fa9a6c3c506c54d2e201930ca693141c26a534789d6104a9a2c4930f0613e42be53438afa05dc9a0c3c511354cfe0978aa8a67b114c833517fa2fe022a083c12f00bd00260048106a63f008c05e80988013482c006933d0012018e497906680134cf40048107016643f482f83f9255a3a1401f931f00c54cf6229933c86b30d541ac90c4a67b10ec08380b321fa417c1fc92ad1d0a419c01f8063a43a002408381ef2022125c05981fd21de3d5c81b8265032606b40d2906f1f3603242a787df0fae1f6442387f11042085403180e902d14cee315865c83df125c149802d013d041e083815303dd4cde317843683df041c99b8db51b72011405b808504fe09dc0f746f58dea2f8299cc4fb09ae150a965c48f25954cde235810691f3009c47c5335843e0082999c0fd0e5a03fa0f7d1bf014e07bc998c3bd07d94cbe0d69220a65b02dc60291bf24414c86046917fa2fe102a33ac6750ce61c0a86ac19317c1041e77e8e85020e43528f8c4d7080e47c408050d5801236d46dc849326420ffc0288435086618a42e6850921aa2f243c184ed0afd435624984830af619d486a532b97921c0c33a8482a643002481b8db51b72419c990905f26064044989c6d30ce24c4a994c5e508154c9e12d8060a3c700cc8f14619891e1862992c2a122e319c43699170a647006c11c46198c32494a980c2652602432a98fc493087e4c7c82f53218012124c98fc60d262f13ac20852b3a5660bd2083c453262d0406083800f02014c763be8702a6370694057468f891e181430b840f179215f43478482a62f3bf4742906708be417c98b9319a60640da98bc009262b1b4c3388db51b724044989c60f12824c32988c03f0ff61ffc454919921e610a4865840b08124c3e2ea82470c421c5447b88e10bed4c36249869f26171e0c938c77d179249c438153098bc6187c21453078926182c2ff8bc90af615dc3be916287870f0c44d5305a516022a981d0cf26034a2c04652eb806a4baa965c60d25954bfe3ea9186a5fb183496c52fb866e1cb417a52f98896105297bc5410c7e14fa8b9c60b22e54bd62fb88ef11694bce47d8810a5e32f2424152ef8c1a4b92976c0a9009a0c72975c48f0c324aea974c82308e94b9e1fc803f087e1f8c4538408a5cb19c436986a289e3054c03e44e389c613c4381414182a20502971c43b22cd4b863078238a5bf00ac08248f984fa01f21a9c5f103fa1a1c1a982888013002447c52dd8be203241fc866b03fa11d445f8883104621248798169043203bc20651e980a247a405552db8c2a4b66017849525754b5e3658688a5ab07f414452d38c5610c2072c0e504294b460258020a58f1b2c3425283879e4a0a943c66b11014966963840aa48721f4480485f90be0a224a4c1fd0be20a241a9868290bf217c45f4941840e252249cc8ed11ed186e01984188137182430d8702801341c44a08009013606b4837849d12714716246803309ee106204dc00908e241c491090371d0a026c0468051100602bc8dc91cb05421a0c15d82b90bca0f3c12d82652022173402880af011236d46dc81f305560aa4315829d087208dc08c8339063946f6335887ca2e318ac35f51138a9e4612004c009128241c24a4c6031233189c2f14009811a00240d28f9b12323d5c0d6906f0a9e1734838866b100646e43fd887d0d0a0fe43b9905f091a4962004c5cd011a41c440187fb187e1f849108e8500122f842ae8175002a0d2c05782a12225002645490711f3645c415082ab07ea2524335828b0512058400488bea2e33e6c83880af0072)))) (q (q (ReplayFast.packedGroup 6 0x41c81b87f110821a3c808826503fa03943eb468f80123f6c833803f012e417c21f81070fea1e6c3f788a90fe2227c3fc8197206e018c0bd8f9b0aba04bc1fc81ef20e207d43358427081222fc26b931d0aee41bc2d8858f10ba075a04bc197005e025c9b68f56843b14dc41c4097832e00bc03180091fb636d46dc817b1f3615743474063832e36d46dc806300564dec7428045016243bc04b8477092e4f0c9f1807d043a0a629f1d37b1d0a0534031421d84f209cc10e93e181a60c729efc00300c14f660c981d0a6f724dc9ec905f07f2065c031802b20ce00fc21f937b20e207bc8089037277b099486781fd0fe21fbc3ea8841113e031c10a82d1166a04129bdd3bd20ce40dc33d81f526f54f6e21f93daa6f700247ed903727b2417c21f803f07f2065c031802b1b6636dc335937b110622fc8cc90f3115a209c030805f08164f44204842704d2098409685e70bda031c06a84c51f364f2e1ac816ca6f7018c2a493cb20de153c9bd8f9a911f053444750d7a1ae085a430c3af10c14f760db80a8a7b7433c2f89258a7b3065c03193d7805612449b652438cd6490c34153d58ac2120a9e9c5f108194f46204805f09ae492a9e7d19710694f362358084a797018c8c1c55723054b2e23192caa6db117c9b653c988be470a9e3c0b1278b020403f8145110a4f0e91383c924c14f063358288a68305dc9a08172a77f09f411d53bd892a065a9ddc04b07fe115487c44578096115a98ec4d727514c66193874480c7018c0cb8363a44e02c4022802306c604544474363832e489c93083c9016201140118db51b7211ac442808080c74c641b1800d1d0a4c7482f843b087e018a98cc19706c6004c007849526323e6c2ae9399a7322f8298cc19706c600b480880091fb63d5c742812f277641bc481882123324c6403253bba776419c1b1800d16414eee1b1800f032e12540048fdb1eae3a14097931d20be00fc08387f10fea227c3cd93bb1f3615745f0819303a616c49d853bb8fe23a1401f819706c600b48088f57263a417c1fc93b9819207f43eb53b5a76a03ca9dbc57b0aee1c943b0870286c724dc1b153b58002017a9aec43b125d1ade2ab84830aae142c2e084390d6e169a8f3c05116430ffc8f34363a0ce065c24a8b2120de155c9ae81b502ea2f8400a801d015e120c1558362a6bb419c590906f0aae00247ed931d20be3a1421f8f57007e041c3fa879b0fde22a43f8889f100a202c0cb812f07f23e6c06487d701e603c40fd84db09b20b442e0935d081617941089011206e08f414981f4a6bb3d5c7cd80c900123f6c6d98db70852109c2ed84fb0b52064c0b4935d0aa61bac0fe93b38fd60b6a590c0091fb64c7482f8e85087e3d5c01f81070fea1e6c3f8889f100a065c24a812f12063e6c2ae903716424ec62bb8b3589ae1022590c0091fb616c442e81d8920703249c4461796422cb420f8b348c0b181430b87028d1f0ff424184eb082610642be868f12054d56275844908254c760cb911d805e1244275845f0825115e22b892e889b11348e14efd979249920cbcefd032e00247ed9355263a447406a9351032d447688e8f9aa73b17042ba511da23a3bf404587fb2162200c42381fd223a065c012804500123f6c6da8db9029a11ac9ce80831222031c0698277063a4e24155906f0372487a9cec025029a13bc23580830206096c9c7c2d104294c769c7939d0aba447477e9037041636d46dc8297276241c424986d30ce21a8c24186a50c1617fc200931ca76307f404588030fc217c433583e5256e0abc144539da73a417a442c27711094e9e0ab814506394e3e7ab8f9b273a417c9c7906f1b6a36e49d39071275f155c24985c10aee15ec27684e1247f1df433a923ea74f3bf4064911d00123f6c2f8809110061fec3ff91b9216243cc9c4840d20de135c2ab85c10af21dcc3358686a4cf124c9b0525d86720bd288ec1972022009c02293a724ce44740cb9011004e01146da8db904fa020c093814502ae4c4c92e5365880e291292ec19704fa15740048fdb1dfa3d5c8e087ff101a061c013907126ca4eb492e5365a0e2065c13e8efd00123f6c7ab8187004e184c17a93af26ca484a9d7c01b2425497692e93659dfa36d46dc81fb040a0c740d99364a75b006c063823b05a203c2933d011274e4e7482f9267032e4a7e0138045223b09f488e526780123f6c7cd8efd02fa022c3fd90b11eae03249c4906f206e36d46dc85570b82499c249857709da138433a907307e24a7a933c0091fb63d5c77e8f9b02fa022c3ff880d01921fec858938920de17042ab88032372065c81b8027008a41c413e8083024e03cc26b85790ee64eb420392670d114eb614e8b82a7570aa4155831ca75317042bb53a788d6065a9d2c1b7274706e418e53a189f610929cfc2a101554e768918196a73703540bb539983664e5e241817706c71db41b1520d824e016c90653958826105430084e2a727031c003810505a2086298ac2230041065e7428197262a4e2c833539190de0b6a9c7c0091fb63bf49c6c1990a9e47ba9c5c051125d4e260cc93778a9e05a298acefd00123f6c01f9315087e417c8e1846d1eae40440c3812f01161ffc8cc805d2633099481b420d841a1f5298ac03f1dfa4e2482f93191dfa00247ed8db51b72404498a8f9b0aba4ddc0c38f5709de) (q (ReplayFast.packedGroup 6 0x2649fa800f03be2f82a23d07901163c8455c82d7206251160168098a88712348e284191eea00bca20cf21287f063404841198232483e8468b1f891a104208cc119287a427a08ccea70686049c12d844316022c7c03287f1233249f4462943f0a7a0464a208ffd02b243c49078f20a88305247ba80ef157d50fe2d885c10952126c850407b8f0e1e0c83c87250e46054c7fe807300f6105c8468075029a3dd40c48abf1582101c562543d890e4342a1dc495013950e63858744a86f125404f54358e620ccc0868806a8671b34364903c95e72bcc2528af08137026c5f4c03508312df65f4943316fa0db45c0543397d20dbc1b98beaa8630b24167914497e30324a13816c926301444984be996fe2fa41bc8bf0922f245c2898525024207ca92cd259285d509607d9424a85f110c02f52df85920b3c96f542d9046231aa15c5ff179150a608e8020a84f208c4008090a84b1cb417b4b878fd61baa5c2cb87170a19fc5c553198e1a4c62a11c887126950868c58408a83f1264255541d8e7a1cec35e53e18062040407f82c927c1506e007800d024910be289842f0a8d50661ff805121f1505e36684aca82b1ffc93e90f31186102425484d70aff16c42bcc57908f215faa09c48b016a0262a08c17d011d047e08f811500fd503e03f8081049e4e9a0a5c14b05c603f2a06c66b0519502e01f8426a81346a42045407848e09b2354c7090e851a86350847b0d5150163af94038b3243eaa00c56302e9095601091db04aa0c729ffc10d038e04ea9fec7610ec6120a3cac3b70f294fee15581ab01594fe621e84a8a7ef0ff42468482a7eb12542bb53f3890e173c26053f18e1a1d1a9f7c75923214fb602880aaa7d703b409b53e988e2231425553e78d9a021a9dec6710d494b9e3af87a2a4a31b6424484ba9df71ffc93e90f321c23bec2054fff8aae120a7cdc4710d0521566d9808681a300247cd80d11ce51b463b9857481a3034442a86d12069243e2bb857f0a921dcc3e6c87d24a11b4601f843b1ffe1b4420584090e2a1f3497384a88f9b16e481e46d1807e227445390f311521fe44628429084e041c02f80610952021c0968135048e16d42dc93bd0da2243c3e688d70c421b9c28053bd848e0fe433588830996140446c88d511f6213c89b88e90c4209ac36f81ff05ba4362973c8c1118a22a48cc8429084e041c9f28060a4e7080412582889fff00fc1fc843b1b0236147e485cd1ffe227445390f311521fe44628429084e017c03084a9010e187c087825b0d8e49cc81d93070cb640f429785b30aee155c81c4fff9b0636146c08d7f007e0fe420584090e2a135c2bb857f0a9215742ab8f8b20724b9c81d878303de2f247ff903d0ba607f42d984a91186230446288810fae22a48cc866f019e10a403088ed048e23dc31052e788160fe433590e111023bea939c66b0d9221f426585830b7649cc2804efb807e1fc4455805f00c210a4197937481a3034442a8efaa22f19c49a584829df710ec88b92e71df54c7649c88e8a5cf00fc98e810700c24ef444f840b08121c5497388c1115210a421393e5898a137c46693c391ea23a29dec8c325cd4c768cc88c525cf12a42dc8f02a22f10ec88b91a70b7241b295ac84f10e9445e21d80490fb540de13593bd0bed1f6e01f930507f21fc445588c300be109c254812d0b6a072c04591810ffe4dc487987150815034642a90351dd610ec3ed803f1f9203442e68f47256a021c02486c7207600fc6c28d8108761fc445590cb00be10a412d81330c3e4f0c0c09307263a3e2a370c137222e23a2068c0df009200fc1fc87f11156017c0308429084e043c19781370e6a205406888cf058a1b8416386e909be4b9a3edc03f011a1fec3ff88a9233210a402f8061065e1f6a40bc5570b51133624086a281a300fc3f888ab00be01842148427021e0cbc09b82471026205c427826b03fa02343fd90370faa133406853e38aba15da9e1c24707f2022c8c087ff09b6038c8799011081609ac85193bd91c221329b9c08d1e051f6e12383f90ffa4dcc3ed537b890215da98ec65b0aba4c262978576a56b230c462927d113e466495a808aa5ff1dcc2d88574a58f36e42545071869641be2ae8176a0cf05540a1831ca06f00fc40187fb0ffe1f844549199084e10a4865903700bd417e39c865aa06f043c123832f026e204c40b88f52266213c1aa826b03fa0a343368620a02307f497f4fdb835a02a27cdc45f20653d5e0d281f09d0b00d430a8418921721f446048499b6a21244854db98ff2232a6dbc03f260936d60fe82169b6722b4462485da346023242ac49920691a3e0d685aa86c7012c497422190aa43820cbc015010500260cb800906c63a120afc231020100260cb84950011025e44f84088013025c82f8009087e419c072c43b2715018e33886c0801324dc004806326fa3e6a031d067007e065c00490370056025c82f83f900c64ef48084063a0ce00fc0cb8063001240dc015809f012e417c1fc8db51b6636dc6dc81ef20e207d4335815f00be049c27780e5020212042a4823105de08844408bc911564c220afc66b07f21fc43f7889f110222a4205815f0aa2154c21485e70bda1f5445a820111f6089a072d18309de41bc2be854f0ee621fc83991b9258d002649b8f57012e417c833843f007e0fe403180091fb6) (ReplayFast.packedGroup 6 0xfc45d34aaf898a137a3f9c7f3155e03ac5a54b5ba34a022a5a6c6cf095d2d2e0748c32955f2abc5a34ac5a16a02ba3f6c2610fd92abe5ad80ef16bd245e8318fe903123d823f2c21317d909c65d38ba9080e2eb207bc23b053101ee3c187230f0e1c6c03d87e516963a9c07b8917155d03de3c18b77213e2d2c75380f70ae61f94093807b0f0e41e439387250e461c6c9518f2102a63ff45a68ac7158a2ae455a808f064e4c64109880112521e6c427944b04e12dde2e580f6969f49340bb4b4d8316513c7904b4b81ee15cc3f2807b0f0e1e0c39387250e461c6c5a58f21169a172c84f4b4d8b62049c04687ff24fa46644618b4d007e42645a7908d16d711242084b4f88862d3c2574b4b8ae61dcc2e5909f024e2d2c2e68ffc9697385470c9079037a513c82d83f107b6512c5c98bb116ea20d441b832304c222448cc9319169a248401d9133069a0e0a11fc443095103de3f2812700f61e1c3c190790e4e1c94391871b01ee3a9c11f8b4b213e2ddc7fe8b971e4243c4a278be91eea2dac8184b978f0603dc7538b4b213e1c8c39287270f0e41e403d87e5024e1c6c11f8b771ffa062c04887ff100246643cd8b4d007200fc84c891f0326074c2da8b2121412dde5bb8495091a3c84846808d0ff61ffc8589199173250ba5bbcb971e4202343fd87ff216246645cc805f285e10ec5bb4b99800200fc84c891f034a3eec0c29440972f43c49fa8f75013215740168fbb2062060c5b5c2d715712d2e3c1871b0f0e1c8c392872700f61f9407b823f168b1194a1e423f9d4e049c5a28b4b1ffa3a9c5b58f2120f2062c04888010f361ffc8cc88032396416c1ed81d1032608fc21d866308221b1c84680cd087e0a84856909896ef10448464b6b890e03125a7c6c708a6198a5a5cf2120f2049c0f380bb213e416c04687ff2332514c5a58577091a4234221823f80ca099411f4b4b9e4241e484f8b4b06960a745be4b4b8aba3eec2a4808d0ffe46643fd90b117e205b47ba8001238a2d2a5a6d42f00be423421d8b1e968b2d14a284b4ba85e42325a2d079288602d484f9079289e06f424a83f10aee2eac2ab8b438b6a428207bc7e50f0603dc557c14d1ee903de23587830e4a1c8c907871b0f0e1c8c3c1872700f61f9448b812720f22abc790818d0122200c3ff8847101a0114040802720620b5c07880f7000e08642038b00955f008c0228080922f245c0588f2092e736cc255491780ee019c093891702a63ff248bd079031a0244400879b0cc6416c1ed865f0d6649540e8423f847e40c23f2cb9b0f0e1e0c83c87270e4a04047ba87e5031a060c7908fbb0aba17349fa47e58f061c9439381011eea2e6c03d87230f0e1c6c3768705122e2d045a18b4b169a2d3c4b9833104262e94073874520623a9c49492c311de42342fb84070bb22d242e6845308ca150484c909f09f600fc24c87e4922f1e0c392872702023dd45cd807b0f0e41e439186ed122e0b5c5d280ed20623a9c5bb92c300b64234a108f210b9a4fd42ae8b44922f2e6c0de8aaf0e4e1c9438d86ed0de22e5c5cf8333287224ac2e688e7173215042a385bb08a6160448b851303c20c545b587a30b162e825cdc7870f0641e439387250e463ff40808f7503124d345cb8b43173604bc75391b108d642342038b94a69b1e1c3c190791ffa1c9439381011eea062403d87230dda2e94753812f07e2510c5a34ba5a0f204047ba82d72062009c11d801b168a15740bb934d02e52d1683c8fbb06ce0d445d280ed16892fee01881031607006c11d4aaf8f0e1e0c83c87270e4a2c0c790849521e22abc7ba4be9892a5112581c7870f0641e4393872517d22c0c5fd544387b6416aa20c03f2132247c0c981ad02d2153c8504b038e4a1c9c080411987e20d2203dc7870f061c9c39287230e3601eca20811921e23dd424a9079155f0264560802d20620b5c58180eb155d510638d87870e461c943c1872700f60464790907917d204045fdcf7515832aa455c80ed1581046608c8ea700f201bc20b908d28822fea5f4c18d17d12fee5fd80b71ff92fee5fd80b9213d2fee0de807920f2416c1f883db08ae0a7484c843d17f5510683c92ad1ffa416c1f8944f07b61fcc5f4c1011ee91fce5a38b9301da2ea208cc25b20f2046484687f30fe249f40808f7517d250fc790944120f2416c0598ffd07e20f6c5a35441831251423f9c25b288e1fcc0808f75025e3ff42e685468fe710ec3f9806097d304bc7fe80b328811fce01f8453213104662468be9238a510c20890311eea200c3ff843b05ae211c8cc80610006085203dc25b0f0e1e0c83c87270e4a1c8c093807b1d4e0464a26908d091a510c20887ff08761fcaa26d079289a514ea298f21031a062c0c28f751ffa3eec0ed9224a8a7513ca28c0b31ff9513e0c4817f1eea4a5c7dd544d824e3a9ca2387f50f361fc493e907901163c84059944d016a427aa26cffd092a049c82d944b87b607642d885b50aee155c85054498b964622a23c25b00ca017421d8443087e00e484f9099090e172c21a863d097504663c1807b1d4e049c12d878720f21c9c39287230e36046421d80650fe249f4a248f75288e1254a2054498f0601ec75387230e4a1e1c83c825b024e1c6c3938119087601943f8927d21e202347905447a0f2511c0c18189031a3eec7fe8f210aba))) (q (ReplayFast.packedGroup 6 0x161c70c54958e5a03ec92e54938496089aa48c709291f0cc43a2548d86621d22a45c4ef05e9522629980fca90f043c09b548580b609baa41c71305b9520619a82f38e4e0bcaa3fc755232151f63a887eb127a1de2457d0e321620a2c1438473115d238e3a2877911c6248aa3dc8c909591e5e3ac8796a8f30cdc395822d05ed51de85f813aa8eb0cec17a5471873615f21c2c18506a202441c2922d100151be3d186bca8cb4a44342545fa3320172a22c7890d494b3e33591de910743cc441520392ca0082259c1a523da4b3a04ecddd1bc202747499203008a496c05c92170966119ca07c3c9281d12ce2598f0b2406027474980b9242e0a8482294451fd242341f186c7004a3d840c390e585764394048411f8102047c44244b3a406027474980b9096545ee012917aa8bb13ec2d35445a406027474992478186491a91dc343063912ce6ee8de1004648ec25993c6a477480c04e8e93091648ea9a7c025032e4d3a901c09d1d26480c9008f0aa6bb02c404c5203a10a4d7436394451fd251748449203036a3e9c0be808f24fa230ca2f84aca40742149ae809d1d2651147f48045208a1b1c057908d054216e41f184ad24060aeaa2ed35d0d8e16d4a2cc85d0959511604e8e93008a41143638ddd1bc24cbc05b932d244242240558151032606941508fa70a9e46147b08c4704b6439a9aec09d1d261264a2c907e9bbf0ae419482ba813b1b1c04e8f0b0dae42146ef907f255321740434ddf813a3c2c36b90850d8e01449ae808d24fa230c255849b164242226edc7870e052c962ab8b24975b099415e4b5f80762d7a5d3c05100412c962e185aa897b02ec25e4b23825e099402e4917805a2c8a484c48b018243ba3f3c3cf073d027604e8fe90b9a242204ec9090b6241143638ddf1bb606f424a809d0fce00b4147941320c642141ed8b25095e232446591cb107a51bca2382a1054a0fc45d3863b0c8e19445d692a9122d2eb613481d9175a2ec409687090fd94aa683181bd02fe51147d3855d036a06cc06a8177272e44d4919c47f0d892e9e83181bd174e28f40bf8917288a3e9c2ae8b29836603549cb4b25a10a10ec59247e792121f9c2e590848fcf411480e945d0b621b1c6ef8ddb0fce2c962208b28813b027c04e802d16492c8e147809e921348cca32849501663fa405a9085164600b404f828f20c651c4954817f1f4e15740d980d5121205da954d2a91fd151c67f49045051e418c1ed8917211a0fc42dc8baaa8cb12549198b23005a027c0598fe9016a421414794452553517c9545445a0c63fa40bf9465122d4aa67f4904520c60f6c1f88baaa4671254a228b22870703244058805112203cc0b6838309ae4aa2591d45d164a12545918b29a71641fa592c0b324663fa2591d01d208a0994a2e8b23097a4212591c03f0932110457080610ca619243f7863d16522c8c4548b250e121754a0585f509f623842a2853d12460d0c3a39425064e2c02919c495203a411413286c7016a4214a38907f007e126422080610fe21fbc8cc880511522314a0584af09f616c42da90892306205c9198f60a8e34e2ca2ed01d208a0994363843b0caa51c4232908528ea3c2ca3b945d211216c421d90f11ec251cc7f4812f00ca2aac3f891990a4a20144629233102d51de059945f1fd148ce0c981b51f4e05ec91984aaa8eb4114842826500ae1b1c04490e728b60234150907f24fa014446193ed015e12ac062849b035a4222a39c1ad243951c632a901d087641143638ddf1bb651c425b9085095e230c93e808d1e1602cc3f38fe8a8e310ec82282650d8e2b942599085095e23148cc8061007e41fc9f682a128e11f9e13284af1186232446288412396466415e944700c201941f083d5000600ec01e812f042a085c3ee87170fcd51c6132946aa8df4114363828f019a418aa2cd46f0172421405b80b108aa3fa4a2c8f0b011a49f446186c7095a126ca0c9088a8df01446ee8de127da247c1e48455086610d42878257063a4e9ca36c27f010951ae0fe82b910ce472c42b88c9051211c425554698192202c402889101e2059c0e2837ea8cf15f4294857aa8cb48947d354638b9a07caa30c47f0041242e48584a6a8bf16e4846545d8b6642328d9c00d2365516e22080871b72432aa2cc5b5277642220d1c0d9034605caa2bc0af03c602aaa2ac49b095942f625590bd095d1f6e24c87da899b11e42665453864e0b7aa28c2c30762207a3ccc2470c450ee61dc87988c4717543114b4f8ace0d7c5a75253890a494aa27c67109263ffc807848285d708e411b820705d61c0aa26c66b06a211d443f88230fc205b4003940ca897125c14a809ca88f0f6c15e54438d9a19ac2569441a5221a0aa1cc44308114f1e02293c6a7d7117c2758b1ea6b71754334934d9272089a99bd273044d449e2439126a633124c240868b0af94b1e2e5844f0979493601f84288d031dcc340520f89ae508287cc3ff089243e28d8c3ff21f12186430828ca34b0ac40ea4ffb864a4faa70cc111116d015602a933680a7014c9ad4e158922104a619c08b2346507a5d0cba11ff616cc7fb4be980ea0d0c0ac4ba98aae4b025d2c92d0e8d2e862dc85b721352e7e0c681871fbd2e6e017841897334b1c02f4b978d6a46d45c9c019015d2dde01f843f00bd2d7e01e91328d7300c435c823c9697) (q (ReplayFast.packedGroup 6 0x2dc8b34ab5800a115c7454485800a3a2c5908ab50ffe43cc20585e52186230c83284851fc200147458dc91b8a02dc0228fdb20ee126c255943320f2124c989829725c92ad68329372916b1e0c9bc4485a0ca3c0c45a9079011a49f44618485156922d686188c3116a37246e285b1260e529483b94cb0d8e155c2498dc91b8a445a861d06500923c0a836c8c3094d4196832800508d63a2a832c0051d16008c6e48dc5278d40f6a529015a85a1d827adc92511152ad60028e8b286612ac55a8dc7a0da10f4590d12320c92ad625680051d1616d49dd90768487119485b400584863c0c6e39079092e2c847f080b3000a41cc2e7920e800b090c7818dc720f22c847f081ef202a02cc9058013207a099424b94af1eb60014832844321862afc55a86550c8619c49fd944f0d79371e1218f0316423f8400290651b8e002422194c128e600b483b90150936438487988c52975493e94388c284872c847f0800520ca090c2219073017600148328243088641cc5908fe10876493a907c6d909813e7e94580648487090c8398dc7964248147f0424390ba090a6e1c56b0905090ea5594d51f3e5344002906516423f841fc8dc31b8e483c7ad81810192022c8c087fb0ffe1c5426c90b111521f548cc85d9285e0184099812b048649d4a6790770a9e4f2aa67d2b909f6142c213906ca4eb126c24c94cea41f53442f28b211fc2483c238849b093241dc83681ad07fe014405782a105560aa404688030ffe1f848cc828900c207ec107825b202a00c411d82e50c56008493a811d0871483e2559433000a41949079079092612a42d88dc91b8a15e42bb807b09022f2404687ff233240f4030826512824052a6acb211fc217342ae8b211fc2001483281a502e605d400a80af0556226ca69d20f0af15346002932120c9533e83b906d298f142c95c4b219642178442e8f0296432c840029065298a00242218485298e12a2a66c45325a5531e0029065298a002422185e11e06531ca1781cb011649f43ed893720d9532ea0f906d00a2532624994bca98f1fc48cc927d118a022c8e0817d1eb63e7c91c9077294b126ca524b21807e41b401c800520ca53140048443299249f446194c70b6a2c82a64c5e126e5531e254849b16432c8483b4779922624d43bc54c58dae4e662329126a703120c91ec4012479467605a90f08bc3178483985cb0bc241cc05a848b233944260078013273117860029065088612542f085b10b6a41dc2ab91831eb644247cf857709ae50e445387f9020e00fc83681b522c9442624a85e10b6a41dc8c18f5b025e001483280c902f64e0426b910928714e0624a85e10b6a41dc2ab89038b6215da2f0c495000a4194a62823f1186227ca1c84d70bc23d6c9a18f9f1206460c83b5343892a03542ae934321fd240e0029065298a08fc2f088c3113e50e4221840b0e2a230445d83f91b86371c2a78199110216543abc5970bae13143ab93808bc3001483294c5047e230c44f9439118a46644028495088604bc0838039007e41b4a5e90770bc215747cf876182f6240a2f0c3ff09ae12546e48dc5090615f42bb876108a610cc21a85090a4217843818b490e4e2d760778b5ca98b125424d849920ee41b4a5fc051297b0ffc35b526580724f428f0c2930d4d22d625484858936126483b91e720d90016242802f24ca0024002844126aa41b2002c8b5090a00140598fe0800b40f4a5e80051f3e4784a59907924ca002424286cd095623148cc806504ca4b6c80a51e1824e04bc8f08f5aa97b4994004849b093241dc957906c800b52f44629199118652cc83c92650012121401794c1297e40f4a19866b288653142f28549238a22047ad8005020d53164059197296641e424284910d0a1a0c3b985e50afa471426b8f5b298704bc9acc17b26b153069058fe0a97f49940048485092200bc2da907726aa460c8368f5b007e041aa5ed4b320f2499400494bba86612aa876d441010d22d624288b5214e185424290ed29660a6245ac4490876121487694b320f24994004840520da00fc24c903d27ce230c46091971152493445a8426a9730994a2d48b5801241e4a19906d09320fec6e18dc7053219ac105887d0d061a143a984cb0e1e175445a88ef0bf54996242802f08b638548538611092237246e286d7097615a61fe84e70ad24992a5bc03526a952d63b387a2890b1214493906ca55f014487c52538882126404687fb0ffe49f445491991186502c02f84a909f6049c22f85b1255d121681e94b320f23c0c046927d11864f9c8399253090a4052929c45b24a547a633581fd23d1494e30a9252a96718349f554b18ba24942a57c0b321dd52b63068b1ea6ab12349aa54ab807200fc499906ca95312549f150c384ca07f4a54840901d603bc03290c3042952a645288a7108e1fe410a80e900c9435e86b840aa94f230c0018857278152962da84a8a9471b5c89354a1805e13ac70a534788b2470a5c2c6d70b9e121c25d4485890a4d1c7458265170a023440188471b6a17948e28f5b0dae116c0c384bb0b9e3f825c2d3471d160994044820b0cf60a7c24280911006211c6da85e50dae116c25d84110ae22e129a3c45d090a00a49a3525b817e11a424590d0a42f011492d940f242d0f0e1c983c2a93f03540b8549d8a1a16a2a4dc7550ef1526638b82dca92f) (ReplayFast.packedGroup 6 0x294a9893a6a767174c9208ef11e3206d490f82a12a9e3b9460389498cd625222e9c43b01ca4904a9c8ef11e323b5402283f91e2e12742e98ec708ea3b942f893b3107f153c33581fd29ea20fa9d9cf191de23b1c78b854f008a3b5423a8ee50be20fe4921466987c616dc0ea44758a9e06646678cd307f2082c013827d01064d7c0938eb502f603243b08821104642c44068475106603cc07886670cd2074426d84d90dd60f6c1f093b28ba7490478b843b01ca54e478c954f1dca4f4c7728ef11e320a6c2e98009180e07f433585f12a36240448290e305fa0a3410c834b05ae544c75a45d3893a301c2e9483f907e217c1578db48ba70dac0fe866b0be2056c6678cd307f2490ca8d85490a961534480890521c60bf496a828d04320a941a5919105a21c640bb83a51116036c3c08787112e174c381554f88765502883cbff014a441aa9cd3c51e1d49060728405088610f4a9c954f221a53f474d8e7728023a6c9208e692aa34f4ca92c4d7251b170424a9214a4833a6c73b8e839c921b34a9282a1251a00649208e770b8212542ab94450b563a0c74e83f1236a0f6c2dc8c44a483013c0268017005a02840dc9151063a490414782e1046949067248e771d060fd41ed9240a51b4a3405755258d9a5494aa8528d9d36064c94691831c714a363668e49019205ec33594451d060d440b3882523721a143b9928ca2a309d48a854018d9a10f4221866b2aa60a84a0089491cd1554e2b181b5015e00540b954018ac606d487f8e392aa600b433582a105560aa4aaa890121c60a2c1a59400aaab19ac2b186830bca101caab82bb10ce215caaa828b04f60d2c18e80d902f1555e1f18e9caaab202c42b93c1000e07ec8fb80f4aaa70624aa8d4451d05553e21e80e5087654e49e295471d8a3bbc78986cd080a456caa68ee327a63bbc2f880450cd607f4a8d8901120a241c87182fd0f364b546da82190542096c156921f26be064c759929982f64a62aa6c43d08764f14202915b008a009c13e935f01063acc093817b087a3bbc366866b2a9a1284aa884070d06241c3cd954eaaa303240bd80f3101a20dcaa7c1d907c63c52aa6c66b087a3bbc064817b0d9a55348dc88c92a95553621e8683080e03cc40788c72a9712b4aa4c5b91e29551e21e843b278a3bbc78986cd036a487c15093c50cd655044a48ee2aa834f1413e9534aa7310f422180e5080a54e488694fd1d3639dca8095411d31551633594f4aa831b34a2a88c32a8a550473455458b6a17c4a215543892a4192aa0d1970d9a19ac34294451d061ddc74e5539aa7254fe21d93c4aa7310f4072843b080a0fe48ad8f131e223bbc3669455118254e4762953d8cd653daa9cceef0d9a5154a9c88c2aa7706240ec5535808a009ca9a5539a32e3bbc36680450cd6546c7719537804e09f4a9ac0832a6709f4022952f055254c63169106aa5f055c9d38bff27090d3e097876102f603241a7552d856a54ae1f1909e8b2b06642a78594a5d3153c9748760aa530af48cb8866aa4f05fca26552587b605fc1a882bb115e2192a91d1912a4322243ee551f825e075aa8ec55d02e9546e2f88682a76f4edc24153c5808a02c401193c4a8835104a2a5519804e0a6aa8bd5150aee1e1c5e455158af615e42768bc89653157459455138aba4e6aa88c18b031a3ccaa87c045004e476aa86ce5d1d3e16dc751550ba13a3dc43b08fb6a62b08cc98a5323801e4c8aa84cd5319f632140978064a64f00e499391b2a7bb01349ee5507836a5416057801502f1540e74e85b31d3116be39d873f035a16ba98cc73d0e7e014421c4e2f834a05d2350c4930d424c643534c47830a06347174147828e311aa80c49909363a62a7fc85d095553f6221843d1cb5049602681b70a1a034c09f8124a657124c99554fb89261a7c2408574a58f4b1ca5254f99c76392c3b08e9ea9ef126ca7ac54f10f91ae617486b9046e049c12d8064a9e704bc083800101e153c62a7819902d553be16482cb074953b616782cb02ed046e08d8115245153ae21e84aaa9d3179498654e78b721212a72c1a523da2f82a71c27900f9538605d86d527e512f62e884bca9bf035401882e90209537605c94aaa8ab16d4a2a51a9881246a425750bb85860b1485d54db88f212043534b2996524892a6cc1ad0159535e009801f046953561dd889aa5db46fc97654d180724e7aa67c73f02420c7282fc73d20bd532e8c5840ca983124c3c491aca97706040b354ab88d242daa3ec7a928f94e5622f9394a4b3110c92c4bf183022fc2a40c7090e8d052e012814a896702cc259479787661e5aa29c70d28a54db6019936ca7e30c9c9f853ef87664fba9a4c55f2691460e24a9182a54f4a9c2055445892a245aa12c397290138560178e14973712445cd53cb867250924a0c67712814e7696384aaa6e7124ca22534f8faa1fbc03052b3a56608da85dc08d21760a32963d1a9081549d63b9857ca42f0f8c15d520f8f124192447c025111d457e8af86bca413155c2e28576a3030fe48c051b7805e46da8b3c02b286d430e09780f0a0f300fca1750778932110492650738aae4e72832c55d0af93f8605c92169e07121c9634e8b804a4822242c0051d1612148398dc988d2528a6e3c025017201144474dc5a74e020a55ac14d269d121624280051d162ad46e34b21808a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4c2a48193193a05dc754855102c2244c0ea893507c6526a64ccec503260464650827d004e0114235808326be126436694eb119620f446088a91186327464c8c9b2a9e55642da8eb6994309f4013804508d6020c09384990d9a53ac4619197218217940c988cb107a2304454953904760b24a9a95592232074c651817b194154e613e8027008a11ac041812709321b34a7588c30326232c41e88c11152215c0fd82cd281a54d4aac82c3194644662dc85b51e3d328eaa781d302f6328a762c6cd08ae046476292991dc53b1622b8ec504fa009c665804505520aac6e2c46b1b893b1622b8ed30d9a011405780ab1d8a09f40138ccb008a5154788953922313b16335845707f2230413e802719960114235953501063b14aac94f71e21557687988c529d555460cc8436aa9f227c42b8805232e0fe433590c111021a142f385ed112e1022aa6c4cb2a5324e499b48978ea6131c4768897122623dc46a888b119a4cdc26f8429084a000c02093c1281a14041528761232206248fc53e98cd64b5294cd0e10be243cc9f492a6894f126c2da84a696ab0ba4080443782fe47e208cc119086e4c644248c89087e37c2424c443087a320221bc119086e480466a44378e7e1cf421d8045086e10f46668dfb1b2249ac366825b04fa35b42f885d39092430208cd29916aa174c08c88a501ca1aac2c89529108e552c21f9401a8024082aa5ce6b2a8f17c49a1d1b90cd64d0c8605529a37254a28f6c1b523da05e2a94c5912a7e10fc33594452a52424aa9fc66b288a3a8ca94c0090d96546e3bb8684a8030994a00529996aa174c741c0e525312d562e9843b16aa3a0c70393c49d0710ec5aa926b0ba609f412d8119114a211c7418d71280317c46da4e8388764f145aac5d3023222948dc8f191de22d54a008ee51d06301ca8d518d82f64632a00cf1719a255725aac5d301ca3c3c7788f19023222948dc8b551dca17c4741951b26871f844238db5055e4b52741c66b1e312d5624e8cd11de23b54022843b2a9e11d623a8ec68ba7046487988c5114a46e42028443087a174c5aa80e529fa443474d8e770d9a3a0c734951b08e212b4920c5b91d393a0e221843d1cee53f474d86cd28aa3a64221843d1cee53f474d94011d052d562e9953f01ca174c21e811921e6231445291b9080a456c7898eef0d9a515478895471d8a5534771951b08e2552a08cc40502320c44181830f0de61bfc2e98e0719a236546a991dd190a10fc6f683ff00a2476c016802b1ae218741408cfb02b209942f8812f16a9477602280b10046477495145d38876110c21e85d3271631fa2e9c6ff0de61014022938b199637dc058802324d6476c13e8d6b0c3a17c44b3411981ca49042e992990b221aac08c9343087e3fb4a9495612aa24082ab0d1831eca3eac0bd944500120f6c3358351245e424aa94c5c1036a52a448284d727a640829a1c59102321aac2028e971cba4d0caa89124aa1b1b2c75153cf89ae1704a5453438b224a5c966ce4b2306511471d800902f60f6c33583511d4648be3658777245e1a1294bc1b5120b158c2e09445132654722c8d091087e3a8208cc6ab080a0fe408c8591120a10fc8928e9f1c9617c424e92438a9e20fc92149059d2e40841328904a20f034c06b8512920b17c43358db505fa24149d9951a8b231aac2029107087e449474f93d3093a135c2c88e3b24534a5c24a855d22ce51c49a1459189ae17c472e83f9092a1574a54857d0b621dcc75186cb07c61a24482890705fa1e6c45e87cf03fa490c10c859101de03b40e951079fda3a5c810826527a617c426b84950aba15f43b990930d960f8ca948688a1ff13bca22934282331aac1fc8119220e10fc72e8e9f21fe392a883c3f91fda423c7d590ff8a9e51145d7c00903ea549a08cc02d0d560464449c015092a2f84050809890872ffc91246ab9cf210fc82441198876224c21f866b0232049c13895611c7509c672e944500123a8ca8683db03121b2c3bb81d9279e1a1208cc941005a046471d80d5266648a407f82e509ca4b34381809f0132159c1128b5721fd046672e802d092a511404c800907b60624751950d07e21b2c3bb8baf175604645d986490ae209c208cc02d092a1574a22809f00120f6c0c4811916ae02bc0b982ab0552036418e41198e9a1aac11881188d57198c32f86ab07e2210a5abcbff0c5a441a449c43b1d2e2d5c4499561829e4b3448b939789de4d0a966c0d5005a11dc23c802121fe08145ff4893824e3fb474b939704b609d413d815917fe036405782a111260ad41ed8009259a245a449c86710d2215c8cc889327814e5e0168df91eca3fb4ab0828f012a00241ed81890aba55940ac8305067e558c4ce861309064e5c06d9262aacb045406c8be0aac71d3419f86630cbe26743558482aac300b4a1b4b57805a2d5c7b280d522f92d5e7f6812f16ad4ece365909296af3fb49d98fed21260f8c5ab944507e14ece147800907b606241f88b46a533389c21f8f0e8ba710ec9e2843b24823c6477885d327663b1caae8ee527a6301c94c555f855606e405752999e323bc476a85f1008a19ac0fe89492a360a844828907015e0bf43cd8193037206dc6da8219110a0ab49af92991d695576022843b2ab7009c13e808101065566a9c9555a43e554e15582a9274d54e613e80450372) (q (ReplayFast.packedGroup 6 0x465c44f888111521a14a1c84c70ea64c7492644a780e2031403b81190e8a0a8425389370d9a225c9f38c60912f1b341fc88c311922314465919710ae227c8e59199107a50e420580cd0e2a179c33593c105161a1415d8003020e50bc0e781c5112e003c006803101523abc7598ca10932220262ec2e917f5225e461889f0816179c2f294390e2a232c41e88c52332230445488c92396215c40291970d9a0fe433593c10d0a0ae415d800303f60b1412d8107285e317475b8c9d039e126444b8880894f24dc3668e25094e1264a5394ea8e8b01c4062807702324fb4055800d002e00e43a284a6a2ab23d48aa47458d9a19ac95385e50e8a31748cc88c518c355242574c5d820e0184759825b1d6d1d16366849924bd129e36683f918c23174712849929d619ac46188c110fa465c42b88a921821a1421384290bda179c3a9954c80ef01c406281191db201dc77a8e2b1dce099460284a70d9e0a6c0fe8ad915e2435c1408657067a0cdc1a185f3063e2be45778aeb155a1d141ed812f22dd129e77a826528b63c4c9f682a128d501de77a80711c563b64062811900ee003401880ab01523ae41508be7094d497e043945b118623044628261113e22a48cc840908164934a0581070e2a089c55788d111f901de77a80711c56031408c8be700ed428e38a811ba146089c47a88ea80ef3bd476c807705420aac08d925f1e01046e6028cdd0236247c0548f13002e0134043945b063a230c12d82e1113e4ca411d411b9db2129c75c82e91db2337408d831d19b643cc462958699b70ba4204840b09ae17945aa810506862c0a253c193025e55ec76481b51e3a16d425388cb107a336aabdd57b2b0f12bc2dc8f20aaf7230c462880510ae46648c6810708e6247203bc0ab27da005c01c8f13010e516c46188c504b6227c8cc840b020e179475b8eb880e30464038807719aa382c6cc957b08ea35d203bd20100ed56164898920ab071b3c70d407780e204646708cbd2632333424c86cd29d6230c44f90e1196a465c39c873d2182179413e846b0cbd01c6038807724023bc203bd20100ed56062a7944caaff02c4022888e844308849f455338f1a1b129d1d3ab015e54c49d1407780e201dc772957f023211d68709547114901de22b8027008a01dc23590b880ef01c4abf95831e1e3c5c24e8cd11daa0114ac080772a6611d2ac1c071008a2da46689558ab0301145b4c02708d62da2abfc0711e32381c09e4071a40201c2abec66b254d55ee235957984fa49aaabbc66b06a521ae4358166aaeb07ec9e0557381b20082ab8c5f1254d55be1f185b903ad55ae16482cd04754f1624c849b20954e862a7952699332034078413d88d64f12038c45719323c4c77a849900e243cc4628be729d501c664c956b023201c49d040d3804a04f406980fea7433bd476c8cdd008a02bc15082a905560a6c9d08f1d294a23248e5846b274e2efc5ac81c517ce0aea9d0d3a11db155b63679216a743337423593a7177e2d640e385c11811336e0eb83e31e4101c6ab5811900e20294621c29b08d62bc2038c119193255ac20484d70816179422b8f131dea3b6424c804507f201c478e85b5294a230c460880508d6336c183831304ee18b412c865f0022020c79083f30a720f8c6214cdb88d622ec45480450156064c66e8ed919b609fc03a8bff1d9253d42a785950cca165c27d878d0a86337e32986c099b711ac66e8ed9008a557475c87611d922ffca97874d0cbe150c30f93a080e301140c98f131dea3b9c66e81b7037206d44428ec900e2090412c81fb05362f9c24c94eb1186336caae8eb899b7201420585f30bd6102466d8cdf07f213640bd80c902ce1f5c235804117a2098c1ac40719e263bd466e8885008a02ac18e807117cf1b3c7904071893253ac4618805063e3b9c20585f30bd6102477a8cdb19be0a6cab6802500e201b475c8be716b213640bd80c9054604a41ac8166aadb33746e2411f88d6047aab5c02719323374022956b05520aac13e8dc4aad7326476c84571e2633740228119015e064c13e95312ada11ccab58f1d294a230c402846b2aba54d475c918d1d9155b613e80270932337402283f92ad63c74a5288c129ea3b240d98dc4aad709f40138cdd008a55a60dc8dc484f309e4139831c9d8b179475b4c9988ae046464c8eef1d8a3b7487090f3118a5592ab3c2a127d1559624c94eb2ac71b2477b555d88d64d7aa9eccb917fe3b04a7a93a51de53b1613e802708ae326477784991d9e32e4022811908d6020c04095591d8a52947794ec5918209f4013804508d602040418cb907f254d4aac8ec12a8a3bca64cc1190d9a3b1424c8c992a7a3b34aae90e0aa7b3b1424c86cd00ae0464a7588c31192230444f88a921c254f4a9cc2a12a7154f608c8ec5193254f2aa7c4f90e0554f602280af0326126436694eb1186227c87088c1115232bc65988cb107a553c2dc8ee89daf07ec75bc23904760ba414e4c9999323b1424c86cd07f253ac460827d004e01142358083010232a4a9a95591d7a54f476b4c999d8a3adc64c5539a396215c8cb866b21824f0415c8ddf000608041368429109623d499b4eb789321b34a7588c3232e09f4013804508d6020c01382a905564e9c16482cd1d5308ec2f290c0994744cc425826c993301140578c9901553286161834b06d6) (ReplayFast.packedGroup 6 0x433c84a4ee3a94a0fe40978e6d0fe21fbc420889f115250e420587151d66135c7d781fd042a039c3ea803f1dc53ebe946902e9e87529444b8ee3a51a4252759c26504c2409408d849924993a967368127025e39048b3891d05320e6c0804e6da0f2019413290249c6338c449b88c3113e102ca1c871509ae23148cc88c1115221047208e531cbf09940fe821500ca395e16881270201394e37490249c833d0c8678f689c6323148cc812f020e41e4032803904ca24cc8124dc18d9a511a65ac25b28b5081e10385e29957064c0eb407b80f632ac0214cb389363272655d4450d9a32ac65784aa99570fe4461889f2872135ca2288c30d9a32bc64ed1970cd6444444087730a92247244bc499112d32463b99110974700fc6554b438aae4ea2482c25b0475234638a86b78dd2178649b9098850b479c7b4407b80860a14a5286b70d9e01ec2f090a08fc70d440bf8ba28bc3460c7ba407b8d6e1b3ca52807b2141128e41b87f080f7511435b86cf0bc206241ed812f0d9e125401685c100f607440ec81930946241446887e31f7622ac41bc351070501ee2e08557025e20d441b880b113e4664a1c840b00ca53cc26b85e504b60b442ba93ad047601ec9a4801f059a3242468c5c1102e142c84c47e3a81641e427d87f5102e1e6c9ec46b7a94a511404384ab03ea01446df84c987fe1ada142d44504160fe446188c1118a232c405889f1152466441e94390816135c38a82850d9e13246598f752452460c3748b431b7e55446e046e9893200fc92680610dc7098408d44c98d9e102c2f2943909ae511424a802d025e041c83c80650072096c1598b35031253cc0ec82d10b6208ec16682070af215dc03d8bc8850b230c44f840b28722304a22820b07f2327465983db0e2a135c46588c1115223248e59447057609a413082a5023641dc65a9229230638c438a866d050a17dc47588f111a2137c37186e909922d7c3f14e319b7e53dc6e0c9371f5d36fe49b9094996b24dc7b44cb38e2a135c45d8dbf1eb237049148f9d196611c4336866f230632d483a4cb3a4523e74a7b918320e93276465883d118a466446491cb025e041c83c8039166a0f6c0c481d103264a3c0574b35926641aa021c04319264c6464084990d9a327425547d3899624e2021c0431cc21f4c6308e528fa73984a2287d3166932361ee922e966b398436684ab093607d48f38e5e8fa719aca228e570d9a230c8cb86850eee398a021c0430fa61b346308cb3191a38c463086cd19662304461889f232e0fe433586850ee62cd4914891d1c82155ca7b8e6c996712bc2dc8e70991b31844619197100a227c20484d70d9a19ac3428773092a4a348328e6d0ec239023e9c7d3191a2d5c2554c91a4c63ffa646d4a509323a948f38e9a8fa739bc461889f0812135c20585f30bd6230445d8c8f07f212543e98e3d22ce323424c849b1d363a941ff80510c56155c7ff84390afa144414c878724c5323626b8e3d2452393c659866f09ae38f49148e4f192232348c18ea5196b16d42ca84c526fe2aba659cc91191a4e0c44047d39cde230c44f840909ae102c2f985eb1192237c8e5880509b22d5c24a8c91191a4a3475285b50ec2393c83287731d4e0f8c3e787d3057a1e3c19895850e8d010e02186cd196a32cc2554cb580863274659d445195f24dc0fa4ca3994608ea253c02d051e129a651c01b0209327646183f90cd6220444f84090d9a465c34287730a92135c48ec4950af9010e49b80428d6f125435b44a785d2041400d823c876f038c3ea40439d3631641db8c59008623044548499094e2474a68842898b312645ab94ea876f0edc5abc6cf1d4d0ede74d83b7008719b433788c11152230c44f84990416102c204871518b2010c5ab811b08492d5e461889f0816102438a8c91191a082c5ab4c599186227c20584090e2a2304454849919223234105842716af131497a4b1d91de17da1dbce9b163a0edc150891d9186126446088a910ae129c48e8428963b3a6c24c88c1115200e425384288e5f460c75244a79186227c42b820b0816102438a927302350ede05788c30932230445488c92396227c42b8c8f19223234105840b08121c54a228e8907b6511c15d825b054a0a8c08d84290006010414683511c9e2d5c18f8ca280ef01c408c80c500ee0c2c18b872f0e721cec98c8c63195a338465e8c59199a1b349f38499007e4f6ca2d88c3119223044628cb504b609a444f91cb11524664a1c840b281641e408384d70e2a17940878127193e2fec1748cc107d60f6c0668b1d16320edc3f6407780e2031408c8077094e327476e90e121e6231445287e12aca47a47774cab8932230c46088c5113e22a48cc943908164934a0580610e2a091c262935a993b01c40628c05094e38847678cb900ee04643358cab001a005c01c804d00a23bbc24c8c9d243e0aac8a88caf2ac612aa657c8c3118a227c8cc840b020e179475b8eac995730140548c9d12663bba64ec20b2ac612641fc945b010e230c460889f115254f4205924d063e4dd2253c4a7193a01da653d491194323ec4944c9d80e204646308e1f195e32cc366866b254e131c49b8ee298c31b3494c4897807e497a253c0770d9a01c408c84a7194e3874655866b2afa131c49b8ed28e8b00c475b44c78bce17b436683f927ce1264a2d88c31182))) (q (ReplayFast.packedGroup 6 0x13242518106899300e401f84c92ac10bfe17f8270917321040fe87d7042a031c7b342ff9fee460c7b785c1092a382c70382ff020e1fc440584a71f6a06d4a548be109da138400e9368894f04bc0bd80c92a4a03ca17fc039007e1324848427184e222948dc8ea11cf254fcaa542719cf23a84a868ea121c239ac20589370812135c2f28e5d07f20bfc74f82711c76129c40e92291c9509c674f8ea10cd6135c8708e6b1cba0fe424a944500120f6c0c4881d1c96157433e82710afa241c0768773245a0e1a40ec54f175d0bfe75093cf259901de0218ef100e2389c76a8f19018a046417f8077114a229c3f087f90f26041c02f80611d6a049c1328ee5126e20740fa44e589ca3d0a40ec4ef16a901de0218071018a0bfc08c8f1921c23b9445c80770fe220149ee840b0bca11bc6028cd519a23bc48f381f5103a3ad4018855719b6170418e81b9249120769ee8c0519aa334476a85570b823b8c90f881d0b56492435d831d22a21d3432d4ee3832606d48c68ec691733c5c24e922e80ef046402180711c4e3c6420484d7081617948708ee5018a3b5466a8cd127ba01dc75a8ee311710bfe02180711c4e3c64062811907f20bfc7e288a5114e46e43f087f90f263bc476a806104ca3b9402f8127020e3ad478c84ef16aa3dcc0048f1b0bca1ddc96b4fc580860bfc0388e271e3204641fc840b0bda179c7e287f10fde22a48f4922f926e3c3a8f4cf17199e334c78c940b249a445627e88570cd64a1c99b854d8a9a24e27e2c119008601c47138f190812135c20585e521c23b9417f80c507f23b8c7b9cf17180a3b5466a8cd11e32041c02f80611d6a049c12d8b5517f60024172884327423b1a771c039007e24cc78742ff80e203149ee80431de2389c76a8cd519a23c6408c855705fe229444e88a70fc222a43fc8793020e018475a826509de3d0c2e08ee5117225048f386131e1e1c0ca05879d28b91e4e001803901560a849e042ff80e203149ee80431de2389c76a8f190232438420584091dca17b43c98eb509ae17942c08cd519a2479c787803f11721fbc454940b249a2abc9b888cd05fe23d411348b98062018402f825b024e2fec17293a3112f005c75b4793825e01dc3f787f523ce1704454879b1e1e502c27d88171e36064c0da83e31d8e05ec0e84077820e00fc8f38f0e808701c408c804300ed19f624a855d0cf915562aa88b88cfb49d43424043912e010c3c98ee3126e4f1433e8fcd1fa23dcc11f85b31fa93dce3358d371a760fe446188c110ae227c94388a90816152c2a6924d0bda179ca94467da78a19f47b988c3113e438480188c3113e102c4629199118222a401f924d20f201844748247026a445233ec67d278a3dce11f94a50b72416233ed3c507f2230c46088c5113e46642058f730d9219f482c904f29ea00fc7ca810721fe3d427b9d3c51ee53b8e44b879300863f148f38ee31f9a3ef487090f3118a48bc0434ee38b023b8c8c191e89dc71b242dc84af11863b8c44f90e1200547a6805904f1ea217c401f812f24b13f168f388970f26010c7e28fcd0cd61264a228fc923d212ac917c6c91fa947a646191971faa1b24a8d51cd8d92413a7e2c4951f8a1b242dc91a909ae2d0a7e2d1831ea2413c2ab85c1092a04bc83c87f1113e4b24a1c4897926e010c3c98e7709323f1444b94eaa05f141c3814fc59cee12641fc88c3250e152444f91970cd6125420484d70afa1dcc34288978d9239fa3c9c0431cfa3f4c44b90091cfa3ebc24c8793007e126446188c1118a227c45491992872102ca05924d020e01842f993e4912f3f4c44b8faf926e413269ac17f1a630d44a7848978932082c03d8793847e131e2dc905a80f700fc24c88c31182231444f88a9233250e4205924d261e0182021c4c70086225c03d8c610f2624dc7e0479398c234c469a86cd27ce1264a2d88c311922304462826904c2227c46f88a9233250e4205940b249a41e42f685e7098a043c47488f711fa23fc47a88ed11b6207c49085010f261d1c7e385b307ae1f42263c043112e01ec49b86cd098e12aca2281f4898f51140fa94451186465c36684c71fb244443bb8ff2898f230c44f840b0bda50e44629199118222a4366945b2816493483c8737098a23a447b88cf09be038c01f88c3113e102c46283f90cd61f6416284c6912f01ec02188971f5e24dc7f84faf9f8a09946b6945a9e87035c9a4489780f6010c49b8ff1112e021c6b6c6cf1ff9225e10588c31182231444f88a9233250e420587150dd101ee021807b26323d0c3668c611f5e225c6b64faf808601ec98c8f430d9a4c64a2281f509563dce461889f2872135c1fc8c9c9e8737ecac188969dc7230c44f840b287223148cc88c111521264a2d9079281649340968e31916e44f44744cb3a8a2237203dc07b008638c43668c6119664f9c25785b9126e409a752d1cd123932ce49b80431c6201ec461889f2872135c8cb8c610d9a0fe488887731d4a32cc2ab891c9d4b1b3444b4cb38d9a32cc8114e3180f638c40214e418532459a718c4951c625294720841b00a252f46df4e419c6252947718f43114e1fe472084ef1d493d0e7188ee3294a0fe4a1c840b09ae1c547a186cf1d4a1fc43f7884111523acc81881fd042a0b447b9802b020a031c3ea803f230642527b9d28d1ee53a967528557205e) (q (ReplayFast.packedGroup 6 0x46436680b7008a173403b8147053e223c235816d010a303c6048b59064a09fc13b86530c9215146088c0b0e7e1c243a385f1125632c440c91bf27fe2efa0a3c077008617340a98119016e07c40fc83e9035206ac0a980b7265e1014235808504ee051c13886f30dfe32c4671861d0be216cc626427184ee11ac44294cf03871ce42a2414799b2335c8df411980ee010c05b81530b9a046414f81c3028e442c277833d0af20bcc08041c39dce3c0475c82d702db11ac0428bed04fe0bc208cc5cd02a6337467080b703f20fa49964077808601c605b804502a623e2021c11900e2010c03b827103863f3c0b69053200a4384451880f0be20e0c82882a71f1e0b4c00483d1025e0b5c0c48e5721b10b4e2ae849521c2228c3cd88a50fc217c433581fd05a60a3486c877306960b442bd951d2a260e842d881931e960f3ca8f42a7a1c2227485888a5108e17c43b08f4b00560a9c0bf938909de4e4a153d0e1114a1f8442385f10cd607f46da93e905a60a3486c825f04ce1c4c1aa82dd054e218c43a4383a0a6401487088a50fc20e0c7c781b517c20054ab380ae8707414c1c1900487a339047a54383a1c2228c40784a723063d2a0b6c1c320a609c40b69051288a002424a8fcf07c23e3c2ae90ff1e9604bc0c483d10aee135c2048383114e00043fc810687a300247e783d109910f86a22800907f24e8424e893720910f461ef905482db511400481c304e24a5c0b68f8e8707102488284a285a7102c87a8686839707ec8fb416d86a2460c7a580c91f9e062409785c1092a364c6cb83f90396041c3f8880b100a1f5ca3483830946059c0b6820304020b4c16c83d109b206542a990c4839700fc8f39048838709c40e181cb1fee2d447fa83e11e6600b46ab8d5307f21254277944521fe3dfc2a7857f0b1e1fc402f8127020203fc177801d01ae250477e458f9fee32bc94343e19fee511400483e11efe19ac2bf858f0fe2017c0308133025609846d88ff70cd6163c4558867288a35546a889371fda07d42148ff90d964a9c15d8227054a4bca2c7d197113e102426b8c030cf915fe01f89371fd90f8600481830a9e00247fb83f9195e51321a6c17f1a61072e13881c311723b8c0e5834d20520f8400483db005613bc9cb8f890afe1fc43fa88050f361a121f0cee320520fe427792291f12153c1f0858f024e017c3f89287093a0f522c7d1670cd613bc6ba8d710056040407f82ed0736006c48e8481179240b436592a70bca24621a6c1cb04e2070c45c94450b1e1fc43f787f511521e6c44f840b0bce17b420484d7100a00241ed802b07f243fc1a686850f9e207420d8b5e903b347c6918fab03ea502c88a84288d0b06640bf8b472711163e13881c31172072ca22800907b600ac1fc84ef21fe0d342bf866b16be12747db86cb0b6e1ddc3428c9d120222ac4a2858f10f91f3e01f8b5e8aff0f6c0cc854f02fe2ebc093810101fe0b440638169104a42c444a8833070e47e41a7c7730afd0d360048fb302fe19ac1a88c8d2139072e13881c311720d3c00488b9092a20dc0e587f10fde1fd48cb8805113e22a43cd840909ae0d3440e8f2b0aba15f43b98b551ee10d361ed812f03121d840ec81d10b6216242c394a928162d7a0e5c8b9001220dc1ed83f916c22074795866b126e3d940fa803f00be018409a812d069a072c45e84d70812229444e88df115221f4a05858d1ee21b2c3bb87ce917b157424a857d0ee63dc4365867d1202241c454887d117a163ea05858d0f9d0d36335800907b60fe41a6889d114622a443e879b2816163c2c181d4869b19ac67e8cf90012102420584d70bda52a47b883f11696323429a834d0fda2ec240ec3f9126e20725d7c19900be07440008835100a4e225b0c00907b604bc0c4810705fe00fc5af84c92952135c204910527692d7e49b8faa906f12541ed8f6d025e06245af87f10fea227c3cd840903b2135c2d894a9106e3eca5afc107007e24dc847434f9dc60daca228d6f1ae640a479f8495069e3e241f081070fe2465c44f840909ae41943b9902d16ab1b2c88843e1807e0f5649b9020869f04bc1a7876102f6136c41082ff233220341f083d5020e53cc5af93909173426c5b088b920552d1e0e880c7249522e65d78f6f09de00ac13283f9168e1fc45aa88b8968f433c5a34baf84ca04bc03287f10fde210444f8bae9caf001c0784baf84ca0fe40fe8215126e424401f87d501ce10225b0cb61175e3dba698d551106a20146984baf89de511487f80091f6a0f6c0cc817f06a234c441290b1112a20cc1bf8e5703a12d86097944500120f6c0c482ff1f6a1324a5484d716c21fc43fa880b0f36128c0e880c721a92d860838b55807e2d1e49b909089930fc45a58537168d0bfe0cc926f0ec1070e0e182ff0992460c79944c996a24a5c2648f7e96a311d47e144c9a88a00243358351030632347fc44a3831203ca0e1c27105fe3b8c25184c91f1206d42b192391e7e04bc2e094a90b52145c28d8b5116c2070c5a444c989460bfc138918316aa229c3fc929709923caa251c27105fe3b8c8c184a3175e3cfa771d0e10be2099445390d70ff24f7a5d7c12f16aa229c3fc810700ca00fc13291e720412d56a92840889475114004817f094619ac1a88c8d1ee113262648106894704bca22800902fe0f6c0ad85c1092a) (ReplayFast.packedGroup 6 0x3647788f19265e389c7718ee5104e22b443f42f1835a3c5c0d28ec70a9e209c05282a1001a0fe433589371e1e0bc424e8e2710be009c0fe8ee4904f00340078881014e209c3ae4881801a069476380ab104f13f478b881d816e389c49b89071e1d13f60d680ae86af096c76241f7a2b207ca06cc93700ee010c78c8ef1094e389c06c93fb19aa334460292ed1e1e0bc400b81f705423c6c365957d12921794772827b06ad07de03b8f0f01b2010c78c8ef1094e389c178801703ee3c5c24e83f9015a069476384fd1dca17c492144fd80ee010c06c80ad034a3b1c7878f19094e389c178801703ee3c5c24e93fb19aa334460292ed04f63c641fc866b29ea227420585e506af08ec1aa823883ef010c9fd807719aa334460292ed20ce3bc478c81ad0b9253640fb90eb05420fa440e8f1b053a1b2c11a89491dc90bc69fd8cd519a23014976831f199e334c1fc8fdb015202ac78b8193034a0a8424e866b1d8e153ca7a928710be22fc44e88ab000e080c10088270816502c0b785ed09fa0bc206cc07700863c6477884a71c4e3b8c77289371e1e0d5c06c8cd519a206b445e887f99aa33443c7c2ab055217240d692b90aae14342d5831d22a21ad435d874d0cc10d5e03b80431e323bc42538e271dc63b9478788f901b33c5c06c801501420d5c3aecbe11d8d0d5e24e803f199e334c1fc854f0cd653d4440887f0fde2274455806100be102ca05924d04d20984474810f0bda179c27e88f711fe23b440f8f1b06ae1dd43c7875c81b301dc0218f191de2129c7138ee31dca335466889071d8e069405782a90556419c0d285cd07a2006c06c81f3063a45441f483352425241e24e803f1dc63b946678cd307f2153c48382a10cd64a1ca7a887f10be1fc4455889d0fc2080c100806100be502c205828b04d2043c27e85ed06b1241e66a8cd107f202bc0d581a903c2076c8a8816d0e9a0d2417282e11d6a00240c1944c91f3010c0d6807719aa334445688bd815e0b9e027804d002e17240d689412572155c28385ab24921e7418e91510e06184c17348ad80ee3bc478c866b115a179460392a6915b010c03b8cd519a2148e15585c9035a4ae42ab850d0a4616ac8a882218d6a1aec32d4077808601dc1108443087a22b49058023117324dc73b48ad888610f445686cd0166482c0068023005a02ac1508949126e39a2456c43b106619f60118b208443010c03b82210cf9228e0c9891e910716cc82d457f801a02cc14cc1a50151088605982990afe482c006802d00563f6c05480ab0326069415088830442126c3648da50b1e34446b18cef0a9e4b72110c221200d220e441849b07f219ac24a85cd254e243c2f884d71f0a50e4a7b889c9107401c2f8957c8aff0a64059920b001a00b47ed86cd07f217342bf849b0956230c44f943909ae4fd42a492868aff31842bf8937204515fe01f86cd0932021c46188c1118a227c45491992872128c2054299816630149fd920b001a00b47ed80ab05420a646d08d9f0afd0a660598c0527f6220c36386cf1c2e0a644519067007e4c646fd48a3816630149fd80570532049c0aa906724b20a0439e87390bca196a14cc0b3180a4fec14c8e1b25d9220e03d8dbf093612ac46188c91182227c8e588a92872102c15c8715126e3aca431c2e5020101eea2d807b010d20de943906c8cfb010c03b867d01664fec60292ad18e631c42bf4833926e3a6a412c73f0e7616b240ecc0527f60b2419a92ec8cfb19f49568c61241600b40598c0527f631b4637857e8f9f08940804685830603240f881f903260f3c0b4882510422254406838701ea1dcc26b85788cfb4ab46498c8f0b1f02cc9fd8c050aff419c97682998166482ca1d85cd005a07e41f48298894f11ac5904077808601dc221843d087610149c5843b221a333466582d3816e054c264407780ee010c1698ef50afe558c253457f8932126c77794c71de5129e25389371ddd129e2bf8ef30b9a3bd465d8cb707f212aca2d8ba311862304462825b094e53d444f91991dba3b04a1c840b20f206948ec8be109ae1794093857903e6003c00d9159047515fe95c84fb0a163bbc4b9940a899351b499642d380ee010c710932f1de6126c1698ef4894f55c477a42d3a65e3bcc05b8045197232f41fc932d29ca04647608edd0cd6153c44190e0828f00fc251407780ee010c2e68147094e0134027805105a6126424d81f51e22333466581ad0aae492426444a389460182253c2d3093612642e684a7035a4ae42ab91fd015e142c2869249055207d466584c9a0ce0c741f481f2894f24dc78842d38d9a12ac461889f05a650e2251d40b085241e40878e30828f051c78e84a300a23c4c5f3849b0956516c03dc26500f5128e5f381471e3a126c2e684ab1186231444f91992872135c2518ee704ca433c0328f13024e114c21a85470c8218e45f144a38416051c78e849b095601ec49b8f12828f4ae427d850b1e261264a0588ad118a2f9c255407780ee38ac0a38c611c3d0f8692784aa87a306945f04383847646cc1aac2e10539051e0218077028e38aa178c4ff06b1051e0a38e2909361b3425588c3113e1024169c4d7232e0a9e2e68c910af105b6a9891d4828f082c0d692b909f6142c71284990d9a53ac46188c9118222a421380392a7202ba08cc02702a2538a03bc04302a6)))) (q (q (ReplayFast.packedGroup 6 0x23440184a12a8e39a2250c04300da110c21d843d00f60a14046927d11861284a8095030959128621d843d050a110c63f884909421adc27e44a198fe10ec3c74285816e054c042825b016e0114046880323964e7c15c407b926e0a14021807b011a49f44618803237201b421e84430bc239a42f88f9b094212b22f0c28500da010c03d8089018a110c21e808d24fa230ca7e94551d32200c8e591b9094212b423881f50d061794aab82bb057a0a8412d80ab001a005c8d985c104760e5458944a1887a110c0e34285926e010c03d808d100601b421e84a1050a551c7e0428589420a14021807b011a49f4461880300da10f4a2a9547204512861428043011a49f4461806d087a12847f7849b095a16cc7f944a1811a49f446188010f36200c8e5843d011251540228b69024e128484b4285808601ec04688032a8e010c04688010f36200c8e5806d087a10ec1424555829a13bc2a344a3880e1a0a1a9c0cb01921552142c04501120a147e090270b720f8c15d82bd0542096c057955d03260d4c79e4285808a2da409382850942353c6a582e289430f8cab791eb057501ee036843d0886010c419808d1006200493e91cb0f36230c49b8ff100f6128425183e32131128e7f8804501120aec15e82a104b6487caae81931ed20d4e0c381d485c70114aad407b895a16e484c406d808601b403d82e309460d4c021806d00f60b8c2f084a38946126424d867d2099128e73e8faf007e0234a1091a70ff61ffc454919921e6102c44184a28cfb531c82b42e380f601b40218089018a19f41718353926e1b24827808d09323bec73f42e3980a3ebc6cf8da11fa60d4c0c5817d030e40ec7c98f4f108613bc0a782e28cfb24dc046927d1186507c2578fcd0b72413a03dc04300f61b342f0c08d24fa230c2579421095647fc26b834e838f490472d407b808601b40e388a5126e01ec36785e116ae01ee33e807b204a099404690e70ffe53fc15091990936018484a803909f9229649b81c7008601b445286cf1d4e082c04694210ff61ffc454919921e6234420548a58cfa01ec6fb8dfb011a53fc401849b239642540d685c9114a13f415082a905560aec1e7906703e522966fb8dfb0d6f0034173467d80ee3a6a0e3c04300da071c49b867d0d9e1adc2f0c08d28421fec3ff88a9233243cc20587151ca64c0c2f046b796ae19f604688030ffe49f48e591991186507c2578e9b1fe2409473681cf1759131e19a831c838f01b40218089018a24dc0e386cf04160234a1087fb0ffe49f4454919921e6230c20587150d6e316474d41c7980a071c24c807b253a507c6478c931cc2062c0be818711863a247278e3d113e00c466d884284e31734138406d808601b405b808900e2310a036c937008601b4263804501121ff433e90031f9a36446c7808d24fa11ac5b488c311025294aac904a8cfb126403b86c90d8e1ff499091a70bca402c33e85b51fa922762f293208cfb011413e8b6920be055c0a290591b4a4e8a263cfd3209a0d4c0be81871f264d4c7a7435389323f4c045927d1186131c254406d808601b43fe86cd011a49f4461941f095612bc24d808906a63f042dc902686a711ac022888116d20d4c2dc8d4f1fde352caac4353a12e0a160228b6908d622046fe8dff2ab101b6021806d038f3fc442e90990d9e03662dc84ae80db03640218045011201b4235888105362bc2036c499008601b404691a724fa2e8444e406d808611ac24c804501120a1414d808d234e1ffc93e90f31186102ca0f85e50d8e1b3c0e3814d028a2fa4036905f0cba19f4316952f1f75071e5ac8fbb1ffa06d40e38bbe850b010c022808916d209f404687ff24fa43cc461840b283e179436386cf06a503660218045050a301405480ab079203647f88df71bf602349d3927d1186529484a93dd08d6221404240d9808a022424c807708d6223c06c808b24fa230c25485b111020a6c5794881804e42e22bfc74d0a890a16021808908d60a140138025053603645c14285808611ac044857f1fe237dc6fd817d011a45fc3ff927d101a230ca5290951102049c0a6814517d25564142829b204a0324078821317a122066fb88808aff010c03b86cf0afe023493e889d91863ff4a5290a08aff010c03b86cf0d8e0114044857f053619f42e0888102ae05340a28be901b245fc2f2865d0cc6417c3168527063a06e440b48818b82155c022808310be527492491fd1109217e13f81b9036e09c233ec9f123b515fe022804301122da413e814d01b245fc2f28353a0be385caac40d982fa060479a407790ba507a021c04301b210ec2bf867d00ee0d4c49b86aa8ebb392c21f8b5e86a7010c2bf80b3113a003405582a1110201dc06c843b0cfa1d742e6885f0be219ac1a993430ee622942bc84d727a52276021920b0afd0b8e17181009103010c2bf887f805a482a3aec9370b2117ae0138b208aff01dc66a8cd101b210ec02182d31d0512ce2bf84b288eb17ac1ac42f18b8a155c92440d985e2036403b804308ea36546cc858e88eb010c06c802d0eba01dc23a885f9aea35c42c748279e963b8c79f481d835a380c70091be8ebb01dc02180d91c16381c2c746858192060c16b81690d0a20840938c9885e3010c90580d980ee010c78c8ef101b2209c178800d001e02a440e875c904f01dc78b80770086) (q (ReplayFast.packedGroup 6 0xf5455d4271802e003411d82c92366013404480c5180a3974138921f06aa14366448bff063a06e4a7c44c9815202ac150866b21764f041458003040209c41eac8a9020e018402f8d551fda09a409583591efe06d47fa849d249a21f42a688e884e30a8472e80e38d6e3a8a03dc0e700da010c2c88ea121224c0c815803f07f20234a1087fb0ffe135c454919921e6432c02f840b2622096c13081270bca1c5424e81f5023610ac262810f0a02236447785f70bb21f54071807a81cf24dc073806d07aa02dc0a9846b010a09fc13b804511020fe49fd9221015606a40d2881d054211d42f882711bda348424e883f129109c613f815304e10f560738153016e01b47038e0b08d61322073c93701cd0b4e0be94270419039e169806d008601140738d571aa60f54aa980af011a200c0a68f3308d6355c6a98089032620cc7fa91131efe5504286483388d6355c6a982e30a1b551c7e143d580860234169806d01ce01145b48fc30be24d0c40142d38086039c0368089011a200c3fd82d307aa20cc0a690b12396011405782a10d6e1434424814d0b02223a286c6b70b0242c4447850c9067010c03688828a1b1adc41943d585a6010c073806d0a1a0234400879b0326049c0eb814d0b021fec858880307aa22b40c9812703ae2122456c14d0112223a1eac581011a1fec8588089111e0f520ebc5b707c6075a447c27d08d6383c70695352a15217e19987468a1b01145b482d30086039c04687ff21e6200c423806d07aa102c206885f0a1a223c0be8f2b1f12557412d91f08a1b01145b481b303624d0c28648a58592040a447c08d10021e6c0c9866910064d0c0228b692059217e046804516d20f540c988010f36200c0c3866910910f56235808d0ff601141fc85f11ae20f546ba849d10be3cfcaae891104ee2ffcaa28f8890bf064c04688010f36061c33488328cfb1274aa242d38086039c03682d3110605140ab808d1006472c02280af01520a8415582a900ea1adc447867d10bd223e7018e01274d19f6022867c910701140468803239602bc15086b7008a2da442fc83310bd21ce9f48f3e90bf02344018849a68640b2419c5f120591ade365921685a7010c073808d10021e6c401806d01120b4c0a686b7030e05f47b681b51e551ade093819303a20f8c84e846b1c1e38341719547205919f67078e0d2745143623a955d1e7d0b4e0228b690086039c046880300da0b4c286804516d2200c0db81b90cfa551c23a467d808a2da4401955d2a8e3cfa169c04516d2010c073808d100601b4169850daa8e40a2169c187008a2da40c9808d10021e6c3ff90f31006211c0db81b905a6096c23a85f127a6086c07681d303a216c41f18e0d10bd11d66b88d7511090b4e0dc81b5036e061c0228b69032611ac04687ff21e620343fd90b11006021404180a500220964aa38d711ade35d46b98f89063a463406485530aa20c7c3a681670b82151c26b840d01ea0d442f685e7170e0b6a12ec29d05c20c72073c04300da3fdc7058e07008a0224073858108d602343fd880121621e6c23a804300da3fdc12e902b011a1fec85888030fc2211c02280890a1a487c15081fd050e0d2c1698db504b655740418f6f001e1d847da866d8aba05e2169cff7011a20043cd88032396179435b86c705a6096ca9642d38b02382c7038ff701060b4c32e8663001e0664313874b1f6a2f240bc450d9fee02343fd90b11c16381c022850d0552029444780851ede09fc3b08bff1f69143602280ab03263fdc04688010f361fec8588803108e16047058e07008a0b4c12d827704fe01bc5ff8fb50a9e47bc1068f6f018e001c277938f020511d60a68f6f0ec23ed4a9782a904ee487c0c982d39fee55747b7909f030e2e84439425d9c16381c7fb804516d255040a68fb5271a3dba106c17d2711039e021806d1fee42447058e070112426c235808d10021e6ca9580e7024e05347b7818703a2064caaa40e780da3fdca95867d008602247058e0705c640ac04688010f361ffc879880d10061f8442391cb0ff63824702804505a6487c15082ab055207f496a82870cde19b415d82b50d8e096c131825d2aba020c7b780e7081a1794331874d063a1434a0d40e7830e0fe420384d909b6086437580ed01ce0744106804128a10b4e04687ff21e61fec85888030fc2382c7038e091c0a01141fc8193036e06d40dc88851f6a5574042808302fa3dbc052801105a6032412c84730aa2059c18e85c1063e1d342a384d725aa0a8c808840d008217cc23a467d808601b47fb80891c16381c171942109ae20cc15582a9274e0a6c33e8bbf16b206fc5c14833808601b47fb8089011a508426b88010f36487c0c981b50cfa3ed4093817d2a56074235bc08d1006472ca9582ba8cfb382c7038045036e06e44428085010602940088259063a17047d642d3832606d48c28fb480f731747b7406d80da110c21e807b05a622e2250c5cd03e10b4e49b807b00da10f421d8d911b1e0b4c036843d00f63ebc8e6804300da10f403d8fcd011a49f446184a128aa412a250c04300da10f403d8d8f1b223ebc21d808905c6400c2f8808d06c7200c8dc90c080f701b421e844300f61b3441984a100da10ec1b145e18e461872250c07b0d9a1b3c0368285887a426203dc06d01ca010c036843b087a01ec14284431d36) (ReplayFast.packedGroup 6 0x153ca7a8bf10faa16241418b90894700e400b800d008602343ff919901124c84a1080610bca135c12d84c8868702343fd83f91d2e08be3358c851912003400a83d105ce07de72583d51d3d06de021807b011a1ffc8cc88032396038c073806d03ee096c0db90cd1eca08bc15093b3057106de12d808d1006472c71d81b70542543415c41f7808601ec0468803239646e4071806d068607dc21f8df11bda3d9411782a105560aa483390930d960ae415d911100b61eac3e185cd16ce1ad45b24271880e4ecc860422f89fa02bc0c981a5076d07de03d8043011a200c8dc80e300da508426b81f71ee21b2c15342018b9a15e20fbc4a30542010c03d942109ae4c842f385ed0bca02343ff83432332200c3f080e300da02241fc84d903ee37ac6f7866b27820a2c2e6800303f6080402f8271026604ac007835907a23eaa0fbc4d7011a1ffc8cc87fb011200fc02f8355024e03ac0fd822f0b9a143411b81f70af1148e2e688250a461e3a286c29d0af20e640f9422f811202942648ac1045e2ada264c5cd04e1128e021942109ae02341a187fb1152038c036945709fa02ac05781db2a62128c67f8f6519f63db48ea849d0e9a502c27d8540894702ac07180af03b607840d2819309fa515c021942109ae4c842f2808d0ffe46643fd806d01120fe41db803f2196017c1aa80ed01d607ec25184c9045e09c2264cb7b055a2e02251cb8f055a1fca1dbcfab2226423a1aac3b700bd0d0e021807b011a1ffc87988030fc2472c8dc87fb0416038c073806d07f2321c6418c89190a3a5c71d8343087606dc150866b05164f04100820306aa10342f68ea30d960ae46ef911104da1d543c7884b1d3e244c24e854b10f90d56203854c8687010c04688032372039c036942109ae17342bc8ea30ee62d52138c23904760a741cd8578836f13f4057931b1d3e064c8898e4a81c7010c03d80e700da02240628c0501c606dc06f827105020c7c3a6833d066e02344018089018a552c14d8af915de2bac3868747124644dca2982dd26060f6c7f64271836e010c036807b01c602343ff90f32332200c4238271002a003401c825d068610fc81085f104ca4f4c02e84d724190d0e01c800d002a010c04687ff21e646649e84271808601b4073807b01c6023440191cb01120314055954b05360a8456c82651f861adc81641b781c6010c03d806d01ce02343ff90f310061f8404480c5180a09c405581b72a960a6c150828110e60d0c19b8aad15d604bc07693d31f8509c6071804300f601b404687ff233200e412e8271087e3fb47b28b23204109c63fe805f1f8604bc79f425d808601b4073808d2a96200a0dbc043011a1ffc8cc88030fc2022406280ab2a960a6c1508ad910e609947e19021025e2dda071c04300f601b4073808d10021e6c40187e10ff602240628c0507f2097407181b704f60d5421f8fed1be237b4138804d22a20aac25142719bda37c413d8c05015202ac5ff82a107921d749e09151000e0494169908e836f038c12e806d01ce01ec021808d0ffe43cc40191cb0112031460281b7087e3fb46f88ded04e2005400b804d0e8a179420684d707020c74155806d04ba06dc21f8df101ce010c04480c5180a37b403d808d1006472c400879b01c63fb4138804d002a1ffc87980170e8a179420684d707020c74251d21f03262ffc0dc875d211e05f43349092870300c41c042718b2202aa0dbc0e300da039c03d8043011a200c3f091b9011209c42f2854c81c7097403680e700f6010c04688010f361ffc40691990ff642c440187e12372022406280e304b606dc21f8fed1eca04bc0c3805d0072128a0dbc27b018a301472e8c89190a06dc90f80a9055601348a841b7990a32242868bff036e53e2071c25d00da039c03d8043011a20043cd880323960224071843f1fda3d9409781870992164615086b7212513267f6921f032607441f19092894704bc05480ab03260a8433593c103a2000c003805d01e60acc25140e3811a20043cd87ff101a200c8e591b90112031472e8e3b030e038c006801709921536a8690c0899339742f2840704763a8c16886b701ea0a84064921f1c96064c0da86691d3d038e0468803239602ac15080e284bb01b4073807b008602343ff91990ff6200c3f08089018a0fe499085e504ba09c412d83550f2601821aac27b011203146028e5d1912321474b8355009a4544155921f17fe06e4725867d1d3d0f5624e94f486ab32146448c05015202ac5ff82a107924f04725831d000e0b4c0928e9e84e300c40628897006202ac75b82a12ae90976021807b00da039c99085ed0bca02343ff91991006472c04480c504ba3ccc71d8f65007e432c02f825b025a3dc436586b707c60a84055800d002e4c9c11d827116220e541f84271854202ac00b825b0bca003411d80891e663dc41f1826919fa33e414e82a5072a1fb458b86511631097603d804300da039c99085e70bda508404687ff23321fec40187e12396022406283f909b2132404687ff23321fec8588089018a301401c804d04ba096c13d80612a123974644850d270a454212ec04d0072005c00685e5011a1ffc8cc87fb2162200c8e58089018a30148d9823b059209c4083805f1aae03ac1aa921f055609721aac039011a1ffc8cc806104c2041c6a887fb0112031414e866b071e))) (q (ReplayFast.packedGroup 6 0x36225c1cd81061a0c0c1f58d3905960b246d283df186a30f41b98baa96f3182c9954b6781aa0d7c0bb4681891a13ac8398681163d2d96395870296b3114c969852116b10d76284835c96c3182ca154b5f89f613525abc557092613bc27290730f0648fa5aac5e525b12d4601f80871b72041a5a5d11d1d252d1e21d94a09647117c70a435d81b60d72590c1b5015d2c6621d846c9623230c462927d113e4664045943901d641e2368cbc90da12be630a93ea95e700fc21e88c31182231444f88a92332102c83b80610bca187c12d865a8d0317943404ac1a7fa1c0a556d07326921e024b9c5e527d5252622f94ac928b07f49f4940d05420d2ca82491d888236da48cc5b91d29243e21f8db6920f0d447d148f9892a37e42ae910891a30ff401491da917f064c88948bd8b7212b222ec02908ba3f8245cd2e91d8522be5dc8b7904262e72456c9eb042627da078c18905ae03c2452cd031a020c7244bc77d0f061a449c0488f8a82156428948838e7e1502440c78909264194294827090e7124c2ab878923f5212606494ba84e31e2413847818f02376a419c833030e05f4794483f84264522419cf7d03023cc2413c3f516f9207627480d701fd1f966238e45030238d23c9c78900f51e3e239828c80db01b47ce818b1f011d765cf8f3503163d621aec4e109a9069e0d3835d2a391d16277913e8de31f945e846e189324fe2237c35108dd1b0e24285b90b663f72237c46f08e24a6a355c5b3234d1a8623285c724a1136624484d88cfb12042be462d8c524caa2fbc5c3242917b63c484930d4d179e3c486a08bb3092c113913d292d16461e086c08097012caae4589aa2200222a6c2cf1149148e0bb839320c9143639e87390cc113662329448898711942e384c2898f0b24263404d825e019402694f289930d2c0fe940c89471b24731404f809e54c20b3c18506a250340038166870f1ddc1ef838681b31b2406c43b7876e424c21f8ea2876f10f42218e9c870722a4a0543579bda10fc6424349893653fa1a1c5c50af10b9e3bb818d23bd0b8e229933a85c3502425542a786a2061445791868513227c9d8428389da458a138c55d0af5097602280b9110108be0c0808a83ff005493241fb84ca3e7c04641f589aa498a08cc045016e0464996410b8ac6541a036c18502fa3f7a026c25b05a208da021c937021601b402690530086023440187e103ea40143fe86ab008a02dc0d541f580860234036804d20a641240858d991b2a01c43558e791df607d424e800d05ce41420fac04300da0134829810b209201c435593210bca39e40468d951df6127482881ad0a4613f20d5d567015504ae0a68b68821701b40268fcf1b3236548298043011a200c3ff87e1233204ac08582a10cd64fa41449005000607ec0fa86ab1cf24c140d58f4a83eb554c5b4412b808602343ff919900da01347e790530112005c01c80450d5639e499087fd00c24c142f2900504b61d147a5410b8086022490f819300da0134829808d0ffe43cc3fd90b11006211c7e78d991b2a364c6cb80ab018a11ac0858f4b029a55744888b6904b609dc8028bff0be24f4c7c783e5043605f400381ff0e324e0c0b4410b80da0134829866b00da01347e78043030e414c2358089243e064c04688010f361ffc87987fb2162200c8dc8d991b2a101408590510ec23e3caa081b1036640142f893d30d06135c363812b0c5a1afca5a86c282572214235831d274e1d3433186610a86189c28986f10c39042e2358fcf1b32365417190050be21a1c34190550f821efc0ea40e389de0402026c937009901ee2e684ef0af1013602680e3008601ec036825d0216023440188470ff60fe4a00843f27b6508426b866b025605b60a485cd0af207cca128100825706b481481a5093a53d47c4410b80f6038c026804300da097404687ff2332200c42391b9280210fc8669421104e135c08582af054d042e04687ff2332200c3f0843f27b600fc86693212842017c6b78d7304d209842f685e709b204ac335828b06960d647c480e78aba38ba026c0e3009a00c4073801503ed039e03d8043011a1ffc073919910061f84071804d029206f4036810b1be237b40b682a12782000c0fd81ab087600c40a485cd09de1e3c0dbc1f7220e14fa0d5c03101124c841ab806082db052405580af03c206ac0d4915102da0b943a683488217010c04687ff23321fec454803101be02241fc843f007e4334990942100be096c13485e509ae2fec75b82e903f607d43ea842902161b82073c04300f602343fd804d01c6039c03683f91d2e08bc0db41f7829245f20dbc0e700da010c04688030fc21fec1fc866b036e10ec13882a105160d2c6428c892a261e3c0fb427189fa02bc74f81a507aa392a0dbc06d0cd6321464480310292010c04483f9264250842f284d7214a392c1ea8e9f024a13f415082ab2782454476b404d81c6010c03d80e700da022404687ff233206dc00680170072013c1a1804d1eca10fc865932100be096c2f28127236608ec67d8cff053a0b841ca91bf28c5013603d8043011a1ffc879804f009a005c00688032372038c036808905060aac251843f1be237b418e915104e210342f28382850701ec02180e301ce01b4251843f0cd637b46f88039001a005404687fb07f217341e882e70eba423c1db81810192) (q (ReplayFast.packedGroup 6 0x110ca1c840b09ae179436980e1052208dc35c8aeb04b633a4076806481c331a418783031a660a0498182e31a9501660498ca901b2127c187830306220b24247936d19d202343fd860d2596117c0628c6902b21864699828104ca2b845738adb12a22aac10880e100b21f52482cd3f01b224141ee8d5c920b024c69f830d06060fac24f82c9120a2b7c0628025004e33a469982d7052e2faa56fcd3f01b20c3418183eb16362bbc34b8adf162d241616682cf16ea00840498ca91a7e24141658bb1030a33a4a898d08920b24140288d4a920b024c6548d3f011e1ffc8cc8039061a0c0c1f5849f059a0b2402280c518d22c6c577844100c21a6c482829696eb024c69f830d06060fac24f82cd05960b241ff83fd13de257450b8a2b1a96350c0628375087a293451e869b00f2454a5b8c46b12bd2d4ea758adf8d9e3572049d1dd223a127c56f8b53052a024c0218c78812744746018adf16a60a5424f80930086359a049d11d1806036456f8b53052a024c181830f05020c441328c0b1a862dc4878815896e30b241678aab025e33cc5a0c02b01f92b7e06c911d1806024c5a0830d06060fac187828116e234fc6b2826515be2dce1f1800496e3036488e8c0301262d04181830f05020b2c1648b7107b634cc1328adb06da2b725b8c0d9223a300c0498b41061a0c0c1f5830f05020b2c5838adf06a209945c78d0c96830c3418183eb061e0a0437f86f3059231a46368c7507b62bbc5e88b1b162a028e34d861c8127447406c849f061a0c0c1658b530126301c0518c6718d231e4021829507d630f463a40a3893e036488e8c0316a6024c6038c0f06060c3c140830d04ca2d0414a83eb0146344c68483db17b92d0606c849f223a300c5a98093180e303c13282c9059e010c6ee8b410d9a4b7c07e945b0a36372c29892d28147036424f911d18062d4c0498c07181e0994181830f05020c3416682cf07d62dcc5ed8991004201440518b7116ea36bc158945a97b734fc0bd943119e12dce16582c906a22f745b9837917b5303e1868303059634cc6b38d0d00860a541f58c3d1ac9301e16582cf02e253b4050847d23b52d4e6038b53238d2f3e3678c9496fb0f6c4f74b53980e0c3418182cb059200ac60783eb179e2d4c5be8d3e981f0c3418182cb05920fcc1ce4bcf861a0c0c16582c907d62df463a4b5381b2300c186830305960b245a9826517060fac5be8d6496a7300c188830302b20c3c140830d06062d4c5b781c907e62f3a5a0c3110606056418782811a86359c63c8cf304ca04bc5a08b8f02f6345a603c303061e03646018281223a127c1668311059e010c6a18ddd1ace31e436682651396516c6e58051004200ac0ac8cf3025e2d4a601d11d01b2127c16682c9005a511460391db181e0284621823d0c1e459c6014c43861a0c0c1f582cb059e0a4c02181711a8636ac68b8c3d87b61f8a607c0d9061a0c0ca2283eb223a0b2c6078d431b560f6c5838b8f06a2345a607d0f71817127c0214c0781b2511488e849f0032301c149847d061a0c0c1f594ed0086350c68b8dab02fe30261ed899c980f447401682cd059e00841ff8ba301b2127c164823d046a1924307864f14b6010c3668ddc9807036424f805100862e8c6a18dcb1bba31e467986cd16a12fb62208b5097cf1b34a2d4be38882041a58dc2cb05922bfc583837516352f8663f82651ad52f7616582c917b92f4656f821315fd13ce2798e14977f37dc8d88e108cdb0b2c167866c977300bc9aa48a1859a0b244504bb7a0ee01244554bb183022e3c6844baf80660b2416784f302092e8e5c88c790882372a5c8c44322552c4e02487da95fb0b5c1a88afc922b0b5c6d540d99a722e446cd891519da03646388ba31972470493e88c3162652925d1c0d9240231c25d0c2cd059e0ffc96840d9922a33b45c88d9b01b216c469c8ba10876110c6c494a11a7203642d88b911b3624546768ba10882363c0978057093e32e406288a3a382061c400879b1146074a5d0cba11b122e8c65c91c1234652925d1c3fd025e0b34167802f004200e402f87f1100a1d844498d0e9743126c11f88c3100a1d845c78d0e922b2e446cd849b01b216c448a83ff159a31c45d091db005600cc65c8d890886469a5d0c05112292b361ff82cd059e009496849159b1e2454638827189de09c248acb911b3634e424f86fd061a0c0c18882cb00ae544c68781bb033213bc1f98da50f464b7c65c80c502fa245456687b515ad158e2b191ec973f01144684b918b820362589c04511a2362421e8abb926e363a138c025029a153206cc30d06060fcc69c82711576360416582c9172203643b983a081b32ce43c48da51b3e1b2458988c301b212b421d84992716363a589d19722212aee69c827115762e445894abb9a720f7c6d24ab985960b2455d8ab906da2af25cec04316db0a548e342719a722e746cd85b504e22e3c6878b6d02f633b427792de971f1574a764b6d9b3634e418683111a1e06ec5b64b838f120a54a7742719a722e746cd85b51706127c186831119722e3c24982711a1e06ec0be8b6d83322db25cecb831a72127c2ab8b9d171e124c3c4857a973b155c37f86f32306511424a857b29da20e46768d610f12343c6c48da51b3e18740bd85b90be22eda5c1cd3917062e462dc8da4971f03145c3c0432246) (ReplayFast.packedGroup 6 0x516c04382611186230444f88a92872102c83b84db023521ce164860f03de08dc62f8cb5199511be49b8b91000a0234a7f807710061fec24d87e1216237cc0d6866d10e611ba457c26521cd209e16682cf07fe2e9a0e6c827001a009401381cc914b366c2d98da48a4b19c42498ffe839b149400280b7053222940e68c9b02a611ac457843d126e332a457c2c916022ac40748abe839b22bc49b8cf7087a073403b48af800a02dc14c88af126e346c21e80770d9e34b2457c08d10061f8400280b7265e4884055819305424614889847325aa35da452c005265e32e46768d9b1a1e21d688981932441209e253800488df36bc68d818508dd1f9e16682c90c1e4efa37bc1530dd311ac29f4525a55a0012247c495241109560498c0b1bb905c624781708127024c12a85248d232f846c7468187f6110416582c915b62b7403087f10d0233c49dc8d128d030b5c1a88ce68a4b024c1fe82cd059e00840288039173e00146478df71b3e11042928d7b04ca01843f8927d011a33742d0c0b321f9149604983fd059a0b3c01080511bee2e7c647803924a64b6c66e4255891e183495d41718c1a4be2049c0290126323c017802918be00d46368005006631946388303061e0a04164817118ce060430686d3192a1b3c457417185960b3c0d2817082cf0b2c16487890749024e049803319da059c0e6c6cf1a09059e01a803319d60994006945b23a233da049d4b30125038616582c915f9036613290ca819b1b3c6fe40939b3e00d46bd802f19ba023493e88c31006472c132800d01261b3c70b4093800a021c15c8df7054242b42248193034a2efc8898d28800b127c187830d06060c4406c8093000a010c0708d5b1bba0ff45cf80c5191e03348ed8035006635ec14088a502b209940978aaa819b0014070849f008637745cf8c8f1ab603340288df7088236dc5d78d0081c30364002849f00860b3416486cd01c2059c5cf8d67004e073440191b904fa3aa20e6c16701c2001424f8043173e359ca87847d1a860334a0894ed1a2d059e066885d0126036424f80c501c20334366800500860954257941f095642f42d8849b039a059c6f991ff0ee6155c93f41cd88e20ffc02893ed123e0a8404691ff100646e48e586831bbe0aec15c870f0d021a4421c86e90d5e120c2d08d590a4a073c0e68aa88dd30b2c1648b0b160a2cf41b682db11d21a7647d88748d230b2c16486b30d762c2c5828b3f06da1a42340c05123a610d212ac43b271610ec06c80e10d9a059c12a846d1ad5095607080d927ce11b463640e181b21b340668093093e0234401927d2372230c12a80e1018a4fb40b3869d08761ba49f38c6928aa322c2ab86810cca4fda374c2550126036424f80e1018a4fb410580cd011a200c8e586cd1a962f8415e83e31bf91a7612a809301b2127c07080c527da0c0c105830f05020334046927d11861b34002941f17c20a6c56c4167800a127c0218ba3283e372a070c25501b20334046927d11861fec85888030fc246e410586cd000a127c0218093061a0c0c16582c9008a2e7c6a194551bae02bc0c981b51a2e0a6c88881670ee603846d54255819a023440187e12acd0336049800519ba0364366849f00863314654866b019a487c12a93ed0156332c0228c5f21da11042f28b51238a326a12ac0c501422342066c093000a337433580d90d9a127c0218cc519520b2c16482a10d3a0954658829b25aa438c48088652222033415d87730fce32fa12ac09301b2001424f8043198a0ff466e830d06061bdc18882cf2a1e00d462f825527ce0144665469d8cd60b3416488c31192465c42b91cb0d064fa415c85e51962096c01a823a8d2351f416d456380e601ac01042118da62922037c6bb0cc10016002830d06060b2c16483f30f120e8202cd4150119001606c830d06060fac02c8093093e01bc14b800507b61a4410883ff061a0c0c1f5829705960b24a8780c515fe2c1c1b98ab88423036402c83db0126127c1658ccb0316023c93e88c3042203144138b07294a0d446f985631a351a46002809300de0a5c186830307d6084420d80d900b200141ed809300de0a5c105830d06060fac24f82cb059203144ae8b1b15fe2c1c34d86910d2e1a7458a8b170e2e209c1b9835101b21b3c0498ce3011e1fec3ff927d1152466446186e8904f10ec30c8ba28dd3036402c867b294a1ba441346e38dc641da413cc6721a6322a108c0d900b20f6c16682cb0592009ca878a1714560dd4526869b277d001604980d900de0a5c65f8005042236bc02288d11b561ae621e807705c71b3c2424211804e2e82002cc75000a08446d74005812632fc06c808d24fa230c04386cf000908460498cbf18ea023493e88c300de0a5c02c83ff00a2476c01a8dab08865294a648dba80df024c1088cbf093e0364049805904220c3418183eb00de031463a8b7315dd01be16682cf008a23446d5806f004a2b3401082e31b5d01be02c8cf1030e01bc16682cf008a2e8401088d11b5e36ac171c43d08d627c2037c2c90052009c6d58d6508ae11ac6d7843d22fe2bc403786f08423036402c830d06060fac16483db13de209c2ae849321b903861f9839e80b3024c65480591a86023493e88c301b2038422b8d4b09322d4a070c093195201646a1808d0ffe43cc8cc890501b2127c16480c518d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13a1eac3fb07a905b6277816c914302d40214565806a228216fc71905bd0d762b2835c85e306bc178425d88d20972449c00d11252bfe0028d528fdb00dc703456f8e621fb22b4c56f0ad11d76249911686b30b0c1ac42ebaad60baa1f2c5cb107101b603694c50011087630f86d70d7d0356132808d07ca1ffc001945e80db2bfc605906300da4474780406da0d6302c831806d1fbe087474484411b6e0352036c06d20d612646059063043a3a24220803f01161fec3ff88a92332117c958421d9816448c831406d80da3f7c6059063258a3e740c080d5891a4db47ac406d9816418c0de80d50eba01b48f191c30aba087257fc41b00a22cd257ec5b309092bee0c9817281ab1d7406a806c8707110424e854f045e46143fd858707051ae63b085b502f604bc93642e3889e506208fc2e315f6047c77f82e3298a002422b90690d7240e257dd12320c12bd621e807695d7049c5b44ae788c6488a570c04315bf02c487b46c3837a1b0a08fc2e3004636f46dd80b1008a489c0b3811e95b3099403042e39d0e24dc834903915b241d46de8dbb05c64c4c8094add8bfe2de256cd4c50cf62b64021906095b32b6488e8efe95b35314004943315b12b6e33c939495b30234a62867b0086418493e88c31d0e2b6400442e3a98a002413282e328b52b66043892720d105c68e8800d02e12b361328be6957f12642208b9895730a4c3514ab188ca4342555c3e309091146228918895531144a24499388a2528a4a8c0b51689245622c94a08823121c2e5855d09d615d422c84110e460ff489393fd2295241621f942091fb02eca7248a59f623dac889909690e72bdc57d867f15e9215619e933083f30fa40fc48498ace2d9a3f3c187228647023abc715118222ec46188050a9e16543b094f503321d5a073c99301cd1b8e70a8255a5020952348c045015d1a060869451174911c616e818f105621da237c2db256a09b216fc32501da0b7a1e4c7350baa4c7208bc115022e02a214cc6730bc509561fe848d1ffd059e05583c90151011e0138239066e09e40239572823b134c08e80dc828f00146e840e390aa41da070c3bb0ee103360288434812705240714037812609540668037087600140708cc502ce051c022932f05323a2c6eb8d1710ea33ca0b3c005016e051a070c00501c202f40a3c9371745038624b90f7289643bc6b38dab19e603845c78d16806f033412a8093000a00dc66284971b12051c98f8c78828f015c1878303059207bc6b3828104ca02cc56d84db016633cca258914806f024c12a80cd02ce359c0a3808d0ffe466406f808908de31e401b88271b96432c1328d8888df0014022932f016e0a646eb88751a2d103601387e682cf19c40a3808d0ff642c42498b8f1a2e059c6d58351054e2fc442482a10a92064c1a4d293015d051e67981470062001411ac2cf03ed051e6b38cf31b12001416482cf028e073601290da828f0b2463c81fb024e038a066c255039a051c06682350d9e0d240f78ce28693051c11a86cf039a325412a81cd028e1b1c06682350d9e082c1a4846f1bf90d2622182cda84202343ff90f308161c548cc87fb115208de37190cc846b09540e68147019a0d2411a8cb90596001416682c90c1e08dc11d88fd05220034676808d1b021fec85880e71a1e0a9c1a882a124aa21221a4cc71069207bc65c434984b6110c8cd8039007e24cc6c740cd881a033434086cf000a05241a48ce3000a052422182c908e11a06221800502920d241648cb908e311c4a1040cd819a1b1c237c6fd061a19c431591e728dd03362068303061e0a0423780cd1b1d11be01f849910e6110c002846f00c21fc48cc927d118a02349fc86910d9e338c2598b8301661a02348c005197251cc452446f90e619c4221800504ca1a4467684d709261734204846f114e2e0c61f808d197121ce6b086cf1af91a46338800504ca33b424985cd08de1e242bc446f9b4a1bf4186830305920fb46c082d708de287461a8fff0f6a1e8c61d446f859216cc3e58d9b142e3ffa206cbcf18e10d2616482cf1681051e0e6825501260014164814706921794237890518be02340a487ff21e61034238c4d7020111be23783490bca110c482840b08e2462c658446f8c1e0d2616682c90d2200c447e823d04b60a4c1a48c7118be023440191cb05720a848b88b9100ee31fa1a4c0050886516c4138ccb1b1e0d248cd846f1be600e415084fc8d231a446368443120a32c403b83491ad6479c6bb4691920a11c45d1844318e2317c046880323964c9400282bb0f2631d41ee8c9488e321cca7f8077011a11c424d88030fc24b541509171000a37cc3488c7f09fa00e48cd4873926e21ca482c00505920b3c015916091fb0b3416480310475136e24b94ae846b0b34164802d052608d20b3c29102cd11be15c886710d2472c42b91991192018425580032165051e49b81cd04aa11bc26d88731706073412a846f09b621cc181830f05022e4416481471ad633dc3488daf0da60b5c5ef414784aa073400282c9028e31946368c750da60b5c0598b04828f1264a7588c3113e10242058715118a466446088a907f200140de803f28b641dca059079065e051c474824709fe23f408d8819041e0d5409b487398be32e466594b91961136e0e68b9104aa11bc10588730526317c65c8c9b1996) (q (ReplayFast.packedGroup 6 0x13ec24292b90b66047a04bce731f92002421f809716263baa04bc4f31e8e002424c843f07f6360c6bf84e5272e047c7c585b5258e52944618757012d13ce004803f121e04bc7758abf0d861396004843f007e460c7a384e50812135c2478fc9025e539c55f44e5887e00fc45387f9020e51cc7e444dfa2be4b9a02ac48926c1014e02a805320ce15fa03fc045180a01fc0408167022e48ea19bc225066d0936126802089b7125c2ab9360897b1b2402644a788f64dea228d00d06a23e1a21cc3511ef50e1637686f90c390c4e08a82ef8b3a06ea10ec3ff090507fe18983050501033e0f78fc6809b07fc0679059009a460c7a841ff843a07fc82380cf20b201347a88da51b522d5c02142e38efa1a2c3c19380843b0b8c82780cf20b201347a892391f2a121c2e18ef709de48247ea821d28210b8e06782e320b10b962779208843b01347a880cf20b2049427287ff21e646643fd88a91dee07fc8238da51b521a842328dc720b639fc01f843f00c2017c3fe840b0812096c093900b0bca135c5fd853f05ca0bbc27d93ab24c6087421541ff809a3d44067905909ee155c24693a8819f0e140268f51019e413c0ff8fd51b4a36a41ff845309de024c0a485cd0a7e151c49887210a1218b21c2c04d1ea2033c82792bf208e010c0ff8fd5019e413c24385cf08a10a9e8af944e83ff033c82781ff132641520ffc0cf209e01347a881ff0876470c823844308ae39fa0ffc0cf209e01347a882a7093616d41c28f95294a230445d859509f623148cc88c3113e49f4067904f009a3d44a088ef70056115c3158e7f03fe10e21c2c49f019e413c0268f510aba4afc9338043208d0a9e95f904683a713bc91440cf809a3d440678ef7233a0a9c461804d1ea2033c77b905503a655fc73f41d3819e3bdc22094a503a50a9e0678ef7054e074e0e98fd4854f0e1423582a6870b0e1482382a70876227c0678ef7093a01347a88e7f007e102c20485e509ae119482a85b5047e2afc021812703de1b4c57984a7092e4b92253c29526de04021c2c45f054f227c0678ef7093a01347a881d31faa0a9c05a80b120aa39fc2da8441007e12a446088c511524664214861f09e6411c20588a100c2179412d86d30cb90a9e0678ef7009a43c47a841d3809a3d4448484db0166010c87e9046819f01347a881d320aa4d1c8238da71b4613bc24385cb27c63e542a78dc91cfe10fc1538fd502fa50440cc82d3230245fc3fd80cf0e2a137c85883d5119a05ac2eb875b12250a9e0e99055009a3d440f8c0bb03e1034e27785cd01a6207428986e883e30524049807b0b9a442c0f88397066a0efc1f641d383a639fc22082a71faa2174a5242a7809a3d4415393c9208d0a9e24f8043009a3d4404991d900f61e4c1688f950ee60e1424241d3809a3d4401281d30b6a129c7ea41d3893a448c823843d234d013602690472246074c1538b49009a411c24684bc854f2d2473f9055054e11049c5904e854f36a46d2804d208e41540e985cd169213ac58f848d0826003c223905916a23bdc9628f9503020a9c73f8b5b0706413c06692d30bba14243088bc90bbd111e275848d0aae41cc9a487230bbd0a9e24c849b209e506482c41d39faa2d4477b8187009a411c24682a720aa47043fd880121621e6c223887520b216d43b08f950aba448c2758e7f082604bc0078afb03a521d6153905516a23bdc7ea804d208e21d473f92af123a413a223c04d208e111c21d8b511dee3f5402690471b6e11248274adb805e2b6c2488b1696a3013488e90469693013422f9046968300fc55f42a7809a411c22382a7009a24548234875809a448c82346858b8612ea223d1231cfd0a9e77b86d71faa013482391270876111c6db904e845f017c14487f0809b01347ea9205009a3f542e688751cfe010c5a09059045e3bdc25980b303de3e54a25900b0a9e12143428193243908be82a88751cfe01347ea8b4120b2126c02184430b9a36946d484ed1f2a06042a7822f16b645fc8c0918524fa0e0c2f284d70326230c82790ad09560a8436394fb0f120a9c24244ed892617342ae83d127c6007406d84ed26f12d06021849320aa110c2e6855725724d8427d904f051200fc24c88ab084d013643a8e7f1b4a36a40de812f009a2d0482a804316923e5435c93af20b12d2622184951b4a36a42ae93af20b2529446188c5113e4664a1c907909ae413ca54857d112e2d625a0c1bd12a2013259fc10f218d21d643a920100992cd659a80eb16b92cd65a480ed172921d643a8f95158302dc0d284a182a6128243ad32f20b24ab443a8ef68d1b144c2a2404d9dee3f540c38b351cfe243c0978ac1209e022c8bf93050ffe17940009199101a430c032821320160134346905905c62cf6a5f849300851a36045927d11860ffc16994a51f2a41542ae84870b964e642bd84830d8e1a343b9866523be416a59acfd51dee2cd482c8ac1030e022c93e88c3294a372482a4b359dee3f540c38da51b52155c56093bb209e372482a8c3322fe1b1c2f2875d00852b065608b1b20aa10f422b904e963710eca514ac19cfe110c21f90551326413a2efc3fd091a4fdc2ba85df15812c5e1fe93d527292b6e23d8ada962b0aac0574337866e0bca585c33b29152c1e112936e960b0fec01f8441269d2c0605892a28d73066435c404f84ea) (ReplayFast.packedGroup 6 0x5061c4951d07ce0e5c0a0820584a2131c2d6835c82830e548d9820504b2093432f40478a160e5c2bc93cb072a009c0238273088d011e285839707120b24128804703ce07741f381412a3a01ae412835c808f142c1cb85792796009c07d839509c214cc298804708fa15742ad80dd00d60baa023c50b072e15e419c80fb0a6214cc27084eb0a3609449e58675072a0e24164857b08ee11ec24385a70ee20fe40bb8175002a006c99183bf0866011c5f490e9008637646ea8dcd1a8e16d430b43f9804e142c1ca80dd0cfa0bae1fc82ea8cfb11dc035c02700d64cd233ac50b072a0e5ca6d85e7092614b42bd462d80ce02ba1aec7390e7e0d746938e130c5a19d433e815d15861eec564467d961e1eec584467595a21eec56a462d958e2c340ae8ad28c5711dc23f86a68bbf07ac1f945dd88ee03422ebc47f01a10d6e1d8835a8b9f0ddca4d45bb8e8649dc2dd45c3933e0082288c9252919142e288850b22b1029e02280a68b2b183c32d4511898252542bc450b82920fc2284d14d09db0cc4122826c89b70024740844120b913561df951c898307ac1f84467892e1a7a22cc0750cbd114e23c85aa86bb0d742298ad70b0a2b3a229c5870b162cca104c6ef0411113e0ee83bf037511260c581851ef5111e1028238882311dc23e857687f31cf432f43e588f619f21c1c5931c310d7659d8b2d0b262b42169c4d50ee21c0a128c73b0782131a126c3bd0e7a095c26341af8662234a068c251049902fe3ac893f0f29025e05f8097206643f404b903305a6047c0688e7300aa3f2477583e51e8e0d74004849b258a3e2c2a78181035e40d41c185c287cb025c81991c307ca116c00443e5812e175c81941af80aa3f2405f891f032606948c28f8a812f025c77580551f9202fc6fc800d01a213044999034812f034473982d3023e01547e480bf06ba002404b849b088640d4021891f0a22064c0d281af1e8d0d7605f8b4485a70b4c06880551f9236146c085c906ba40cc04b90350aae114c029435d80aa3f242e48d851b020d7481a90f90892003402984790ac24e521aec0d11ce60b4c0048441017e117c1ae84eb15f2252414f8af086bb36146c08ada85a701542618fc881a301547e4932f01a108360a993cc81a311ac06841afa2263e2a068c11f017e011402a8fc91d163d1c0688eeb00aa3f249108ac10b9d04762e8800881a301549568fc880ab02fc068903300aa40d40d78097041a3bac011811d1b0a360403f420d80aa40d40689033035e002421e8097023a02fc4af8043008a0b4c8bd81871e8d06be08e8487017e434208ec0d1206610ec08e8467041a39ca08ec0d12066015481a846b012d034602a848d2246047422c80d0823b448c7398055206a02fca5091c31dd63d1c48e943d0011015605f8f030012015481984eb22464abc95f84491c2a39cc08f8f471dd616d409788a280ab142405f8f030012110c02a8eeb023a010a073c679090502fe0738eeb035e40cc01785dd035e40cc0738eeb2942106c0738eeb017e125406880e701623baa0d7c0e71dd602c40738eeb035e02cc7e441af817e025c81a8e730012039c77588a1023b0ffc22183f9092a36146c18d811afe136c08f94a5258e230c44f943909ae113c7c5855d06ba22d42be40bf81ce3bac06080bf1f9239cc48a9033041a10fc0d740e781ce448c08e40e781ce111c819841107ca047a208c0e701763f242239033268e10447a3938d1f15039e73980891b0a360400480c501ce40cc04b80430bbe110c81a85111e8e531c08f84ed1f16060457e8b5a888f39cc24380bb1f92015421f8aa9206904766e4800908ae40d405b850a81cf00242eb91231e8e00246c28d811ce603142ca85c52572039c08e8447091a4abc06840e78b8a155c0d680e6888f13ac2238b1e8b2b047c57e8eeb0c561654220938b2069165608f849b0b2918ae08f849b087616565ad8181258a3e2a288cd851b02165424983ff0aae4ae49a284830a2219d22efc49f0932126c81a8b3d023d175e89180330bae17769aa90348baf127c8e1848d08360342285cfc9093e12646c28d812066010c21e850b1f1605f4169929d22fe100c23f86c729d1142e24f8089018a3f2428592391e8e061c2eb8b5a8a17127c04490330086124c7e480c5023e5294461927d16023baca0891c11f164d4c7a340538a1646c402991648baf4cbca738fc88b9f22fc7c545c388822d6a2cac11f0d5612122bfc4890db245a20d7c9932069014e0d780528a13115c73944f3852608e2272c0bb27e5113e24d85b50eae5292106c05512a23baa02ac20d206a0154106903500120ffc021849305a605f40c38f8b16523d1a169c08b24fa230ca52821d8a4a047a106c057298a025a02ac0551e8e113c24385cb273213bca0c93e3023e03347c5941105a61ffc000919900be049c31c854680ab113c9828187238200e400091810ff6121c2e593992362135c85886c7023e08347c5855d043a15d402a86650ee6479403643e58aae0f92261c1ad164a02eca6c86b50985130604b85d1012e122c26086d7012f025c00484991ce610fc28484a909e63bac00484e515fa047a284ce73012e13cc77584950012126421f803f0836230c46088c5113e22a48cc84092816017c2e684d709f6049c068853e89e721740048499087e12a402488ab2816))) (q (ReplayFast.packedGroup 6 0x86e7bc845d1c7e023493e88c30ffe4664401884704ca10ec2b28f7b219a17c4a658f7d01aa086c26b892f024e0b440768015001a040c7914565887638fc2b2843b1ef21b3404393571ef911762b48f7908ae3df422e8f7f0b4b1b3403b445d8ad21ff47bd8d0b1a1211722b4c43b08ae3df48918f7b087a1596a518f7e8ac7118c2364511a2463dea285c4f50ad113763678f8289ab503c05444d18ae6370a267c3c1201d132e31680c4898f0ba40188ca286770cec39092b326dd11ee2b085a68277043c09d44478e4251d2213c72106760bda091c123285104e608784c501da140c89d8138817f02fc461406980d235841fc8d95000a00dc33d80431b1200d4213920b1971109e0348d6107f2365401b867b008636242138c7108f6363c220803f088d11ee1fc8d95006e19ec0348d610086209c01a8d88888f159412d919a884f0fe46ca80370cf62e1a034c3f91b2a001401b867b00d232e42d0842680d30fe46ca80370cf601a41058089053501a603484471972131c23d867b006e52ac6ca44c780d219ec01b8d950172111c65c806908f731c433d80371b2a122497792e51b12179404687ff21e6102c21f8aba888f01a433d80371b2a02d433d803704863652034c44700d246dc65c40699b3e0fe46ca82330592023440191b908f601a410984bd17dd01a66cf83f91b2a023440191b908f6111c1058069097a4442034c5e504660c3c18187730cfe21cc5ea828100d2234223dc66b097a1a0a223c3f9084f010c6c443f984664e621f3c1e501510f962e281ad24550e0e1ea87fa85d70bac046435d99220e82175d28b21990b3e34b87a51499073616482cf03990b4e4b882bf8f6225b212cd1b91f350946433885725a908ce36386d30dae08cc1288259000a1b4c36b87ed0d8e010c25982bf0b4224dc6e58de51a2e2e8c6eb83fb093219ac2d9854f12150afea39800484b31b1c36986d704660944021911d1ba109463f68043126e094415f825919a10afe15f82591996316c62f83fb093200fc22080e3010e19ac46188c121da465c42b928711524cdc2ea91110ea6109c47b870f099623b212cc08d100646e4129c9732181094663c8cc51ba24aa46e542338da61b5c119802704fa1594ab58647008617ac0a34233a3ba08ca126d291282d08ce36986d70d8e08cc1288b9f0499094614d8005008a02dc4aa91da8467115c3f68029004a0a6c11980431bca33cc33591e505ce1dcca778daa849b010c6e8423399a2332c6588cc50cd617c421e92a6845b16941e681210f461bec2894165a3a2003422592d308f619e42098415099e4af206ec3b5021a44ca05fc85703fa4a1c3eb8165281901ae18b83f2808f3d6c3a34021804202fc12680470a160e541c4839706d60ce42bc93cb01f6056428d81e703ba54740de857909c208b439582c900d6180c381874f15962bb455b815d06b6222c49280dd166e2ce457283310e0e1d1a06ec3b1033e2b8c5978b3106621eec3a4402182a60082053c5b50fcd019e7b08f0b030e3fa2010c0a700ce0ce4285825105d202fc0238389072e0fcc18b83c1004215e426884d501b9029e19c80a6844711dc2bd40218466088c39582c9262a51840108140814f029c1f94251808e0ce40a6912e82831dc491e406b8e7601aa05fc047017e51e40a68047017e0ce411681eb028103e61fe84770d4a187205fc24d0a160e541c48397067203e40f5820916f62dbc5bf8b8b17120fcc1e08b8d0f4a02fc12c4209877a0fca07cc52d049a142c1ca8389072e0dac19c80f917ae30ac60c8bf70e1607ac1f99141077e30bc5e2875905d503e6126850b072a094407c82090a423072104c24d0a160e5419c838917ea1d541ae81eb06d6087c6168bc306b6222c46b838281f309440f5850b072a0e2419c80f9179a08248a08bf88413142c1b587a50ea20b4a07cc2510e22142c1ca838906d60ce43aa820906ba2f643d280f9215e24d4443893f04a50d760f5914084131d54388850b06d60824175c35b11162494139c3310e8d0826285839506d60ce4139820903d6087c5e342d385d642ba128c52d049a142c1ca838917a6305c5f983310eaa094460d87a506b90946296850b07120e545f982c3049a305c398836b0672094429082d3048230545e083b106b60444a90435d8a5a142c1c4839517e6093460b87070b9e0bae288893a81f32f3407c8bba85a707ac10f427383d60ce48a0425992425232129d3ef0f2e056c2c0844e849b142c1cb85330a7215e20cfc1110b0e067c418882f11ae222428086e506b508ae05c804284131c443aa83310f4a238a053c3bf077a029a102c929124623bc46785fb0dce137207cc75506b6508c2e740d188ca0312039c0432089008623e8020808f03e40a6822b0aba155c227847d008e03e429c82050a6e01cc32f824d0d2101ce19c807304fa03442b1820905ed08ae02381eb0a160e2419c822b043e05d2115c0470b82011c22780f903d60ce41f98045077a02ba10fc3bf07e508162ae855901b903e62858397008e07ac29683e507120ce416481590a6e03e417482ed0a7214840a083f3062e0f0410286270cbd08165e482d2828307fc1f940478a160e241cb8339059215e49e580fb008e056427085330a62146c0f381dd07ce547406e8141043e08ac12982050632175c2ee85e32a29) (q (ReplayFast.packedGroup 6 0x8cc6e247578e2e084c237474582f63b0a3a1c6ad0ed21e740dd8177169e003c00d84b1012a1a64062829b10da020a37dc7350496037237cc1e721911bbe37c875f0ed20fc40f686ef0af51be636983c107e21e8c0f09219053919f691e86130cf91bbe04a8699053911c60ae84708dd30dcc372c70d01d245bc9f8453f866a0e541f6447181d21c4c1be847087570eac122832926d513e633886d30d79113e2a3853f0e9640ba08ac115089d13a627484f9101117f624387448bf317e436f85fc8d870c9497941c38e7e070a2adc6710926507491e8bc921b9120633f90dc886b156c9fe857c82a306b40f9405381be061c0c0802f00a610d40a887e51c96390c046927d11861b0c72784810dab010c72346c3a9823934728849b0b661b3c2564481811a200c8dc82538d9a094a12cc66b23c90876275820082a310d40c38181005e063400b80090b9a3494690815109261e24983857b090246aa0a8d12300863e8a00bc435002e010c0a88017030e0604017818d043a16c42e282591f4e3e9424d84e084b3123491a85e504b23eec7dc86cf0936516212cc6cd011a138412c8802843b08748918fa90daa115c36146d5893213842d9932f1f49087601b806d1a5608747d346c39f423e6468d8d1d04391aae24d85b309c302348d1941682a3060421a801702a10876246802908c648d420986010c22139c5e487810af50546021821c802f061c0c0802f031a005c0a891231f2d05460c68181030e00bc00b87892246054424982998da64ef20a8c1811a32061c01787890cf600dc2498291011a3e1c40181fd108e19c4369869f0bca17fc3058219179202dc99680e921ba05444a5421da2463e3200bc01702a611ac2e6821d08ae3e6210ec43d2842037c26b8b35088e151a00bc67b006e124c3c4846b0b9a1b542bd843d0902005c68e93072355005e10e801680a7061c0c0802f240a014a0fcd2ed20ce07e2029c053030e0604017818d1a42349400485cd05321e242bc84d709d63e8c4828fab284210ec00b42999a4a348402182991f451376a8a951709c21e0221ac4650302061c5c2802e8863139c217cbc9276d087639f873d0861047e588808680a7061c0c0802f031a014c08f842f18163e5a08fc18d0302014c08f94b31f2d047e0c38181005e0634029811f0886124c2e68d131a2a0a242bd88c30efa1e0c26e923d0439047e2ab811f10ba1372217cd131a2a0a6696085590ab610ca029c187030200bc0298299258213ac2ab85590ab60804217843500d2143e3668036886b1e2421a8fb91f76126c35544358d9234bc219d2bd27d510be0c38181005e014c27582010f121dcc9608557053253fc24d91ff1f710a66029843b0882061c0c0802f258217342ab855909d62c7c2bc86010532346c68e8780853313ac58f86010bca1234209800d08da10cc21a873f0a1e18cca8b842f00d2343409380d480a7061c0c0802f0d8610ec22184411a2e34647c68fa10b9a005c7d3808d24fa230c02982991f49014e2e6855700a50a6624d86e5282d005e2498789260e54543148299002e10d2361c187030200bc36194c10daa3e9424d91a70dcb16cc7d446d58f121734a6946c38302061c017849f00863e347d386cd00ee53fc7d0849b298e3e92353cbc909ce498c9fb468b81de0b7233fc55915b919f619a833d047519d60fe82b321ad18b623f8477052a173c3524617a682440a306c5cf052218aa302d155044d180e0098b6c8bbb14d451e45d788fe11f43b88a4f247a1e943908a4a8b9f1dfc3c2923c84a3094415c45ad8e4e0bd22b4d3fd242115963c4889d0d3d1446220930089bb126c57e823e89131d541ad445b8962120a0b8c0d700620ba4274810482cb1b54360407fa1ba156c2ac860525b100be0178f7702ca24dc7be81711c7e00bc7bc843f00fe3af4a1082eb011a09843fd87ff115243cc205871508b6122c2448f7e8917046c83b448988b613647c0445b80fe3af47bc81711c7e023493e88c3126e3df49f394c51efd01fe03f80431142122c558421b84ba010a0b8c02f1eee05c492d8ae715c23dea0b8c9371efa3de475e81711f024b2c7bd94dd1efe137457a4171805e3ddc75e81710ac63dea0b8c9371efa3de40b88f7f0d9a2bd20b8c02f04ba3dda0b2caf91ef501fe01781ef1eed00be0b28f7f005e264c7be402f82ca3dfc0178f8129ba05947bf802f1f0238fc7bc846500fe42dc7bd80b526063af20b2c02f1f02059475e808d0ffe46640b88f7d0436110421e8e3f25963dea10dc02f1f02059475e8f79011a1ffc8cc81711efa137403b41719ef205c422b89331ef638fc01c8265088601820b2c165126e3df20b2cf7902ca38fc13284dd28b505966858d09027901fe244860d08b64c5a017cf7904363af4017843b00fe38fc13281651ef6429c2f289151efe117636685d282cb3de403f8e3f04ca17c47c186cb0ba501fe017807f1efe115c7be843d0a2101fe10d8ebd004600bc21d8d0b1a123f82017c21b1d7a3de40178f7b00fe38fc630925b1efd01fe7718f78805f3de40b28f7d005e38fc132807f17ce3dfa03fc21b122a3af2017c21b1d7a02c4231802f1a16342403f416584363af422590a71c2a1244300872907fa342c684816525e1086e7bc845d1c7e023413287ff2332086c771806121963dec01c91d11ef9) (ReplayFast.packedGroup 6 0xb34813808d016e200c3ff83b71d3a211c8cc942104ca07ec56c84d7024e000c10a82d101da040c7b542cd809a07fc0a1811f0ba20ffc05b8043076e19ec245902d059a39c2245c3ff0ba2050c08f80b7076e010c02681ff011211fc23b93031d46325c64a932115ea179436382898d461a7c2e7829683ff07fc0a185d100860a241ff867b006e37fc98942898ba2050c021828900990c76307860c851319ec01b83ff0ba2050c08f80b7076e11f41448c9726422bd42f286c70eb90a2633d820b0599090638a82611152122a0ffc1430ba2383c70693130085050e08f85d107fa421c026814303fe3c3405b8e9507fa0ffc8408441093237a46f294ff0d9a16f20ffc0b3023d050e1fe811f028602cc786414387fa407c02683ff21021744843811f0a2202dc74a411f823e0132099c47d0db9047e2e88013023e04cc6fc8f1a8267047c0a181551c5a04cc5b84155802637e20a1c11f00260ffc0a18df91e29050e144813312be12640a1896b273a516c07182e10ca21c544b6948f278624820a1c6cd006e047c00981431bf233949898f2082870a24099811f0026050c6fc8ee882871b3401b849912be015c0de8265219e254c3f887ef2332193c32b864303fe227c45488c512ce25b44b4840928161b842f986a90b76135c27d85b1124216142a088f512e2050c0aa82270e76090418e4289823e0ff40098df91e1908be0fe8265160904ce2e883fd07fe1f9c117411f8ba20ff41ff87e90266047c117c3b72102110474a411f82660ffc117811f1ed601dc09987e907fe08bc144811f1ed614447a28d051a0e1b349898f74823f1fa409985d112be0a242df89670e9225ac328863b0caa25b44b4895329221c242ea8265124224a447a88ef0f32047c2fd474988fe100c36386cd006e1d24a0e930c8e931b341fe8043211916fe4af83fd0bca191c327896b12a61b341328037264237a480f85bda6264232144c47f08fa11dc20183fd07fe3a5474e8c97192a173414488c3283e1b1c3668ea7113a4c32117c013003a07da099c7e90ba206f41fe801f0026006400e83ff210e424c75183b712be08bc4a5813301be1fe44a985bf0b7a09a44b692030e92147449589631032521a3fcc25b05d516f606f894b08020ffc4a982690b7e25b43a4892b1032239ca4381370b7a258c08485810a2516fe009801d0a5e03fa099c95f045e252c2e881bd08fa11dc00f8013003200747b881330b9a480c2df88e5124a1d24984896c845f0ffc2e89093007e0ff4843847d08ee049c29b822e8fd32dc43f3c01300324b8a3f2c3fd07fe3d8c21e8f6a8ba3174423b92368f2f100c1fe84011bca37a43c04795933a28ac1bb8a4c81cf158407347858612463a3b4c48d09d62daa377c01d02e5059633881648dbb124c3be91a08db70a0c9a446618cc21b6c61287ad184115ae2b593408a7b1ce429e46db8f661f146164661984e30a43d78c1e897f12fc03a86608bb31d7c944438d81da133a17dc33d228108961cb83352661087e50887bd141d067e074837905ba21dc89b881911320bec09b419d8e161d1a09fcc13033e067409f8b6306820fc41cc838b072a31545da8c41186e03a4267886f110e122410f8bca833f0dac1f8819d827e2d8c0de8b2b03c2067c112836b033a5354620419d979604345da83730762057461b8c1322b21d5c06f8be5065e04dc409882d033908960cf813f16c62cac0f08bcb021a2ed40de838d186e4564a1280df0bb23104a4f815d0db604dc197822517c91b6e40a8829032117669129174871b04fc5b181bd16562ed40f08bcb033e0e34086834105820c9407481371026205489b82dd29321b6c62885d90ddd0e360868397071a30dc620832501d204dc4098815110e44dc36e419f827e2d8c59581e1179604340f68c4f176a06f41a08c550ece30dc3b48785071231041d8815d031e067c0758c4b0a3231223c2cb2b176a315409f8b63037a07845e5810d0ece30dc03d84468ed30dac1bb8c4107760fb23b3c32501d21c4c1be91388eb31c5c125811a8bb30fb499883a718620914899413f8ece14e42ec8c37004214cc09f91590af117663ac85d917ca0c8c3b483410a660fbc2938c4906d6312c38c82dd0eff1fa443b47598bb22f941918539189e0ef41df83bb18622f2c62082450a66149c3ac8c491896525c39b8cb28bb314e462783410a6619343208527189231446298c4b07e60ef41df8c310bb22f2a3b4c533189203bc5da476783ce2caa3adc10f1ff51d66086811116c6149c62542518cd60942112c22518251d5e1cd83368e8705740ce8831105e45e444486dd85ba1b741ad46ef8c9a2f92356c1ed07e1063e0c7947e81431ad4377809501420fa41e0873b04661a6699e80ae8b47016c3ab459f903204da0c7c88d1056063a267c325290512de446882b03230644029818e896307b4111434981de03ac4bd40958692028404a86ad172e11f47ff84ce88b726444cc8213134d0d2605084b108b6133c87d87670d6a0d2222dc3c10dde0e6437c83f3068212c42d184b708b6167c25c854488b7116c23f91b488b712e4111845a8b4702842d144b1814212c42d1c6b5243d02860f083c107e60cf418486f90dde0e641c5853f0e7602843a187a30b46167434c857a8e8b21c402987451da11a6625880950d320314a8c833d060e)))) (q (q (ReplayFast.packedGroup 6 0x398c866825b28e208ea12bc0bd050a06c41ff8ff3009a35746af808d0ffe43cc23f84770522173c7e393031cc653743698ff90d3e10f499441b18362187c142828907fa050c7868de9017a3fac1ff90811bca11fc23e84770802095c12e9087093249ec04786c7009a1fec93e86cd1152230c8468425294a12a42e784fb211616c434f85a70f3a45ca12ec257050a0a24232801f0026006400e85c284af10eca518285051210ec12e927d118620043cd825703260ff46f480bd1fd60ffc8408de5210e1264220804d1d2a0b8c4cb83b9234a12b21dcc3fd1bd2379423b84030b621372171c0130032029426a425d87fa050c0478f0c84af06c41428289017a0ff47f5847d003200744a68173131e3ea40cc908b015e095c35d86b3162a26c44d583b91286249412e899f0c8618d431f8991134e52444d6425d88ee10ec342804d07fa37a46f28143017a11fc23b80130032421c06286cd211a173c34f86371b8906c6142828907fa09740d88fa907fa02f47f5894d07fe420417184e9131e06648458019015e26a420e843b08ee180c2cc86b5134a46244d584a5210d180e1fe81431e1a11fc23e85ab0d7a16c436386d728b2421a274c3ff014a08b491941b188fa00740b983fd050a0a241ff9081080206d40d8851305c726a420f89a284bb0134142825d05130ff40a18f0d1bd202f47f58de508fa11dc0be818705123ea47b184e90f2e419212ec14305c60a6c1fe8f0d211a0ffc8408285011e1ffc8cc86030c1a3a5412e90870932184e366927a8c1b0ff40a18f0d017a3fac1ff9081003e004c01f930521963d8c12d911e8c07200c3f091b90ff619ac1fe81431e1a37a405e8feb07fe42046f2847f08fa100c20085e50c261a0c91e86c70d9a1afc35e9087054244843ce825d2782422c74a800307aa4c147d4939b1ec50b8e1fe81431e1a37a405e8feb07fe42046f2828508fe11dc20084f90522173c369901f0d3e45cc3ce908b051202443ff927d2332230c06c8e95294a5374843428987fa050c78680bd1fd611fc23b817d169e3ea2142c289050a1b1c9cc4285809a02f4171828907fa180c142896b1fd602e4731843f08ca296a301c28902861b6414e42e387fe050c6ff8dfd0c060a72144c0bd0512001423f840307fa0ffc171860d1fe6357c7f585bd15ea023436387ff21e6102c2f2930d0085183617180bd090a062c02683f11811180e989829685c70ff40a18f0d05120ffc78a843d017a3b6c242804d07e20f6c4ae8a3d08d60312144c1431e360ff48438485017a3fe40c5809110021e6c40191cb1c1a383c00c804d00860fc41ed895d018a0a24057819303a2049c5b48296851311fc20182a105761b1c986860f052d050e144814300860b8a0a1c0bd02860a247fc804d0c060a5424283f107b626740bf81891f6e4e5c7b84603809a050c14480bd1ff2180c2e8c48507e22df22dfca2b133a1e541b98337142d16ee05a895c8a8311f400e899d06fa185c52644f3a6ca28fa171c3fd0286421c144c013282507fe4f7836d13d5050e026849f017a0ff40ff8feb008602f40ff84770026050c9ae8e62828702f41ff81ff1fe612641fe8feb02861b1ca7588c5233216f401f90cf00c23f1c12d84f283ff0ffc1fe81ff210212640a186c705120b8c25588c523320ffc1fe908108ee004c2df809885c70ff40ff83ff210211dc009844126ba3a52144c143017a12141f883db0a820a220ffc49f03fe010a144c0bd06d60f6c1f88a3d0c8e195431d8651148a274c5238a4b194e23a20ffc1ff028610f405e860307e212141ed8a3d08fa11dc009809f0d2e519a0ffc0bd02861b1c30183f1090a0f6c002847d08ee0ffc6ff82e3133a15f42bd81ff09ae16c48d441438026050c2dd828916da0a12144c0bd02860ff47f583ff1fe612642dd896b29d602c44628e632332433c1448fc68b77127c05e83fd0b76010c7f545bb893e010c0a1896b050a16ec23b83fd07fe420424c84ab118a46642dfc917203e02c406c8e948b77050c1fe83ff12d6302c840844101623a52142c0bd090a0fc41ed8a4882870ff41ff86cd028616f42dd8285211916f605e83fd07fe3fcc21e8fea8b7702f4002811f0c5a0fc4242814307b615064ce81ff890a0ffc0bf81890fca07fc21e93971f6107fe1fe93971f51050e08f86cd017a001423f847d08ee100c1fe81431fd64234316848507e20f6c4f785411479050e08f86cd017a001423f847d08ee100c1ff81431fe6426431685bb090a0fc40ff83db261a225c0fe85e5149a26741be90d88b7702f4002811f0c5a0fc424280cf07b628f423f847d08ee100c4f78541a61a225c31a8795078e13e2144c47f08ee183c55c41ff817a11fc23b862d0d460fc42f2867513dd050e08f80bd000a11fc23b840318164c340a193bd0c1649c20a1c11f017a001423f8403261a179420590f3118a11dc23e88970dc216c42bd411f88fe507205ec11f016617440a180430da617440a181ff008611fc05e860f19c633949a540bd828607fc08f83ff0ba202f405b8e2d00863c6c78a8ce519c6013423f84771dd2433c13287f128b6227c363840b0bca0a2205ec3b7017a3c6c21e8f1489e7007c009860f09e5122e3c0857c802f11fc23b818d002e2d3c24242cd92f2265407489ea83ff050c08f85d1002600741ff81ff009a) (q (ReplayFast.packedGroup 6 0x16ec004411d802e0ff41f18fd7023a02cc4b5411d802e1f2c36782b1023a282213ac019052e1fe417189ef13fa1f243d889f5158a28020b2c2f5078e059413d833704ea09f423e8019003a02bc05583610dea031219bc47700260a4c04f42f584f6183c11a8017003e004c3ae8337052608f4393916705e90cde3ae827b04ea09f4307867b08fe11dc36986a3066e2022414c3dd1b121d666c6930a866f11fc30784770d460cdc105867b07fa006405780ab017620543ac8819902640cc1f18fd68eb3285c5018a450eb2291a40ac64300c642d4928481387ba0f7c7e5480987fa00643fe80af015603148df8d8d1b5a0f742df475d84f609d413e860f08fe11dc1fe801907fe478434f82330db2195432985d109b602ac0628019015e0ff48df879507ba363211ac75d067a08d4998879707e11fa623f84770da61afc31b869e846b12fc3ae823505c60e2c19e801708fe11f423b84010fd20fcc18683c10ee245cc8d547e988fe11dc00c86d30d3e193424283e783da0f9a25fc73d0e7613e2171c47f08ee1a94324862a846b1d7419e80170fd20fb41f9839707321b4c3fc867b08fe11dc1fe80130d46183c327863705c6173c187823519e61ff414084bf05990b8e39d82e28ff311fc23b86530c9a1a8a3f4c3bd07821b4c031475d8eba1f9c3fc89e70fd21d7400b89e10f661eb44ed89e30e7220241de8062901319ec1fe83ed07e6173c0f693f30ffb00dc6e847f98fd21d741e083ed0732272a3f4c75d002e0c2c18183050682173c4f183f10fce27843d687c513ce276c2e492e68fcf1a5c4e5475d802e1b4c4f289e10f721e9c3df89e313ce276c1a0875d22811d263f3874913c91f9e4f0833d14911f963de87c315091e5e00c80ab03c202ba3aec1ed12a51d263dc89e28ddf07b44b545c78b8e1e8a36ec73b0d531d7c91e467588fe0bec19e82090d8918d652e8a5f0f4a298210fc21f1405183630689e48c2f283450787b91421180e3018a988c1b274c3de89e28c072a5c3de8a468ba328f452e87bd14bd16f610d8aa1153a1ec4524428988fe11dc144452388fe11dc20086a305c61d7c8b944e988fa11dc29985390ae913560688a9f153a1ef45244485890a2a1454387b9150512964d789ab09171ee44d64485890a2a7c3e28aa2890b1efc3dd8a9c88d3295452f87bf14b510765308a5f0f4e296a1dcc21b15421ec454e431d943a1edc51442e3940227ec3d689fc8513100c985421b84361ed43e38aa4850b0a143da87c1154d0a1655087ab153d08ae02d89868437293c3d68a4a8287016c4c540d181a229343dc8a4a81a31f1c3e08aa2817b1f1c54240b992da1ee44b74017802e02f40a180b912aa031458d80b913e2005c0a180bd01a2255200bc14307fa0ffc00b8f152102013410d9027011a200c1159547213108ae1ff8017017a3fcc1158dff1bfa02e423b8468843702f41ff80171fe608ac6ff8dfd04360c7484c421b87fe005c1fe90810cf6372402140179b92005c1158017090a050c05e8edb043606140c68f8326a63cda10dc143017a3b6c14285bd07fa3fac24c80b908fe11dc94e917f0d8e107200bc0bd02860a1400280b908fe11f423b840307fa100400e821b1db6357c7f593510f023cdc1448017050615f2144c49905c64a7210dc28507fa050c1448f0d087a126405c847f003a4d4475d821b118653ac171c6c726e6010a10dc3fd02863c3467280bd000a11dc201801d100a227c20484d7155a086c78f87611d950a2600e9351050a12641fe82891ec6470493e88c305c61b1c1dc84ac88d3173c14c42e3850a0ff414480b908fe4dcc84689fb0d9a0132144c285087a0b8c144441d8bca1a8c02142e38d8e11fc23b84d4851310f424c80bd000a11f423b840308020b8494e84d7030e341c2454285817202f423f847707fa3fe48438e0f1c1a010c11585cf0da61a92115c04d017202f42e841b1867a082205cc285080610040a180b919ca338c3c0847d08ee15ec2be83ff1e2a02f476d81b104563b2c29485cb09de3c6c75d843d02f6267a115c285080610040a180b919ca338c3c0847d08ee15f423f82e281730a1423e8477003a02e411584d70a4508ae05c828508fa11dc00e8177072615ec2e5841c843711dc20184010f02419205cc2890362004c11584e9094a11a4a1080b909ae086c72844e984560a240d8808d24fa230c142847f08ee3edc24c94eb087a1b1c26ac565008511a611582890362004c252942112be135c10d84691ca1086e1158289043606c404687ff2332004c00e890f16ee492c79644a59a5e34b421d843f1fc2394220ec1b12996179423f84772356010a115c41d043605f44a681b109ae532c2f2828508fe11dc252822b0f1246aa252c1b1011a1ffc87984d708120ffca6283b6883b086c0be8143017a10744a680c508fa11dc89f441d843605f40d8828508fa11dc2be894d0f1208aa144c3ff051210742778f6a883b0a24142840308020ffc6fe8dff0f02086c04687fb216211fc23e84770af6170484b87611f620b8e5a7828285130a14201840107fe37f46ff878104bb11f423b857c84af11f4377421b817a35746af83ff1fe606c400982570086086c21d843f1fc2398a10dc0bd07fe3fcc0d8808d0ffe43cc12b8ffd050a466423e8477003e004ca1087fd0816135c7e385e50436) (ReplayFast.packedGroup 6 0x18c48208a4b0c0611043838247229d0846526801709aa292431987bf148e290c20f851f148102061fe811d04b606547e58d8d1b12005c23f847d08ee00741f880810d4a18b41c58eed02ee1dc47c683c102fa0fcc4d5834104221212040c11d04b60ff40ca843b07fe40fc23f847d0026006436c9041088239d40408083067e1be48a080e083bb002c00b811303ba08ac34a89f08457005c00583fd022607746c48d8d080245cc23f84770d4a296c20e8469078208441a0852b04020fca0eec3fd1b12363420091730c16005c23f847d08ee100c009801d0c96191c352848504222a7454f87a515420f04890853f146a288c1ba9033052a3bb44d5817700a63e347a4817d02ba03f47e581dd1385084600b847f08ee0ff410883f11f960a545a78eed1f1a05f424589ae842307b405c4113947a08ac32584d48017047412d8017079e08d4108800b0226065411582e309aa1f043258a5e832b0ff421d8195296241020cac3fd07fe40fc220819485c708ac26a864b14b508ae32386450ba1065618e8e74822708d419d400b846a11fc23b91ab002e0ff41088fcb07b2204c8198d8b1b1a361c1ff903f1b1208d408e8329079e096c1fb8013080200643079173200208ac36c86470c8a18c482085d10c061104123841f084239d413783cb01065574425835f024e3d248998f8d019206540fe8113001508ae1fe8211046a0f3c08e825b002e004c00c84d50c960b8c0418e7502861f041158a5a8287050c52f42e3802e08d41e784e909a9084611a83cf023a096c00b840307fa004c200801907ba0f8c15982111fae0b8c19d860f0c163efc89082651cb20f2c26a8a9f0c961f0c041853915050f2e34a83a2867711fc23b91aa85c71b4c1424211823a0acc11a867b002e0b8c142821106c2194431c864506760ee61dc8aa70f6e2a1a1dcc7c30f562a2219dc3b903c60cea1dcc96f0f5625c219dc3d707c60ca412d83fd0026006419d896f154e297c54c89c703d21ccc123898b0106016c0868c7728ed0cee1eb832904b60ff400980190f5625c45308a9b152627240f48735048e1c3c2ea898d010617d402d810d11c231dc3ee42e3823a0acc11a83cf04b6005c23f847d08ee100c1fe80130802006400e86d30d3e135454f896b0c16192c3e1912114b62a0c51a81e303d226ac0b989c3130e020c0ae805b1c8d093e3f28aa30f922a1a11ac01707fa08d412782c90e4e0cec1dc923d0ebe0f3c17142118f62084450043b99b1a0f746d6433b859212fc2e7424f823a096c00b83fd04ea093c19b833b0772173c6c483e31a850ee66c683e31a8d0cee12d831c866f0ff41e285cf1b1a31ec1328d68849f047412d8275002e0ff41e5824f067640cc1f18fd7063b004c00c912c849f005c23f847708060ff41ee8758846b1ce423f8477080608d4164930a846b1c6c39c811d04b619ec00b83fd0026007411a8275049e14d429d846b08ca040c3fe85cf247a0cec3af83dd063a3d2416b9000849f047412d8275046a005c39c833707fa004c00c801d049e14e4081808307720cec2e783c59b1231e41328d6687730ff440983dd2962410473a8f492002110416b8a18867740cc7408265201909d600f80130c1e08ea127c67b07fa0cea11ac67b07fa0ee208ec67b002e0ff408e8275078a08d412783b98a5614bc19dd2510ffa0bd2127c33b0e720cdc12789d70ca6195c3208a6b14a229a43e5841f14ca147c531433b8e361ce400f82c90b9e48f49b7875f0c1e0ee419d89e70d2e1ed44f043b9960e1fe2127c7390e9a1c6c1fe83b90c821fe412783cb247a1d7c27c43cb9b120f746d5424f849e19ec1fe85cf05221ff4a6e8280866f0ff41ff8dcb0b9e0cda1dcc73907fa004c00e89cf0796276c29c8977020603b41dc83dd1e910f2e3e587b713c21ad44f343b987fa3d4c67985ce85630db40768f52846b0f1413a811d0cf6005c23f8477056208d435a86bb07961a8c32d865925ce1d5c2c083b9065a1f243e38a83216a16644e18a770222234c2948a6a877316045478a9d152e28943e585d50e2e2a142fa90b50b3223ac4e28a79221e14a470c8a6c846b0ac41e28235002e086c369847f08ee1a8c1088a9c85630f1413a8235002e1a4c1dc8275023a19ec1fe84010e760f2c3af92e7056245ca1e2c235078a27ba1e3c33329010f1611a89d304ea005c34b8a49078a086c32084f8878b08d413a89d30eae285c34d8a450e2e047433d83fd0e761aec1e5875f148e4b9c2ea85f511c2248c9f88a4b0e3648f4158c6a10ff909d611a8017056209d436984d486c32a943d58aa2866f0ff41ff903f07ba4172158c235002e0cdc4e9411d846a005c08e89d305620cde4f287c1066d0ac600b8235023a274c1b08739139a0ff438d83c513c21ed415889e71b121aa21e2c11d0fcd0d864e989e30f8e0cde36989e085eb1ce414442cf9496086c52782cf149108463de87b1154e1a5c550411d823a08d400b847f0fd20bd466f821085eb006417a80ae8423086c171821085eb19ec23f83fd0e76173c36986bf102a1ff2171c21b05c61ec454e869713f90b8e55086971401047608e87e884eb11fc23b865302cb193434f411d8032047444d83c5015d04760b28017046a09d423b8013013e005c23f847708060ff434b811d105216fa08ec01707fa40cc08e8a490d9e))) (q (ReplayFast.packedGroup 6 0x18c11a834107d90b3e115801707960b3c1cc847d08ee088c0f6857d0a5602e2111c47d04450b3e167822b002600748b082cf04560f2c00b847d08ee100c1fe840107b20cdc2bb83c50a661ce416683e799e61e021ecc22b0796005c4ff87bf066e27d2167c22b059e0f2c031847d003a0e5c1c4817707b20b2400b847708060ff408689950e72047ca8a43d9872e005c009801d021a27fc3df814913ea0f5e29580fe8797018c4fd822b00c60e6423e84770dde15ea1e2c9f50f8a27f21e1c4650d090a3e295857c8457018c1e7800b002e11f41fe8013003a0fc4115839507160e640bb823507e60d0419e833f094a1d2407e874502aa0a3c1e183c50d963fa47d3817b1ec10f16009801d01fa0ff44c38a2301d23cec13280b11c6d0f0e7e58f8d02f63d2211ac47f046908ae031847f04560fcc11ac3bd0b2108ae1f88063002e0c2c1818341067604364ff89fd0f7227ea031c013045650dc031822b02aa1e141f88235002e006408683f3077e2c52086c3990142020400e838b08fa05dc1ca836b00320c1418f833f021a02bc18ec5c103750436052831d07861e9451c89c7144e262c4d783b3021a03a40df87428787007423e8177135a28dc4e2830713110c7600e847d02ee28ec4d8898d13920c1e0ae81bf005d08ae11a806307fa005c23e8013003a0fc41838209067e0cd418e838b073205dc07e8745135e26b43d289b1014208aa18ec063060e0824185823507e208cc00b89fd067627fc3d2831c8677100c2008780860f018c005823507e208cc2018401003202ac05783bf07e60c2c183833d067627f41e1878113fd0f0e1198017002600643dd89f509723714062433b861608cc23f847d003e004c1c5839901421dc433e829a846b018c1a082090c72450491940638786055411a833b0c720d0439c823308fe11f405086c526620e2c1cc877100c50f0e19d800b046a0a7400f86450026194c88d433b846a1ce419d86390682467c1c7d33124650cee1198477080625540f684dc866f07b44aa4235846a005c3cb807d13fa27d43d7831d8d6a2802167c4770026027a11ac2350016004c905829c846b06f41ca838b073208d40f681e503d625b44a6896f12b625644a5894f064e11c211ac47d0732088a115c3fd002600744b6896f129a1e943a2897101fa088619f91408267167489a411f8b9a1d1208ec013003a03f42968104822722b44e5400b8da6002a070d4370189020604080e115121e9454340e18f5e1eec553408195462a943d48a8480fb00641f340638e9648f2005c00b0cf611fc23b83fd00c61a7c03e83410c96020418687fd29620fca040c47f08ee018c34f860b00fa002c39c86a5080648f40709515072a14e404040e1868211fc23e919f01c20fb2040c34108fe11f41c58771228206f40f681e512de25644a5894d0266253a03ec47f08ee018c34f860b0c1e002c00b8401090a044c03e8081023e45ca040c221010101f6005811d04b619ec1fe801300320c343fe83c507e6030c0f5807c844311fc23b86a507160e5400b848508fa1dc41e083f3037a07ac0f681e501722a7c51189871356270c099c10d0ecd044e23f84770d4a002c00b83fd002600741858303067e0cd491e8081052a0fa45a780fd0e8a1292040c13307e1018e00b80630226020418583030a4502060058081023a27ec00b82af13fa27a44aa87c5041207b44fa411388fe11dc03186a3023a096c11a800b0102004c00c83410c66192c4fd82af13d225548af93310df2020c19b406380160e6408e825b0d36417c23f84770806088403181132661088608e825b0d36417c005839908fe11dc20183c107da044e181930a80170204005811d04b6005c18e8113059e1b4c52484d5055e1a6c1108a02822708ac18e829106d6002c08e867b002e0ffc39c811304661a5c34a86d90ca218e45268a45147a291c12385d506761c3c2fa8a1711d60e3c2eb88f5110e28ac4ce87990912107c4db822d14810cee1fe83ff06461c4c10990172032110423741138e7208ac18e8291023a19ec1fe81130b9e0cdca6e87fc8227002c524822b063a0a44040811d04b6005c23f847707fa004c00c83ff149a1a7c3df81130c96290c1088539202e020c1328e8c863b002c4f7422b801608ac4f74235803e004c970422b846a0a5c005822b149a0c7411a811d0cf6005c23f84770032082c1188a450d3e17e447988530786280c4ae833b14961eec2768a4300ae12e4a2b80c4867711fc1158477063a08c434f863906750f0e18e823108fe08ac23b869f0d660cee005831d0462291408e820b0cf617e447588f511d2291a115c31d0102002c08e867b002e1a6c34b8a4514920abc367822b1406082c2fc88eb11e223d445988e9148e1aec1678a4f0c7e1ecc51e8a43088a14e402d897c863b047412d8275052e08d6040800b023a005c23f847707fa0ffc14986d314920abc501899d0456285c11a869f149a044c1be821120b908d623e83fd003a1a6c1e19341148a28ac10984508457005c23f840305924dbc26a821b0d361cec98641dd920e00220cac15d1f2d020623f8477010246ac1fe8d8d1b120a22040c3fd1b1a3624005811d04b6005c04085cf0d261a6c4f7852307e2192c0ca89f081030ff46c48d8d080245cc1ff903f0016047400b81dd0102293410886d90c8a) (q (ReplayFast.packedGroup 6 0x18e1dc8a4f149a1ea4521400b85da0a3c10d809d0e7208ac031800b002e11f423b840307fa007c0098401003a1c6c0a38365072248f43c0876502ee0dbc04f83a30ca6191407b43a3883a293c3d98a48872308cc20e8450828f027439c840307fa10042e681470b9a15c404e85390e360bb4147822b00c6002c00b847d07fa00743c5876502ee0e4440c87f287233d4c793817f1e5d0dbe1b780531df2060c761436f9ea63c9c0c28eb086cb0bb4147821b013a1ce41158063002e11f423b840307fa10042bb8a43143a14cc20e8379130608cc07484be85db0a3c04e8013003a0bb21b0c013003a14e41eb428f851e027439082c90e7211f423b84030026100400e8781088e2c2c07f85390aed0bb6a44810484370a3c04e822b0016005c23e847707fa004c38d86dd05920c341198ddd25ce50c42e0806919e615dc365853304350a3e0ca809c8437288c0748986832b11f423b828f0af506460c88a9f0f962a1a0c8c7c10f862a0a0b0c7270db903462109230813b018c00b811f032a292c52687a50f76293c5218205215208ac0318195002e047c5268a4b0f76290c3d28a4f040a002c1fe84d5013a1dd43bb80d108fa11dc1ff8a2b032226dc11686d70d622904523857d04360ff41fb83ff1f2e41740048161083e108c41b421b8456018c08f83a1032a293400b8a4b0f4a293c00583fd09aa02743bb87750f76290c1028191136e0f342ce87a30dda11dc27785cd043606ec48b836e832328ac23e847702ba0d6c446857d105606440df852d12f9065600b8063023e1354119822b08fa11dc009824f03d21cec10282ed013242a40ca83a106ca1e7c1b04195849e0ff40ca81e310310d9600b811f03d2093c10282ed08ee004c854806309aa026435a847d0742245c1b286ed0f3a2e4c0f181bb0afa13bc1b7c30905ed0d9603183a1002e135439d823308fa11dc1b0d23d06731cb42be42ed802e047c12781e9040a42a419c811f00c60e8417643398456005c08f824f03d20814031800b0436093417683a305d20a6a176c017023e11a20cac3fd05da1ef451b819513890bb61fe8a39032a271a126c40308020d941769120840b11f400e8177026605ca0f4c3610f7a1ec4553411f8456002c00b847d07fa007419c836f05921c9c1c881770dba07a410287b1084228ec08f82c90e4e1b7423b83fd0026027c04c839b032a20640f189c8840b0b2439386dd00c6005c23b8013149e1ebc521824d013e1d5c1cd89d305f20cc42b8820b046228fc522819d0e160812126c063002e0b2439386dd149e1ebc521801d045611f4005839102ee086e1fe811e83d3002c1c8822b00c6005c16487270dba086c00e847d02ee1dcc1fe801307be293c5158a490f5e0274521857101fe07a41cd89ee83d3290c524847707fa0ffc1f390ef03d212e40ee84391f423e3424c824d222110e61fe83f707fe058421c905d093219ac3e6443982fe10e21f3c3fd07ce122c2248ed102fe3b0a245c1e912b90f9e1fe8f971df205740be89b703be3f5a1efc2c90e4e1b7400e847d02ee0ff400987b1084228ec2b880ff07be065424589c887bf0b2439386dd073628021b7c013003a45141b743738e761d7c119923c86df018c1b78a17002e002c031822b08a20ff41ef8a4f0f5e290c2b88a3f01de0f9c7a983730a8228aa228c3fd0466377452486cb00d10f7e3af873b08fa11dc20183fd080200743c0923d0e4a28fc2bb80ef216a3d4c0b9837306ca28aa1b7c01708061f243d887c706de15c42108a830e761d7c119828286df08ac00b847d08ee0ff42bb84dd08a23d4c1ef837906de3cbc5148a1509d3171489a445188fa0ff400e8451216a05cc1b284e9032a28540778a2e832b0dbc0ca44e9936a03bc4dd44dd88fa11dc2bb840307fa100400e878707ce114439d90b522421e040b982331a2e11c64e1815d1469114653880ef14510f9e20183fd080233d41f343398456018c00b840307fa004c200801d149611442b88a6d06722894082837901de33d467984be8673005c1158063149611442b88a6d001611f420183fd08020074164839102ee28dc1b78471067226240758cf5097f1e047a943398e4e0b2423b840307fa100419c925d05ee1e0448b8d1919ea060466444718026007423880fe87231c9c3b283910f1511c6228847d07fa00740bb8a3706de11c47cb815d138a122e0ef881888e30e6c4fe445188fa11dc2108a850e761d7c2288233254248f2234c24f07fa173440c441d883a1f2c3da8a88817b114405e8a8288a31f2c3e48a9c8843108454487b1150910863e487b71549107655087b71505051e3c083f9028d0f6647a86248797107c28f8a748563006435a80aa80ab0f7c02a422b80c6267400b801904560ac44d687c90f621f1c4d289b113561ad456242b180c62674115800b002e100c2008739056226943e587b7135626c411987810bb10ac6031899d04561c6c39c840307fa004c200801d0ae214e407f89a112ea17342e581470f0248f4223876513320ac44cd422b802e11f423b857b135e15f43de852b1359018e11585cd00c50cde54e8aa10f4a2a7a167c7af1539018e167822b001611f423b82230aee1c943c5875f066e02cc031433788fa088c167800b08ee15dc392878b0ebe004c6fc8063859e018c0058017066e0a743304337859e) (ReplayFast.packedGroup 6 0x2794548821315461c3419380812902248c89b82db12de0dac3564143828629bc0318aa3144e1c3419380170f1a04cc19b80810c62191c54c8635048e14543a38a7b1242107c1ec414380c62a8c513870d064e005c3c68133066e020400581c115321d1c49088f503d22794123822b0c8e18d40a1824f887e1892115c9e515460c9c3868747124644dc548865f042614dc16f898a83d3005c031878d02660cdc00586490caa2a4420386348383018c00b878d02660cdc00586310381073e0f683f283832a44203863b14bd050e0318aa30e1a09cc49191371252213c19380df149a005c3c68133066e020423b8013280e082c4ff869502860b741b5829f0d5a02620a1c0ef135d04ce3d687a71545018e3c6801700c604cc0a1852b038206840e78a270016147c29a853914f6297c4c58407064a2a44326863313ca072454c41a18a560b240d041cf802e1e9c09981430a5607040058a230a3e14d429c8a7714b6261c10d83250c9a18cc4f08a950393016c20f8138838329bc3d38a6a8287050c3d387a91505050e54f87b3150d04ce328864502662a443c6800b08fa004c00c83ff14be101c53781c10c72194c2998519150e2a644f28083028629ec2d38585083e3a62099c6450466018c3c680170f5204cc53f852b034214e43228a1f0a6a295c2958a670026006400e83ff130a040c07686390ca62a2c04189dd00b60f2c71c41338ca2005c3d4878d0e6611f4009801907fe04cc0c881c114ca14cc28c89830ca629cc2d3863913b6020c0878a8100b60cbc20f82470f3231f474c88ff0f22207a0e0c23300c61e3429581a10a7214ac50d81c1042607220e0c52b0a3e298c32281c10393194c4eb41c19302007c009801907fe096c02d823b010639a420f863914d1064652a852b14a104ce00b87a90466018c1a0878d0016135c2038a550c72194c52c89d503422864099851f14a504ce1098323002e1ea4005840714aa1c3c3a884c503221fac09982db12fe0dac26041a18e7211fc23e8013003a14e4390923d0ee20e2407f84468323175439988ff0dd6524c16082c3140a28645168389266104ce3f5881b071a1d6c1b581bd07e1018e3c680df0016005c52680630f4e14ac5248a3f01ef191429a8a45080e28f206fc00b002e0f3c06f878d0f56018c0f482850a6a14ac3228a5f14de101c54840df81be2a9c00b80f7079e2a8c196813315221c248aa84d50d6a1ac410f94930c0504ce0998017079e03dc06f8aa70d6a1352099c017079e03dc06f84d50c62180c1278aa3065a04cc0c8860d03421744005821f055a07041378853125a212c47a86210dbe1d1a0e0c3ff088610fc4b784b92091068626a8247048a180c359821e8323005c32484d4826703dc00b83cf0c8e135207bc0df154e005c201840101ee193438e86330c8a27948908a9903222a7c19482b3048e28e439a851f0a720b0c1d48a7b1316043c899884b04de14d40a140f781be002c00b8a9101ee04cc0c840f781be2a4400580f7150e04ce29a8a5f080e14ac53740f781be2a9c31c8a991522002c20184010ca619444f28a5f080e29bc299871f131644840e78a39048e1cd41d482c30a66262c195805b0a3229ec08790bf0275037e00b813301be0ee435a819081bf04cc06f80f7001614ac0e081a10a6a1ad412641a18382005c3e0800b043606820e0c0170f820f3c20184010c9a1c7431985390c8a0a1453589e1130e2a5428f912106521cd41238a77146a131408782c307520c0446d8503083e0b8a099c0df01ee005c3e0800b17260724295822b02660a1429a8645049904ce00b87c1001611fc28f8133028e1d3c29c8535038218cc32286be8383070452d89d514a2295c5298a2d0d621c4426282c305db0f2452c41c184361ac4176840714162774545898514ea070451942ed940e275c534898114c628bc0e0c2ad0e6a016c08781c0845714d4329822b14b509365308a93080e29c20e4c0170f860ffc1dc8191141208b45398653002e06444ed8329048a0ab431c86450ca22a0453f8a5505da107c2998623130623fc429948483830b0c1d541a18a6a296a0c7c9f7080e27ca09bc9c1080e26ea07dca590c7a275207bc0170f7a26b206fc0170f861ef41e78013003a03dc06f813709aa093c0f4820501f603f44c480ff049a0cac0e48a3705860ea428a86b10d6a29e43018c57069103ee00b87c3026e093c0f4820501be0dec3de81df138a07040c783ad01f6146c512831314f20c84a418a37022221bc89a882d0b0206820c7c1c101be0dec009801d020a093451b83a902ba063a09bc1370a6614e429d82ed14a904de06f80170806004c200801d266603fc295852f0a320ee40c88983232a29cc8908639065607244ed8737021e28c45408247026e0b0c1d490be8693087c087824b22610c4e06f837b0026007451280fd0642520c4378887091227140efc3cd03be0c4a0a3c3cd215503de0a3819504ba005c12781e9040a1ef41e7800b07fe03dc2e685cb0a5a14a441989890ba2072421e8f3285db002c00b819114ca1914147c40714fd08ae005864d0ca6086e546840714d5051e0ca80170f7a093c0f4820500a603de00b824f079e1354005847d08ee0ff400983ff0afa17342e5852d0a5226242e881c922b6026436988a0813b0d2450d80e91301002e04e800b0329))))) (q (q (q (ReplayFast.packedGroup 6 0x386070895f014227c2070c22101c22624197805b0c622a5c123914107e20cd41b58a250e2611bc4fe820b012a1a540aa829a81c3004c00c80830e0e0cc48a083f1066a05cc3a38923226e065405084b901c106561b58959099e03a44a6417392f202544a54143827e04e4023813300422a944f387070662050c5148173142608241f8833f06d626343a38923226e133c07489b082e7008409f813913ce2a9438380470266002c1228173067e0fcc1988731077e0eec4e48a3b0a4229f4139811128a224b20b9c0130032020c4b88a010972031434a88a0828708cc0238133066a1cac0ca413f846604e402381330042002c00b813f154a0934549863513ce050c1048a1302e628a4396819582820fca0b9c21302e605e6296898c82e70f1c02d850882872a4c55289e7067e0cd44c68a29078e016c10989290cbe213c35984ed142504fe0098019008e04cc09c9141067e020c005813f014212e4062862b114104fe1f8836b22820cd44b6895312ce20fc4ac4139844614d4111852b008e00840058139034204fc1268a7114521934319851f0a72279c54d8a7d131a0c8c0e441398266464c023410992ce257c203896081ef0a3c53240478042037c0058017080610045278109142e011c07b8a430f7e2924322863902f22914523897d064a04e42038a3f0e3e44843298a2b13a60dd412385a28273037c02380f708fa11dc51e852f0ae903de02380df0212285c2ee80df01ee147c520852b147e002c2038a450c9a08444e98539064625f402d813881ef14ac51f80f70015011e06f8109142e1c4c1608021149e005c1ff84d514961eec1938a43028644d45158375008e29041168521136e14544be8a3f0d6245dc35a860310de1bec10f4047802e037c0108a4f0212285c38984d514960c9c3dd8a43028644d451583750eaa06540b981df0d6a056c10f83af008e46420b9c19501be292c00b8021149e042450b871309aa0c9c3dd8a43028644d4515837502e6174400589b70a5a28fc2038a450c62180c20f890d10f21d1a0cac01701be00845278109142e1c4c52583270f76290c0a1913514560dd40b985d1001625f499c8a3f142e0ffc2e584ef133a0e840748f55087a00220b9c51d148214dc294897d147e03b43bf91768287037c00b8a4b0f76290c0848a17064e1c4c1608021149e16042cc859d148226dc088817314560dd40a1897d032a17440e088b7037d070606f8a4b064e235489b9177037f14a451f419581be292c0ca88db12564fc20cac0df0222005c26a8021149e141420f86b1148d05ce08880df14961cc400b84d50042293c201840122421ad4358821f0c060ed41258811060223ec46d8227116e29143948a3e8287037c0108a4f002e292c3dd8a430b3229042ce89b7022216040848a17064e14b44698a3e8213008406f8a4f0e76005c20184010592050c52587bb148626740ca923d22421d3c51587950382290408485810b3a26dc0b9835b022206fc445897d11ae14b445b8a3e8213037c20084030042293c0ca912114560b0c099814314961c1c00b87bb14861e5439d82c9247a1d3c102873109aa002c0f289b7079a077c35a86b1037625f4158821f0c06042419984b9075e092c40f893d0ef607a633d804283cb1004201802101be293c0ca91210286292c00b87bb1486267423e8477032605cc0df897d0a5a15f20e0c4010806008406f8a4f032a44840a18a4b002e1eec521899d07fe08b429089b702e606fc4be419588fa11dc19c414381be005c0a18a430f7e29243288a3d01be002c23e84770c8a29142038a3f0a5615ea0bcc645148a002c2998a3f080e14ec51e41438a560972099c195002e04cc3dd802101be050c5278a4309d2005c09987bb01be050c521817903c625720bcc143037a05ce00e847d02f2037c4db8a2b0eaa26743ca81c08287005c09987bb0042007c0098019003a050c0408485240602844fa4143802e1eec0a1847d003a07940f681eb02e6253c4b8894b03d2018c4ad41e9802e1ee44b582c30eaa0ddc1d8835b111650d435886b512d2092c4ab4143934a07b44a6413381be292c0f4822281bb133c07489ac80c70f0443d402181be005c3c68063010204cc19b81430f4a292c01080dd03d307b44b640dd802e1e9406e83f1071627f206ec0170f4a28943a8873308fa007451b83b3135a05dc06e89e30c7a19d206ec78506ea1c4c16083230456283c12280dd07e60efc4e2835b02ba222c0179179100e06fc3458111131229b428d8a7881bb0b04182833f131203a4a41886f01ba07a4899422b86460dd416083bd0d66082454b833f048e2624074948310de221c899835b03d3043c4e28a790b3606ea010c06301be005c0a187a514961e34040833504560a1400b87a5146e11f400e89ad02ee0fcc3c283bf004227144c481bf03d10a1619a83bb07120fba115c0170f4a11f400e81bd03ca27140b989ad03d228dc1dd838907e907a63a8837703830d6c0ae84b6828709743c6801700c604cc19b823301be29340a1872d0282020419a81c107e5050623f847d062e0eec0a041c183da25ba0a1c0631546037c52680170f1a04cc19b8081144e0c9c3868143067a18f454c864915225204490892311ea44dca498a11077a21542ef836b13160b7407489ae828727940318a2701be293400b878d0286) (q (ReplayFast.packedGroup 6 0x8cc20184010e361c0c3b28a2d05861d3c3228a570c720bb2084c063097211dc00981ed07e2031404fc399013d03ee07d865314b903ee31e8063008e297c0758a5701f628f40f6867481f71c2400b825b01f60cb43d8874714c2248435a88f529262812075c06309721a4c021407d821229b2031c07d044a050c075896100fa08cc03187250dba08b41698016828714ac0f2410994ba101c54740eb89ae002c0758225028614e40b08108828703ac11281430a3e07140b084d7045a002c00b8967049a101c3d88a5c838b0894031840107fe1d7c8b64161845a005c15f807d00c61c8c113414381d6135c03e822503ca150a075c22d044a14d428e853701d60cac196898881d7018c07581430e46259a0a1c22d00fa005c0a187b10c8e2a3a0a1c07d0466018c36e8647152503be3918727143d03ae0a180eb01de03b44ba40eb828605844c480eb1359058611680170f62071403e823300c625ec0b0898c838b03ac4a6414380fa08cc031814312da071411a86dc838b005c11687b112e1050e4b68715045a1d1c4919137119e52641bc8143134501f600b822500fa018c009801d04de25744b5895904d21f1c85a896d129e14ac38d853912c21b744a58103061a03b40e292e70b9233a2051c229014509be03182c90e4e1b74134426d883e3a5a134c01700fa25744b587b512e1097616487270e05095e39c8882849f1f2c00b42458f92005a112c225002d08ae20183fd0d261872112c07d045625741128964817b02f45218a4b0f8a2922115c0630e3608ac4b2415582aa107452142358e4e2562116c07d12b908ae03e895d00c61f2c3db896b044f0dcc4b842258f9225b20efc0431e0d04ce5208585149d02660ef89e680fb04cc031807d12c211dc009809908fe100c00f8019003a15c49018225062e0c34985829d12a90896099806300fa2584392801707da0c0c1a086dd12da1ebc4b841338266018a111c30b062e0faa110c2210f661eb45424221859e2a0a10fc71b0db908463d9801683d71c9436e41af887e3a7a0d0c36122b1047e3d687c5151101f603e80630806007c00984010032007400b811f0e761d7c1e081af240607ac4b581a10f8a1c0c38d896c83d7018c3af873b0806100411986b10e0625a4391871b0e4e259c4b6895911d232849f841af80c6047c85a894f280a258c08883c125ce16043af873b00fa100c20081a10e061c6c0d7896c8343018c18183ed02670e644aa411f8016005c26b847f12e2047c4b2813312d61eb44b68535021204e631986bc8267135c08f8965001601f4031840307fa07944b6833102721c8c349861d0c8e18c4105895f12d204cc1238921125223d4427824f04d904e626b811f12ca002c4b381090342255c09c94930c7625a209cc4d703ca25b403188f5124204e44aa894b073213020d0c4d703ca25b403e870b04b6018c1de8225038225640d0894b05be451c42f41e58016191429a8108823f002c00b87af0f6625b44b586450ca2042203ec95300c6047c119863d0ca619d400b896d00fa079436e407d92e21ebc03e8964823f254c26b806308fe07ac35e86410c6e190c084811e83d708d419e806300324b9c7ed83f283cb018c39387230c7a457435a836b073227e44f589e9132a27dc193824b027e1a7411341df83be162c4d941df8b02161409089d88393455c01041c183d643220dfc0431dd906864a989590426259a0cec40308020b245b2419580864212090c40107fe048428940df81be011c5264021808e008455341798b0e29f20b9c43f0fb505562d883a282871c2c5574141852a179a09fc7190d1504e6199819c82671c2c13940e9890e17da027c2a9009d011e3b9804681c309a42b740b9858e0d4a04ac27d08e901be0bd82fe80c725bc023c22300de14dc02381330042018c04a898d14020fc40c9838b04ae26c41838a3a812b018c0c980b9008e04cc1f880e1012a0e2c12b894b12b60c1c4a640e1827227f4023813301721ad48a0833505f60c7c383804702660fc41b5806f017218ec323874713ee248449188f5226e03844ef94931399038645688e905b62882031c063040a01bc05c8139008e04cc0108aa513920efc1f883f306d60cf419a89e71452191c8a4821315250376440804280c7011c099802100c627241df87850639018e02380b900c604cc8a083f1066a0e9405082b0817305040238017027201bc0998a9d01c2185c1f880dd00ae03a408680b9052a12d406240e980de04e40058017017212d402140e18272011c00b8021027e0f0409983f3066a289419f898907e20dac54e810d071626b451b80e90eaa133c437888706b6271405280b880df04e402381330042037c00b80e1027e0f040a18a5d07e60cf419f87491312016c06e806f141d037609c8047002e008409f83c102660fcc19a8a25067e262406f833d0e920c7c1f8836b153a0abc122826f109a44dc06e414381c2050600b87b9008e008409c813f078204cc1f883f306d60cfc19a898714464fc44919137094a03a4267413f954a1ee455040e18272011c0998021001608cc070833d05f618f410483f3154a2a6c50983bf0776050439887070496272451d8649049a1cb451483270d0205e2070c139008e04cc09f814301c2278c383914107e20c7c19f833506d625dc4e78747124644dc26780e91321) (ReplayFast.packedGroup 6 0x13ca084c0df08fa028c258806281df03bc21e84431d3103be0d7908e8147028c02140c381d613cc10d87b50499028e05180a58cf6005c23e801300d2029401b8aff29da34841f1899d02fe05f40048b6d19a1028e03582f500d600848c980de80eb1edc126406b8146018c00c801700ea16f408a81ed00d606c419e81cf077e02ba035c0a3002e01d42de811500c607b4052806b002e045403185bd03da008428683f10e46100c1fe801f00260e641cb85cf22510296181830d07e501d603580a300421a4c03a804280fb26c44d687b1133901d603580a300421c8c324822b0466005c03184b901a20294185831707da0e641cb94d680d701d423b80a300fa042425d823300c603bc0618017014a0344185806a81df01d403e80a308ee03bc25d81098ae20082077c0750146018c00f8013046612e400b802101a2029439e830b062e0c6432f83ed05020e641cb823c814b028c00b80d10042018c2018401023e1e041f881e70a8901d60518075014a027a03ac07501de028c031847f02ee07b4084866303621b020bbc07500c605dc0f3817980c6004c0628b9d07e105de0e1854501de028c08fc01701f204561108aa5023e2a8207cc06308fa100c20083ff04661e041f881e10b56144c184831507d901d603e80ef00ea15c40bc806280eb028c0528075013f034400b4075814a03bc03e87250806100403a87030eca028c031847d08ee004c00e80f90a36079c19f85a702ee045410484cb013e0fc207cc0a501de100c2008075014611f4009801907fe020c2a287811bea0c541df85ab0a25029603e857101dd01d603e80ef0146018c23f82330cc601d436085710622028c23e840107fe03e4052806282f31cf422c81c28223044454481791391044608889bf0b0a26f2088c58b0b2629ca07cc5ab0d1903be051802080fb03ac07780a3049a01f403180170f5e03dc25c86d3008503be03e80eb014609340c8821a8147067405180ef01f2018c06f81110782073a0d0cb9106ad067607780f9027d044606f833d0cc5043603181cf01bd03e60868571002e03e405180ef01d6086c3e3807c821b03e41e780ef017a005a07cc73b0ebe051c05180ef01d6043407c8a1f080e286c2b88111002d051e201840104b9044651187c51439043605180ef00c611fc23b8a9d00fa292c0f583c1060601a400b86cb039e0fb425d83990d461fb207cc75f014603bc07580f903d6086c27983c1002e1f1407b94030382150a07cc32700d20c3418180a301de018c23f8477002e04441f68399039e1a8c25d87ed0d9627ea051c0ef0e76018c07c875f02860674181830d014604345118327028e29241f686f906d6261c37289aa828f03e40a180ef0ebe0c3423b81470b8e12ea0a3c3cf028601a4186875f002e1e8c05e83e30b922bfa086c0a3021a1f1c00b410d821a03bc05180f902861cec3af819d142e0c9c00b8111861a1d7c05e87a3216a16642c089b7148204444698571147d043607c8143061a0c0c0778063039e043400b40a381f2050c034830d060603bc0318a9d002e028c52581cf0219028e391840307fa0acc4f180a313f9043603486cb08ee12ec3f6869b078903e6077810d0342037c03181ed008e2a8c1f8804700c607b41e082d108fe11dc1b581c50d4a079487d814701f2271a0f2c3fd070a535c13d83f281f30c9c23f84030b02166453d81112292234c1058a6f0e5203e20e2c04700c607b41e0838b0df21e144d782051472262c18382ef138d0686077813f890a005a086c047144e037c19a83c101de018c00b848503da0fbc1ca810c81df03bc09f82330286063e03180a102c3011c4ff413f81de011c03180a1027e27fa0aec06308fa0cd42589140827f018c07780a1046603ac0f5818e81df08cc07580df0d6a1b740f581430e0a01f4279832d01de299c50386b114d2092c30240ef81d605841968705080e03bc3a38923226e04fc0ae41618e4e0684203816114350686077816186f205764d08407134d050e39186dc81f708cc0d040eb828608cc07d80eb02ba05840d0c21f01bd058607580fb147a29541228a5c82bb28f452a8a610f6e005a0a1c0fb147a03ac52a824f14b503ee0758a5500c611dc00f8013003200740b0814307821be400b81a10976296c07d82cb060601a451683f30d9e07843368d21137205742e141a184661b74392871b0a8d050e0b080eb14aa29840a180170f5e29741a08639071e0e644f8414394c203ac52a821114b503ee36e80170e361f1452e40eb81d6296c0a18a5d01f629840c8c7ad002d03ee0758a5b01f6050c52e8063002e1f1c51e81ed05f5050e07585b103422984023852b0322297c29c8142834303ec3208a590e6a0d140758a5b00c6011c52f853912fe005c326851f0f6a295c5298a3d021e07b40d881a107e6281450c83a70496524c16086c281f703ec0b0c04714bd03ee07d8a5d01d6296c2d8806308fe14e400b852b0322050c53087b5147a07b41a082090d81050e00b897f0e36296c23b80130dba0b2418680690a9a286497386cf01da0f0c67d40fb81d61d0433180eb14b6018c00b80470f8e1eb452f8a3d14c21c8c0f683c10dba0c0c1f940eb81f6050c52e8063002e011c52f80eb13e2197c3588a610f6228f41cc86ac828727542d886450a3e064452b8a530e2a13140238a5f0e72))) (q (ReplayFast.packedGroup 6 0x135c087825b04be099c47486a308ce050432e88ff00f2025c1f88535103e0f4c61a40c1807e126422083fb010e038ca2d939d05c2230446288e90be6083c454919911ee502c4678355155d0086052803b00421fbc45490770c3e0994a2d86c7001619c415384f8814b02947de80bd9a7a0262052c03b014a02f406086cf25d63f1a060c44100ee4bac76640bd8cf602f400280c101871b3c6af93128183126422080e328b6098403b80a31da102f601f84411f7e3b3404687fb233650841209320814b00ec97e80a50d9e033a052c4410932038ca2d82610cf6028c0f78fbe81474e7485182e0814312f4a7f409f83fa19ac43093e8813b010c7f4403d801619c42498481261900ee6a780051f9a00ec2218fe3007a3b4c0468803237252cc7f886cd091a4fac27585e50c2218047cd868917924bfc270403d8076110c7f1843b013a3f047e6826525fa429c7f885e508b900ee04e8fc11f9a099402b849f00763fc477186cd1fc600f476980c523365344873403d9f9a3fc43668fc116aa174a01dc09d1f823f341328d4d1a92015c24f809f1da6031404681fb10061fec8cd91cb108e1f8485880030072000401d803d042a085c38b8325015202ac0c982a121ce4b5414382b50d9e11cc33783a906da067c0b49522813f002c2928fef0da6125c3388fcd1a9e001486e867f0d46119c14a84d11fe60fc47ec86cf07ba16cc622409d95f23f8c6058d4f013300149894081a522430203ec2c5058e1f5203cc39b05e501ae7688fe722263cba031c0432085011e0c0888728fd008622080d8803f014c048401788824432009c73f0a79002e0058013002e037a00ec4990dc236cc214401989322bcc2544017808e007400c8013002e2a8c00f852f002611dc25d8108803f004c00c871f06821ce40318233247a00840e4876b014205741d240178e82004c00e801f002e063c040401f8e8201e400ec0190a5614a403540198026018c00c801f03da00740b04079802604fa00fc0790026007c09f4079802600641a083c1021a15e200fc01900c60284023801313fd00760e283f080330084009c01900261194035401380fa0064031847d0806007c00984010e721c6c03c83410132027411984b90ca619143c080f907da0fc405285a70bfa0efc06081e7053a08ec08882cd003a3d0204ed399003102661fc86dc80f3006403c80fb273101e600c806308fe005c03c8155096a14ac04e407980f21ce404c407980fa005c2ec807900321dcc03185cb02aa1b1c3298645014a02d414e809f0146096403640a5803211f42fe8446813f007c009823b053a044c0518ede80fb0064031807d096a01ac39c82890032018c03e84b500d614ac00b84b908fe0c0c18686a1039e4b9c04ec139018501f62bf801880f30b2c3b280ee803b082c05e942502250066021809d0032007403e8079002e03442358178813b0064328801d013a029417a409d80fa01e408a8016803b01f4208807d00f20064031847f08fa11dc201801f002600740fb852f0a2e169c04e81e122b2044400b811504661954323823b00861a5c98581131af1027603e8079013d01f603e8019013a0e6c29485370026007406e80ff0b59037600b807d003214d404e8079066a04842de409d80fa007400c8537002614a407f915900f2007c00b85350b7a027432386550471027639382c90806100417c82f706161e0203ec07d0efa010a03ec0dd0032018c009801d01ee01f411980690a6e03f429480eb013a33ec67380050a1e078c23840eb803a004c07e8233134226644d589750a1e03b467d407d81ee03ac03c801901de005c03e85bd0a6e14a408e86550c8e027408f81218d2e010a08fc39d003e004c11d80a302263ce207bc2cb01ba100c200836906ce0c5c3c040dd88fa007400c80dd268103be39c871b247903ae02187890d5a018a05ec40307fa1782051c1ff13d90266119833a80f3010c00c806308fe11dc04c80790c9e195435180a30e760a22051c25b0cf60ffc181830f006e37b4642828105260bac66840998032026423580190a6219ec0f580370e761d7c0a3827500ea01a420184010e4a448464280a30a5e09944e889cf12ee278c19286e908b5026600c80990a7614dc3698063002e02f41e086f8814719ec0a1869b00d200dc64282651395026633d873b0ebe051c009801d020602640a1869b006e33ec4f989eb01da25e204cc73b0cf611fc23b8403013200dc98540998e761d7c0a3809902261a5c00e8013020611fc201930d0f120c0c186806919f6005c00483ed05ae0f7450b40998e761d7c0a382750cf611fc23b8403261601d601b8d708033047c00c85cd01450066035871b0e7205dc91e876507fe03ac00c83b70146018c03a80ef013205540f081110a32104204cc0eb07fe03bc1db80a300d6018c32986450c7202640f081110a3204dc126858b01ed026604c81f30a4e044204cc1bd00c6076c0908099130629cc5188a8113b62a2402d832f0e6e043c09d82c30766091c85f409987fe16cc04c81330f6e263453e8a9b00b609b203ac06b01d6018c23e847b0b5614640f081550c8a01d200cc06b002600640c880830ca611fc8b5419182a6028a0bbc0a300d603ac1ff81a102a608cc23f8013003245ac041411f80d6042438d80a301d6018c1ff86dd016e068203ac0f700ea) (q (ReplayFast.packedGroup 6 0x4d7c0c9956f0cd2049c3a2810d099241ba088c5b51986331c220803f159a2d04a528135025a230c4628857233204440304147800a155c2e091f5028e0606246815589d6117c9f5800b08261804219800f0db5051e8fa84990282388c0a38eed00fe505c46488cb239620f478683e32ada0a843488193036a1d140ea4141959a3bb208ec11d0281048603c8005093201ac6708f0b091a13ac891845f26da4fac71584131d7218043088441007e003c5f18bc90fde4fdc454812124c501ae24986710da603aca0e806a827304e47734079818601e42dc85b51e3e037c7904079800a10f424f86e11186227c20585e50086124c33886d3283a1a7c3c4807880d701e45b0806a828f16e478641419dc21234891936d1c3e2fb4755413f85ae30e209cd4b31dc104865af940a81fb3a447408e4702aa048205fc0190046030c00280fd027202fc00280c301fa04e424a8499223a04fc0a385b502d205843669417028205e6461919702ef157424a920100ee31ec33b867922220a0c93a41418b6a4474a0b9015028105a65808e3682c344740908d8d0279051e6ec813d1d2104fe5668f49208604bc2da8b40817f4474277922909320fec05f813f028e16d42a78161249e505a0b0d57f024105562da941724d255420a3d57f1d2102fe914849907f6110401f8acd20863e3405f94a48273170424a809d0cee155c8fa8679026d03fe01d8f6281fb030c002911d1ad204e480d85b501fe3cec09e80fd1ccd03fe24c83fb09de55fc9148e671f0e400407f93e6827344746b48495013a002c33b813785064a32099c8a121e103fe2a7924e804700140a380ff02ba2d2c891846b004503fe01f8441003204dc0a3815509320574099813915b21fbc454940b09f6447456c87f50f3604bc0af80ff2111057e2e08817032655bc846415d800a050a0aac00502aa44740a18de1027a3a4a0aac441007e00640029183223a050c844904501ff16d407f908c826f001488e8147026e35a40434147800a127c02181438ce21b4ca0e8086828312545808e46827f55fc723413ba23a3e9a09cd11d1ec104de88e901c82674474822412b8b6a0d3202ac10900aa0132091c4950139048688e8e74823f473c93540ff81fe2b6208ec6c91dd104563648e2c8047008c6f093c6813f01f404f41138e6a1cdc212411184be027a086c00f032d04261ed8aaa81ff36e45a640fd825e2d0203fc04508d655744888277000a049407e402f854255b200cc019005e396c6a78005093e01fc0218fe30052118c246891b0826184430084e70a1603e203fc02f1a9e01fc00280e78da619c42499313007a01e42ff806b8f121a7a017c02f224600bc0358019011a200c8dc80e70cd64fac2f284a30d0503f69d5804081cf52cc730400b8016039a07dc00b086903e6005842e81ef002c2b440ef80161342076c00b024503ae00590dc81bf002c29240dd8016543a067c00b23b502e600593fc813b002c7ff40778016120a035c01900fe3874891802f803201fc03b800501863964035807f00ee027400c80c31cb23f2c366849909c200bc12d90e705423fac13f82771a8e16cc7f38041800a127c9d2921e805f01dc0618feb003201dc04e80c31f963efc04688030fc2472c8dc87ff0ff612642708e590b4a10ec3668d4507f616cc7f3866b03fa430488892d5281a011443e85ef0bd21dd43e182a105460d2c9af82bd02163cbc131802f017215443ec804106b101ae13e80271a8e0114027812b1b8a2c540dc81b3032601ac01740c38cf6302a05ec6cd29fd027603f8077093e07a476840998f12016203bc49f013a002c03b80bd000a030c21e8d4709261e2433886d30131030e0058499000a124c3c480591a8e19c4a7f86c70131016624c8058817b01dc03f8ed900fe002c3388cad000a1b4c24987890133120434f4077819e01dc7f48d47013101de06780dd093e010c05e843d000a030c03b40dd819e01fc76c807f195a026206cc0450255033e03f8005019e351c03c8fe8819f01fc24f80cf0086124c21e80770d8e19c404687ff21e6102c2f282970d45033e76c8cad000a01e600586d30926437433f807881830a4ca1b407f818243f400c80b11cb612640608b47000a31ac03f8e611caa1b3425588c3232e1b345aa90c080ff002c248807e8183033c95280c081a3032443540c18032001424f80c0819f0064002849f016203066358e59010e010a050c00b2586123420a84130c12142c2184087801619c424b90dd0da6149401e867f0c4e119c26f84f880771b243bb9465010d008624a9100803b230c46088c5113e4664205840900c2083c1aa4019807612642208019003a3f4c01080a11d9d008600c801d181644747e5401d803a1b3400c8d6c803b00eca5c803b2552006400e802115f23b32052d16709ee057c8e240218076006488e801d893211041fd8c0b1fd235146a093e701c6230c460919710ae22a4335911121824a1c99b940b0ea61c3c2ea87d28033008401d80a5003252cc7e54019803a1b1c00c844100163b3c10584930ce2159404687ff21e6102c86e85e500f30a5c266401d80324aa4767401980324bf47e54019809a002c2928fd101821b1c3388d3b1a6e082c249803f093211042d9823f003a2d0400c88c31182231430f889f115246642058409281601843a685e50426) (ReplayFast.packedGroup 6 0x72051d201003a028c24a81ef288a018c2ae849f008601dc33280a5003a157424a80770cee19e420d84b30032028c0f7849f008651140318b8f017e3a4c0368de1007e04bc08383db03121fd43cd81d90506240a05fc41b003a12cc00c80a303de127c0218063171e126436684ab17da05e2052c495004205a47a980ff1ec1028e00e841b096602fa031c06325b60672031d2c5003b028c03180a5005a482c002801d0cf6127c0218f8d1a2200b424a92c3128218543538418814b007403180a30cf6127c20d80431f1a168405f403ba88a00ea03ec6270cee178a00ec0a300c63e4c0528063014601f40108f251f2607bc7c2803f07f64bf40268f8d0b660074370407d8146018c03e8f931c862b7c0ce40a581be3e4203ed2ad1c85018e0968063037a035c051813b288a025c0bf80a502fe00fc24c83fb01922f8c08a87f10fde01f43eb880b1152430ca05907705b21cdc26282490bb6188447b88ed0aa65132052d445012e19ec0108499093e0fec021944d1e92153c7a6802119de00b40028495014904b603181bd083604b4a2280be825b028c04b806301ae04b481e817b019206f4002867b093e04f4335835124c2489c150819310d504f66398e7b15b6051a09dc1bd033904b606b867b0146008424f8e330086448c7a44063a23a127c20d80190146035c33d812d28e6018a096c41b0032028c06b8069025a030c6c6813381664fec60285cd03f104b609680a3012e060c06b849907f65602096c41b0032035c33d80a30042127c2d080431e91047e12a848e820b16d43b0942d095d035e08f80d7037a106c0448079005a028c24a802103de3d3c5738615020a106426b8114823f035c0de841b011201e4051849f03de01ca06bd11d0836006443f80a3093e035c04b807301f312543c482950531035e20d801901ae0dac95680370146050c73e80f92011035e01080a3006e050c7a740a3a23a028a052c6150265028e24c80a50d9a12ac46491cb1186224442b91970146035c08f8057025a0294366841b0146006408f8bed00420572096d445005a1b3420d8019004204b41ed8dc1026b05fc09d411f8146029424c86cd0956230c8cb8857112223248e580d7026a5114002849f023e2b846d6813c82bb030c793411f8146029424c86cd0956230c8cb8857112223248e580d7026a106c00c83db08d6047a09ac67b0042127c09a86d5288a1b3420d8019004205ec0ae812d8cf6127c021812c82bb00b436683db1b8204ee12d90c106a21794a0681cb06fd04d60218e36814b4474052413384aa1062052c0a5026600fc02b80a3083600640108499093e010c7b08135025e2f8c3f787f511521e6ca0584fb02bd04ce051815c82570a0c83940a5814a035c0f79123020b10145a540d78836028c05f40a58146125424f815d00862c0474940a3a23a028c95680d710fe19ec24f80430149035e05180fd0932028c956849507f61b3425588c3113e465c460866b01ae4444a7b85490ee615f48d684d708123a42051c12b0146101409d8133014704ac95681051c9e3e9c05186cf1f7504ce8db92d90d360872095d11d10fe04ac06492ad093e04140218e93045e4072095c021093e04140218f60820b00dc0a140fd807e19ac24c83fb27ce1b3406b88c31182231407190ed0a9e154c2a89197115201f48cc87350baa4444a05805f0e1e2cfa07cc03f01920fec0fe822f0fbe025c3f083510f1e028206bc6cd07c102967d38e47159a3e1a050c183019207f41a887d9104249e2010c41b004210ec05080bf21fe008421d843d0882106c05080bf014a006424c8495122e459c8e184ef230603f40a687cf156902960f791c3253e3a4a050c4950056173417284ef029206da010c1d301ae041401091831f21008608280d701f2065c099819d000a106c00c8495122e025c015849907f6460c8218d9d014202940109526820b035c07c81970266067420d801909320feca5288c3100a04147c691c3014a4a1c010c5370a920082082c495122e34d404b403b812e19ac01d40f9832e04cc01b80d70322368482291c3238a067496180a50c122f2429b802081af074c0cf80d70d9a4f9c46191970341035e099819122ce1254015841b006e065c00c81b1122e01b41ed812b238613dc8e292c3014a182411881050a6e035c2bc80f9220634ac11187e2825701b47d3812b230642220d8c41b032e02fa0d7c6650139067e24c819f0d9a12ac46191970d9a068624c83fb0cd64a1c2a484ef1d49067e0c88197092a067448b957f00da106c00c8e4f02561cba0cec41b017d065e015920a826704cc0c8c02b03de106c90580be831f218c9f04147808639d204fc10f013d028e071945b04ca028a08ac03f025e04545f141359d263d847d386b9211104b67a98bed1d010486465883d1192472c24f86b723d655ba01dc03b00990476367908c822b4a149ac41119c8e2fb479340a388821264a2d8247014504362cb86652a6501e600c80bf024201e408e8019000a051c086848d2246117c9b693eb0bca180430881111c52318c5e480770cca0454a204111891a13ac209800f2232110424c8b41095204bc4608c9f11522f24a05807709f607d2086c14709323c242da81111c4611ac7769417118623244658857239620f47868eed0d9a011424f83e32ada0af4150825b243e)))) (q (q (ReplayFast.packedGroup 6 0x3d840208193014e4222033d04500ce01b408e80e280cf00dc6f0811912824114033811d24f5019e6f0806702fa044c7d3403d806e008413e860f0da6250482f803c80b3127c0218037087a005c02c87830efa008436989410ab5038e0c5927a805f124c9074017822a03bc07e81bd000a008400e849907f600bc071843d002e09f40138f0919923c2c027804501b237147588b150cd606cc45c40e3821203bc00e8499093e06fc36684ab025a3c3407e801d118223248e58109093e03bc0df86cd02423ac409a8021003a013c0178f09199203f40de80050932127c1fd84ef01b2031471180e30c3e041c0558ec3002a0e04421413585421ada090c01d0d9a03f40de802117da388c0228aeb024104b60778c0a805f03f40de800500420074017843d002e3324027802704fa0114aaf8dc4805f042407780fd0042007424c849f037e1b3425588c31192465c42b8891239604ec01780310d9a127c02192391df2511c76183db026900be09d84990212127c00e80ef037e1b3425588c1115223248e588c301fa00bc010411382e2537c424954e805f0ba401884990226465c36681bd000a127c1fd80431992330c09692872182013c2a8813d0bca4934711827d005e08ec9d2801b029504ee084849f003a03bc0df86cd093212ac46491cb01de03f40de80050042007424f804319923bb4758804f17da388c013827d008a55a4017410981de007424f813a805f1a440178f0c81df19c424980fd0042007430781090d8e1a7c30781bd0ce204fc1f88055000a037c077814702c216d45d541098042007430780fd037a19c409f8055000a127c20d80df028e05740af85b5033205840ea879b118e12bc22080d9021105860ae86710c1e04fc0bf8cc12625057e0108671003a183c09f80fd037a00140a385b502ba057c25786e1087611b4664931282bf066446188cb100a20f43b08ead086e3aba0aec49301d615746529312828f336498941418aba01da09fc2910bd904b691c8ec281fb045400e849f027e19ec0df841b0032173409f867b093e010c09693e7118a466446491cb0d9a00fc22081150836006400e80fd00be3b0c09381a507a207cc00a83cf251e4c6a096c13f0cf6045420d80190042007424f812c827f127c00e81150276124c33880370042250430786d30d3e1df43c1855a827b215c8cb866b21824a1c88893370e1e17542a989388277010c78541398b921e74347412d8086331466481191c45005e24f841b002d045657c802082230d7c0ba410d801e2c0a085c673040d042621d86192219041e2da88bb0a9e066408694f681ff10f424c87fb0ffe22a48cc90f3249a433483c84090816091c19785d50e2a40da06bd089013e422a04cc5cd0ded01e621e8098804301e4605802080f3007403c4085811a1ffc8cc87fb115210f4a1093210e2a126405e823680ff160c43e40798cf600dc035402180f2008400e8499083601fc034806b208a023493e88c3010a006405fc04d013f1b2445e408580fe400400e806900d6411404687ff23321fec45488030fc2362c6c6849907f6028c73a8441007e2edc8cd940b00be091c133809e80ff007424c83fb0836021400c800500d602fc06b808d10061fec93e91b90fc2230c07f81070b7242348458de31bce37a4366807f1ec6061c084836b0cd607f495b93e922224d8c43e85e90bde0a841a587550ef2042c2a88fa882130a7c1f881091701041e270811d095903fe046927d1186001403585b528aa138408e40d7800a01ac80e84e10b72407a05fc01d010a0014035841b0032126406b80bf0a2224642704085893e173407f846b008a054c05b80ab010a070c150825b0146359c3fe850f04a103fe00e849907f6035c288808d18f231ec40187fb00d646e43f08e930d9a138474a85b31d22155c17881ad02da38dc14d866b03fa4fa4888894510fa0b9c14682a10f86391c74081630d320fa45de40d79cce359c01d806b017f40742888e9280f3008420d93c92966448c03c80d71e9e39f405f891d0031035e22f848d09d6104c00691232966007424f80d7018a02ac14d82a1011a2bc440184410fc24fa473240d780d2029203cc45f091a13ac209800d27d6180430885e5224652cc00e849f00f200dc05f80c501560a6c150808d10061f8457884411cde324c5e492d50cca01da05fc037014b117c27593eb0c0218442e68013014901e604686cd06c500ee24c84410179008620d8079003a00ec6628cc900d6028c78580211c4500ee20d80790b9a007489184eb279252cc9f5845f258a004c3088601017e00ec09c8e2b1d723b24064822e817f173403480a480774b1489185cd003a00ec62f80a5979220e2051c0b7265a09fc10640638506113a01dcacd003a387c75f844101f9008e271844e804300740a08ee0803b007421e8021088201a40b04021803a10ec044841b00424ab4abc80788043007421e8441092a008424f841b168e31ec5d18e37007619ec33880df0da607bc0118e911d2a44942e686cf0b664c1c972869f052a1e0c26d82f9027d00ee00e8441004210f45a38e3708362e8c63d80890932127c74986cd0b1e006403c944509b60624335803b02220d446468e9480771b340bb8e95237216e4a3d401da40200742ae849501d6018c051849f0836051c03980a5003200ec09d40a58966) (q (ReplayFast.packedGroup 6 0x18e03b80c300ea005c49b8f13204a099483f806327d5035e0598fda8187127c03b804281470df410c407580ea005c49b903e80eb447424f802b124e030c00b904d011a49f446180d7278a028c25680750099035e49380171b22123403481548187249c06140d3926e005c74640cf8706007a05ec34b23e502de00b8e9a8147127c364804880971db40254077893e00aa025c76f00ed01060158042804b00ac89192ad004a010c6c68069014500960208025019e1b3c0218f0b002e41fc9dd9089093616cca2c40418086012c02080248097009402180cf08ae005c99786ab20f9010600b80bc804b00940219040804b4ab40ca81df008200942e68153008602dc99780d71ebe3e8c84188bf094100962e6815300f6024c012839702a2034a020c457019e00243bb86cb00962b0402092ce81af02dc7ab404ba65e034a012c1cd02a6012c01284550b9a07dc03d84ef0aaa20740e1801b0f02129c32686410bc5034e012815301a503561bd82ba819f4cbc015804980920132061c0171ddd02862ac92bc8093010c02480a1002e24dc84040bfa632373205ec4571e0902860218049210d027e00b8f048093027c02480a1002e426204fcbb9224601247908049296e4fac2f28ea7013e40c2024d11d0091025e21d840f09564a445cd92ab0af1012689180a10092005c49b8f148093028405e8017012e126c49380190092138205ec0a1017a02fc7168ee904ca005c78a86cd0ed217942e940bf817a028400b86cd124e409c74e826521ce117c150848d258a13ac9e488a50826064c00680ae817b028405e8017296e3c5205ec0a1012e126c58c80bc814f04bc03740a1a23a2be489193eb0bca3a8c78d902d013f09948d7409b825e0352038c01b00e1026628c8658812f427400b9097008601448e8908a812b04bca9d40378a0e4722015c6d30ce224dc33d802b006e50740a180e680e3003c03840878ac204e2042c6070215020e249930a80ff1c240704037806e37b203cc0191fd901d682485b3209501c6269807080e73c442d98f0e80e303b4289406d984630843de8bfc80d706cc58a40638bca46ba030c5b90069015622b8018809316e42da9096807b153c036402b805607bc01e801719a23354073402b892600ac2ae80ea805700f400b8049005635c40a1402b807a012407c803d0092015401594310285015600b803d009201546928d21010d015600b8055007a0124249800900c200fc075854907f6028467d8cff010d01866448c85010d015601e92010093005c668806a8083014c0c28f2a807b00f4024849301d61564997841b244206a428980b702a6173424986710da60264235820d0ada05942a2403d8092015400b86d3007a0104989803d011201aa02ac055011a1fec858820b0092022400b849300d603ac38086f30dfa1bfc57f82710aba018c3b08d2080ab082c044801701be38040354049809201a40448055041601aa02ac0170092366403493132009012602a820b0112005c0308405009201aa030c0550416022433d94b30ffa01aa02ac01700aa39ac6428c892625015602a806080db0d445f84055887e00fc1fd867b011a0bac99094210ff61ffc13087151152466408d8b770856493408784c5093a4e1c9b888d900aa0d52031ccff19f61c0a030c0170cf652cc3fe90191baa4c4a02ac203163901266e893031909010639e831b062e1ce46ba80950b2900f633d840d00e900ee0128045019e557c022955d024a2212013c04504fa009c0278dc4806b0f8c92b4021801201546d88fce803b052401a848d09ee20742e6825701f6026a00bc02115f2010400b801d007a00ec01f84410042082c24c83fb0ff61ffc93e88a92332230ca05924d00c2017c254832f048e043c135884b11ea443c31086e70cce01fc280403d807a00742208499008249f446184ab0092127c08e80728093010401b801d0882126493e88c3095600843638671283a4c4a020c08d002d00f600b803d003a00ec24c84410082230c25e84aa8083012400b403d807a007400b80490882005c010820b09321fc44558173219a41e4a05924d021e0cbc1238041012e03fc135943f0b3e2142020c0170042082c042403d802e01e4605401d8082007420d84990042005c0318e931cea00f421d86cd0092230c2568e95009e31ec63c809f0b660064748806787ca06b43d0906700b100f6020801d00c63a4c01e8e7480c70074020802118f631e49894041981619ec01b801d0042010463993128083005c33d8037003a008457a86cf192e4c4a00ec02101b2007201ec5a5002d007600e8563004100760208021004e005c20d8063003a01a47a48d8d00a606340c380450aba025c00c81a3034e02dc13c84f0803b00740388020803b010403180170042007424f841b003200143a2818719ea011401e843b2a6d00f600b85a50079018e061803c80b317344a089470f3a018a020c021007a005c24c841b00b210ec02085eb0032022c93e88c3017d010602c843b004217ac01e8499002e016421e8021003a106c00c843b011e49f44619417004e011413e80830b6a05140ab809f1bd2013c002867b2756010406b4059807a005c24c8613097a30ca01ed12300b200f46f0802104fa00dc0138017003a126420d8119009e011400c80670876020c0938145274e05340ab93ab162a) (ReplayFast.packedGroup 6 0x356085810d0122200c3fd91b923961f8485882b91bbe0aec045826504c20ea40b1866b04b21a0c9e087550e1e001c10185fb11d6221c899919103364dda047c07f0236023c068c25902c5023e047808b06e20ddc872408f8fc2438c401886501aa0242045c28b0cd6058a03fc11b02c619ac012810f011a200c8dc86830ff6237c8e582590ee60a9415182a101160434a66810707f612748de82010af203fc07e85b1011e0f8c27f858d057a01fc3e8408b823613ec0b1808d0cd6096440191b90d06022c15082a301fe023e3878025021e058c04687fb11521dcc044810b021a1dd4047810707f600fc24e91bd085a152c2ea934c811f009485693ed018a078c2bc408b82c6096408d808d1006472c3b982bb01fe0f8c10080fc802b00540b1403587c603fa00ac025021e022c3ff9199037a0224062801501f204bc01a93ed020e00fc02e80d1055a023a068c08910021e6c0de8c0103a100d6045880323960a8401a408f8116200c8e580358d6e03fa00ac089004a022c40187e1037a031400a800d006206ac03b401581120094087808b0ffe200c42387fb037a0314335803527da041c1fd803f002a1f640638c05243e023c0a78381020601dc16891d6811f03b407793a517fe04141ea80c2802b009404581bd0112031401a87fb216203b4077800703fa01dc602921f015600541c093a517fe04149c480c2806b0224012808b10061f840de80c505424fa403b80ed01de30141559367031d009690091230056010c01d802501fa00d40c3817d02e203e201ac02b0086448c900803b0236042401280fd011e20043cd8803239646e402280ff0d9644441a7803481632b8405890f7021219ac93082a1244e064c01280fd001223e4abf80c3029a052c06880f881e704bc079417380ae03e408d812f02d105c69a980c2825711b4095401388be12342e693eb09d61794300861100261b443434169821e01dc0838265007e01720b2c8032372123427590730ee64fac2f281af0d0d058e015810882c3491c012400587e20014577415fa98a00aa0aed4c5021d0126365804882ab2e3c0aa4157a0e250320aac48d27c64a040a0409d890e02720a3c1470121054e012810e806f157c01b402388be008a06ec4f50d4d009e06e8026822308e497d823c8043159c0884005800a00820a6c0052529052e00281dc828f00142c44145800a53e20a1c005190904fe0028c8880130014004413d800a334209dc0051e3104e60028e0c826f00147134135800a3b52099c0051e3504b60028ea0825700148154125800a427a091c0051fed04860028f6e823f0014829411d800a111208dc005208104660028d98822b001484e4113800a3a7a087c0051d1d04360028dce821700146e94109800a4212083c00520f50416002908281ff001484340fd800a3f9207cc0051ebd03be0028dd081db00146ea40eb800a38ea073c0051ee1038e0028f4a81c3001482840d9800a3f3a069c0051ff1030e0028fa2817f001472540bd800a3e3a05bc0051d2d027e0029048812f00146f84095800a3a8a040c0051cb901e60028e7880ef001480c4075800a40b2033c0051cd501860028fc280ab001479f403b800a3c1a00ccef1000b01dc0024017884e0e7a002c49f0086006401d8005002e115c83f403b893e010c00280451266015400c806700ea005c05f8005008a1b340468803100249f48e5879b1186515483e803b1eba061c030908080cf01e40334055800a127c012805480cf127c021800508ae019a03cc49516020012039cb21036a02f4a8e4067813e006689180058186001400c80d280c7096c0864019800a0064493804f2a01006600b8005124e00640318ba92a05018e00c8005002e249c0e34019818601d400c84e100c50066493800500c6030c03a86cd002e389463f8c8100ce16c40398019023e5404a50809725b101ce002924080cf005c00285a11cb6018c061807500ce5404a0b88c3232e3a642488c8118fe1b34a2191110bca1dcc8538b9b238a10ec2858e39020a15ec2ae8e4880cf001400b8c8118fe018c06180750d9a1b8c12a843b173612bc2f28080809f155c2e08838800b01e40278005016e030c03a801700c6127c4938f1109363c5403994171186465c0334079800a030c03a801700c61b3424f911d126e41f406c802d288a482c82e80790b6a51541ed88cb107a55447d090ff012a3d7206cd11d000a030c03a8017126e41f424d8dcb017e018c366901704ca42042d994171192472c15e83e307ba0064099905c800b479c05b8017000a013c6668ccb030100160618017092a51cc091800b000a19dc88e8dcd026d02de044808d009e200c8dc806780c6030c1298074809f030c03a801700c624dc782804f002e0362027c063018601d400b89371e0a0234400879b1006472c05b86cd093e2504070843b009e031400c90810b720f8cab682bd0542016c65580ac809f013c6e68dcb00cd0386046927d1186005c6e68dcb0d9a53fc85e91ff00161dcc09540b7818601d400b80630d9a24dc7829017011a200c8e58bad01b2038405b801881c3005c1f1908081b341f43559080816f1b34046880323962eb41e787ff233222bc150826509fa00e402e81270b920542031c93700c601dc05b40638186005c49b807720fe447403180770186005c49b8af920fd))) (q (q (ReplayFast.packedGroup 6 0x6400580e1000a038c0ad801f0ff60f54493809e803b0054a62848d003a038488e802709d600140128057037a038c00c8187018a00ac08b811f02b20cfc1a391c10ff642c43b080bd20ca2af45638773009a1f1c12c4027a98a0014071911d0032061c0128057037a031499f401d8b82123403494c50232095490a4015a98a046a002c01d000a01049e48106800b005400280150062014400e8027089600cc06688270c5e11349eb91c50002031431b863102ce2ba4593936700b62aca00ad2bf032e00d40218014806b007401389310b9a024c03d84ef0c52129c1648082806300c44938041023500c60158043124e000c023800b00fd007600e802b006900760278197003a00c400a401d975e0072018c04f0062002c20d804309de17340a4807b03ee50c42538257010601c497b8084809f106c9e4804f0086124c00584ef0b9a0524049816d0f2615dc0d4936f111d013e0cb8015807613bc00a40478086042201cc31b062e06ea008d1130326488405480ad000200e41508010800f19ac1a8854f0516216442d82fd104605ac0b78183000e015407c95770be2028a011c573004501166e48000806f1b2c1734001a98a000409b804f01d6011c021815d091a04b40128045006e044c02c866b00a61064007892707a202dc06780be80a70164023804302ba12340128045000204dc096804f01d601e401b807f0cd603ec0a1813f0bca4af48dd805301b60f42027c04f008e010c0ae848d028604fc02c85790c3649143b180a080b35314023804309d6057201bc00b006d013e01285cd0089012e0258368808f011c02284d90049011ea70802a804702e486f4001804602d40598000806f011c022400180020112011d0fd004605745a280428047090c0154017802e01b2008c08d10061ffc8e5919905764a0c02f400b802200e499781ad0aae037c2e284c3243a4ae42d780431752058c005803b023603bc07f86cb002a145c28d805d00b2013a008c0111fb602ec015804301ae00ec0d68fdb017600ac02184fd0542172404388250022058c00a80ef011a200c3f093e900ee25041414011835a17244128087006e018c95e81ad006e021c03185c9104a557c27e82a920ce004422f93950046105c23c84530c4e16a435a8098802317244128011257a01f4011406387f200ac3f69473027a0594046405d811a200c3ff91cb23320172027c04f00ed01761328bad00ba0f3c09381508093531408a4047a98a0092005c10f18f231ec04e8677090e002c14180e8808b53140404025804a0002017c0dd091a19dc0a040018056000400481bd00f2010c001848d005e04dc062809509d601140758187011a013c3fd8801022642c43cd8669028a064c2ae906502ea0e4c55b4045805606f401ac0432792000a017c1bd0056010c00184eb037a00ac0218b23000500060de8005004a000457c8066804f4c6404b4001804e06f4015804327920002013c027037a00ac021911d0001009e012813701d60dac0de81471006225416b8189012a0e1c015812c804b06f489180058082000e0018045005e03e40008077000a00ec01280ed004d0096035955f162a030c45f8104800b5114058400382c6000403b800309ae03f40878005288a00ec04688030ffe1f844068035008e030ca618024808f135c27780f901e6031c0038156806b511401d81870049001600280fd0012046c1ed81630056000c07f83f10eee125407b8bb302fe0624061937d01f1001601580c5053a0012000c20b0006135c07e810b021a07f408d802f01f2012401d8187012200ac0b188030ff61ffc400829b0cd61f849a188a9233220343cd93c105420a94151921f0326011c0878457020e00d4094846b00c604c48998811103e03d445888fb11ba0004065811d266e4e1a031c2d105aa44cc40888b1124223ec08e93f1266e1bc46088641181900d608d803503a1011e08d820b04ca011a024c0fd005e046c900810f04ca07f4105800309ae03e4097811b02c619ac02387f10fea202c42b879b26b24f0406182a1112601cc05781050326075c07f404781f204bc0b980e500c900be2778002805b07f4a068162804b13bc07c400381fa00940878047011e03e4097802f0012046c016807704ca0b5c02482150006001c02e928501e101260978845108e203c3fb80f100020172016c015007600b40608025002a00ec08d810f025e041400483db00de030c0c48109009252a4aa185b10ee615ac0ec80c7106a20ec8cb880b23961a2486182bd0bca0b44031402f823603f400a803b008e041404780f9014e030c012810f005e5114084804900ee03fc13283e3057a21a48cc893702e5029e012810f006a029a047c0fd002a00ec0238163011e002408d807f004a043ca22807704ca07f4068803505790346012810f00ee099443388691082466410a8e5f05a210ec080938b024e05a2047c11b020a023c061834d0b6e03fa047c015245200ea045c015007502263658162808f0054946803a802b0094044811b008e041404580fd018a00540be92070185022e07f811b02c6011c08286cb04b21dcc1a1404782361604023816300ff19ec024404781a20094087811b00fe023c06a81630012046c046866b100646e48e587e10d060ae415d808b27d24f042f2870f04b60ea403b8203098e17ec07c804711d5) (ReplayFast.packedGroup 4 0x531400a8001037a057c003804e802b000400d8015037a00445a28003091a13ac74293eb0bca04cc013809b00e9006e0af94c5008500460af8006801f4814021400b801601247d48f0d00223d8a000c04d02be001c0228053011a057c0228025008600c4014848d003e00644018001082a11b42f2934300c10016902800b000e00140218047020a00ec045802b011a00cc40191b9218217940108009053a00f406183d1001e006c08840218cd6002c04687fb01de03b40828937020e0f54061894100420a0a003c9510086015488e800310fe000c25980c300160414019803101660064002807703fa099401f810700a24fb448f81670542064c9f4800710b2438c004849505fa2404432804b042a0adc16883cf06b900fe0fe802b000612cc06180c9006202cc1fd803f0fb2216490d93e880ab01544a880470b42048a02ac951008606f488e800280a7009409a404f80ae0312000c461000101360b08000805300a400040418256011a01ac089002900ce03f80188063054c0014021834a0082017c005024100ae00280f8804f0014073402383e2001200fc02502450076a6280198082005600a94c5003a036408c8069003e006405e401f891a0f442ae8155005e050400780db083215f433b802280330054a62802b023e19ac00e80d90b42)) (q (ReplayFast.packedGroup 3 0x13c021800309d6123400c800b1d0a4fac22f829b0c021844209800d015602a400486cb15ee08cc35793f7028200e45e44009800a057ca62804300064fac2f2845f000e00640008123027600bc04d8040800b0044902815f001e004c0b18001003a057c007803b011a200c3f091cb0056002c01a85cd0046001403b829b0cd609640168bad006e1dcc1a583cf0f86005c0044013803a002c0af85a1014a1fb409e86cb04b21dcc10e400b82be005400594c50022034c09981250272023440191b90cd6004a005c01b01fe002c00a88fd1fd5002e00a801d02be3fac07f80230b9a13945c280bb0d8e10ec003800a802b) (ReplayFast.packedGroup 0 0xa057ca628043000613ac2468b43000200140af8007298a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44330 : (runProg 6 (evenMask 217) (s44330,get4 s44330 0) p44330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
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
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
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
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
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
  intro h2 h8 h21 h22 h38 h46 h52 h71 h78 h85 h88 h108 h110 h116 h119 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u119 (R u101 (R u71 Z2000 71) 101) 119)
  have u44 := (R u108 Z2223 108)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s44330 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3376,(R Z7502 u88 88),(R u1 Z9 1)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4368 u22 22),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5460 u22 22),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2570 116),Z6610,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z190,Z3577,(R Z7740 u128 128),Z190⟩,⟨(R Z1036 u88 88),Z4656,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1901 101),Z5996,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2774 u38 38),Z6829,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z508 u78 78),Z3810,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u27 Z1377 27),(R Z4828 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2193 u44 44),Z6222,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2944 121),Z6989,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z676,Z4088,Z676,Z676⟩,⟨(R Z1522 u22 22),(R (R Z5091 u22 22) u78 78),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2382,(R Z6450 u88 88),Z2382,Z2382⟩,⟨(R u110 Z3194 110),Z7304,(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3445,Z7531,(R (R u65 Z34 65) u69 69)⟩,⟨Z914,Z4452,Z914,Z914⟩,⟨Z1775,(R Z5491 u22 22),Z1775,Z1775⟩,⟨(R (R Z2616 u52 52) u55 55),(R Z6719 u88 88),(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩⟩,⟨⟨(R u71 Z331 71),Z3635,(R Z7847 u128 128),(R u71 Z331 71)⟩,⟨Z1148,Z4720,Z1148,Z1148⟩,⟨Z2016,Z6037,Z2016,Z2016⟩,⟨Z2801,Z6860,Z2801,Z2801⟩⟩,⟨⟨(R u91 Z557 91),Z3858,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1395 27),(R Z4861 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2256 108),Z6262,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2976 121),(R Z7035 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z749 u7 7),(R Z4156 u78 78),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R Z1549 u78 78),(R Z5126 u78 78),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2421,(R Z6484 u88 88),Z2421,Z2421⟩,⟨(R u119 Z3257 119),Z7353,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3489,(R Z7644 u88 88),(R u1 Z103 1)⟩,⟨Z936,Z4524,Z936,Z936⟩,⟨Z1825,Z5671,Z1825,Z1825⟩,⟨(R u116 Z2682 116),Z6765,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z394,Z3689,Z394,Z394⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4759 u8 8) u78 78),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2061 u103 103),Z6060,(R Z2061 u103 103),(R Z2061 u103 103)⟩,⟨(R u119 (R Z2856 u103 103) 119),(R Z6920 u88 88),(R u119 (R Z2856 u103 103) 119),(R u119 (R Z2856 u103 103) 119)⟩⟩,⟨⟨Z596,Z3881,Z596,Z596⟩,⟨(R u91 Z1427 91),(R Z4905 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2272 108),Z6309,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3052,Z7210,Z3052,Z3052⟩⟩,⟨⟨Z780,Z4232,Z780,Z780⟩,⟨(R u91 Z1586 91),(R Z5213 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u110 (R u108 Z2462 108) 110),Z6523,(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,⟨Z3279,Z7402,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3539,Z7692,(R (R Z164 u2 2) u8 8)⟩,⟨Z995,Z4588,Z995,Z995⟩,⟨(R u108 Z1859 108),Z5955,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u116 Z2698 116),Z6790,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z462,Z3750,Z462,Z462⟩,⟨Z1344,(R Z4789 u8 8),Z1344,Z1344⟩,⟨(R u110 (R u108 Z2144 108) 110),Z6092,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u57 Z2918 57),Z6949,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z628,(R Z4016 u8 8),Z628,Z628⟩,⟨(R Z1494 u85 85),Z5014,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2316 101),(R Z6354 u88 88),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3136 121),Z7254,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z811,Z4300,Z811,Z811⟩,⟨Z1623,Z5352,Z1623,Z1623⟩,⟨(R u121 Z2525 121),Z6560,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3326,(R Z7443 u128 128),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3412,(R Z7509 u88 88),(R u1 Z17 1)⟩,⟨(R Z878 u85 85),Z4396,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R Z1734 u2 2) u38 38),(R Z5466 u22 22),(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨Z2577,Z6619,Z2577,Z2577⟩⟩,⟨⟨Z247,Z3591,Z7760,Z247⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4672,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u101 Z1934 101),Z6000,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6836,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z512,Z3816,Z512,Z512⟩,⟨(R u91 Z1381 91),(R Z4842 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2198 108),Z6234,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2948 57),Z6996,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z683,Z4112,Z683,Z683⟩,⟨Z1527,(R (R Z5099 u22 22) u78 78),Z1527,Z1527⟩,⟨Z2391,(R Z6454 u88 88),Z2391,Z2391⟩,⟨(R u110 Z3204 110),Z7312,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3452,Z7541,(R u65 Z65 65)⟩,⟨Z922,Z4468,Z922,Z922⟩,⟨Z1788,(R Z5505 u22 22),Z1788,Z1788⟩,⟨(R u116 Z2623 116),Z6726,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),Z3642,(R (R u71 (R Z348 u69 69) 71) u103 103),(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,⟨(R u119 (R u71 Z1193 71) 119),(R (R Z4733 u8 8) u78 78),(R u119 (R u71 Z1193 71) 119),(R u119 (R u71 Z1193 71) 119)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6042,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2805,Z6901,Z2805,Z2805⟩⟩,⟨⟨Z566,Z3862,Z566,Z566⟩,⟨(R u27 Z1399 27),(R Z4865 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2260 108),Z6282,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2980 121),Z7179,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u71 Z755 71),(R Z4172 u78 78),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u27 Z1554 27),(R Z5139 u78 78),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2430 u103 103),(R (R Z6492 u88 88) u128 128),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3267,(R Z7361 u128 128),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3496,(R Z7652 u88 88),(R u65 Z117 65)⟩,⟨(R u27 Z951 27),Z4540,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u108 Z1846 108),Z5760,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2686 116),Z6770,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3694,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4766 u8 8) u78 78),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u57 Z2074 57),Z6064,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2873,Z6929,Z2873,Z2873⟩⟩,⟨⟨(R u108 Z604 108),Z3891,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1446,(R Z4911 u78 78),Z1446,Z1446⟩,⟨Z2276,Z6313,Z2276,Z2276⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7228 u88 88),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z789,Z4252,Z789,Z789⟩,⟨(R u91 Z1596 91),Z5264,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2468 108),(R Z6532 u128 128),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3283,(R Z7423 u88 88),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z173,Z3547,Z7700,Z173⟩,⟨Z1006,Z4604,Z1006,Z1006⟩,⟨(R u116 Z1863 116),Z5970,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u37 Z2708 37),Z6797,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z471,Z3763,Z471,Z471⟩,⟨Z1350,(R Z4795 u8 8),Z1350,Z1350⟩,⟨(R u110 Z2150 110),Z6174,(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u57 Z2928 57),(R Z6958 u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4032 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1499 u85 85),(R (R Z5058 u22 22) u78 78),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u110 Z2356 110),Z6364,(R u110 Z2356 110),(R u110 Z2356 110)⟩,⟨(R u121 Z3143 121),Z7262,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z821,(R Z4316 u22 22),Z821,Z821⟩,⟨Z1644,(R Z5431 u22 22),Z1644,Z1644⟩,⟨Z2548,(R Z6568 u128 128),Z2548,Z2548⟩,⟨Z3337,Z7450,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,Z7514,(R u65 Z22 65)⟩,⟨Z892,Z4416,Z892,Z892⟩,⟨Z1759,(R Z5470 u22 22),Z1759,Z1759⟩,⟨(R u116 Z2581 116),Z6678,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),Z3599,Z7773,(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38)⟩,⟨Z1139,Z4688,Z1139,Z1139⟩,⟨(R u101 Z1938 101),Z6019,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2788,Z6843,Z2788,Z2788⟩⟩,⟨⟨(R u27 Z531 27),Z3830,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1385 91),(R Z4849 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2207,(R Z6248 u88 88),Z2207,Z2207⟩,⟨(R u57 Z2952 57),Z7004,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4128 u78 78),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1533,(R Z5108 u78 78),Z1533,Z1533⟩,⟨Z2398,(R Z6460 u88 88),Z2398,Z2398⟩,⟨Z3221,(R Z7338 u88 88),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3463,(R Z7565 u128 128),(R u65 Z69 65)⟩,⟨Z927,Z4488,Z927,Z927⟩,⟨(R Z1812 u103 103),Z5550,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u116 Z2674 116),Z6750,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u71 Z380 71),Z3652,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1210,(R Z4741 u8 8),Z1210,Z1210⟩,⟨Z2053,Z6046,Z2053,Z2053⟩,⟨(R u119 Z2837 119),Z6907,(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨Z577,Z3868,Z577,Z577⟩,⟨(R u27 Z1403 27),(R Z4881 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2264 108),Z6293,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7193,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u71 Z761 71),(R Z4188 u78 78),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u27 Z1565 27),(R Z5145 u78 78),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2435,Z6500,Z2435,Z2435⟩,⟨Z3271,(R Z7369 u128 128),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3514,(R Z7662 u88 88),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z970 91),Z4556,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u116 Z1850 116),Z5778,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2690 116),(R Z6778 u128 128),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨Z429,Z3713,Z429,Z429⟩,⟨Z1307,(R Z4777 u8 8),Z1307,Z1307⟩,⟨(R u121 Z2100 121),Z6070,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z2881 u52 52) u55 55),Z6936,(R (R Z2881 u52 52) u55 55),(R (R Z2881 u52 52) u55 55)⟩⟩,⟨⟨Z608,(R Z3987 u8 8),Z608,Z608⟩,⟨(R u21 Z1455 21),Z4927,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u37 Z2294 37),Z6317,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z3106 57),(R (R Z7237 u88 88) u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4268,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1609,(R Z5317 u22 22),Z1609,Z1609⟩,⟨(R u108 Z2479 108),Z6538,(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3289,(R Z7429 u88 88),Z3289,Z3289⟩⟩⟩,⟨⟨⟨Z180,Z3564,Z7709,Z180⟩,⟨(R Z1015 u52 52),Z4620,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u37 Z1880 37),(R Z5982 u88 88),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u119 (R u101 Z2729 101) 119),(R Z6805 u128 128),(R u119 (R u101 Z2729 101) 119),(R u119 (R u101 Z2729 101) 119)⟩⟩,⟨⟨(R Z480 u2 2),Z3782,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨Z1354,(R (R Z4803 u8 8) u22 22),Z1354,Z1354⟩,⟨(R u108 Z2157 108),Z6190,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2933 121),(R Z6974 u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z665 u69 69) u78 78),(R Z4048 u8 8),(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨Z1504,(R Z5074 u78 78),Z1504,Z1504⟩,⟨(R u110 Z2367 110),Z6370,(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨Z3155,(R Z7271 u128 128),Z3155,Z3155⟩⟩,⟨⟨(R Z825 u78 78),(R Z4332 u22 22),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z5443 u22 22),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2560,Z6572,Z2560,Z2560⟩,⟨Z3352,Z7458,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3437,Z7523,(R u65 Z27 65)⟩,⟨(R (R Z908 u2 2) u22 22),Z4432,(R (R Z908 u2 2) u22 22),(R (R Z908 u2 2) u22 22)⟩,⟨Z1763,(R Z5479 u22 22),Z1763,Z1763⟩,⟨Z2586,(R Z6707 u128 128),Z2586,Z2586⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z3615,(R Z7795 u128 128),(R (R Z295 u69 69) u78 78)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4704,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u37 Z1959 37),Z6033,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2795,Z6851,Z2795,Z2795⟩⟩,⟨⟨(R u91 Z548 91),Z3839,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1391 91),(R Z4856 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2252 108),Z6256,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2956 57),Z7013,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z728,(R Z4140 u78 78),Z728,Z728⟩,⟨Z1541,(R Z5120 u78 78),Z1541,Z1541⟩,⟨Z2414,(R Z6464 u88 88),Z2414,Z2414⟩,⟨(R Z3236 u55 55),Z7344,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z88,Z3472,(R Z7638 u88 88),Z88⟩,⟨Z932,Z4508,Z932,Z932⟩,⟨(R Z1817 u103 103),Z5634,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u116 Z2678 116),Z6755,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u71 Z386 71),Z3665,(R u71 Z386 71),(R u71 Z386 71)⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z4755 u8 8) u78 78),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2057,(R Z6054 u88 88),Z2057,Z2057⟩,⟨(R u119 Z2847 119),Z6914,(R u119 Z2847 119),(R u119 Z2847 119)⟩⟩,⟨⟨(R Z589 u44 44),Z3875,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1423 91),(R Z4887 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2268 108),(R Z6302 u88 88),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7204,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u71 Z770 71),Z4216,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u27 Z1572 27),(R Z5179 u78 78),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2455,Z6504,Z2455,Z2455⟩,⟨Z3275,Z7389,Z3275,Z3275⟩⟩⟩,⟨⟨⟨Z150,Z3521,(R (R Z7681 u88 88) u128 128),Z150⟩,⟨Z985,Z4572,Z985,Z985⟩,⟨(R u108 Z1855 108),Z5878,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 Z2694 116),Z6783,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3721,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1326,(R (R Z4784 u8 8) u22 22),Z1326,Z1326⟩,⟨Z2126,Z6084,Z2126,Z2126⟩,⟨(R u116 Z2897 116),Z6943,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z612,(R Z4000 u8 8),Z612,Z612⟩,⟨(R u21 Z1467 21),(R Z4956 u22 22),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6330,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R u57 Z3118 57),Z7245,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4284,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1616,(R Z5326 u22 22),Z1616,Z1616⟩,⟨(R u57 Z2497 57),Z6552,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3321,Z7435,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z186,Z3570,(R Z7731 u128 128),Z186⟩,⟨Z1029,Z4640,Z1029,Z1029⟩,⟨(R u101 Z1891 101),Z5990,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u119 (R u101 Z2740 101) 119),(R Z6821 u88 88),(R u119 (R u101 Z2740 101) 119),(R u119 (R u101 Z2740 101) 119)⟩⟩,⟨⟨Z488,Z3787,Z488,Z488⟩,⟨Z1358,(R (R Z4810 u8 8) u22 22),Z1358,Z1358⟩,⟨(R u110 Z2162 110),Z6201,(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R u121 Z2939 121),Z6982,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4064 u22 22),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1512,(R Z5084 u78 78),Z1512,Z1512⟩,⟨(R u110 (R Z2378 u78 78) 110),Z6384,(R u110 (R Z2378 u78 78) 110),(R u110 (R Z2378 u78 78) 110)⟩,⟨(R Z3181 u46 46),(R Z7295 u88 88),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨(R Z829 u78 78),(R Z4352 u22 22),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5453 u22 22),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2564 u52 52),Z6591,(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3359,(R Z7467 u128 128),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3378,(R Z7503 u88 88),(R u1 Z10 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4380,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5461 u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2571 116),Z6612,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z191,Z3578,Z7743,Z191⟩,⟨(R u21 Z1053 21),Z4660,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),Z5997,(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6830,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z509,Z3811,Z509,Z509⟩,⟨(R u91 Z1378 91),(R Z4829 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2194 u44 44),Z6224,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2945 121),(R Z6991 u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z677,Z4096,Z677,Z677⟩,⟨(R Z1524 u22 22),(R (R Z5092 u22 22) u78 78),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2383,(R Z6451 u88 88),Z2383,Z2383⟩,⟨(R u110 Z3201 110),(R Z7306 u128 128),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3446,Z7534,(R u65 Z62 65)⟩,⟨Z918,Z4456,Z918,Z918⟩,⟨Z1782,(R Z5492 u22 22),Z1782,Z1782⟩,⟨(R Z2618 u52 52),Z6721,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u71 Z332 71),Z3637,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u21 Z1149 21),Z4724,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2019,Z6039,Z2019,Z2019⟩,⟨Z2802,(R Z6862 u128 128),Z2802,Z2802⟩⟩,⟨⟨(R u91 Z558 91),Z3859,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1396 27),(R Z4862 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2257 108),Z6263,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2977 121),Z7173,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z751,(R Z4160 u78 78),Z751,Z751⟩,⟨(R Z1550 u78 78),(R Z5127 u78 78),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2424,(R (R Z6489 u88 88) u128 128),Z2424,Z2424⟩,⟨(R Z3260 u128 128),Z7354,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3491,(R Z7647 u88 88),(R u1 Z104 1)⟩,⟨(R u27 Z938 27),Z4528,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1831,Z5710,Z1831,Z1831⟩,⟨(R u116 Z2683 116),(R Z6767 u88 88),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z397,Z3690,Z397,Z397⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4761 u8 8) u78 78),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2062 u103 103),Z6061,(R Z2062 u103 103),(R Z2062 u103 103)⟩,⟨(R u119 (R Z2857 u103 103) 119),Z6922,(R u119 (R Z2857 u103 103) 119),(R u119 (R Z2857 u103 103) 119)⟩⟩,⟨⟨(R u108 Z598 108),Z3883,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1428 91),(R Z4908 u78 78),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2273 108),Z6310,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7212,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z781,Z4240,Z781,Z781⟩,⟨(R u91 Z1590 91),(R Z5219 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u110 Z2463 110),(R Z6529 u128 128),(R u110 Z2463 110),(R u110 Z2463 110)⟩,⟨Z3280,Z7403,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3540,Z7694,(R Z165 u2 2)⟩,⟨Z1000,Z4592,Z1000,Z1000⟩,⟨(R u116 Z1860 116),Z5956,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2699 116),(R Z6792 u128 128),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z463,Z3756,Z463,Z463⟩,⟨Z1345,(R Z4791 u8 8),Z1345,Z1345⟩,⟨(R u108 Z2145 108),(R Z6098 u128 128),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2921 57),Z6950,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z634,(R Z4020 u8 8),Z634,Z634⟩,⟨(R Z1495 u85 85),Z5020,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2317 101),(R Z6356 u88 88),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3137 121),(R Z7256 u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z812,Z4304,Z812,Z812⟩,⟨Z1626,Z5378,Z1626,Z1626⟩,⟨Z2537,(R Z6565 u128 128),Z2537,Z2537⟩,⟨Z3327,Z7444,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3413,(R (R Z7511 u88 88) u128 128),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z883,Z4400,Z883,Z883⟩,⟨(R (R Z1735 u2 2) u38 38),(R Z5467 u22 22),(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R u116 Z2578 116),Z6620,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3593,(R Z7762 u128 128),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4676,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1935 101),Z6010,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2781,(R Z6838 u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u27 Z515 27),Z3817,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1382 91),(R Z4845 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2201 108),Z6236,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2949 57),Z6998,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z685,Z4116,Z685,Z685⟩,⟨Z1528,(R (R Z5100 u22 22) u78 78),Z1528,Z1528⟩,⟨Z2392,(R Z6455 u88 88),Z2392,Z2392⟩,⟨(R Z3206 u128 128),(R Z7332 u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3456,Z7543,(R u65 Z66 65)⟩,⟨Z923,Z4472,Z923,Z923⟩,⟨Z1789,(R Z5506 u22 22),Z1789,Z1789⟩,⟨(R u119 (R u116 Z2626 116) 119),Z6728,(R u119 (R u116 Z2626 116) 119),(R u119 (R u116 Z2626 116) 119)⟩⟩,⟨⟨(R (R u71 (R Z349 u69 69) 71) u103 103),Z3644,(R (R u71 (R Z349 u69 69) 71) u103 103),(R (R u71 (R Z349 u69 69) 71) u103 103)⟩,⟨(R u119 (R u71 Z1194 71) 119),(R Z4735 u8 8),(R u119 (R u71 Z1194 71) 119),(R u119 (R u71 Z1194 71) 119)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6043,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u119 Z2833 119),Z6903,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z567,Z3863,Z567,Z567⟩,⟨(R u27 Z1400 27),(R Z4867 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2261 108),Z6284,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2981 121),Z7180,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u71 Z758 71),(R Z4176 u78 78),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u27 Z1558 27),(R Z5141 u78 78),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2432 u103 103),Z6494,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3268,Z7362,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3508,(R Z7655 u88 88),(R u65 Z118 65)⟩,⟨(R u27 Z954 27),Z4544,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u116 Z1847 116),Z5767,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2687 116),Z6771,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3696,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4769 u8 8) u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u57 Z2076 57),Z6066,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2874,(R Z6931 u128 128),Z2874,Z2874⟩⟩,⟨⟨Z605,(R Z3976 u8 8),Z605,Z605⟩,⟨Z1447,(R Z4912 u78 78),Z1447,Z1447⟩,⟨(R u37 Z2287 37),Z6314,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z7230 u88 88),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z790,(R Z4256 u22 22),Z790,Z790⟩,⟨(R u91 Z1597 91),Z5276,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u110 (R u108 Z2472 108) 110),Z6534,(R u110 (R u108 Z2472 108) 110),(R u110 (R u108 Z2472 108) 110)⟩,⟨Z3284,(R Z7424 u88 88),Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z175,Z3550,Z7702,Z175⟩,⟨(R Z1011 u52 52),Z4608,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5972,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6798,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z472,Z3775,Z472,Z472⟩,⟨Z1351,(R (R Z4800 u8 8) u22 22),Z1351,Z1351⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6178,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u57 Z2929 57),(R Z6971 u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4036 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1500,(R Z5060 u78 78),Z1500,Z1500⟩,⟨(R u110 Z2358 110),Z6366,(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨(R u121 Z3144 121),(R Z7264 u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z822,(R Z4320 u22 22),Z822,Z822⟩,⟨(R Z1653 u88 88),(R Z5432 u22 22),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2551,Z6569,Z2551,Z2551⟩,⟨Z3339,(R Z7452 u128 128),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3432,Z7517,(R u65 Z23 65)⟩,⟨Z898,Z4420,Z898,Z898⟩,⟨Z1760,(R Z5472 u22 22),Z1760,Z1760⟩,⟨(R u116 Z2582 116),(R Z6688 u128 128),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z285,Z3602,(R Z7775 u128 128),Z285⟩,⟨Z1140,Z4692,Z1140,Z1140⟩,⟨(R u110 (R u101 Z1939 101) 110),Z6020,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨Z2790,Z6845,Z2790,Z2790⟩⟩,⟨⟨Z534,Z3833,Z534,Z534⟩,⟨(R u91 Z1387 91),(R Z4852 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2222,Z6250,Z2222,Z2222⟩,⟨(R u57 Z2953 57),Z7006,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z724,(R (R Z4131 u22 22) u78 78),Z724,Z724⟩,⟨Z1535,(R Z5116 u78 78),Z1535,Z1535⟩,⟨Z2401,(R Z6461 u88 88),Z2401,Z2401⟩,⟨Z3227,(R Z7340 u88 88),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3469,(R Z7633 u88 88),(R u65 Z70 65)⟩,⟨Z929,Z4492,Z929,Z929⟩,⟨(R Z1813 u103 103),Z5599,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u116 Z2675 116),(R Z6752 u88 88),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u71 Z381 71),Z3658,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨Z1219,(R Z4747 u8 8),Z1219,Z1219⟩,⟨Z2054,Z6047,Z2054,Z2054⟩,⟨(R u119 Z2839 119),Z6908,(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨Z579,Z3871,Z579,Z579⟩,⟨(R u27 Z1404 27),(R Z4882 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2265 108),Z6294,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7194,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u71 Z764 71),Z4192,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u27 Z1566 27),(R Z5146 u78 78),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2443,Z6501,Z2443,Z2443⟩,⟨Z3272,Z7372,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3515,(R Z7664 u88 88),(R u65 Z129 65)⟩,⟨(R u91 Z971 91),Z4560,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5782,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2691 116),Z6779,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3716,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1319,(R Z4781 u8 8),Z1319,Z1319⟩,⟨(R u121 Z2106 121),Z6071,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u119 (R u116 Z2886 116) 119),Z6937,(R u119 (R u116 Z2886 116) 119),(R u119 (R u116 Z2886 116) 119)⟩⟩,⟨⟨(R u108 Z609 108),(R Z3988 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1457,(R Z4937 u22 22),Z1457,Z1457⟩,⟨(R u37 Z2296 37),Z6318,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z3111 57),Z7238,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4272,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1610,(R Z5318 u22 22),Z1610,Z1610⟩,⟨Z2488,Z6539,Z2488,Z2488⟩,⟨Z3290,(R Z7431 u88 88),Z3290,Z3290⟩⟩⟩,⟨⟨⟨Z181,Z3566,(R Z7711 u128 128),Z181⟩,⟨Z1018,Z4624,Z1018,Z1018⟩,⟨(R u37 Z1885 37),(R Z5984 u88 88),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2732 101),(R Z6818 u88 88),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z481 u2 2),Z3783,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨Z1355,(R (R Z4806 u8 8) u22 22),Z1355,Z1355⟩,⟨(R u108 Z2158 108),Z6194,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2934 121),(R Z6977 u88 88),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z666 u69 69) u78 78),(R Z4051 u78 78),(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨Z1506,(R Z5076 u78 78),Z1506,Z1506⟩,⟨(R u110 Z2369 110),Z6371,(R u110 Z2369 110),(R u110 Z2369 110)⟩,⟨Z3158,Z7284,Z3158,Z3158⟩⟩,⟨⟨(R Z826 u78 78),(R Z4336 u22 22),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z5445 u22 22),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2561,Z6582,Z2561,Z2561⟩,⟨Z3353,(R Z7460 u128 128),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3439,Z7526,(R u65 Z31 65)⟩,⟨(R (R Z909 u2 2) u22 22),Z4436,(R (R Z909 u2 2) u22 22),(R (R Z909 u2 2) u22 22)⟩,⟨Z1765,(R Z5480 u22 22),Z1765,Z1765⟩,⟨Z2587,(R Z6708 u128 128),Z2587,Z2587⟩⟩,⟨⟨(R Z296 u69 69),Z3620,Z7809,(R Z296 u69 69)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4708,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u37 Z1960 37),Z6034,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2797,Z6853,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z550 91),Z3840,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1392 91),(R Z4857 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2253 108),Z6258,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2973 121),(R Z7015 u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z737,(R Z4144 u78 78),Z737,Z737⟩,⟨Z1544,(R Z5121 u78 78),Z1544,Z1544⟩,⟨Z2415,(R Z6474 u88 88),Z2415,Z2415⟩,⟨(R Z3237 u55 55),Z7345,(R Z3237 u55 55),(R Z3237 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3473,(R Z7640 u88 88),(R u1 Z90 1)⟩,⟨Z933,Z4512,Z933,Z933⟩,⟨Z1818,Z5637,Z1818,Z1818⟩,⟨(R u116 Z2679 116),Z6756,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u71 Z388 71),Z3666,(R u71 Z388 71),(R u71 Z388 71)⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R Z4756 u8 8) u78 78),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R Z2058 u103 103),(R Z6055 u88 88),(R Z2058 u103 103),(R Z2058 u103 103)⟩,⟨(R u119 Z2850 119),(R Z6916 u128 128),(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨(R Z590 u44 44),Z3876,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1424 91),(R Z4888 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2269 108),(R Z6303 u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7205,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z773,Z4220,Z773,Z773⟩,⟨(R u91 Z1580 91),(R Z5193 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2458 u44 44) u46 46),Z6514,(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,⟨Z3276,(R Z7396 u128 128),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z161,Z3522,(R (R Z7686 u88 88) u128 128),Z161⟩,⟨Z989,Z4576,Z989,Z989⟩,⟨(R u116 Z1856 116),Z5879,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2695 116),Z6784,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3722,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1329,(R Z4786 u8 8),Z1329,Z1329⟩,⟨Z2137,Z6089,Z2137,Z2137⟩,⟨(R u57 Z2914 57),(R Z6945 u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z618,(R Z4004 u8 8),Z618,Z618⟩,⟨Z1470,Z4980,Z1470,Z1470⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6338,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨(R u57 Z3123 57),(R Z7247 u128 128),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z808,Z4288,Z808,Z808⟩,⟨Z1620,Z5340,Z1620,Z1620⟩,⟨(R u57 Z2503 57),Z6557,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3322,Z7436,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z187,Z3572,Z7733,Z187⟩,⟨(R u116 Z1030 116),Z4644,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1892 101),Z5992,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2753,(R Z6824 u88 88),Z2753,Z2753⟩⟩,⟨⟨Z501,Z3789,Z501,Z501⟩,⟨(R u27 Z1365 27),(R (R Z4811 u8 8) u22 22),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2170,Z6202,Z2170,Z2170⟩,⟨(R u121 Z2940 121),Z6983,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z672,Z4072,Z672,Z672⟩,⟨Z1516,(R (R Z5088 u22 22) u78 78),Z1516,Z1516⟩,⟨(R u110 (R Z2379 u78 78) 110),Z6390,(R u110 (R Z2379 u78 78) 110),(R u110 (R Z2379 u78 78) 110)⟩,⟨(R Z3183 u46 46),Z7297,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z830,(R Z4356 u22 22),Z830,Z830⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5454 u22 22),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2565 u52 52),Z6592,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3372,Z7480,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3380,(R Z7504 u88 88),(R u1 Z11 1)⟩,⟨(R u65 Z859 65),Z4384,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1712,(R Z5462 u22 22),Z1712,Z1712⟩,⟨Z2573,Z6617,Z2573,Z2573⟩⟩,⟨⟨Z192,Z3579,Z7745,Z192⟩,⟨(R u21 Z1055 21),Z4664,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u101 Z1932 101),Z5998,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6831,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R Z510 u78 78),Z3813,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1379 91),(R Z4834 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2195 u44 44),(R Z6230 u128 128),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2946,Z6992,Z2946,Z2946⟩⟩,⟨⟨Z679,Z4100,Z679,Z679⟩,⟨(R Z1525 u22 22),(R (R Z5096 u22 22) u78 78),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2388,(R Z6452 u88 88),Z2388,Z2388⟩,⟨Z3202,(R Z7308 u88 88),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3447,Z7536,(R u65 Z63 65)⟩,⟨Z920,Z4460,Z920,Z920⟩,⟨Z1786,(R Z5493 u22 22),Z1786,Z1786⟩,⟨(R (R Z2619 u52 52) u55 55),Z6722,(R (R Z2619 u52 52) u55 55),(R (R Z2619 u52 52) u55 55)⟩⟩,⟨⟨(R u71 Z334 71),Z3639,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u21 Z1150 21),Z4728,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2028,Z6040,Z2028,Z2028⟩,⟨Z2803,Z6875,Z2803,Z2803⟩⟩,⟨⟨Z560,Z3860,Z560,Z560⟩,⟨(R u27 Z1397 27),(R Z4863 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2258 108),Z6264,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2978 121),(R Z7176 u88 88),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u71 Z752 71),(R Z4164 u78 78),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R Z1551 u78 78),(R Z5129 u78 78),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2427,(R (R Z6490 u88 88) u128 128),Z2427,Z2427⟩,⟨Z3265,Z7357,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3493,(R Z7649 u88 88),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z941 27),Z4532,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5734,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2684 116),Z6768,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R Z405 u88 88),Z3691,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4762 u8 8) u78 78),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u57 Z2067 57),Z6062,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u119 (R Z2858 u103 103) 119),Z6923,(R u119 (R Z2858 u103 103) 119),(R u119 (R Z2858 u103 103) 119)⟩⟩,⟨⟨(R u108 Z600 108),Z3888,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1429 91),(R Z4909 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2274 108),Z6311,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3074 u52 52),(R Z7214 u128 128),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z783,Z4244,Z783,Z783⟩,⟨(R u91 Z1591 91),(R Z5220 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u110 Z2465 110),(R Z6530 u128 128),(R u110 Z2465 110),(R u110 Z2465 110)⟩,⟨Z3281,Z7408,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3545,(R Z7696 u128 128),(R (R Z167 u2 2) u8 8)⟩,⟨Z1001,Z4596,Z1001,Z1001⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5962,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2700,(R Z6794 u88 88),Z2700,Z2700⟩⟩,⟨⟨Z465,Z3760,Z465,Z465⟩,⟨Z1347,(R Z4792 u8 8),Z1347,Z1347⟩,⟨(R u108 Z2147 108),(R Z6100 u128 128),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2924 57),Z6951,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z637,(R Z4024 u8 8),Z637,Z637⟩,⟨Z1496,Z5038,Z1496,Z1496⟩,⟨(R u101 Z2320 101),Z6358,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3138 121),Z7257,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z813,Z4308,Z813,Z813⟩,⟨Z1629,Z5381,Z1629,Z1629⟩,⟨Z2541,(R Z6566 u128 128),Z2541,Z2541⟩,⟨Z3328,Z7445,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3415,Z7512,(R u65 Z19 65)⟩,⟨Z885,Z4408,Z885,Z885⟩,⟨(R (R Z1737 u2 2) u38 38),(R Z5468 u22 22),(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R u116 Z2579 116),(R Z6626 u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),Z3595,(R Z7767 u128 128),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4680,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u110 (R u101 Z1936 101) 110),Z6017,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨Z2783,Z6839,Z2783,Z2783⟩⟩,⟨⟨(R u27 Z518 27),Z3823,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1383 91),(R Z4846 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2203 108),Z6238,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2950 57),(R Z7000 u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z688,Z4120,Z688,Z688⟩,⟨Z1530,(R (R Z5101 u22 22) u78 78),Z1530,Z1530⟩,⟨Z2394,(R Z6456 u88 88),Z2394,Z2394⟩,⟨Z3211,(R Z7333 u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,(R Z7545 u128 128),(R u65 Z67 65)⟩,⟨Z924,Z4476,Z924,Z924⟩,⟨Z1791,(R Z5507 u22 22),Z1791,Z1791⟩,⟨(R u119 (R u116 Z2627 116) 119),(R Z6730 u128 128),(R u119 (R u116 Z2627 116) 119),(R u119 (R u116 Z2627 116) 119)⟩⟩,⟨⟨(R (R u71 (R Z350 u69 69) 71) u103 103),Z3645,(R (R u71 (R Z350 u69 69) 71) u103 103),(R (R u71 (R Z350 u69 69) 71) u103 103)⟩,⟨Z1206,(R (R Z4736 u8 8) u22 22),Z1206,Z1206⟩,⟨(R (R Z2035 u8 8) u38 38),Z6044,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u119 Z2834 119),(R Z6905 u88 88),(R u119 Z2834 119),(R u119 Z2834 119)⟩⟩,⟨⟨Z570,Z3864,Z570,Z570⟩,⟨(R u27 Z1401 27),(R Z4876 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2262 108),(R Z6290 u128 128),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2982 121),(R Z7187 u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u71 Z759 71),(R Z4180 u78 78),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u27 Z1559 27),(R Z5142 u78 78),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2433 u103 103),Z6496,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3269,Z7365,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3509,(R Z7657 u88 88),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z964 91),Z4548,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1848,Z5768,Z1848,Z1848⟩,⟨(R u116 Z2688 116),Z6774,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3707,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4773 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u57 Z2080 57),Z6068,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2875,Z6932,Z2875,Z2875⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z3980 u8 8) u78 78),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u21 Z1449 21),(R Z4915 u78 78),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u37 Z2290 37),Z6315,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7233 u88 88),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z793,Z4260,Z793,Z793⟩,⟨(R u91 Z1598 91),(R Z5315 u22 22),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u110 (R u108 Z2474 108) 110),Z6536,(R u110 (R u108 Z2474 108) 110),(R u110 (R u108 Z2474 108) 110)⟩,⟨Z3286,(R Z7425 u88 88),Z3286,Z3286⟩⟩⟩,⟨⟨⟨Z178,Z3551,(R Z7704 u128 128),Z178⟩,⟨(R Z1013 u52 52),Z4612,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1878 37),Z5974,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6801,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z475,Z3776,Z475,Z475⟩,⟨Z1352,(R (R Z4801 u8 8) u22 22),Z1352,Z1352⟩,⟨(R u110 (R u108 Z2155 108) 110),(R Z6186 u88 88),(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u121 Z2931 121),(R Z6972 u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4040 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1501,(R Z5066 u78 78),Z1501,Z1501⟩,⟨(R u110 Z2361 110),Z6368,(R u110 Z2361 110),(R u110 Z2361 110)⟩,⟨(R u121 Z3149 121),Z7267,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z823,(R Z4324 u22 22),Z823,Z823⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5433 u22 22),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2558,Z6570,Z2558,Z2558⟩,⟨Z3341,Z7453,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,(R Z7521 u128 128),(R u65 Z25 65)⟩,⟨(R (R Z904 u2 2) u22 22),Z4424,(R (R Z904 u2 2) u22 22),(R (R Z904 u2 2) u22 22)⟩,⟨Z1761,(R Z5473 u22 22),Z1761,Z1761⟩,⟨(R u116 Z2583 116),(R Z6705 u128 128),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z289,Z3603,Z7788,Z289⟩,⟨Z1141,Z4696,Z1141,Z1141⟩,⟨(R u110 (R u101 Z1940 101) 110),(R Z6026 u128 128),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨Z2792,(R Z6847 u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u91 Z544 91),Z3835,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1388 91),(R Z4853 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2250 108),Z6252,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2954 57),(R Z7008 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z725,(R (R Z4132 u22 22) u78 78),Z725,Z725⟩,⟨Z1537,(R Z5117 u78 78),Z1537,Z1537⟩,⟨Z2404,(R Z6462 u88 88),Z2404,Z2404⟩,⟨(R Z3233 u55 55),(R (R Z7342 u88 88) u128 128),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3470,(R Z7634 u88 88),(R u65 Z71 65)⟩,⟨Z930,Z4500,Z930,Z930⟩,⟨(R Z1814 u103 103),Z5601,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u116 Z2676 116),Z6753,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u71 Z383 71),Z3661,(R u71 Z383 71),(R u71 Z383 71)⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z4752 u8 8) u78 78),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2055,Z6048,Z2055,Z2055⟩,⟨(R u119 Z2841 119),Z6909,(R u119 Z2841 119),(R u119 Z2841 119)⟩⟩,⟨⟨Z582,Z3873,Z582,Z582⟩,⟨(R u91 Z1421 91),(R Z4884 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2266 108),Z6295,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7199,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u71 Z765 71),Z4204,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u27 Z1570 27),(R Z5156 u78 78),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2444,Z6502,Z2444,Z2444⟩,⟨Z3273,Z7374,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3517,(R (R Z7666 u88 88) u128 128),(R u65 Z130 65)⟩,⟨(R u91 Z973 91),Z4564,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u108 Z1853 108),Z5788,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2692 116),(R Z6781 u88 88),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3718,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1321,(R Z4782 u8 8),Z1321,Z1321⟩,⟨Z2112,Z6072,Z2112,Z2112⟩,⟨(R u119 Z2888 119),Z6938,(R u119 Z2888 119),(R u119 Z2888 119)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z3992 u8 8) u22 22),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u21 Z1461 21),Z4946,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2299 u46 46),Z6319,(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨(R u57 Z3112 57),Z7239,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z801 u8 8),Z4276,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1614,(R Z5323 u22 22),Z1614,Z1614⟩,⟨(R u57 Z2490 57),Z6540,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3317,(R (R Z7433 u88 88) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z184,Z3568,Z7724,Z184⟩,⟨(R u116 Z1019 116),Z4628,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5986,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2734 101),(R Z6819 u88 88),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z484 u2 2),Z3784,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨Z1356,(R (R Z4807 u8 8) u22 22),Z1356,Z1356⟩,⟨(R u110 Z2160 110),Z6196,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u121 Z2935 121),(R Z6979 u88 88),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z668 u69 69) u78 78),(R Z4052 u78 78),(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨Z1507,(R Z5077 u78 78),Z1507,Z1507⟩,⟨(R u110 Z2376 110),Z6372,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3160,(R Z7291 u128 128),Z3160,Z3160⟩⟩,⟨⟨(R Z827 u78 78),(R Z4344 u22 22),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R Z1658 u88 88) u128 128),(R Z5451 u22 22),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R Z2562 u52 52),Z6589,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3355,Z7463,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3441,Z7528,(R u65 Z32 65)⟩,⟨Z910,Z4444,Z910,Z910⟩,⟨Z1771,(R Z5485 u22 22),Z1771,Z1771⟩,⟨Z2592,Z6716,Z2592,Z2592⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z3632,(R Z7811 u128 128),(R (R Z297 u69 69) u78 78)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4712,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u37 Z1969 37),Z6035,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2799,(R Z6855 u128 128),Z2799,Z2799⟩⟩,⟨⟨(R u91 Z554 91),Z3841,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1393 91),(R Z4858 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2254 108),Z6260,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2974 121),Z7028,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z745 u7 7),(R Z4148 u78 78),(R Z745 u7 7),(R Z745 u7 7)⟩,⟨(R Z1547 u78 78),(R Z5123 u78 78),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2418,(R Z6476 u88 88),Z2418,Z2418⟩,⟨(R u119 Z3251 119),Z7350,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3475,(R (R Z7642 u88 88) u128 128),(R u1 Z91 1)⟩,⟨Z934,Z4516,Z934,Z934⟩,⟨Z1819,Z5656,Z1819,Z1819⟩,⟨(R u116 Z2680 116),Z6761,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z390,Z3668,Z390,Z390⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z4757 u8 8) u78 78),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R Z2059 u103 103),(R Z6056 u88 88),(R Z2059 u103 103),(R Z2059 u103 103)⟩,⟨(R u119 (R Z2853 u103 103) 119),Z6917,(R u119 (R Z2853 u103 103) 119),(R u119 (R Z2853 u103 103) 119)⟩⟩,⟨⟨Z593,Z3879,Z593,Z593⟩,⟨(R u91 Z1425 91),(R Z4894 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2270 108),(R Z6304 u88 88),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7206,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z777,Z4224,Z777,Z777⟩,⟨(R u91 Z1584 91),(R Z5211 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2460 u44 44),Z6516,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3277,(R Z7399 u88 88),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3524,Z7688,(R (R Z162 u2 2) u8 8)⟩,⟨Z990,Z4580,Z990,Z990⟩,⟨Z1857,Z5953,Z1857,Z1857⟩,⟨(R u116 Z2696 116),Z6785,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z455,Z3724,Z455,Z455⟩,⟨Z1330,(R Z4787 u8 8),Z1330,Z1330⟩,⟨(R (R Z2138 u44 44) u46 46),Z6090,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u57 Z2915 57),(R Z6947 u88 88),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z621,(R Z4008 u8 8),Z621,Z621⟩,⟨Z1476,Z4981,Z1476,Z1476⟩,⟨(R u110 (R u101 Z2311 101) 110),(R Z6346 u128 128),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨Z3129,Z7248,Z3129,Z3129⟩⟩,⟨⟨Z809,Z4292,Z809,Z809⟩,⟨Z1621,Z5341,Z1621,Z1621⟩,⟨(R u121 Z2516 121),Z6558,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3323,Z7439,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z188,Z3574,Z7736,Z188⟩,⟨(R u116 Z1031 116),Z4648,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1898 101),Z5993,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2754,(R Z6826 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R Z506 u78 78),Z3791,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u27 Z1372 27),(R Z4826 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2181,Z6203,Z2181,Z2181⟩,⟨(R u121 Z2941 121),Z6984,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z673,Z4080,Z673,Z673⟩,⟨Z1519,(R (R Z5089 u22 22) u78 78),Z1519,Z1519⟩,⟨(R u110 (R Z2380 u78 78) 110),(R Z6398 u128 128),(R u110 (R Z2380 u78 78) 110),(R u110 (R Z2380 u78 78) 110)⟩,⟨(R u110 Z3192 110),Z7298,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4360 u22 22),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5457 u22 22),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2567 u52 52),(R Z6598 u128 128),(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3373,(R Z7487 u128 128),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3401,(R Z7507 u88 88),(R u1 Z15 1)⟩,⟨(R u65 Z866 65),Z4388,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1726,(R Z5463 u22 22),Z1726,Z1726⟩,⟨Z2574,Z6618,Z2574,Z2574⟩⟩,⟨⟨Z193,Z3589,(R Z7747 u128 128),Z193⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4668,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u110 (R u101 Z1933 101) 110),Z5999,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6834,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z511 u78 78),Z3814,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1380 91),(R Z4838 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2197 108),(R Z6232 u128 128),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2947 57),Z6993,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z682,Z4108,Z682,Z682⟩,⟨(R Z1526 u22 22),(R (R Z5098 u22 22) u78 78),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2389,(R Z6453 u88 88),Z2389,Z2389⟩,⟨(R u110 Z3203 110),Z7310,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3449,(R Z7538 u128 128),(R u65 Z64 65)⟩,⟨Z921,Z4464,Z921,Z921⟩,⟨Z1787,(R Z5503 u22 22),Z1787,Z1787⟩,⟨(R u119 (R u116 Z2621 116) 119),Z6723,(R u119 (R u116 Z2621 116) 119),(R u119 (R u116 Z2621 116) 119)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3641,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R (R Z1173 u7 7) u55 55),Z4732,(R (R Z1173 u7 7) u55 55),(R (R Z1173 u7 7) u55 55)⟩,⟨(R Z2032 u38 38),Z6041,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2804,(R Z6882 u128 128),Z2804,Z2804⟩⟩,⟨⟨Z565,Z3861,Z565,Z565⟩,⟨(R u27 Z1398 27),(R Z4864 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2259 108),Z6276,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2979 121),Z7178,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z753,(R Z4168 u78 78),Z753,Z753⟩,⟨Z1553,(R Z5138 u78 78),Z1553,Z1553⟩,⟨(R Z2429 u103 103),(R (R Z6491 u88 88) u128 128),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3266,Z7359,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3495,(R (R Z7651 u88 88) u128 128),(R u65 Z116 65)⟩,⟨(R u27 Z945 27),Z4536,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1845,Z5748,Z1845,Z1845⟩,⟨(R u116 Z2685 116),Z6769,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z406,Z3692,Z406,Z406⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4765 u8 8) u78 78),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u57 Z2070 57),Z6063,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2859,Z6924,Z2859,Z2859⟩⟩,⟨⟨Z602,Z3890,Z602,Z602⟩,⟨(R u91 Z1430 91),(R Z4910 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2275 108),Z6312,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7227 u88 88),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z784,Z4248,Z784,Z784⟩,⟨(R u91 Z1592 91),(R Z5221 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2466 108),(R Z6531 u128 128),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3282,(R Z7410 u128 128),Z3282,Z3282⟩⟩⟩,⟨⟨⟨Z172,Z3546,Z7697,Z172⟩,⟨Z1003,Z4600,Z1003,Z1003⟩,⟨(R u108 Z1862 108),Z5966,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u37 Z2706 37),Z6796,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z469,Z3762,Z469,Z469⟩,⟨Z1348,(R Z4793 u8 8),Z1348,Z1348⟩,⟨(R u110 Z2148 110),Z6170,(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u57 Z2926 57),Z6956,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4028 u8 8),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1498 u85 85),Z5041,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2322 101),Z6362,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3142 121),Z7260,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z820,Z4312,Z820,Z820⟩,⟨Z1635,(R Z5421 u22 22),Z1635,Z1635⟩,⟨Z2547,(R Z6567 u128 128),Z2547,Z2547⟩,⟨Z3331,Z7448,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,Z7513,(R u65 Z21 65)⟩,⟨Z887,Z4412,Z887,Z887⟩,⟨Z1752,(R Z5469 u22 22),Z1752,Z1752⟩,⟨(R u116 Z2580 116),(R Z6628 u128 128),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3598,Z7771,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1138,Z4684,Z1138,Z1138⟩,⟨(R u101 Z1937 101),Z6018,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2784,Z6840,Z2784,Z2784⟩⟩,⟨⟨(R u27 Z522 27),Z3828,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1384 91),(R Z4847 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2205 108),(R Z6246 u88 88),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2951 57),Z7001,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z694 u46 46),(R Z4124 u78 78),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1531,(R Z5102 u78 78),Z1531,Z1531⟩,⟨Z2395,(R Z6458 u88 88),Z2395,Z2395⟩,⟨Z3214,(R Z7335 u88 88),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3462,Z7558,(R u65 Z68 65)⟩,⟨Z926,Z4480,Z926,Z926⟩,⟨Z1799,(R Z5508 u22 22),Z1799,Z1799⟩,⟨(R u116 Z2630 116),Z6748,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3651,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1208,(R Z4738 u8 8),Z1208,Z1208⟩,⟨(R (R Z2037 u8 8) u38 38),Z6045,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u119 Z2836 119),Z6906,(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩,⟨⟨Z576,Z3866,Z576,Z576⟩,⟨(R u27 Z1402 27),(R Z4880 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2263 108),(R Z6292 u128 128),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z2999,Z7192,Z2999,Z2999⟩⟩,⟨⟨Z760,(R Z4184 u78 78),Z760,Z760⟩,⟨(R u27 Z1564 27),(R Z5144 u78 78),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2434 u103 103),Z6498,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3270,Z7367,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3512,(R (R Z7659 u88 88) u128 128),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z967 91),Z4552,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z1849 108),Z5773,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2689 116),Z6776,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3708,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4776 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2093 121),Z6069,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2879,(R Z6934 u88 88),Z2879,Z2879⟩⟩,⟨⟨(R u108 Z607 108),(R Z3984 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1450,(R Z4918 u78 78),Z1450,Z1450⟩,⟨(R u37 Z2291 37),Z6316,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3105,(R Z7235 u88 88),Z3105,Z3105⟩⟩,⟨⟨Z796,Z4264,Z796,Z796⟩,⟨Z1606,(R Z5316 u22 22),Z1606,Z1606⟩,⟨(R u110 Z2476 110),Z6537,(R u110 Z2476 110),(R u110 Z2476 110)⟩,⟨Z3288,(R Z7426 u88 88),Z3288,Z3288⟩⟩⟩,⟨⟨⟨Z179,Z3563,Z7707,Z179⟩,⟨(R Z1014 u52 52),Z4616,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1879 37),Z5976,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6803,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z478,Z3780,Z478,Z478⟩,⟨Z1353,(R (R Z4802 u8 8) u22 22),Z1353,Z1353⟩,⟨(R u110 (R u108 Z2156 108) 110),(R Z6188 u88 88),(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u121 Z2932 121),(R Z6973 u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4044 u8 8),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1503,(R (R Z5073 u22 22) u78 78),Z1503,Z1503⟩,⟨(R u110 Z2366 110),Z6369,(R u110 Z2366 110),(R u110 Z2366 110)⟩,⟨(R u121 Z3150 121),Z7269,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z824 u78 78),(R Z4328 u22 22),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R Z1655 u128 128),(R Z5439 u22 22),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2559,Z6571,Z2559,Z2559⟩,⟨Z3351,Z7456,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3436,Z7522,(R u65 Z26 65)⟩,⟨(R (R Z906 u2 2) u22 22),Z4428,(R (R Z906 u2 2) u22 22),(R (R Z906 u2 2) u22 22)⟩,⟨Z1762,(R Z5478 u22 22),Z1762,Z1762⟩,⟨Z2584,(R Z6706 u128 128),Z2584,Z2584⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3613,(R Z7790 u128 128),(R (R Z294 u69 69) u78 78)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4700,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u101 Z1941 101),(R Z6028 u128 128),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2794,Z6848,Z2794,Z2794⟩⟩,⟨⟨(R u91 Z546 91),Z3837,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1389 91),(R Z4855 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2251 108),Z6254,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2955 57),Z7011,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z727,(R Z4136 u78 78),Z727,Z727⟩,⟨Z1539,(R Z5118 u78 78),Z1539,Z1539⟩,⟨Z2406,(R Z6463 u88 88),Z2406,Z2406⟩,⟨Z3234,Z7343,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z87,Z3471,(R Z7635 u88 88),Z87⟩,⟨Z931,Z4504,Z931,Z931⟩,⟨Z1815,Z5616,Z1815,Z1815⟩,⟨(R u116 Z2677 116),Z6754,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u71 Z384 71),Z3663,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R Z1223 u22 22),(R (R (R Z4753 u8 8) u22 22) u78 78),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2056,(R Z6053 u88 88),Z2056,Z2056⟩,⟨(R u119 Z2843 119),Z6912,(R u119 Z2843 119),(R u119 Z2843 119)⟩⟩,⟨⟨(R Z588 u44 44),Z3874,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1422 91),(R Z4886 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2267 108),(R Z6301 u88 88),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7201 u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u71 Z768 71),Z4212,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u27 Z1571 27),(R Z5172 u78 78),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2445,Z6503,Z2445,Z2445⟩,⟨Z3274,(R Z7376 u128 128),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z141,Z3519,(R Z7679 u88 88),Z141⟩,⟨(R u91 Z980 91),Z4568,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u116 Z1854 116),Z5829,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2693 116),Z6782,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3719,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1324,(R Z4783 u8 8),Z1324,Z1324⟩,⟨Z2117,Z6082,Z2117,Z2117⟩,⟨(R u119 (R u116 Z2891 116) 119),Z6941,(R u119 (R u116 Z2891 116) 119),(R u119 (R u116 Z2891 116) 119)⟩⟩,⟨⟨(R u108 Z611 108),(R Z3996 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1463,(R Z4955 u22 22),Z1463,Z1463⟩,⟨(R u110 (R u101 Z2304 101) 110),Z6320,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨(R u57 Z3116 57),Z7240,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R Z802 u8 8),Z4280,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1615,(R Z5325 u22 22),Z1615,Z1615⟩,⟨(R u57 Z2493 57),Z6550,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3319,Z7434,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z185,Z3569,(R Z7726 u128 128),Z185⟩,⟨(R u116 Z1025 116),Z4636,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1890 101),Z5989,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u119 (R u101 Z2738 101) 119),(R Z6820 u88 88),(R u119 (R u101 Z2738 101) 119),(R u119 (R u101 Z2738 101) 119)⟩⟩,⟨⟨(R Z485 u2 2),Z3786,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨Z1357,(R (R Z4809 u8 8) u22 22),Z1357,Z1357⟩,⟨(R u110 Z2161 110),Z6198,(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R u121 Z2938 121),(R (R Z6981 u88 88) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4060,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨Z1510,(R Z5079 u78 78),Z1510,Z1510⟩,⟨(R u110 (R Z2377 u78 78) 110),Z6382,(R u110 (R Z2377 u78 78) 110),(R u110 (R Z2377 u78 78) 110)⟩,⟨Z3173,Z7293,Z3173,Z3173⟩⟩,⟨⟨Z828,(R Z4348 u22 22),Z828,Z828⟩,⟨Z1659,(R Z5452 u22 22),Z1659,Z1659⟩,⟨(R Z2563 u52 52),Z6590,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3357,Z7465,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3443,(R Z7530 u128 128),(R u65 Z33 65)⟩,⟨Z911,Z4448,Z911,Z911⟩,⟨Z1773,(R Z5490 u22 22),Z1773,Z1773⟩,⟨Z2594,Z6717,Z2594,Z2594⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3633,(R Z7816 u128 128),(R (R Z298 u69 69) u78 78)⟩,⟨(R Z1147 u88 88),Z4716,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2011,Z6036,Z2011,Z2011⟩,⟨Z2800,Z6858,Z2800,Z2800⟩⟩,⟨⟨(R u91 Z555 91),Z3854,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1394,(R Z4859 u8 8),Z1394,Z1394⟩,⟨(R u108 Z2255 108),Z6261,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2975 121),(R Z7030 u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z747,(R Z4152 u78 78),Z747,Z747⟩,⟨Z1548,(R Z5124 u78 78),Z1548,Z1548⟩,⟨Z2420,(R Z6482 u88 88),Z2420,Z2420⟩,⟨(R u119 Z3252 119),(R Z7352 u128 128),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3488,(R Z7643 u88 88),(R u1 Z92 1)⟩,⟨Z935,Z4520,Z935,Z935⟩,⟨Z1822,Z5659,Z1822,Z1822⟩,⟨(R u116 Z2681 116),Z6764,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z392,Z3670,Z392,Z392⟩,⟨Z1254,(R (R Z4758 u8 8) u78 78),Z1254,Z1254⟩,⟨(R Z2060 u103 103),Z6058,(R Z2060 u103 103),(R Z2060 u103 103)⟩,⟨(R u119 (R Z2855 u103 103) 119),Z6918,(R u119 (R Z2855 u103 103) 119),(R u119 (R Z2855 u103 103) 119)⟩⟩,⟨⟨(R u108 Z595 108),Z3880,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1426 91),(R Z4900 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2271 108),Z6306,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7207,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z778,Z4228,Z778,Z778⟩,⟨(R u91 Z1585 91),(R Z5212 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2461 u44 44) u46 46),Z6521,(R (R Z2461 u44 44) u46 46),(R (R Z2461 u44 44) u46 46)⟩,⟨Z3278,Z7401,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3525,Z7689,(R (R Z163 u2 2) u8 8)⟩,⟨Z992,Z4584,Z992,Z992⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5954,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u116 Z2697 116),Z6788,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z459,Z3739,Z459,Z459⟩,⟨Z1331,(R Z4788 u8 8),Z1331,Z1331⟩,⟨(R (R Z2140 u44 44) u46 46),Z6091,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u57 Z2916 57),Z6948,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z625,(R Z4012 u8 8),Z625,Z625⟩,⟨Z1483,Z5003,Z1483,Z1483⟩,⟨(R u101 Z2313 101),(R Z6348 u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3132 121),Z7249,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z810,Z4296,Z810,Z810⟩,⟨Z1622,Z5348,Z1622,Z1622⟩,⟨(R u121 Z2519 121),Z6559,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3325,Z7441,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z189,Z3575,Z7738,Z189⟩,⟨(R u116 Z1035 116),Z4652,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1899 101),Z5994,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2764,(R (R Z6828 u88 88) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R Z507 u78 78),Z3792,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1374 27),(R Z4827 u8 8),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2188,Z6204,Z2188,Z2188⟩,⟨(R u121 Z2943 121),Z6987,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z674,Z4084,Z674,Z674⟩,⟨(R Z1521 u22 22),(R (R Z5090 u22 22) u78 78),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u110 (R Z2381 u78 78) 110),(R Z6449 u88 88),(R u110 (R Z2381 u78 78) 110),(R u110 (R Z2381 u78 78) 110)⟩,⟨Z3193,Z7299,Z3193,Z3193⟩⟩,⟨⟨(R u1 Z840 1),(R Z4364 u22 22),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5459 u22 22),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2568 116),(R Z6600 u128 128),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3375,(R Z7501 u88 88),Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44330 ok44330)
