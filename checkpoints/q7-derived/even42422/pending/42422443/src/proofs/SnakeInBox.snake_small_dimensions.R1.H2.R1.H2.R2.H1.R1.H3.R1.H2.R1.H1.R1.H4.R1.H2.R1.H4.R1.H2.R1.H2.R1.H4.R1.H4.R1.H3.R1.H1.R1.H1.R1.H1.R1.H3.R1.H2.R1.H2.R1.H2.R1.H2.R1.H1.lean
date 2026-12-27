import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s39077 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3473785) (lf 8191291207615796346916) (lf 155655)) (node (lf 11342766245) (lf 900825488791437336) (lf 11342766245) (lf 11342766245)) (node (lf 15906611405) (lf 1112503466297262088) (lf 15906611405) (lf 15906611405)) (node (lf 68727060930661) (lf 8781695088973470040072) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2953019405) (lf 1116999921246863400) (lf 9445795924111591833670) (lf 2953019405)) (node (lf 105564794618024) (lf 1135017067730141212) (lf 105564794618024) (lf 105564794618024)) (node (lf 6241869907) (lf 891790799531458574) (lf 6241869907) (lf 6241869907)) (node (lf 1728691) (lf 8707800028486463782924) (lf 1728691) (lf 1728691))) (node (node (lf 261225272941174802) (lf 10201464856) (lf 261225272941174802) (lf 261225272941174802)) (node (lf 16711622809) (lf 9371810775139363586092) (lf 16711622809) (lf 16711622809)) (node (lf 1144037465621479638) (lf 1062947929356861476) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 114852675792889672658419772) (lf 8560226076996030562318) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 999903581552459918) (lf 126458199326806) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228341791) (lf 1144037464077221984) (lf 4228341791) (lf 4228341791)) (node (lf 1099005867797004452) (lf 8559928836122088685576) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 141304359002337) (lf 8707908122574102265882) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1335443) (lf 13087653934) (lf 9445777891021384646692) (lf 1335443)) (node (lf 31888924573730) (lf 1026937273474383896) (lf 31888924573730) (lf 31888924573730)) (node (lf 6443114574) (lf 1112467182681440268) (lf 6443114574) (lf 6443114574)) (node (lf 1067481769849749676) (lf 693631310576697356) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 95668115988618) (lf 107215269527616) (lf 8560289170271767347292) (lf 95668115988618)) (node (lf 3825639461) (lf 9298275991627431346204) (lf 3825639461) (lf 3825639461)) (node (lf 9224371956933029675162) (lf 1153019920428040206) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443547861) (lf 9445795892225754628108) (lf 16443547861) (lf 16443547861))) (node (node (lf 2214830107) (lf 123155906297886) (lf 2214830107) (lf 2214830107)) (node (lf 35738222026797) (lf 7084387492795500675124) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510321745) (lf 1062958375723958342) (lf 6510321745) (lf 6510321745)) (node (lf 9445872513900345131228) (lf 9445795893325266255886) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 303139) (lf 16912449648) (lf 303139) (lf 303139)) (node (lf 11806492703664705601592) (lf 125358553563236) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 131407143526599) (lf 846751500763136008) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440927) (lf 999902477677985824) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 1597552) (lf 9445669817824467091516) (lf 4765048839)) (node (lf 12684992677) (lf 9150620972045170425880) (lf 12684992677) (lf 12684992677)) (node (lf 14430134419) (lf 936847138179645452) (lf 14430134419) (lf 14430134419)) (node (lf 139654017663150) (lf 999876089398689804) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 3489890328) (lf 1117010364661170262) (lf 9445804950002544263272) (lf 3489890328)) (node (lf 1515687) (lf 954857690277183528) (lf 1515687) (lf 1515687)) (node (lf 139103322218701) (lf 135800692178976) (lf 139103322218701) (lf 139103322218701)) (node (lf 113643749955258445950943288) (lf 936826793187606542) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 4093878285) (lf 139649520484396) (lf 4093878285) (lf 4093878285)) (node (lf 68723570810925) (lf 1035937877941076026) (lf 68723570810925) (lf 68723570810925)) (node (lf 140752589668572) (lf 1112519963803762768) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358756543) (lf 8560027925209495666714) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 125906229436579) (lf 711652311524687896) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023044231) (lf 1117015860944175200) (lf 127008023044231) (lf 127008023044231)) (node (lf 66527500738601) (lf 8781388844198808289288) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424567) (lf 1071971067906097184) (lf 3424567) (lf 3424567)))) (node (node (node (lf 21991843241990) (lf 109961632899100) (lf 8117504250012521594950) (lf 21991843241990)) (node (lf 7449468943) (lf 6862963500321660567580) (lf 7449468943) (lf 7449468943)) (node (lf 122609976533143) (lf 1071955127001006092) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007715) (lf 8117414146134136815628) (lf 1007715) (lf 1007715))) (node (node (lf 1677910025) (lf 139651063988336) (lf 1677910025) (lf 1677910025)) (node (lf 8120639541) (lf 1035920280788975656) (lf 8120639541) (lf 8120639541)) (node (lf 53332690001951) (lf 135805256138784) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816747) (lf 7305757407988951777294) (lf 17114816747) (lf 17114816747))) (node (node (lf 52229017165851) (lf 12885819456) (lf 52229017165851) (lf 52229017165851)) (node (lf 139101174472885) (lf 9371954901322555981888) (lf 139101174472885) (lf 139101174472885)) (node (lf 7315726437) (lf 7305541231908302716936) (lf 7315726437) (lf 7315726437)) (node (lf 70927023808609) (lf 8707755000186771390490) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 6912598055) (lf 9150359763266782461976) (lf 6912598055) (lf 6912598055)) (node (lf 876623) (lf 9372081032898448162936) (lf 876623) (lf 876623)) (node (lf 1049465172316979368) (lf 8117504215927661133832) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3457381) (lf 1153052355081388064) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 9445669804630327558180) (lf 1106053)) (node (lf 15637749927) (lf 9298023787849274884120) (lf 15637749927) (lf 15637749927)) (node (lf 5436465223) (lf 1044933528968298504) (lf 5436465223) (lf 5436465223)) (node (lf 504463088763568172) (lf 5682236762817187397644) (lf 504463088763568172) (lf 504463088763568172))) (node (node (lf 918820095354028164) (lf 1026927928967725100) (lf 8781641085360360095824) (lf 918820095354028164)) (node (lf 12886311080) (lf 1135023664799907868) (lf 12886311080) (lf 12886311080)) (node (lf 8255168603) (lf 990890333842407438) (lf 8255168603) (lf 8255168603)) (node (lf 8121131109) (lf 8560280119092047478796) (lf 8121131109) (lf 8121131109))) (node (node (lf 405355854314037266) (lf 94568469331996) (lf 405355854314037266) (lf 405355854314037266)) (node (lf 4094124059) (lf 1008922876307046444) (lf 4094124059) (lf 4094124059)) (node (lf 1144036915530088606) (lf 990895284127760444) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 139105067180253) (lf 8560280120191559106574) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 35736342749209) (lf 125359358771296) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575611) (lf 126457259884646) (lf 12953575611) (lf 12953575611)) (node (lf 61029942616163) (lf 693629111553441800) (lf 61029942616163) (lf 61029942616163)) (node (lf 141304358772929) (lf 846766893925957664) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 9463472261) (lf 13087752250) (lf 7674737350748855124028) (lf 9463472261)) (node (lf 1417261) (lf 1135023664531472408) (lf 1417261) (lf 1417261)) (node (lf 7516979281) (lf 98415686189068) (lf 7516979281) (lf 7516979281)) (node (lf 1957999) (lf 7674539165976971395084) (lf 1957999) (lf 1957999))) (node (node (lf 221203) (lf 1135014321366990912) (lf 8707908158857985982556) (lf 221203)) (node (lf 103916265447589) (lf 9371720695450234617886) (lf 103916265447589) (lf 103916265447589)) (node (lf 68176164135002) (lf 135800021057562) (lf 68176164135002) (lf 68176164135002)) (node (lf 1040503) (lf 6936669404126758780942) (lf 1040503) (lf 1040503))) (node (node (lf 1946378253) (lf 13423149096) (lf 1946378253) (lf 1946378253)) (node (lf 33539064504349) (lf 8412580087702768582708) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555735073) (lf 990906273405468723) (lf 53332555735073) (lf 53332555735073)) (node (lf 9335178535360133824700) (lf 891797393312579610) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15235063971) (lf 139654889193596) (lf 15235063971) (lf 15235063971)) (node (lf 17248559293) (lf 138552693194864) (lf 17248559293) (lf 17248559293)) (node (lf 9076843046387410583718) (lf 999873890375434248) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457321) (lf 1153024867290284064) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355786375) (lf 702645114081869848) (lf 8781641074365243818044) (lf 13355786375)) (node (lf 15906349229) (lf 9298275989428408090648) (lf 15906349229) (lf 15906349229)) (node (lf 16376307922) (lf 1112510063635562508) (lf 16376307922) (lf 16376307922)) (node (lf 62129856946257) (lf 1152998479010988044) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5838659603) (lf 1135030264486920288) (lf 5838659603) (lf 5838659603)) (node (lf 1466535) (lf 1026930677478359080) (lf 1466535) (lf 1466535)) (node (lf 121510330736797) (lf 108863664209952) (lf 121510330736797) (lf 121510330736797)) (node (lf 1153058410315284712) (lf 1062927584633028622) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 103914386186381) (lf 13423247412) (lf 103914386186381) (lf 103914386186381)) (node (lf 4575080794195117834268) (lf 9298185936127558189114) (lf 4575080794195117834268) (lf 4575080794195117834268)) (node (lf 6913040483) (lf 1112518865231642718) (lf 6913040483) (lf 6913040483)) (node (lf 140203773386943) (lf 7305757414586021543962) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125906229469349) (lf 8412471985918548705304) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035945575395639430) (lf 9372063005305799114848) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 540493534982881320) (lf 8117414143935113560072) (lf 540493534982881320) (lf 540493534982881320)) (node (lf 3440955) (lf 1062970465587003424) (lf 3440955) (lf 3440955)))) (node (node (node (lf 756688309476966532) (lf 1116999920441557020) (lf 8781587036667273412678) (lf 756688309476966532)) (node (lf 16040452263) (lf 6862999529118679597084) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553853078) (lf 1153057303689166860) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007267) (lf 8781496932788888633356) (lf 2007267) (lf 2007267))) (node (node (lf 31338296188937) (lf 85772107743256) (lf 31338296188937) (lf 31338296188937)) (node (lf 3825541145) (lf 6862999537914772619308) (lf 3825541145) (lf 3825541145)) (node (lf 4649011904371877396558) (lf 130853897093152) (lf 4649011904371877396558) (lf 4649011904371877396558)) (node (lf 16846119099) (lf 8560136005003482988558) (lf 16846119099) (lf 16846119099))) (node (node (lf 52228882915343) (lf 1736904) (lf 52228882915343) (lf 52228882915343)) (node (lf 103915996946589) (lf 9298276011418640646208) (lf 103915996946589) (lf 103915996946589)) (node (lf 7852564517) (lf 8559919828922833928200) (lf 7852564517) (lf 7852564517)) (node (lf 70927023611969) (lf 8560226083593100328986) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 11745419399) (lf 900818891721572376) (lf 11745419399) (lf 11745419399)) (node (lf 1794253) (lf 630578722608611336) (lf 1794253) (lf 1794253)) (node (lf 1925227) (lf 8781587002582412951560) (lf 1925227) (lf 1925227)) (node (lf 3441009) (lf 8191201135623248773156) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 8781641061171104284708) (lf 1597573)) (node (lf 101716168319113) (lf 1008916277895102488) (lf 101716168319113) (lf 101716168319113)) (node (lf 6375989319) (lf 1071931485487259656) (lf 6375989319) (lf 6375989319)) (node (lf 139104127639781) (lf 7305550241306580729868) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1171471) (lf 1035935128356700206) (lf 8781650092559614853200) (lf 1171471)) (node (lf 417827) (lf 9371954881531346681884) (lf 417827) (lf 417827)) (node (lf 14832853203) (lf 999897533097164814) (lf 14832853203) (lf 14832853203)) (node (lf 7852564533) (lf 8560289126291302236172) (lf 7852564533) (lf 7852564533))) (node (node (lf 102814874558611) (lf 14228357148) (lf 102814874558611) (lf 102814874558611)) (node (lf 138001528627387) (lf 9371954890327439704108) (lf 138001528627387) (lf 138001528627387)) (node (lf 70925010329693) (lf 1153024867290284083) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719069) (lf 8560289127390813863950) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 53330676293657) (lf 139653010145376) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325103) (lf 1008923978503028822) (lf 12819325103) (lf 12819325103)) (node (lf 61029808365639) (lf 7674539163777948139528) (lf 61029808365639) (lf 61029808365639)) (node (lf 141303956119745) (lf 999889283538255904) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1105927) (lf 1638595) (lf 8707755018878469062716) (lf 1105927)) (node (lf 4094009357) (lf 8412724187497681911832) (lf 4094009357) (lf 4094009357)) (node (lf 14027423944) (lf 1112479277309526028) (lf 14027423944) (lf 14027423944)) (node (lf 4649083970763082219598) (lf 8707556834106585333772) (lf 4649083970763082219598) (lf 4649083970763082219598))) (node (node (lf 14161240211) (lf 13423370352) (lf 9445795936206219739228) (lf 14161240211)) (node (lf 1098981675520925874) (lf 8265006123018195828766) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68176164134940) (lf 990890334647713818) (lf 68176164134940) (lf 68176164134940)) (node (lf 2089207) (lf 8191048001141289992206) (lf 2089207) (lf 2089207))) (node (node (lf 51129237069837) (lf 98967589650476) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860061) (lf 1035937877538422836) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838113) (lf 1112511167710609488) (lf 8657838113) (lf 8657838113)) (node (lf 70927023726687) (lf 1044919782924877850) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 55528357437477) (lf 954848893110288408) (lf 55528357437477) (lf 55528357437477)) (node (lf 1728707) (lf 1026938370301657174) (lf 1728707) (lf 1728707)) (node (lf 62129454243941) (lf 1152996279987732488) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408175) (lf 1044943972181000224) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355901063) (lf 109961364463640) (lf 8781650081564498575420) (lf 13355901063)) (node (lf 130303739076749) (lf 954849992890368028) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376054867) (lf 1112511163147206668) (lf 6376054867) (lf 6376054867)) (node (lf 70926084186217) (lf 8117306059743079727116) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14429659287) (lf 1117018065000661092) (lf 14429659287) (lf 14429659287)) (node (lf 2023615) (lf 1008922876038610984) (lf 2023615) (lf 2023615)) (node (lf 8265136760400524181660) (lf 114361222430752) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1153058410315186360) (lf 7305649321597894688782) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 103364630364300) (lf 105565599039546) (lf 103364630364300) (lf 103364630364300)) (node (lf 139101174472891) (lf 109964048597056) (lf 139101174472891) (lf 139101174472891)) (node (lf 15772459235) (lf 1153057309863182440) (lf 15772459235) (lf 15772459235)) (node (lf 9445881518900173848766) (lf 8560136011600552755226) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 6641602578041397330052) (lf 6641602569237720039448) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128107132035209) (lf 1117018059967430756) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 8781496930589865377800) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522881) (lf 1062971565098647584) (lf 3522881) (lf 3522881)))) (node (node (node (lf 900812294652502150) (lf 864777999202385950) (lf 8707854103567829532742) (lf 900812294652502150)) (node (lf 131403384938639) (lf 9297969746852769595420) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120885273) (lf 98415820406798) (lf 8120885273) (lf 8120885273)) (node (lf 2023651) (lf 8191246158425383026700) (lf 2023651) (lf 2023651))) (node (node (lf 10268885128) (lf 98966247473176) (lf 10268885128) (lf 10268885128)) (node (lf 12416622761) (lf 9297969755648862617644) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862875) (lf 891811143516471332) (lf 140202833862875) (lf 140202833862875)) (node (lf 68727732019261) (lf 7674737325460087685134) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 105014032031887) (lf 1638512) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401697948) (lf 14228717680) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307497681061) (lf 5682236760618164142088) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889525345) (lf 8191345245313766752282) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1384489) (lf 8486313005409049673752) (lf 1384489) (lf 1384489)) (node (lf 1925315) (lf 1112473779482869768) (lf 1925315) (lf 1925315)) (node (lf 909419) (lf 8707854069482969071624) (lf 909419) (lf 909419)) (node (lf 3359091) (lf 7674737337554715590692) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1597575) (lf 10604339230) (lf 8781650068370359042084) (lf 1597575)) (node (lf 15637881001) (lf 1135017067461705752) (lf 15637881001) (lf 15637881001)) (node (lf 6375989263) (lf 1153057303420731400) (lf 6375989263) (lf 6375989263)) (node (lf 139104127590573) (lf 8559928838321111941132) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 351306061715726342) (lf 1116994971498381370) (lf 9445777915210640457808) (lf 351306061715726342)) (node (lf 1466531) (lf 9150620974244193681436) (lf 1466531) (lf 1466531)) (node (lf 16846151899) (lf 1112518859862933518) (lf 16846151899) (lf 16846151899)) (node (lf 16712114357) (lf 8707908114877520871436) (lf 16712114357) (lf 16712114357))) (node (node (lf 8043618172539944263818) (lf 138548935098396) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126003273486450842) (lf 1008916279371497518) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510338081) (lf 990900781685899334) (lf 6510338081) (lf 6510338081)) (node (lf 139104664527069) (lf 8707908115977032499214) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 432380750814494748) (lf 138553766936676) (lf 432380750814494748) (lf 432380750814494748)) (node (lf 17114325167) (lf 1035951073825439840) (lf 17114325167) (lf 17114325167)) (node (lf 128108608643271) (lf 8707556831907562078216) (lf 128108608643271) (lf 128108608643271)) (node (lf 1157564758855778496) (lf 1153011673150554144) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 4764803079) (lf 15033983072) (lf 8191291220809935880252) (lf 4764803079)) (node (lf 59927477723173) (lf 9371954879332323426328) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430150867) (lf 891811141905858572) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485231) (lf 846753699786391564) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 28589181566994) (lf 125358554243172) (lf 8781713150650979549278) (lf 28589181566994)) (node (lf 516135) (lf 1026907583976079390) (lf 516135) (lf 516135)) (node (lf 139103053766869) (lf 1071955127940530202) (lf 139103053766869) (lf 139103053766869)) (node (lf 8121131113) (lf 9445426598155821203470) (lf 8121131113) (lf 8121131113))) (node (node (lf 6241394717) (lf 14228488236) (lf 6241394717) (lf 6241394717)) (node (lf 35738221912093) (lf 1135006070466281524) (lf 35738221912093) (lf 35738221912093)) (node (lf 141302345490641) (lf 1062963873282097232) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358985967) (lf 6936714446720102334490) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 450384154677518370) (lf 9371648634557661675544) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 47284235067398) (lf 1117010363386036310) (lf 47284235067398) (lf 47284235067398)) (node (lf 62129454243881) (lf 8117306057544056471560) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473717) (lf 990906273405468704) (lf 3473717) (lf 3473717)))) (node (node (node (lf 22541666164743) (lf 711654512359882780) (lf 9445777904215524180028) (lf 22541666164743)) (node (lf 3154436111) (lf 8486258964412544385052) (lf 3154436111) (lf 3154436111)) (node (lf 5839052823) (lf 1112516660705427468) (lf 5839052823) (lf 5839052823)) (node (lf 13577380161132323242088) (lf 8781388846397831544844) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14429708439) (lf 136348770959472) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361316282518) (lf 9298167911833444024360) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976408625308) (lf 135804450734112) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17114833147) (lf 8560027918612425900046) (lf 17114833147) (lf 17114833147))) (node (node (lf 990895282651873420) (lf 12483166266) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139100906021037) (lf 1144030866470584384) (lf 139100906021037) (lf 139100906021037)) (node (lf 8634112179769926238370) (lf 5682227753418909384712) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023841393) (lf 7674737332057157451802) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 8412526040113556504708) (lf 954857689203441688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127556839325832) (lf 1144040757645934694) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835899561) (lf 8191246156226359771144) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490139) (lf 1071984262045827104) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1269899) (lf 878300894658461736) (lf 8707863110767084290118) (lf 1269899)) (node (lf 12953444525) (lf 9297996768450533867548) (lf 12953444525) (lf 12953444525)) (node (lf 8053768216) (lf 846775145766289422) (lf 8053768216) (lf 8053768216)) (node (lf 2056403) (lf 9445624755439914237964) (lf 2056403) (lf 2056403))) (node (node (lf 12349284488) (lf 14228324376) (lf 12349284488) (lf 12349284488)) (node (lf 12953526425) (lf 954865387127128108) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862815) (lf 999897534573559844) (lf 140202833862815) (lf 140202833862815)) (node (lf 68727329366109) (lf 8781541969884674048014) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 122608365592719) (lf 15034122336) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592315) (lf 1026943873765376096) (lf 4362592315) (lf 4362592315)) (node (lf 134706081079461) (lf 7305550239107557474312) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926621089857) (lf 8560289133987883630618) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 10920940896786378440740) (lf 900822190256504856) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1053962173263921290) (lf 846775145363636232) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 16040943843) (lf 8707863076682223829000) (lf 16040943843) (lf 16040943843)) (node (lf 3375481) (lf 8707755005684329529380) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286727) (lf 3539321) (lf 8560226089090658467876) (lf 286727)) (node (lf 92919941079177) (lf 8265006119719660945432) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832738445) (lf 990890333439754248) (lf 14832738445) (lf 14832738445)) (node (lf 62129722662957) (lf 8781713103371979554824) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 2953019405) (lf 1144021519011135528) (lf 8191345275000580702288) (lf 2953019405)) (node (lf 11678351528) (lf 1008922875233304604) (lf 11678351528) (lf 11678351528)) (node (lf 8255152219) (lf 1112497969141694478) (lf 8255152219) (lf 8255152219)) (node (lf 9224480056518695862450) (lf 8781587004781436207116) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 405340461017030674) (lf 138548666662936) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 9150449853405299277976) (lf 116561655726124) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1008928926708973726) (lf 891816092325429308) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 114852675792889672658288700) (lf 8707800029585975410702) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 999903581552427150) (lf 14362214486) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228243487) (lf 1035953272043389028) (lf 4228243487) (lf 4228243487)) (node (lf 1099008066820260004) (lf 8707502788712033533960) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304359002305) (lf 9445777885523826507802) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1597587) (lf 12080734260) (lf 8781713118765142343716) (lf 1597587)) (node (lf 58277203640354) (lf 1035944472729141272) (lf 58277203640354) (lf 58277203640354)) (node (lf 7516856398) (lf 806229005090111500) (lf 7516856398) (lf 7516856398)) (node (lf 1135037413930401964) (lf 6051225687487578062860) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 783713206178758790) (lf 1116998270033264704) (lf 8707863122861712195676) (lf 783713206178758790)) (node (lf 4094074917) (lf 9372062967922403770396) (lf 4094074917) (lf 4094074917)) (node (lf 1810525) (lf 84665818152986) (lf 1810525) (lf 1810525)) (node (lf 16443547829) (lf 9445804899425009385484) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143888236557) (lf 125354929586206) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738222026781) (lf 900822192135553076) (lf 35738222026781) (lf 35738222026781)) (node (lf 8657838173) (lf 1112519963132674118) (lf 8657838173) (lf 8657838173)) (node (lf 9445872513900345131196) (lf 9445804900524521013262) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 319523) (lf 17046683760) (lf 319523) (lf 319523)) (node (lf 12953575613) (lf 1117018066141511780) (lf 12953575613) (lf 12953575613)) (node (lf 131407143297191) (lf 891787497707929608) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490079) (lf 1044938474622779424) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 16644595832) (lf 8191345264005464424508) (lf 9597689991)) (node (lf 11611185293) (lf 1116976278525575192) (lf 11611185293) (lf 11611185293)) (node (lf 8043744303020015894674) (lf 936825696293617676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139654017630382) (lf 1044912086343483404) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1237015) (lf 123154631360608) (lf 9445804952201567518828) (lf 1237015)) (node (lf 1515671) (lf 900818892795314216) (lf 1515671) (lf 1515671)) (node (lf 123709890863261) (lf 103366105989152) (lf 123709890863261) (lf 123709890863261)) (node (lf 141303956283625) (lf 990869989521358862) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6241361933) (lf 125356003328046) (lf 6241361933) (lf 6241361933)) (node (lf 68723570810909) (lf 109963645943866) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214564942032) (lf 999920075568562268) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 140204578824415) (lf 8707601877799440515098) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 99517413531813) (lf 9297870665461944008728) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575462789314) (lf 1135030259722092640) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 66528037642281) (lf 9445471630853560107016) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522871) (lf 1153035862406725664) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2684551177) (lf 116558702665756) (lf 8191291226307494019142) (lf 2684551177)) (node (lf 61027123585039) (lf 7084324429206577840156) (lf 61027123585039) (lf 61027123585039)) (node (lf 1108007568553951430) (lf 1071933685114978316) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 111830139851395718072385586) (lf 8191201122429109239820) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797321) (lf 1135043454868357240) (lf 2214797321) (lf 2214797321)) (node (lf 4362543145) (lf 9150620980841263448104) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701855) (lf 129754385448992) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816731) (lf 7674692289463813898254) (lf 17114816731) (lf 17114816731))) (node (node (lf 18144022421519) (lf 136352327729216) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557073053) (lf 1116998268758130752) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930430971941) (lf 7674476113383164837896) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023808577) (lf 8781541976481743814682) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15503532199) (lf 9297933715856727310360) (lf 15503532199) (lf 15503532199)) (node (lf 876635) (lf 12013461536) (lf 876635) (lf 876635)) (node (lf 9150634525732254580904) (lf 8191291192222633558024) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424615) (lf 7305757420083579682852) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 8191345250811324891172) (lf 1138821)) (node (lf 12416524453) (lf 9371810764144247308312) (lf 12416524453) (lf 12416524453)) (node (lf 6376005711) (lf 1112516660436992008) (lf 6376005711) (lf 6376005711)) (node (lf 558507933760831532) (lf 639588115048153100) (lf 558507933760831532) (lf 558507933760831532))) (node (node (lf 918828891447050372) (lf 1116987274916986924) (lf 9445723872015111913552) (lf 918828891447050372)) (node (lf 1466419) (lf 1008892085954936860) (lf 1466419) (lf 1466419)) (node (lf 6376087579) (lf 990869991333789710) (lf 6376087579) (lf 6376087579)) (node (lf 8121131061) (lf 8707854071681992327180) (lf 8121131061) (lf 8121131061))) (node (node (lf 87421711769747) (lf 98966515908636) (lf 87421711769747) (lf 87421711769747)) (node (lf 8254890043) (lf 116559776186412) (lf 8254890043) (lf 8254890043)) (node (lf 1843297) (lf 1112510066856788028) (lf 1843297) (lf 1843297)) (node (lf 139105067180221) (lf 8707854072781503954958) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 53328528793625) (lf 15033303136) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575599) (lf 1117019164847833190) (lf 12953575599) (lf 12953575599)) (node (lf 57731273482311) (lf 6051225685288554807304) (lf 57731273482311) (lf 57731273482311)) (node (lf 141304224751841) (lf 891802890870751264) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 11074084997) (lf 12886040640) (lf 8117459208518689669180) (lf 11074084997)) (node (lf 4094009381) (lf 1144030863786229784) (lf 4094009381) (lf 4094009381)) (node (lf 123709085556937) (lf 76973800161292) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826572574823) (lf 8117261023746805940236) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 679955) (lf 1144019867797536832) (lf 8781695135152958406748) (lf 679955)) (node (lf 134702859460773) (lf 6862999530218191224862) (lf 134702859460773) (lf 134702859460773)) (node (lf 52782799994908) (lf 846775146571595802) (lf 52782799994908) (lf 52782799994908)) (node (lf 974951) (lf 7305604285601620901902) (lf 974951) (lf 974951))) (node (node (lf 4093878299) (lf 125355600674856) (lf 4093878299) (lf 4093878299)) (node (lf 68723570860085) (lf 9298023803242437673012) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010313249) (lf 990906279244038224) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445872510601273245884) (lf 936833390257373210) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1017911383462019235) (lf 5829873772398985314328) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17248559289) (lf 139652204839024) (lf 17248559289) (lf 17248559289)) (node (lf 9076870068535266164902) (lf 1044909887320227848) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522857) (lf 936857579513495584) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10134610055) (lf 711652313336627224) (lf 9445723861019995635772) (lf 10134610055)) (node (lf 15906218125) (lf 9372062965723380514840) (lf 15906218125) (lf 15906218125)) (node (lf 134155184283858) (lf 999876089398845452) (lf 134155184283858) (lf 134155184283858)) (node (lf 70926084202601) (lf 6936714439023520940044) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10268893331) (lf 1144037459983581280) (lf 10268893331) (lf 10268893331)) (node (lf 1466519) (lf 1035937876733116456) (lf 1466519) (lf 1466519)) (node (lf 139103053717661) (lf 108859637678112) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445854497302812360888) (lf 1071934784021987342) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506572230797) (lf 123157382692916) (lf 121506572230797) (lf 121506572230797)) (node (lf 4575080794194715181084) (lf 1135009369001164858) (lf 4575080794194715181084) (lf 4575080794194715181084)) (node (lf 7181492323) (lf 1112519964743286878) (lf 7181492323) (lf 7181492323)) (node (lf 9445881521099734106334) (lf 7674692296060883664922) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125905424130181) (lf 8486258962213521129496) (lf 125905424130181) (lf 125905424130181)) (node (lf 128107132035271) (lf 9372081019704308629600) (lf 128107132035271) (lf 128107132035271)) (node (lf 540493534982864936) (lf 8191201120230085984264) (lf 540493534982864936) (lf 540493534982864936)) (node (lf 3506491) (lf 1071977664975962144) (lf 3506491) (lf 3506491)))) (node (node (node (lf 900803497552822404) (lf 1135014318951071772) (lf 9445669823322025230406) (lf 900803497552822404)) (node (lf 12819226767) (lf 7084360458003596869660) (lf 12819226767) (lf 12819226767)) (node (lf 9076798001593970114710) (lf 693632411363393550) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007251) (lf 9445579719443640451084) (lf 2007251) (lf 2007251))) (node (node (lf 2214797321) (lf 86871619387416) (lf 2214797321) (lf 2214797321)) (node (lf 8120639529) (lf 7084360466799689891884) (lf 8120639529) (lf 8120639529)) (node (lf 3542202753600629358622) (lf 135805658841120) (lf 3542202753600629358622) (lf 3542202753600629358622)) (node (lf 9372081034554964132026) (lf 8707709957593427836942) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 86441664369572614550798358) (lf 15034024032) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100905971885) (lf 9372062987713613070400) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598678076773038304280612) (lf 8707493781512778776584) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70926889590897) (lf 8707800036183045177370) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 15503581351) (lf 954862087250018328) (lf 15503581351) (lf 15503581351)) (node (lf 1925325) (lf 1112466082901360648) (lf 1925325) (lf 1925325)) (node (lf 7449976939) (lf 9445669789237164769288) (lf 7449976939) (lf 7449976939)) (node (lf 3457393) (lf 8560136017098110894116) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138823) (lf 13087473688) (lf 9445723847825856102436) (lf 1138823)) (node (lf 128105521160357) (lf 1026930676404617240) (lf 128105521160357) (lf 128105521160357)) (node (lf 7449731143) (lf 1071955126732570632) (lf 7449731143) (lf 7449731143)) (node (lf 130307900350637) (lf 7674485122781442850828) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 42882966872070) (lf 1026927929504596020) (lf 9445732879214366670928) (lf 42882966872070)) (node (lf 417811) (lf 1026906484464451612) (lf 417811) (lf 417811)) (node (lf 16846135515) (lf 999877190588547086) (lf 16846135515) (lf 16846135515)) (node (lf 16980582645) (lf 8707863078881247084556) (lf 16980582645) (lf 16980582645))) (node (node (lf 102815008776339) (lf 123155772080156) (lf 102815008776339) (lf 102815008776339)) (node (lf 138001394393243) (lf 9298185928430976794668) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332690051105) (lf 1153024867290767420) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224653533) (lf 8707863079980758712334) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 288248520107065368) (lf 126459138850916) (lf 288248520107065368) (lf 288248520107065368)) (node (lf 12819325087) (lf 1026938377012543574) (lf 12819325087) (lf 12819325087)) (node (lf 61029808136231) (lf 8117261021547782684680) (lf 61029808136231) (lf 61029808136231)) (node (lf 1157564759124410592) (lf 1044925280483049504) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 1006706695) (lf 1736899) (lf 8781541995173441486908) (lf 1006706695)) (node (lf 7315365933) (lf 1008889886931681304) (lf 7315365933) (lf 7315365933)) (node (lf 15034097868) (lf 846775145632071692) (lf 15034097868) (lf 15034097868)) (node (lf 4132570630350539702318) (lf 8781343810401557757964) (lf 4132570630350539702318) (lf 4132570630350539702318))) (node (node (lf 945853788618670227) (lf 136352864755832) (lf 9445804943405474496604) (lf 945853788618670227)) (node (lf 1098979476296319140) (lf 963880282023968798) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709890978005) (lf 1112510064575086618) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023655) (lf 8559982882616152113166) (lf 2023655) (lf 2023655))) (node (node (lf 51131384569883) (lf 102266124582956) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738221977645) (lf 1135017069340753972) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010214945) (lf 1044949474772582480) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023726655) (lf 1062934181702795290) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 55528894308389) (lf 8264843990133075312664) (lf 55528894308389) (lf 55528894308389)) (node (lf 1859779) (lf 9150611998930776129622) (lf 1859779) (lf 1859779)) (node (lf 66527500755045) (lf 6936714436824497684488) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440943) (lf 1062958370958917664) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13356032135) (lf 116561320017944) (lf 9445732868219250393148) (lf 13356032135)) (node (lf 130304812884109) (lf 9371657643955939688476) (lf 130304812884109) (lf 130304812884109)) (node (lf 5839151175) (lf 1044912086343639052) (lf 5839151175) (lf 5839151175)) (node (lf 62129722695761) (lf 8191093036038052151308) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671546515) (lf 1144039662764933220) (lf 10671546515) (lf 10671546515)) (node (lf 1368215) (lf 8486466136592473571368) (lf 1368215) (lf 1368215)) (node (lf 9298167940976811344028) (lf 114357195898912) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8523849851) (lf 7674584203072756809742) (lf 8523849851) (lf 8523849851))) (node (node (lf 120956816408716) (lf 13423296570) (lf 120956816408716) (lf 120956816408716)) (node (lf 103916399665325) (lf 1144024269400817728) (lf 103916399665325) (lf 103916399665325)) (node (lf 15369789603) (lf 1071986461069115443) (lf 15369789603) (lf 15369789603)) (node (lf 9408965512754617893054) (lf 8707709964190497603610) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412526040113757855906) (lf 6862963498122637312024) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127557309112518) (lf 1135032458745348196) (lf 127557309112518) (lf 127557309112518)) (node (lf 136904835915945) (lf 9445579717244617195528) (lf 136904835915945) (lf 136904835915945)) (node (lf 3547567) (lf 1071978764487606304) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900812294652502148) (lf 109961767116830) (lf 8781641079862801956934) (lf 900812294652502148)) (node (lf 131404458745999) (lf 7084387479601361141788) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120967193) (lf 135799215751182) (lf 8120967193) (lf 8120967193)) (node (lf 2023635) (lf 8560181039900245147660) (lf 2023635) (lf 2023635))) (node (node (lf 12349284502) (lf 102264782405656) (lf 12349284502) (lf 12349284502)) (node (lf 12416622745) (lf 9371756731943835041836) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195679) (lf 1112497970618089508) (lf 123710025195679) (lf 123710025195679)) (node (lf 70926889492573) (lf 8117459183229922230286) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122606218076303) (lf 16644636792) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808194401632412) (lf 136353670561912) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134706081112293) (lf 639585916024897544) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889525313) (lf 8560280126788628873242) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 22542605918217) (lf 810731503327019032) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925339) (lf 98415417753608) (lf 1925339) (lf 1925339)) (node (lf 16040960235) (lf 8781641045777941495816) (lf 16040960235) (lf 16040960235)) (node (lf 3391859) (lf 8117459195324550135844) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204363) (lf 13087522846) (lf 9445732855025110859812) (lf 1204363)) (node (lf 15637749897) (lf 1144024266716463128) (lf 15637749897) (lf 15637749897)) (node (lf 7449731087) (lf 639588116323221516) (lf 7449731087) (lf 7449731087)) (node (lf 130307497500845) (lf 8707502790911056789516) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938911367) (lf 1144021520219095098) (lf 8781713142954398154832) (lf 96217938911367)) (node (lf 1466515) (lf 1116978477548830748) (lf 1466515) (lf 1466515)) (node (lf 14967070875) (lf 1071934784022142990) (lf 14967070875) (lf 14967070875)) (node (lf 16980549861) (lf 8781695091172493295628) (lf 16980549861) (lf 16980549861))) (node (node (lf 8043618171440365453450) (lf 94568603549726) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126004372998078618) (lf 1026930677881012270) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329681) (lf 1112510067527876678) (lf 70925010329681) (lf 70925010329681)) (node (lf 139104664527037) (lf 8781695092272004923406) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 432380750814494744) (lf 139653278580836) (lf 432380750814494744) (lf 432380750814494744)) (node (lf 17114325151) (lf 123159530307680) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777095) (lf 8781343808202534502408) (lf 131407277777095) (lf 131407277777095)) (node (lf 1157563659344150720) (lf 891816085010481184) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1543626759) (lf 15301959780) (lf 8560226102284798001212) (lf 1543626759)) (node (lf 59926403915789) (lf 1026904285441196056) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698586323) (lf 891789700019830796) (lf 14698586323) (lf 14698586323)) (node (lf 140203773452463) (lf 891789696731185164) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1879244818) (lf 14228676720) (lf 9445795937305731367006) (lf 1879244818)) (node (lf 93696104730989123072213014) (lf 1144001175227334686) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053766813) (lf 1112519960179884058) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034793) (lf 738668406630514702) (lf 8658034793) (lf 8658034793))) (node (node (lf 33537319477261) (lf 125355869110316) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311917) (lf 1144013269855240244) (lf 68723839311917) (lf 68723839311917)) (node (lf 141302345474257) (lf 1062963869255565392) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358985951) (lf 7305649328194964455450) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 450388552992464930) (lf 6346391613663047041048) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 56080328089606) (lf 1144031961552912470) (lf 56080328089606) (lf 56080328089606)) (node (lf 66527500754985) (lf 8191093033839028895752) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522869) (lf 999913472794427424) (lf 3522869) (lf 3522869)))) (node (node (node (lf 21991843241990) (lf 756690508633669660) (lf 8781713131959281877052) (lf 21991843241990)) (node (lf 7449468967) (lf 756690506821730332) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038389123694614) (lf 1062947927746248716) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13577380161132323209296) (lf 9445471633052583362572) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14429642887) (lf 136352529055856) (lf 14429642887) (lf 14429642887)) (node (lf 1515577) (lf 8486529186987256873000) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 122057803939872) (lf 1826911) (lf 1826911)) (node (lf 16980599019) (lf 8707601871202370748430) (lf 16980599019) (lf 16980599019))) (node (node (lf 120958896808076) (lf 138550948364346) (lf 120958896808076) (lf 120958896808076)) (node (lf 139100906021021) (lf 1008911877164236864) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 630578716770140168) (lf 1876069) (lf 1876069)) (node (lf 70927023841377) (lf 8117459189826991996954) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8412526040113757855876) (lf 8264916047727113371672) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1044949476249747592) (lf 1135043453861691504) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 128108474212521) (lf 8707754990291166740488) (lf 128108474212521) (lf 128108474212521)) (node (lf 3539291) (lf 1153049056546455584) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1155085) (lf 109962438205480) (lf 8781650087062056714310) (lf 1155085)) (node (lf 12953444521) (lf 954868684588318748) (lf 12953444521) (lf 12953444521)) (node (lf 8053850136) (lf 846754803257671694) (lf 8053850136) (lf 8053850136)) (node (lf 2056371) (lf 8117504218126684389388) (lf 2056371) (lf 2056371))) (node (node (lf 1269787) (lf 123155503644696) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 9297996777246626889772) (lf 16711688377) (lf 16711688377)) (node (lf 140202699612375) (lf 1112511164757819428) (lf 140202699612375) (lf 140202699612375)) (node (lf 68727329366077) (lf 9445624756539425865742) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 855771350710796430) (lf 15302557796) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592303) (lf 1035951073020133472) (lf 4362592303) (lf 4362592303)) (node (lf 1099008067021611234) (lf 7674485120582419595272) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926620958785) (lf 8707863086577828479002) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 10920940888539839889416) (lf 954865385784950808) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14832771277) (lf 1112492471180820488) (lf 14832771277) (lf 14832771277)) (node (lf 16846282987) (lf 8781650052977196253192) (lf 16846282987) (lf 16846282987)) (node (lf 3408249) (lf 8781541981979301953572) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 286739) (lf 3375485) (lf 8707800041680603316260) (lf 286739)) (node (lf 128104447402149) (lf 8412580072309605793816) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906480269) (lf 1112510063367127048) (lf 15906480269) (lf 15906480269)) (node (lf 68727060930605) (lf 9445795890026731372552) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112711552966797) (lf 878300894926897196) (lf 8560280156475442823248) (lf 112711552966797)) (node (lf 12886327468) (lf 116558702444572) (lf 12886327468) (lf 12886327468)) (node (lf 6241869851) (lf 936847138313863182) (lf 6241869851) (lf 6241869851)) (node (lf 2007157) (lf 9445669791436188024844) (lf 2007157) (lf 2007157))) (node (node (lf 405355854314045467) (lf 139648178307096) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 1531963) (lf 1008916279237279788) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479582) (lf 936852081955274803) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141304224768237) (lf 8781587005880947834894) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 8191210140077751713934) (lf 138552827412566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 125357748256868) (lf 8523341871) (lf 8523341871)) (node (lf 1099008067021611172) (lf 8781289765007005958152) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 141304358969569) (lf 8781713113267584204826) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1597603) (lf 13087703092) (lf 9445795905419894161444) (lf 1597603)) (node (lf 58278008946722) (lf 116558434009112) (lf 58278008946722) (lf 58278008946722)) (node (lf 61579094270030) (lf 1112473779751305228) (lf 61579094270030) (lf 61579094270030)) (node (lf 9298226494919463764140) (lf 6936669403027247153164) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1204243) (lf 1116999922857476160) (lf 8781650099156684619868) (lf 1204243)) (node (lf 7852171301) (lf 6862963501421172195358) (lf 7852171301) (lf 7852171301)) (node (lf 68725987057755) (lf 98416625713178) (lf 68725987057755) (lf 68725987057755)) (node (lf 16443416757) (lf 693632410088325134) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537319477275) (lf 136350046027806) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311931) (lf 837768494254080052) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510321697) (lf 1153030368271532102) (lf 6510321697) (lf 6510321697)) (node (lf 9445872513900345000124) (lf 738675003700281370) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 811043) (lf 138555109113976) (lf 811043) (lf 811043)) (node (lf 17248559295) (lf 1135032464651026532) (lf 17248559295) (lf 17248559295)) (node (lf 9076870068535266394310) (lf 936823494652723208) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408169) (lf 1062952873400696864) (lf 3408169) (lf 3408169)))) (node (node (node (lf 10134560903) (lf 16913031292) (lf 8560280145480326545468) (lf 10134560903)) (node (lf 15906218149) (lf 1134990677303492632) (lf 15906218149) (lf 15906218149)) (node (lf 134155184283858) (lf 1112503466565697548) (lf 134155184283858) (lf 134155184283858)) (node (lf 62129856946281) (lf 1062926485121400844) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2080579607) (lf 123158389456992) (lf 2080579607) (lf 2080579607)) (node (lf 2023609) (lf 900825489865179176) (lf 2023609) (lf 2023609)) (node (lf 139103322218653) (lf 135802302988320) (lf 139103322218653) (lf 139103322218653)) (node (lf 136905641238713) (lf 999877188910317582) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6241624093) (lf 102266661453876) (lf 6241624093) (lf 6241624093)) (node (lf 68723570745373) (lf 1135017069743407162) (lf 68723570745373) (lf 68723570745373)) (node (lf 140752589668560) (lf 1044956071842349148) (lf 140752589668560) (lf 140752589668560)) (node (lf 140204578824383) (lf 8781388854094412939290) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 125905692598437) (lf 6641584554839210524696) (lf 125905692598437) (lf 125905692598437)) (node (lf 963880284776317062) (lf 1144037459111051360) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 540493534982881380) (lf 7305757404690416893960) (lf 540493534982881380) (lf 540493534982881380)) (node (lf 3359035) (lf 999920069864292384) (lf 3359035) (lf 3359035)))) (node (node (node (lf 110512261111943) (lf 85771236016156) (lf 8560226107782356140102) (lf 110512261111943)) (node (lf 11142328850567594819598) (lf 8264916049926136627228) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1108007568553951382) (lf 1112519959240359948) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023669) (lf 8560136003903971360780) (lf 2023669) (lf 2023669))) (node (node (lf 270361) (lf 1135043458626453624) (lf 270361) (lf 270361)) (node (lf 4362543129) (lf 1116985074618597416) (lf 4362543129) (lf 4362543129)) (node (lf 69825364451415) (lf 135805524607008) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114816699) (lf 8117414147233648443406) (lf 17114816699) (lf 17114816699))) (node (node (lf 34636831121423) (lf 138551351017536) (lf 34636831121423) (lf 34636831121423)) (node (lf 139101174472877) (lf 1135012667536048192) (lf 139101174472877) (lf 139101174472877)) (node (lf 7047258149) (lf 8117197971152999383048) (lf 7047258149) (lf 7047258149)) (node (lf 70927023743073) (lf 8117504225823265783834) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 11745419427) (lf 9371720692151699734552) (lf 11745419427) (lf 11745419427)) (node (lf 7114276942) (lf 630578718045208584) (lf 7114276942) (lf 7114276942)) (node (lf 1117020816129196200) (lf 8560226073697495678984) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3539303) (lf 7674692301558441803812) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 8560280132286187012132) (lf 1204357)) (node (lf 11342749833) (lf 116561655562264) (lf 11342749833) (lf 11342749833)) (node (lf 7449747535) (lf 1062947927477813256) (lf 7449747535) (lf 7449747535)) (node (lf 558506284292014124) (lf 6051171644292049518604) (lf 558506284292014124) (lf 558506284292014124))) (node (node (lf 918828892453707914) (lf 116561320198190) (lf 8560289163674697580624) (lf 918828892453707914)) (node (lf 434227) (lf 9150593952646429409308) (lf 434227) (lf 434227)) (node (lf 104576584825608357357961242) (lf 1112510063769780238) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389566565) (lf 8781641047976964751372) (lf 8389566565) (lf 8389566565))) (node (node (lf 102815008792731) (lf 102265050841116) (lf 102815008792731) (lf 102815008792731)) (node (lf 94905178124558541550665754) (lf 1117009267364134956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510338141) (lf 999902483382517820) (lf 6510338141) (lf 6510338141)) (node (lf 139105067049149) (lf 8781641049076476379150) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 53330676293663) (lf 136354475212896) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575583) (lf 136352864600176) (lf 12953575583) (lf 12953575583)) (node (lf 61029942616135) (lf 6936669400828223897608) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304224751809) (lf 936838887815544864) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 11074117765) (lf 13087801408) (lf 8191246184813662093372) (lf 11074117765)) (node (lf 3020201997) (lf 8486466127796380549144) (lf 3020201997) (lf 3020201997)) (node (lf 123159329734856) (lf 135799081533452) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856897071) (lf 8191048000041778364428) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10403111059) (lf 126457260105830) (lf 9445777921807710224476) (lf 10403111059)) (node (lf 846777897163571364) (lf 9297996769550045495326) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 558499136593936412) (lf 891811142845382682) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 974935) (lf 7674539167076483022862) (lf 974935) (lf 974935))) (node (node (lf 6241361947) (lf 11275206696) (lf 6241361947) (lf 6241361947)) (node (lf 33539064438813) (lf 9371810779537410097204) (lf 33539064438813) (lf 33539064438813)) (node (lf 8657838161) (lf 990906275217506384) (lf 8657838161) (lf 8657838161)) (node (lf 2089087) (lf 990876586591125530) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 6641530511643681980440) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 1144052858045317244) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076870067985174806694) (lf 1062924286098145288) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522861) (lf 990900775847247904) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11208351879) (lf 878300893584719896) (lf 8560289152679581302844) (lf 11208351879)) (node (lf 103915460010125) (lf 9372080980121890029592) (lf 103915460010125) (lf 103915460010125)) (node (lf 16376365269) (lf 999897532962947084) (lf 16376365269) (lf 16376365269)) (node (lf 62129856913489) (lf 7305649320498383061004) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671562903) (lf 1035953271707844708) (lf 10671562903) (lf 10671562903)) (node (lf 1564839) (lf 109962437984296) (lf 1564839) (lf 1564839)) (node (lf 139103053652125) (lf 135802974158880) (lf 139103053652125) (lf 139103053652125)) (node (lf 1153058410315284664) (lf 1152999578522615822) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121508719730843) (lf 125356405981236) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557187765) (lf 116561655889984) (lf 106115557187765) (lf 106115557187765)) (node (lf 477437642305986594) (lf 1153043562411065438) (lf 477437642305986594) (lf 477437642305986594)) (node (lf 9445881521099734106302) (lf 8117414153830718210074) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 99517413499013) (lf 756688307798474776) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455614601) (lf 1035953266137808996) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108608659657) (lf 8560136001704948105224) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375425) (lf 1153042459476590624) (lf 3375425) (lf 3375425)))) (node (node (node (lf 900812293645844612) (lf 774706006654812190) (lf 8191345269503022563398) (lf 900812293645844612)) (node (lf 16040583343) (lf 900818891990007836) (lf 16040583343) (lf 16040583343)) (node (lf 8120967255) (lf 806229005224329230) (lf 8120967255) (lf 8120967255)) (node (lf 2007219) (lf 7674737324360576057356) (lf 2007219) (lf 2007219))) (node (node (lf 3825410057) (lf 92369177608216) (lf 3825410057) (lf 3825410057)) (node (lf 8120639513) (lf 900818893063749676) (lf 8120639513) (lf 8120639513)) (node (lf 4649011904371877330974) (lf 140749501890592) (lf 4649011904371877330974) (lf 4649011904371877330974)) (node (lf 2072701) (lf 8781496933888400261134) (lf 2072701) (lf 2072701))) (node (node (lf 87421577519247) (lf 15302459492) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905971869) (lf 123159531028576) (lf 139100905971869) (lf 139100905971869)) (node (lf 130307766132963) (lf 8781280757807751200776) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926889590881) (lf 8781587012478017601562) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 15503515783) (lf 8264952076524132401176) (lf 15503515783) (lf 15503515783)) (node (lf 1679499) (lf 806222407751811080) (lf 1679499) (lf 1679499)) (node (lf 893035) (lf 8191345235418162102280) (lf 893035) (lf 893035)) (node (lf 3482023) (lf 8707709969688055742500) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 10470121500) (lf 8560289139485441769508) (lf 1204359)) (node (lf 128104447385737) (lf 109961364242456) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302181903) (lf 1071931486091722760) (lf 5302181903) (lf 5302181903)) (node (lf 139104127639725) (lf 8117206980551277395980) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42884040613894) (lf 1144021519816441908) (lf 8707908152260916215888) (lf 42884040613894)) (node (lf 1482931) (lf 9150611967044938924060) (lf 1482931) (lf 1482931)) (node (lf 14832853147) (lf 1044933529370951694) (lf 14832853147) (lf 14832853147)) (node (lf 16712114405) (lf 8781650055176219508748) (lf 16712114405) (lf 16712114405))) (node (node (lf 6862900449933387776138) (lf 10469900316) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855787295844221082) (lf 1116987273641852972) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510338129) (lf 936857586157355078) (lf 6510338129) (lf 6510338129)) (node (lf 141304224653501) (lf 8781650056275731136526) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 432363708182921240) (lf 15301738596) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 17114325179) (lf 1117010369560117334) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798886) (lf 8191047997842755108872) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 1157564759124410560) (lf 1062939679260966944) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 1543577607) (lf 14362894422) (lf 9445624781828193304636) (lf 1543577607)) (node (lf 7315234829) (lf 9150593950447406153752) (lf 7315234829) (lf 7315234829)) (node (lf 15034097864) (lf 1112492471449255948) (lf 15034097864) (lf 15034097864)) (node (lf 4649083970763082022958) (lf 9445426597056309575692) (lf 4649083970763082022958) (lf 4649083970763082022958))) (node (node (lf 3556974611) (lf 139651400097918) (lf 8707908159957497610334) (lf 3556974611)) (node (lf 1098981675319574692) (lf 1026937273877037086) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 139103322218715) (lf 999897533902471194) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023639) (lf 8707556835206096961550) (lf 2023639) (lf 2023639))) (node (node (lf 2214830093) (lf 105564659515436) (lf 2214830093) (lf 2214830093)) (node (lf 35738221977629) (lf 1026919678603984948) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025212113) (lf 1112516665268830288) (lf 123710025212113) (lf 123710025212113)) (node (lf 115457138711704186634747966) (lf 1071941381091754010) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 55528894341157) (lf 8412417942723020161048) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 1035945569556414550) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 7305649318299359805448) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457327) (lf 1071965570347876384) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7305658333200028598407) (lf 1008889888743620632) (lf 8707908141265799938108) (lf 7305658333200028598407)) (node (lf 1062952877763625100) (lf 954855490448588828) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6376054855) (lf 1044933529236733964) (lf 6376054855) (lf 6376054855)) (node (lf 70926084186193) (lf 8560027917512914272268) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14429642899) (lf 1117019164512288870) (lf 14429642899) (lf 14429642899)) (node (lf 2023591) (lf 9150548923247225389096) (lf 2023591) (lf 2023591)) (node (lf 9298167940976811278492) (lf 135803645329440) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8389615675) (lf 8117306060842591354894) (lf 8389615675) (lf 8389615675))) (node (node (lf 120958896808090) (lf 123157785346106) (lf 120958896808090) (lf 120958896808090)) (node (lf 139100906021045) (lf 116561118363712) (lf 139100906021045) (lf 139100906021045)) (node (lf 15772475619) (lf 1153057310265835630) (lf 15772475619) (lf 15772475619)) (node (lf 2105473) (lf 8781496940485470027802) (lf 2105473) (lf 2105473))) (node (node (lf 8412490009117514285188) (lf 7084324427007554584600) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114362699792520) (lf 1144039658134306916) (lf 114362699792520) (lf 114362699792520)) (node (lf 128108608430249) (lf 7674737322161552801800) (lf 128108608430249) (lf 128108608430249)) (node (lf 3408215) (lf 1153043558988234784) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1155211) (lf 1008893187278503966) (lf 9445723866517553774662) (lf 1155211)) (node (lf 1071961176664227982) (lf 900822190524940316) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8053850198) (lf 806234502782550030) (lf 8053850198) (lf 8053850198)) (node (lf 2023603) (lf 8707754992490189996044) (lf 2023603) (lf 2023603))) (node (node (lf 101165338640520) (lf 105563317338136) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711622837) (lf 7084387488397454164012) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862871) (lf 936847139790258212) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889492541) (lf 8191246159524894654478) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 122608365592731) (lf 16913072252) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298010295745849426076) (lf 1008923977697722454) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 130307766132901) (lf 6051171642093026263048) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926889394241) (lf 8707854079378573721626) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 31338833158153) (lf 9297969744653746339864) (lf 31338833158153) (lf 31338833158153)) (node (lf 1794187) (lf 135798813097992) (lf 1794187) (lf 1794187)) (node (lf 15906726115) (lf 9445723832432693313544) (lf 15906726115) (lf 15906726115)) (node (lf 3506547) (lf 8191246171619522560036) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1335435) (lf 13087604776) (lf 8707908128071660404772) (lf 1335435)) (node (lf 8560118005452542083208) (lf 963886878691082264) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1712209) (lf 806222408020246540) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598604) (lf 8781289767206029213708) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 86871016292486) (lf 1008911878976176192) (lf 9445795929609149972560) (lf 86871016292486)) (node (lf 1482805) (lf 1134992876326748188) (lf 1482805) (lf 1482805)) (node (lf 14698569883) (lf 1071955127135223822) (lf 14698569883) (lf 14698569883)) (node (lf 16980549845) (lf 9445777877827245113356) (lf 16980549845) (lf 16980549845))) (node (node (lf 8043618172539877081226) (lf 102265185058846) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548349) (lf 9150593962542034059310) (lf 1548349) (lf 1548349)) (node (lf 53332689952801) (lf 999907980940656710) (lf 53332689952801) (lf 53332689952801)) (node (lf 139104664395965) (lf 9445777878926756741134) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 432380750814478360) (lf 15435956326) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 1581121) (lf 1117015867118256224) (lf 1581121) (lf 1581121)) (node (lf 131407277777063) (lf 9445426594857286320136) (lf 131407277777063) (lf 131407277777063)) (node (lf 3547567) (lf 936852081955274784) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 15302418532) (lf 8707800054874742849596) (lf 4764852231)) (node (lf 59927477723149) (lf 9150611964845915668504) (lf 59927477723149) (lf 59927477723149)) (node (lf 14295916691) (lf 1112497969007476748) (lf 14295916691) (lf 14295916691)) (node (lf 139654017663206) (lf 936825693675978764) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 3489857554) (lf 138552693776508) (lf 8781713156148537688168) (lf 3489857554)) (node (lf 1515699) (lf 9372080983420424912926) (lf 1515699) (lf 1515699)) (node (lf 139103322218709) (lf 1153019921233346586) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658034745) (lf 846754799298019342) (lf 8658034745) (lf 8658034745))) (node (node (lf 51129505521677) (lf 136350985551916) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311901) (lf 9298023806540972556346) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564942032) (lf 1112518864292118608) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304358887647) (lf 7674584209669826576410) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125905424130211) (lf 954849992621932568) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023060679) (lf 9150612004428334268512) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642341) (lf 8560027915313891016712) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359031) (lf 1044949469739221024) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1610686470) (lf 837755301926486044) (lf 9445795918614033694780) (lf 1610686470)) (node (lf 4228243471) (lf 9150341751067296202780) (lf 4228243471) (lf 4228243471)) (node (lf 122609976631495) (lf 1112518859728715788) (lf 122609976631495) (lf 122609976631495)) (node (lf 13577380161132188991568) (lf 7305757406889440149516) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1253401) (lf 138547794247792) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 1026913081534218280) (lf 4362543157) (lf 4362543157)) (node (lf 53332690034719) (lf 135804584968224) (lf 53332690034719) (lf 53332690034719)) (node (lf 16980599003) (lf 8781388847497343172622) (lf 16980599003) (lf 16980599003))) (node (node (lf 1302559) (lf 13423345728) (lf 1302559) (lf 1302559)) (node (lf 106115557138605) (lf 9150593972437638709312) (lf 106115557138605) (lf 106115557138605)) (node (lf 7047258211) (lf 6051162634893771505672) (lf 7047258211) (lf 7047258211)) (node (lf 70927023841345) (lf 8191246166121964421146) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 3154452519) (lf 8412490000317058220056) (lf 3154452519) (lf 3154452519)) (node (lf 127557309112456) (lf 1144050653250650224) (lf 127557309112456) (lf 127557309112456)) (node (lf 136904835670185) (lf 8781541966586139164680) (lf 136904835670185) (lf 136904835670185)) (node (lf 3514795) (lf 1071986461069115424) (lf 3514795) (lf 3514795)))) (node (node (node (lf 229389) (lf 1026927928699289640) (lf 9445732873716808532038) (lf 229389)) (node (lf 12953428137) (lf 9298023790048298139676) (lf 12953428137) (lf 12953428137)) (node (lf 1794139) (lf 891790796242968590) (lf 1794139) (lf 1794139)) (node (lf 1859795) (lf 8191291194421656813580) (lf 1859795) (lf 1859795))) (node (node (lf 32437673631771) (lf 125354526933016) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416524441) (lf 900825490133614636) (lf 12416524441) (lf 12416524441)) (node (lf 122610245099679) (lf 1044933530847346724) (lf 122610245099679) (lf 122610245099679)) (node (lf 68727329235005) (lf 8117504219226196017166) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 999886538786652302) (lf 17047388286) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523358271) (lf 123158725001312) (lf 8523358271) (lf 8523358271)) (node (lf 9003074085041039229092) (lf 8117206978352254140424) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70926084087873) (lf 8781650062872800903194) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 10920940896786378440712) (lf 837753101091291160) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15906513101) (lf 891811141637423112) (lf 15906513101) (lf 15906513101)) (node (lf 1126030764565946594) (lf 9445732839631948070920) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3424633) (lf 9445624768634053771300) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 2281848838) (lf 3391869) (lf 8781587017975575740452) (lf 2281848838)) (node (lf 11342766217) (lf 864774698855563288) (lf 11342766217) (lf 11342766217)) (node (lf 1062970472298815628) (lf 999897532694511624) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 558507933760831588) (lf 9445804897225986129928) (lf 558507933760831588) (lf 558507933760831588))) (node (node (lf 774704907278172292) (lf 109964250415148) (lf 8707854109065387671632) (lf 774704907278172292)) (node (lf 12886327464) (lf 1117009266290393116) (lf 12886327464) (lf 12886327464)) (node (lf 6376087635) (lf 990869989521514510) (lf 6376087635) (lf 6376087635)) (node (lf 8389599349) (lf 8191345237617185357836) (lf 8389599349) (lf 8389599349))) (node (node (lf 405355854179819538) (lf 86871887822876) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 4228358203) (lf 963886880033259564) (lf 4228358203) (lf 4228358203)) (node (lf 1144037465621446814) (lf 936852084572684348) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224768221) (lf 8191345238716696985614) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 35736342749213) (lf 139652339056726) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523341855) (lf 1117018065336205412) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 9445372551661757775880) (lf 1892455) (lf 1892455)) (node (lf 141304358969537) (lf 9445795899922336022554) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 7158066364012550996100) (lf 12483387450) (lf 9445804912619148918820) (lf 7158066364012550996100)) (node (lf 58278008963106) (lf 1117009266021957656) (lf 58278008963106) (lf 58278008963106)) (node (lf 61579094270030) (lf 76969236758540) (lf 61579094270030) (lf 61579094270030)) (node (lf 1135037413527748780) (lf 7305604284502109274124) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 188435) (lf 1135012668542779456) (lf 9445732885811436437596) (lf 188435)) (node (lf 93091568025198314593337380) (lf 8412490003615593103390) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725718605853) (lf 84670381555738) (lf 68725718605853) (lf 68725718605853)) (node (lf 991351) (lf 6051225688587089690638) (lf 991351) (lf 991351))) (node (node (lf 51129505521691) (lf 139648580960286) (lf 51129505521691) (lf 51129505521691)) (node (lf 33539064504365) (lf 9297996781644673400884) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010313297) (lf 1153057307581481030) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872513899808129212) (lf 846761396367786010) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11208532131) (lf 139654620758136) (lf 11208532131) (lf 11208532131)) (node (lf 12953559225) (lf 136353669906544) (lf 12953559225) (lf 12953559225)) (node (lf 9076870068535266394278) (lf 990866690986475528) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424553) (lf 1071960072789655584) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208302727) (lf 17047249022) (lf 8707854098070271393852) (lf 11208302727)) (node (lf 12684992653) (lf 1143997876692451352) (lf 12684992653) (lf 12684992653)) (node (lf 14765695186) (lf 990890333708189708) (lf 14765695186) (lf 14765695186)) (node (lf 70926084202605) (lf 1071933684510359564) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 2080563219) (lf 1117015862219309152) (lf 2080563219) (lf 2080563219)) (node (lf 1564851) (lf 1008916278968844328) (lf 1564851) (lf 1564851)) (node (lf 139103053717709) (lf 108856349188128) (lf 139103053717709) (lf 139103053717709)) (node (lf 141303956185273) (lf 1044913185855111182) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51131384569869) (lf 105565196386356) (lf 51131384569869) (lf 51131384569869)) (node (lf 2361457992901419434012) (lf 1026922977138868282) (lf 2361457992901419434012) (lf 2361457992901419434012)) (node (lf 140752589652176) (lf 1062971569863491678) (lf 140752589652176) (lf 140752589652176)) (node (lf 140204578693311) (lf 9445471640749164757018) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 99517145063557) (lf 954855490180153368) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035937878814244998) (lf 9298276029010826690656) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 504460889471877160) (lf 7674692286165279014920) (lf 504460889471877160) (lf 504460889471877160)) (node (lf 3391803) (lf 1044956066809085984) (lf 3391803) (lf 3391803)))) (node (node (node (lf 110512261111941) (lf 1116978478823964700) (lf 8707800060372300988486) (lf 110512261111941)) (node (lf 11745419407) (lf 9371720694350722990108) (lf 11745419407) (lf 11745419407)) (node (lf 1108003719927611542) (lf 1153019920293822476) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056437) (lf 8707709956493916209164) (lf 2056437) (lf 2056437))) (node (node (lf 204809) (lf 1144050654123114616) (lf 204809) (lf 204809)) (node (lf 8120705081) (lf 1144006672785473576) (lf 8120705081) (lf 8120705081)) (node (lf 69825364418591) (lf 130849266098208) (lf 69825364418591) (lf 69825364418591)) (node (lf 16846250171) (lf 8191201123528620867598) (lf 16846250171) (lf 16846250171))) (node (node (lf 52229017165839) (lf 139650862661696) (lf 52229017165839) (lf 52229017165839)) (node (lf 139101174472861) (lf 1144019866925006912) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315693605) (lf 8190984947447971807240) (lf 7315693605) (lf 7315693605)) (node (lf 70927023743041) (lf 8191291202118238208026) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 15503515811) (lf 8264925054926368129048) (lf 15503515811) (lf 15503515811)) (node (lf 1679555) (lf 806221308240166920) (lf 1679555) (lf 1679555)) (node (lf 1117020815994978472) (lf 8707800026287440527368) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3375473) (lf 8117414159328276348964) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 8707854084876131860516) (lf 1335429)) (node (lf 15637749925) (lf 963880281621315608) (lf 15637749925) (lf 15637749925)) (node (lf 5436465167) (lf 1112518859460280328) (lf 5436465167) (lf 5436465167)) (node (lf 558507933760782380) (lf 6936615359831718608908) (lf 558507933760782380) (lf 558507933760782380))) (node (node (lf 7527046286980775231620) (lf 1035923581135798318) (lf 8707863116264642429008) (lf 7527046286980775231620)) (node (lf 483379) (lf 9298167905236374257692) (lf 483379) (lf 483379)) (node (lf 14967087323) (lf 999877188910473230) (lf 14967087323) (lf 14967087323)) (node (lf 8389566517) (lf 9445723834631716569100) (lf 8389566517) (lf 8389566517))) (node (node (lf 120407194837147) (lf 13423050780) (lf 120407194837147) (lf 120407194837147)) (node (lf 105016045559963) (lf 1135023665873649708) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690051153) (lf 1112511166368432188) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224719085) (lf 9445723835731228196878) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 53330676293661) (lf 138553498501216) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114341567) (lf 139651399532656) (lf 17114341567) (lf 17114341567)) (node (lf 61029942616103) (lf 7305604282303086018568) (lf 61029942616103) (lf 61029942616103)) (node (lf 141304224555201) (lf 990882084149297184) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 90169349832837) (lf 1638539) (lf 8560181066288524214332) (lf 90169349832837)) (node (lf 7315234853) (lf 963853890657894424) (lf 7315234853) (lf 7315234853)) (node (lf 123159329734856) (lf 806234502648332300) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826572574767) (lf 8559982881516640485388) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161207443) (lf 13422911600) (lf 8781713149551467921500) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 9371783745845017919518) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68175962783772) (lf 936847139119169562) (lf 68175962783772) (lf 68175962783772)) (node (lf 2040055) (lf 8117261024846317568014) (lf 2040055) (lf 2040055))) (node (node (lf 33537051025421) (lf 136350717116456) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860077) (lf 116561655791668) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510223393) (lf 999913478498795600) (lf 6510223393) (lf 6510223393)) (node (lf 70927023825007) (lf 999883785980084250) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 29140078370853) (lf 900805697581842456) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 9371954913417183887446) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 1071931485487104008) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 999907975236206624) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 864774700667502616) (lf 8707863105269526151228) (lf 13355835527)) (node (lf 130304812884133) (lf 6641539521041959993372) (lf 130304812884133) (lf 130304812884133)) (node (lf 1761367) (lf 999876091076919308) (lf 1761367) (lf 1761367)) (node (lf 70926084202577) (lf 7674584201973245181964) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10268893319) (lf 125357412712548) (lf 10268893319) (lf 10268893319)) (node (lf 1564823) (lf 1117002670025932840) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811344076) (lf 114354578415648) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1121531563521933496) (lf 6936714440123032567822) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121508719730829) (lf 138550545711156) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557187741) (lf 1008916280579457088) (lf 106115557187741) (lf 106115557187741)) (node (lf 15504023779) (lf 1062977067421630568) (lf 15504023779) (lf 15504023779)) (node (lf 9445881521099733975230) (lf 8191201130125690634266) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125906229436549) (lf 9371702677753190219800) (lf 125906229436549) (lf 125906229436549)) (node (lf 128106595147913) (lf 9150621013826612281444) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608659625) (lf 8707709954294892953608) (lf 128108608659625) (lf 128108608659625)) (node (lf 3440961) (lf 1044957166320730144) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7379454317793297612932) (lf 837756401438113822) (lf 8560280150977884684358) (lf 7379454317793297612932)) (node (lf 16040452239) (lf 954862087518453788) (lf 16040452239) (lf 16040452239)) (node (lf 6510272537) (lf 693632415926796302) (lf 6510272537) (lf 6510272537)) (node (lf 2056439) (lf 8117459182130410602508) (lf 2056439) (lf 2056439))) (node (node (lf 101165338640520) (lf 94568200896536) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526453) (lf 954862088592195628) (lf 12953526453) (lf 12953526453)) (node (lf 4649011904371608895518) (lf 140754065293344) (lf 4649011904371608895518) (lf 4649011904371608895518)) (node (lf 68727732019293) (lf 9445579720543152078862) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122606218076311) (lf 15436677222) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298023808194401697964) (lf 125358554284132) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 128108474425509) (lf 9445363544462503018504) (lf 128108474425509) (lf 128108474425509)) (node (lf 70926889590849) (lf 9445669799132769419290) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8486285992611741450374) (lf 8412526029114077249560) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794243) (lf 806229004821676040) (lf 1794243) (lf 1794243)) (node (lf 8255299691) (lf 8560280116893024223240) (lf 8255299691) (lf 8255299691)) (node (lf 3539313) (lf 8781496945983028166692) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1335431) (lf 13087506460) (lf 8707863092075386617892) (lf 1335431)) (node (lf 12416524425) (lf 1117002668952191000) (lf 12416524425) (lf 12416524425)) (node (lf 7449862223) (lf 1153019920025387016) (lf 7449862223) (lf 7449862223)) (node (lf 139104127590605) (lf 8190993956846249820172) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42884040736783) (lf 102263910432826) (lf 8781695128555888640080) (lf 42884040736783)) (node (lf 1532083) (lf 1035913683719208988) (lf 1532083) (lf 1532083)) (node (lf 14967070931) (lf 1062947927880466446) (lf 14967070931) (lf 14967070931)) (node (lf 16712114389) (lf 9445732841830971326476) (lf 16712114389) (lf 16712114389))) (node (node (lf 8043492070650799079562) (lf 136349911810076) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1126004373065261234) (lf 1144008871808729132) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8657838175) (lf 1112503470458011718) (lf 8657838175) (lf 8657838175)) (node (lf 141304224522429) (lf 9445732842930482954254) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3542063110672340975640) (lf 136354743648356) (lf 3542063110672340975640) (lf 3542063110672340975640)) (node (lf 12819226783) (lf 1026943874570682464) (lf 12819226783) (lf 12819226783)) (node (lf 131407277777123) (lf 8559982879317617229832) (lf 131407277777123) (lf 131407277777123)) (node (lf 1157564759124213952) (lf 1071946878649925664) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 2617319431) (lf 15033524320) (lf 8117504244514963456060) (lf 2617319431)) (node (lf 33538124849165) (lf 9298167903037351002136) (lf 33538124849165) (lf 33538124849165)) (node (lf 49483795292178) (lf 891789696731340812) (lf 49483795292178) (lf 49483795292178)) (node (lf 131407411994799) (lf 738667307118886924) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3557007379) (lf 123159530987616) (lf 9445777922907221852254) (lf 3557007379)) (node (lf 466983) (lf 9371954882630858309662) (lf 466983) (lf 466983)) (node (lf 123709890977949) (lf 1062947928685772826) (lf 123709890977949) (lf 123709890977949)) (node (lf 2039929) (lf 8781343811501069385742) (lf 2039929) (lf 2039929))) (node (node (lf 4093911069) (lf 13423181868) (lf 4093911069) (lf 4093911069)) (node (lf 68723839311925) (lf 9298185932829023305780) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345490653) (lf 1062963868517138483) (lf 141302345490653) (lf 141302345490653)) (node (lf 115457138711701987074490430) (lf 1153006175592382490) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 234211372563734562) (lf 702645112269930520) (lf 234211372563734562) (lf 234211372563734562)) (node (lf 56080865017927) (lf 9150621006130030886998) (lf 56080865017927) (lf 56080865017927)) (node (lf 66528037642343) (lf 7674584199774221926408) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391797) (lf 1153030364848504864) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122313) (lf 83572212760600) (lf 8781695117560772362300) (lf 1122313)) (node (lf 1433647) (lf 8412471988117571960860) (lf 1433647) (lf 1433647)) (node (lf 6376054807) (lf 1044912087350706188) (lf 6376054807) (lf 6376054807)) (node (lf 70926084153425) (lf 8707601870102859120652) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10671546503) (lf 1144040762276560998) (lf 10671546503) (lf 10671546503)) (node (lf 2023575) (lf 9150593959243499175976) (lf 2023575) (lf 2023575)) (node (lf 9298154428528259072156) (lf 120958292295712) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8523833403) (lf 8191093037137563779086) (lf 8523833403) (lf 8523833403))) (node (node (lf 990895282651873420) (lf 125356808634426) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 103916399599773) (lf 1135023667215827008) (lf 103916399599773) (lf 103916399599773)) (node (lf 15504007331) (lf 5239505895649074839560) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841401) (lf 9445579727140221845530) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8412526037914533249156) (lf 900814493674995736) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1044949476249747592) (lf 1117019159479058534) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835899593) (lf 8117459179931387346952) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539287) (lf 1062977062656868384) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1171595) (lf 878296496611885096) (lf 8560289158177139441734) (lf 1171595)) (node (lf 11745468585) (lf 8264979100320919928860) (lf 11745468585) (lf 11745468585)) (node (lf 6443155480) (lf 846754799298174990) (lf 6443155480) (lf 6443155480)) (node (lf 2056419) (lf 8781541968785162420236) (lf 2056419) (lf 2056419))) (node (node (lf 101165338640520) (lf 13423018008) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526441) (lf 900822191598682156) (lf 12953526441) (lf 12953526441)) (node (lf 123710025162911) (lf 1112503468176310308) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889361469) (lf 8707754993589701623822) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 122606218043535) (lf 14363033686) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808193998979228) (lf 1117010368754810966) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 134705812644005) (lf 6936615357632695353352) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926621089889) (lf 8781641055673546145818) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 57727112224777) (lf 9371756720948718764056) (lf 57727112224777) (lf 57727112224777)) (node (lf 1925259) (lf 806234502379896840) (lf 1925259) (lf 1925259)) (node (lf 16846266603) (lf 8560289124092278980616) (lf 16846266603) (lf 16846266603)) (node (lf 3539315) (lf 8560181053094384680996) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1597579) (lf 13087637548) (lf 8781695104366632828964) (lf 1597579)) (node (lf 3154485283) (lf 1008922874964869144) (lf 3154485283) (lf 3154485283)) (node (lf 61579094270030) (lf 639588120886624268) (lf 61579094270030) (lf 61579094270030)) (node (lf 1135037413930598572) (lf 9445372553860781031436) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 95667109314694) (lf 105562445316160) (lf 9445804936808404729936) (lf 95667109314694)) (node (lf 4094107701) (lf 1144000075715706908) (lf 4094107701) (lf 4094107701)) (node (lf 16846119067) (lf 1071934784626606094) (lf 16846119067) (lf 16846119067)) (node (lf 16980549813) (lf 8781713105571002810380) (lf 16980549813) (lf 16980549813))) (node (node (lf 1286173) (lf 117658348077086) (lf 1286173) (lf 1286173)) (node (lf 35738222026805) (lf 9298167915131978907694) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329633) (lf 1112511167039520838) (lf 70925010329633) (lf 70925010329633)) (node (lf 139104127525053) (lf 8781713106670514438158) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1335331) (lf 16643981424) (lf 1335331) (lf 1335331)) (node (lf 70922862567457) (lf 1035953272848695396) (lf 70922862567457) (lf 70922862567457)) (node (lf 128108608413863) (lf 738665108095631368) (lf 128108608413863) (lf 128108608413863)) (node (lf 3383707) (lf 990895278289027104) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764917767) (lf 15436636262) (lf 8781587031169715273788) (lf 4764917767)) (node (lf 11068532865973856010252) (lf 1035911484695953432) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14698602707) (lf 936825693676134412) (lf 14698602707) (lf 14698602707)) (node (lf 131407344877742) (lf 990868890009731084) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3489890322) (lf 117657073221718) (lf 9445795942803289505896) (lf 3489890322)) (node (lf 1564857) (lf 900814494748737576) (lf 1564857) (lf 1564857)) (node (lf 123709890928797) (lf 98417296834592) (lf 123709890928797) (lf 123709890928797)) (node (lf 8121032761) (lf 891790796242812942) (lf 8121032761) (lf 8121032761))) (node (node (lf 51131384602653) (lf 138550008840236) (lf 51131384602653) (lf 51131384602653)) (node (lf 33538661785629) (lf 1008916280176803898) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709958095056) (lf 1071971072536854608) (lf 123709958095056) (lf 123709958095056)) (node (lf 141304358887615) (lf 8191093043734633545754) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 99517413499043) (lf 8264852997332330070040) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007083520135) (lf 9298194964217533874272) (lf 127007083520135) (lf 127007083520135)) (node (lf 62129454227497) (lf 8707601867903835865096) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408183) (lf 1062963868517138464) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2684428294) (lf 864776899690758172) (lf 9445804925813288452156) (lf 2684428294)) (node (lf 7449600047) (lf 6641602571436743295004) (lf 7449600047) (lf 7449600047)) (node (lf 118211661586583) (lf 1071933684510515212) (lf 118211661586583) (lf 118211661586583)) (node (lf 958563) (lf 7674692288364302270476) (lf 958563) (lf 958563))) (node (node (lf 18143619768329) (lf 138551552344176) (lf 18143619768329) (lf 18143619768329)) (node (lf 3825639465) (lf 9150611973642008690728) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701911) (lf 127555362160672) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980598971) (lf 9445471634152094990350) (lf 16980598971) (lf 16980598971))) (node (node (lf 18144022454287) (lf 125357211287616) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557138589) (lf 9298167925027583557696) (lf 106115557138589) (lf 106115557138589)) (node (lf 6778806309) (lf 6936606350433440595976) (lf 6778806309) (lf 6778806309)) (node (lf 70927023808625) (lf 8560181047596826542106) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 6912548903) (lf 774702706307989528) (lf 6912548903) (lf 6912548903)) (node (lf 745551) (lf 1144052852273938544) (lf 745551) (lf 745551)) (node (lf 1117020816129425576) (lf 9445624753240890982408) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3391845) (lf 1153051255569743904) (lf 3391845) (lf 3391845)))) (node (node (node (lf 360461) (lf 1035935127954047016) (lf 8781713137456840015942) (lf 360461)) (node (lf 105564794618024) (lf 9371810766343270563868) (lf 105564794618024) (lf 105564794618024)) (node (lf 6376104027) (lf 891811142040076302) (lf 6376104027) (lf 6376104027)) (node (lf 1859763) (lf 8560226075896518934540) (lf 1859763) (lf 1859763))) (node (node (lf 50031738707987) (lf 126454038577176) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622825) (lf 9298023798844391161900) (lf 16711622825) (lf 16711622825)) (node (lf 140202699579551) (lf 1112516662316040228) (lf 140202699579551) (lf 140202699579551)) (node (lf 68726792364093) (lf 8191291195521168441358) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 999903581552459926) (lf 123159664394326) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228341807) (lf 1117015866312949856) (lf 4228341807) (lf 4228341807)) (node (lf 1062977070778040484) (lf 8190993954647226564616) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 141304359002361) (lf 9445732849527552720922) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10920940896786378424328) (lf 9371783742546483036184) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 14027432077) (lf 936847137911209992) (lf 14027432077) (lf 14027432077)) (node (lf 1941613) (lf 8707908112678497615880) (lf 1941613) (lf 1941613)) (node (lf 3449251) (lf 8117504231320823922724) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p39077 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48362488682a3834704208841321214786906813b23c1483671e812f1e55482e15180be8f870aec3e987c2a4134824099813f1e5548267dc81251ec9481e2f385e50a9e16b2361c6c30f3548161ea85e0a3f701dc24d817323f53d367a68e391c4a049c7304f4da40a048c09e8f4ca40b3e7c0988f26a40703c4480520187620fe28ffc03923e947f624784d0a3f7045c00a809ca3f31b8c3a751f78e7e09cc32051f581d601728f9d1f30276049409f8e2aa3e747cc0a381331c4147ce71f812f1e5947c61ff8432a3df14ac25647e38ffe1f8a8f6c4390d0547ae17c8068a3c70f7c08383e123c51fce3f98662a3d3478c08351e7861236428f2c01703a91e8e3ee87a2a3c7001411251e1824a38a28efc55b0c11477629284aaa3b7033417e51d9828202028ebc147010147560758062a3a7051c03e51d19f6e465c73c512b819a44aa8e7c0e5017547360548106a397039c0314317852e0c5a8e4c5fb0bf21a0a8e3c0e3238b02a405d40a180ee02828e1c309020d47068df9069082e418a8dfc40d081641ea8dec0a9017146ee39e8640a3731b7c18b51b787661a0a8dac511095946ce29c8432a36304bc040512182420f7c89051af808644420ccc533033146b6184895888cf1ad423351ab8a5e10a28d4c48f0a09469e247873d0a6e14128d2c5270851468e2998428a3431a74391519980ea46628cfc13f0959467603b9198a33714b42145199808602728cbc13b0101465635a86b10a11464e1f491918d6a1ac4280518f8ac21594811518d859219fc2d3518b8b3618fa8c4c56503ee171a8c3c6c50d0546161f5859b0c79460e120827ea3030f9c1f6917f85360a64013517d8a4214bc7e2517b8a423a1a8bcc73d0f2545de210917387be12aa8b8d17122e645d628a8521214d45ce8b8908b0a1a424a8b8c5170a5a148c841514f80360034202808ea1df04d403e42fd80da01ac17e80f291c714a421448d985fa03da453c3f30a05228e06a8464913b1ac41ca914e8e9f1ac43a7487586b21b7c3914871852a0bcc1584315852e0c5242ac8a71146238c3b988d8862b0e4c18a46cd8d5e1b32427c6af10e91b4635786d090971abc8774819860243ba0c8c191113a206442a41918322212c4274191832221c28b7c0cd01e545b616780f2861b0a3c186516b85860afc0bd47cd8f9a2036407880ca2d3122c0b48102a24302a408148758bba44823e8c7d10fa6202a3e2c80f0f89212e0c6884a903306240c88874830f20540c38818a2cf01e403b80751c8238840b48e0aa2cb078c2d4515d859e03ba8a6c56d0d05239e35782ff2299231e35785d90d95230e1cc863e913f231c46188d90ef6227a463c8c711ce1ddc44e48e78ef21dec46148ab9156239a465c69f056522ae8ae88aa8f770e54465479d8f3a1eea8b1c6b10db21d2a0c3c1871055458614a836105de1a7c15848dd8b8622ba453c8a70ede1dac44f48a791ba1de445348cb80f20a5c372831a915722ac3bd88ca8f9f1f3c3fec7ff0ff9457e34d872490e3062c43842b5852a0ad28aec7610ec622723d4c7a90fda20028adc29505de0ac20c0c7b70ff505f60be82cf030145660968e20a2af19dc3904185873606128aac79d0fa13dce7b98e8902463f1a8a9c54f0af5061603c807701b206123f8c6af0d320bd4365479f8f3e1fc433151518a9e16a23dbc8090f6d453e372874e8f7b1e7c3de82ba8f4f1ffc3d3514d8d261b2a3f5c7ed0fd5452e33d82d8a293167416c51478d460aca8a2c2490e49231e451877d118d061627f8184a2870a5c35886e50d050abe14a82ae85670a5415951418db21d324edc9db1466180c51841ef834e07ba89fc001054602f289ec43908911cae24a8116855b0a5415647278e56199c393513b852e1b7c18c51398d5e1a5488d5117852e0c522c2c6af222d15fe35981e70aae169a07cc57f0cd21612078c0f9058603c289bcb61178a1de45e4513585fa03dc169821ca2670afc166821ca2632d8c5ed875d17b944be350857aa25b1e241c7874ea2570be407b512987560e9416c512780ea0944202802d0115449617d86d08f67099415d87b30ffe1f021e3c3af078d448e357912185fe1b42473c8e7118e1da4451444d8ac219445e84447888e19ac226511f8cce19e422247b58486022a39bc6a9070a1cdc13288110fda1ed288ec1e30b55446e17f86cea22b4454513511986021b4288bc3010d9d445650f911388da2872888c077013d443e0f5854f0b4d443634a86c8a217036427f839b08ca19e43a7510980ee027404f806d00d603641cb82fd21a1435603a90d4a20f020c882c11f09ad440e2b08608a2030bbc1d650ff83ee017a87ec3fd004a007487dc5f307f143e624b8682a1ef1c6434150f58be61882879c49b07f143c601c805ea1df1a4c36650ed8aca06e2875c017001e43a610d806ca1cf20243f950e58bda1822871c38b04e9438612b8282a1bf083403650dd81c6065286dc03d0129436610a806ca1af0ff421850d387361b6486950d587fe022a869c6b109f21e043a750d18d66078c16c50cf837a072c01350cd85f203ca572c6b10c762b8e0f585ac8b6b16d45eb85bf15c516d62d885b515c9432e2d88b8c96530b841738b288ad7078c2d345498b6215242b542098432082416c50c980a20f22863c2dd063e0e82862c5490b29) (ReplayFast.packedGroup 6 0x1cd492d53658152473a999d3330e554cbe0b8932ea6c73e746e3936181c64a3e94780baa6bf1354268869d0db61a0a947c00100b91b96054928e872b1b941ca874ca6bb12540c1839302354d6e77192fb1f394d660a58088a6af05cc8cc47df8fbe1c029aac1730936027405083f9002a09ac997811ca3b7476c035535382be47029a8c03326214d3e0f3855703551ffe1e287ff078d4d3606c8468a69706842f6822504460f941bf848306194d262459347882e0f929a2c48b02c213aa914c09d245244429a1c391062d4d0609e807ca67f010c91f533d82ee05e416c5229872e48a299dc02b0086437a99cc51325154cde23e83f8a66b000405d533382e24cc61fc811b265f1b9c18b532d891e133a995c45d088507060e08026a6530afc0bf528f82c24a3a993c5f104454c960259323809a0b62907c171241d4c868658508a63f12140af8102a63b005c0eb4e5f9f3a397c09a807d1cbd4c6e1d790faa63308b40415317805601aa98ac05305b14c4620c9310a62703c4474531182ce024a987c393062d4c3607180f111ed4c2e01e84152613057c04953078bd618b4304530584c2025a981c5f321e701e4879530187261f7297fc0f101c623a297ec1f721e14bee075922ea5f31444254405f8066017a97bc029011117862cd85e0a5eb1014128802d011d4bce202824b01194b2e34c92caa4ff00ac93f52f188aa4bb2977c41902d2025a976c4130b1a0eda975c61905114ba62fb92e78bea1a0a972c62307f21bb423e84aea5c71a8c15a52e183a207542bc82b0a5bf008405281d1053a02f296ec3bb04ae161c31f52db845a491296cc22d24a317c492850f788020fe426a85f721ed4b5e90686830bee0fe296ac25725a717c40d0822d04454b4633e8464a59f454431f52cd8be6462a959c41925654b2e17a86cca59300840ea52c785ea0ac2962c22900fd4b0e24e8682a583100430e92bf8e324806384920d24021a0a95ec20f05054aee1c887dca57317c41f252b78be6091431052b5828601f2959c16901254ac6116807ea55f101401492ad8496022a955c70f0d054aa620092a78e261872952c00301294a8e0f8821b0372159481d52a181524a4294fc58707754a763cd87990db21d4a94dc3950dca1d4a8a6c57322994a662a785a6a52f1dfc39251b9883646e294ac6ed095d4a4e21c8464a52300e4003528f8916040a946c0392483104c920528b88fe12aa930c47f24c14a2608f807ca50f106c01e9240a50b15d431045c98b9206c42e252838a4612c28c2c73d23094a060168243010d49fe10a8068a4fb159c306527b887a02ca92dd25b1fc949e639e8500a4ef02a40968102a4eb122c937527385b249c606980d7004d49be2f683e4a4db0574049526b862e1f7433c866724d3112426b52678d42160a932c6f32081498e2cd83c2a4c31434255525f8092009a92ec0a924b7068400352598ace182292bd21b00d1495624292538bd60f92928c261249f0684111524d841e0a22925c7530f2915be0d4856ea49309ac18b524787c612b2922c1430101490e24283e4a39b12148e652418b1a0eea91fc02b041a01a291ec26f222148ee1048286a47311544045237807a02628e0c033012515be2b785970ab146fe13780a0a37300cc8b4c2610129444e0198094a213013c05150cb8dca0e5418b50c782d245a4862c0010125203e2cd83c6840f081c10b82d8901300f41dc4807809e02723ffc04322111fde20484228f6b1a94224473580ea1ed2356c47322251aae35590c48b2b1aac2ca445b8d5a116a360c6a70d811aa635487348feb16cc86542a7851a0a9a3f6c379218d1f7614b91b88fa7470420491be8f5b1f4c3d647ab8fa61eaa15dc7ff05751f063ee87c08fc31fb43f047f390121fca3efc809100d1f6e40487de8f8f20243e347af901e1eba331c7f70cc51f663fa8662891b1f6c24647c18fb2123215dc7c105751efe3df82baa46b01e403b817ca1b7105486d48198d5e20628b2c6b322c9228e22088a2a2831ac48a048c785fe231a8a8c6b322a144b6358912c8e5701e4395510b8d62442a88cc6af22314436357910ca24b1abc892511b8d5e446a887c6b3221d4476359911c823301e408c411580f2045208dc0790235047603c811c87930ebc1e443c3875e0f0a051c077014543261d790c88e971ac43a5431b852e0c6a18cc29706311d4e35887528e9b1ac43a6411780f2045a221c3b10885023603a808c811f01d4047408780ea021a367c6af0d9d1b2e35786ca8d931abc36447518d621d42059c29b01650ac614a82b08b531acc2d44ae38d662b8a2d6c6b30b59169635985a48ad71acc2b545a78d66169a2d5c6b30b550f161d783c48ab30ecc2ac41ab853206aa04ec0770139022e03a808a811301d404444638d6a118a235c6b508d5119635a846488d31ad4234518d8cea463289cc5d9227148ce11a8129010548c6073922f80660172916c73117b94836249920ca457099c0f7522984ce0b62913c7310c694896137863ea44711541dc5221847601fa90dc0452435487e11a807ea43b14b420f521b808e0b6290cc5eb0c69485e11a808280e7039c02e407180e20024039521587f614ec21952138dfe12b2873c2bb0cc6439c3df41db84260b620e9c1db001e074a04fc077009a09c404f52118d361ca2907c16d05b1)) (q (ReplayFast.packedGroup 6 0x144c23f92128a5b14b42104809807a20240499459889e4f5aa2bc03321fd515601c83baa8a714d4217545183ee018aa27c53114215136093944b87be4772a24c0d908c9511e334844a85fb15d430f406b80d60f1406882fca88b04f4256544389361174a20c0b1088550fe07588eea87b0e9c140543b8e2a187aa1cc3a7286f082c144526d891e14dc9365039a0720892a1ac3e10446089412b837f01461ecc0ae82e3033550ce1ff92f6a62b014498a537b82964deaa18c173023950be0668502a85b195c214542b81e22e52a14c141026a3e92a13c5310a2e3f42a12c38d02fe0b0c1d65423875e0fe2a10c0e3135b0a8c4d6541f824601f2a0ec04f0789506e17c83aca8330b3c15f80f6a82f002498e515d85f245741d65415881e5042987c11b261e045aa09c409282314bc210540f8a3a1082a06d31d00d1502e1848100a813039447c54078642251aa02c4151011500e0a09401846e020a9ffc2a320494f9638f871d0af52bc625e869d0e412bae27c839b0ea12b3e5678ed90ac23b6a567c5650ace3c62531c403029e023a19cc46517290cb619c833f065a2c82194caf10646297c18f8a6286472bc4191832915d52b2e9f28acf0b6e2b2a57fc24527392bee20593be95eb11941e44af194c22ba419a8af48d871c4436140cf819e2bfc578831f15f5033e0678af506562baa067c325066e2ba2065c0cf0196009a9fec40f01294fee2079112a18f106486353f98ada48329fbc033007a35829fac0d5004d2dde2d083c896eb034c0134a179caa159c74c4a0f8e221a84269446d941e2dd4508846d142d2dd6238846f16fd283e5ba8a0f08e62dda9f9c79d0cc54fc62078096a7df0af436753ed807a105404c4b4586860ca45a253eb8a2a109e205842693bf278c4ef860113b94d2e345934aa7d31ff43f453e78d1e1c0254bc5bb152d1f163e28804a7cb170c2dc8b8aa7c70fcc905c6b30d6218f288ac0a924152f4e02883c6968f050403e4b3597a62d1c1958b34972b44543568b91972a11bc5ce46ad8d5a11c45c853e18b9a45429efc59724194f769ee93df170a17045c653df8b7e170c5c353dd959a2b3c2de8ac8a7b717ac20683e4a7b305cc8ce53d782ba140a9eac1431ca94f369e6900307fe39541fd92b520194f367c9852f27994f4e37f84b0a79b10849e993cd20194f4e1ef813909554f4602483c4a79f121409391dc847b08f403f53cd88024074201921f1ca9136601e83ba89a7134c1f484d8a7970ffc04453c987fe10c29aac17326aa006404e53c78e6213b29e2c14f2787091c0465277890a49da9e0c3cd085d4efe28a8420a77b17b411253bb80720ee29dcc52108414ede071812123894ab620292aca76b1d443a582bf0cce1b32313c5dd2235187e30f83eb0c4d4ece0f585a68dbb126c08c46db8db61b741fc53b1860203da1c2c3850d514ebe1e78049101d4eb63cc87970d26446a9d5c35f07594ea60279110a74f1b4c35453a59fae3f6c3798fc6a74719943398448a743440c1f08422a73f103c211539d8be6188a9cdc6d90e9d4e661fe842ca36b11fc8da5397891e0fe29cac40d2727193421153918e7a190a9c7c243011d4e361cd8752a717149c9c4c64f083d4e1e287928aa70b107c252c4a50c0d4e0e0a5808ca703110c9744735805a1cd29bfc8a70a020e6c3a641a383460784111537d87e618829bdc49509a11f6e2a487db0f494de60259128a6ef14dc93c5375892a046a9b9c131090a12aa9b8c6af0bbd4b9e31386210db64b9a9b7c20f26db0914144536b825201f29b3c3f30c394d8e33e85fca6b7039c05d5359881e1082980c22f26014cbe2948420a603194c2f685630c114a8e2478500a4db1c4c26750378fba04727cec1a103713d2e2f9826f013e4b3c3104e5f8a6e13526e3c49b0305030e72f8f4b1b8e00a4061811f1f3a04e481b903b880602227a5cf9d0186397c7a58403027240da814c5f30c813d2e9ad9029075e030c7ce8139206e04847a5926d092a397c03a83f90186047c006903b0e5549b6061811f0112397a814d029207b00e4039503ba65e046a81cc37f0f653f960f882829dc748a40bbc1770139341e2a786829a0b00f420a80928fff115427547c9a3320e5c8d747a78bda088a12cc11b2602045a061ce5f26c600a47ce8259018602249b28f4b02964d5c81b93392071157602487fe84b34d8c3d390290092397c7ce8d051a0e100c81b933901ca14948e780c1095612c423b80050156029c1f184830d1e113c22d83c9078a1f542c383cf0fe640ec2ae854c81873b8c3d39029075e4d8c72f80751f3a4d9c07d926d206e4ce481c849b07f217a40248e5f0052341468392ad0e6a022c81e8fe50452159c30681a10dde088c11292a3037206ec12b825904ba0c3403482df050e1f2415d80c3219949b672f936324cb00a49ac47a79cbe4d8c0148f9d26ce1e9c771935720724ce481b903f88064d623d3c415007a397c3d383e90806101481b903d0772113c92d903f24da49929b4c6f30a5612c2932cf9d267240e428185090a161cf493284b0a6970b84360525b84c2436a3d3c415007a4d9c07d8e5f26c600a4044814b206e0eec72f8029011608a402b925b255a1cd4002903d1fca17b42b3934b044606ec30481b90f92096415085b90f4e07f29b3cf9d26ca3d2a92dce5f0052) (q (ReplayFast.packedGroup 6 0x55a635a80d905b1559e1b7810d06ed4dc63599370aacb0bbc91a55638b364892ab0c40d0841557e141828505ee0872aaed1290501489e20b922697b31634325873117b12dd60218077040e019c5ba555b8d361602aacc3a70511555e09d807caaab2d1c0615553841a0a0a4cec64b133946c611891b0a9e708bc93e531f824e4c7a196d16329e50c8e1968322aaa310249975531848a54c2874c3d121d106061708180a99b4434a6654eb8ed653aa91cc41524711ab606e86aca7570bbc9d55285848a4a12875c3d121d520162028804aa9f0e34a0d46ab8b621aaaa74c2e129d151ce015947289b3105426c53c588064f12a73c3ff0119473609691cca937100ca4d4c9b86c2539a2b7c5f90add228e35a88a2918f1a54463428d851a326aaa6c71f08020924311554b87fa1882aa4c657273d45a620d9168aa8f269c4b3876f135152ce20094b2aa8b0ac40e9554380920f3482055418be20892a9fc3cb21ad54c6200821b005615d40e992b703aa069c0d4861f0e2654fc00b9530aa7f0f3c2d6953da596177aa98d53100dd54ee1e890d6aa7303340c15537881e14b2a9ac3cd086154ce389840109a954c640c85e6aa5f1c7c82e54db842a01c26a9c3cd21ad230e461863c99cf00aca6d428d99ce0a348778c5e8527194c211428f8052021a146c28f052200cc6088029010e047c149828d017d0a461498291000d0a3e114828f00fe317a147c229051e0a441258d52aa5b08a40414d53a77a354a86fc03900b9417e2049454a0bb12540a684d6a0b3103432684249f5304e499c480584a6022a3cfcfa9100a1e7a829c58d0c65412e29a8432a08300ac86f503586021b327abc58d0b8d3bbe20793b8933b16344ce4dd3881a5042402c8051ba63bbc8209433023e40d47ab93651f513bbe4028dd32096103c2068eef291e417a825d4111f5140d6a968fa920a63bbc81a80c3081e052c997904aa06b54b40a5904b2a5e41747d4811f20a63bbc4028dd328ee53ec114905900d640d420a852501ca158426c847b095616dc1f1860880d700a402483cd00d554be40292af1ba554b64028dd3005250cc061952d2076412aa96d0531dde540c7d45053900a374c9ab90532a5a4bdca1984030186412c205847f100a374c97b840524de4172a96c8051ba63ea49ab9053023e052c99c904aaa57111c488552988121082a93c40b084154960189222aa470ff4219552188021342a8fc4b507f154761048288900b20147d4540f8816143c2104e6b8816503a688c47f09592016688879fa1de39aa381c79f100a1c0a8dbc3b1236d344668880e300ae03c447c4d119a223d5ca1ac12126c934462238d1120824ccc97d8eeea667052c24a83ff00ea4f2c689c00d00224cca688c52f1a221082372c1210dc934466888d13081e10242068eef206a013c07580730006000401a8037017a11ec031842905be170c0c081af2869546e1288624aa330f7c210551781c6545609c928eaa271a5c3645511881a543e32484229fcb095c7f2550d88fe10441f2550b8c7e190c1cd85fb2a1313e43a755078072488aa82c0e7251d4dee201937aaa07103c99755018832024aa7fc47f268d53f62f586450c1153ee1ff94f987a210c2a7bc35925750606a7481812695023e202808ea447104491154f581a203caa79c751113a0e3c1b954f18c720fe2a77cf2702d23e828f9c68d0daa18043804f4da3e63d32355c1e10c5a1aaaa76c2eb0d8153ae34385c30d8153a634582a6a9cf0bbc157c69f055d53963c682fb1095538e2628546a9c31aec74c54df9d7a0c2475254dd845e3912a6dc20d03a91b5e34986c8870b18bc3b386d70709536603c80751ab20c246af54b580f252d2a6bcea1045e396aa6ac6d50619534e1cc8750a9a30e4418d54cf87221902a66c01d00164b2c89181d6a9970b4c13a54c98d4a44f2a63c2f10d46072415954c58796203aa61c699298548d61c683ac832348d40c854c385ea1b3aa60c2f50d320aba96ec41525b952fe1228622a97b06840db54bb8e9e18f2a5cc257050d52de38a8622a96b0e4488b54b38e3e188aa58c1a1037520de41c8837004d52be00a809c810304d404054ad888e25e2a55c46905861b42a54c84f223201a23ffc47f0ffd529e01582a904220742a4dc14f293552960a5808ea9471484212471d8e3a1a0aa50c4970a01526e016949aa93f1a0c8e483b3272d52762948424849b00b4126808aa937093404754998e0e1a0a275c04f100e0f140ae844f09d5525e17982aca92b03940ca54938356009aa48c04900d9523e13791aea91b14bc20f548b8be2490aa44c6790cce1122a43c3f1004d058e13793a8807700ec0b18092a90b002404351e580124792a41c41328a95206298898ca8ff0f34a3ec049078d16962a785a4a8f70dec3d9547980124352a3bc02921a949962019264a8eb0bc415654738406069c0e854718af215c4341546fa222095c31a546d8a1e109aa35c26127f54df61f4937ca71710349c55469851e0e043e1436586ca1c9aa33c40d0c921092404c415101151962f98401272e47e41fc54638aea101412890f4a5bb00f496e8094a8c307540e981a905561a0a083c2330612041c00293bca8bf159c0d0822f0bda06ec9de860d053a0c143768374a8bb1014129808ca8b70ffc39a4103890a049c0815213827e) (ReplayFast.packedGroup 6 0x3f52b8ec3cb08615c6eb5981d6ae330fec82556b3852a5aca915c04f0402168c915571783164d62b8ac40f05255c4e120814d25921caab88c14d022d07be02681eeae1f0ea4140570d87520a129d6c20d0056569a94ed29d275a446c3338752ae170c0490350538826414ab84c3d908615bee3aa96fb0ca2425a3adc75b083d5b7637a96dcae0f0904ac9570587aa24dab81c51b083d5c062b38561203d498e2cd926317a618f446184650cf21d3ab7fc41907c952e62b394b8adfb1bccb6e56fb8c8a191c84c45e38b06178a438c6a310e15be6107802b2d9d302e33c87209813302c60482d8adef4c5423083c8adeb149cb5056f381ba0302b78c5eb0c8e181ab77c5eb0c8a181ab76c1410f3d5bae3588642add3012403456e78ca21914813435586aa046ab72c3e9086117861e585e0adc711fc6e556e1891e2022a5cd61329723e72307c5670c1d5b7e9cd8640adbb191cb2a56118c8e5842b6dc3bd17295b6615180c2adaf1abc3588798894b17ac82c84a527b5014e2cd805317a65b3410456d58bd6192430556d3a5860472b68c3d108695b3e1e79490901f5b2c34d85e680a7166c40785e517a6014c36382d92d9b09b439f8642ad97179c2f2854f0b0552e60f894b8ad930f9c21951ef8de647bab63c495029a13520d2c1a50a995b161fd853b0859346eae28d1aa65b0fec29a932ca5bf003496f56c38c925842b60cfbf0ace3e32688c5131a2157a638b95e8ad7f17ac32291029eaf19147ab56bd87120d443ee56bba0ca3ef48ff8de495e70a8c57956b9a41e44222f7c3b30352009a244c5ef09120f92549c5c115255ade0f585aaad6b125408e56b385de0b62b58c40b2171436601590d8ad5f039c09680baad5b1e9c0018072ad57113cacf56a98c76177ab53c5eb0c6558b6324962cad4b0a8cb51c12b017d5a86242812d09555a7e184890cad3b19e42338508ad37145420f5699ac760272b4bc6552335487632a921cad2b11fc937569385f6177ab48c7170f355a3e2428106ad1b2bec749568b8bda1832b44c23901c65a1e15181372d0e06ea8dec12501c60a8c8de54ff8bd653fab43c00501715a162e683c8ad0717ac20983e4ad0304e44d8567f82724772af8c0e52be159f600193bcacf70e3c3a85679823e4a3ab3bc6530b0e4622a4fc7070e22527ab3ac655234559ce3299102ace308cc9d0c653274159be0728a0cacdb113cb20566b8dce0c62b34c04f2cd2113c23b5669878a0f242cd83dcab1b0494184958caccf04aca82566595f63f42b31d32b0d05598638b8e5eacbf04dc9b0565d8002473a7a9d4351ea5596e2908428acb3143c6d44e5f891e397ab2bc59b079159562f5860aaca71d0c37556518d8a177ab27c63b07915936227852f2c81592e0788302ac93122c08356479cfa591628c964388aa59060728476ac7f38f4b1ed4351c5158ee0ae9276ac3b58748d75639890a4f6ab1bc567037158d62b385611f2558ce24591c2a9e717b4a795631827212c2b17c73d0a6e1e62b16c5672c2158ae204841eac531ea43605627852a0a640eb43698aa20fe20e1c1c305e20da41565625881a102483f5623852a0a64336867f0af6075ab10c3d323b5587e108820305b1587612b9612ac370c141135619819a0b62b0bc58d1711585608f91c4ac2717b4117924eac2317ac304560f890a04cc083560d8ca64faa7c0d4351f01582e28e917cac13192421356078ca646aab02c52f1c81580e01081d084e705e41399108ac03049c8e354af82e652bc08e55ff890a57eaafec567107957ee09384aaabf30334056872aa94b100ca5255f784e605e4051434b85460d2a0edc20503b557d6056811cabe7052c24a84d6abe304dc0ce41ef8b3a07baaf7c751073e1cc45b355ed892a0462af5d35f07f157a60a684d2aac717ccab155e7a1063ee4af2c6e51ec9578e021804f07b1578613580a1071a0a12aefc129026a073e0a18f2c8383073c0e055dd83a6458414452c9801a4b22aedc29505320762aeccae30796169a4c9c993132a16dc4cb4177809605daaebcfff1f524002aeac22d2011574e2428131095957460b995cf8146005408e55cd875e0f5c41855cb87d20fcc31155c9809a48a2ae3c26b0141571635986b52b87013c1e455c1828605047cf55bf9f4e051c7e5557b881a55eaadec22d04623fbaaddc48508fe3652adcc64d0c9e42b2adbc40d08123772adac2492b671c7c30f55b19b62149c6d355af881a10247da558188021c7cac0954cab5b143c2938fd4ab5715947ce55a982863f1a5bac6b3079115769d4826b100e523c021821b042e157403383c7078a463406c90d08abb085c10d93a904d6099c40383af291e010c03b917f0aba55a41e486b30afe2dd2ad3c3d300d956967c78fcb2b47068499352d788024b5aad0c4010c3a0fcc267559f88264eeaacec26f2b3717cc8dd5599845a3e4aacbc22d2005565624583e4a68f11fc2f89346ab27082cab85591890a11fc7b3558f80863b8aac6c48b02c20412ac5c295052e0dd2ac4c29b052e046aac3cf8f02623c92ac2c09d02da48a2ac1c17301394b0e24f92c2ab030fcc26a44278a3a109aabfc3e92afb0fcc312557b8c9e108aabcc40d277155de35d847aaaeb1a7c158557387ba0f1aab8c2a903a555be33386770b0155b602788072ad20f22ab5c54509a9)))) (q (q (ReplayFast.packedGroup 6 0x25b489c8972ab3356c4acc822d1f2e3e2c3269616afcf43bcbf35597ab2e08b46e9901eafcf01fc114933b291e56c4bb8822d1f2e55ecba68f98afcb568c7d357d18e3e5b1a85ad33b243e523c85a825704ce5f8cb85c21b2e9e010c036801100e2523c03b809d019a5f44079941d2e155f8e87797e19f2a3f74bbc95a2a16b086c85a8070afbf3efc7ee957b1fbd178e8d7826721ae467499d948f043601c42f18435019a5d7c90396cb283a19ac27b8464847708ec041471d860a0dba386c70d0e395f7608e8117069e0d5c14455f9829a57e2bedc22d19e1178e35786b30cca19c42f15783846a5e0abeccfb91f764d1c7e057d7a1263ea4845514b8cde452abeac7232fa719a42fe578d846a5e32be8c0cd01e60be418082890bce184c30d83f9087e13f423250b58086028c14380cd219942a685e90b5268e42a2be7c5392a455e961188da0971b5e94761813b1dc92b361188cc495972b2c5c68b890b762b32be6d2b51bc15f2e33e8580820b0404082800507c60892bdad12f0cfa112264ccc9900fd5ece6e3811aaf1b08c4bc655778a4655dab79c6bb0a6211eaaf4c20d23ca074c91f829d2de532662ec97b52f6601f490f9429243e04a408f8229256a04d47e48f332ef600ac10695e91f7e524464c55e9881e487c95a8fc9092a4efca9b84211fa23f7c285939507521c5caf48fdd06ee1a9489e9278af93111c4bd57678cae3812baac20b04020b62862c03323ea3e52081c15f218a040aac0d5810276051c7e455819f4a04f48234c999f6648e4b708fd08bb3176429692b521de3f1a2ecd767193214b42ec807f00fa04d47de95992a865d522ecc5d9193214b4ac0807d026a05047d157678a5a326491890ef1b55410602483cd0789326629690ef1d8d1766296921f21de3f5a296cc990bb254ec64c9767208201fc95a852d2f8f43bc7dc452d881e504420792b52f8e15d41188f9f2f3a14b47e657c7a56a5df2820d7670bb2326403f9531208201f409a95b0aee308c4bb85041845256049ac90410a165f1638997b8af830914bdf5777a56a3b0abb4c0e7141917662ec8c992ece5da495a92312eee15d49588db8aeef4ad403f8229045a36e410783fd2e3a5ebabb4c07f2ece32642ec83fd24625da42ba807d026a5e2abb4c2292b6a187c87a976f0e325f02bb3cc992ed201fa2ecc07f2eee5bb4bbb8c992ed208a4bb3871f05fa43bc2ec5767a56a08a403e811f02523d941aa9766aeef3264bb482292eee5efcbe2976f84625dbabe2c03300fa47d40a09770af8708c43cf57c1841e074c8b097bb05615dde95a8c992ed208a4ac097bf2eea5ddabdfc20f0aea577417e5769aed201f409a81411d795da695a97692f7b43bc761576984521c7c17e807d026a5da2bddc2812f570b04bd55581a51256021aac20f0aea0bf40e992c926fa0d52bdcc4012b965e4e94484d499335ed464c807f043608a414483d100e20e7421a850b01ba487c95a9793026a0672bc9c3d12f2a3f2264cc07f243e32648778fbeaddb08c40614c99af6a326490f840f256a5e4cb7694111f915e4e90f9763a1de2d1c7d256edaf6a01f410d8c99045204d490f81291e66125420793bf2a6e10847e88fdf0a165c3caf483a904ae1b0c04b913d27ad410603e95372dd9326690f8ec9026a020c90f97931e060f4410d80711932325c114828305120be41c5921b20825d8abc9d21f1d925e4ca0857b5a43e5ed4bdbd0ef1b595ed691897b3a43e43bc76457b1a8460f62bd7c61f0c4243d414482830bea5394bd6cae30bbd5b8629a96e0af570afc13a57a98ab606e2bd3c2490c3e1c6c97357a5827a051c75e57a382c23ab2bd0d5b5062e1f742fb861caf3f14d4a914baf88aa145c3988bae990731fc6418682af3b0924a1d579b87e6135abccc40d1e295e5e1c48286af2b0fec2185793881a102478f93af1ded5e4637b84b0aeb3482cbac51fd8a6a47f2bc7c415083240b2bc6c22d1fd95e2e1168d9eab0f08b4ac35789845a3302ac0d3590a165602bc3c22d201d5e161e783c4af0708b47fc5781845a3d0abbfd77d0a4e08b47cc577d845a3e3abbdd21f2ef308b47ca5777845a36e2bbac2292ed55dce3828682aee308b47c4576f845a36ca2ecc22900fa047c2ec95b1845a3e322ecc40f26b2142cac0976d2b620ea438a879b0512176430f576d80be3f94889576b8066017c2078fe501295da61168ebaaecf08b47ff57658ce61112bb1c22d1db55d8620d848b02d24f1abafc30101e55d76ba3828305120e2c894941aaeb74b2c366869503ad5d6616c9741050e5d5e1c78640ae8309a4ba05755ab523ec4825c3fb2472412c7e7444d8d761132ba9c53908695d461d1921aae9f1acc35785e4ae9b0ea4144574b87a6564e99f88072752033413580f3294e0aa41d395930aa615ec333869b2ace5d2618d836eae8f0a5414c81d0ae8b0ea49265491879a5242ba1c4bf088d5d0613682d8ae7f4ad47ff436987f601dc247932d225e0ecc1b4573d8a765b1ab9dc41b012d5c6e025838d2e355ce695a8da6ae6f436c31684d8ae6b04ec09e8dc8ae6714acb185731874e483ab97c20905055cb67cf8f9b2a1a3e82b95c1f71f395ca61fd9708ae374dc4b8d572790961b3434b84d6ae4b0e9c1435723ac263e5ab90d129050d5c7e1fd921508663edc29a959f08aa) (q (ReplayFast.packedGroup 6 0x2b32c0cc79f294e3992c0bce2f1c6a529c7165815a6925d72c09ce7f1cfa39b45ec8e84afc34a740218cc104524abc1b4948f2fd20a24c059807301260341d595852efa48549a39804aefb08ac061529dae0606b48d7826b198208a495783690086523cbf0821704f65df494e8c6518c26034c01d5852b314a76a478369255e46bcb8197e10aba5df413d826b25395666bce8715298e55bcba4529daf024a7428590592b3239ccb218e90afc35c0c9578369291e5f84bbed78130065df474d580d845639a2bf0c41d198208a414483ab06d24abcbf498072e0646bc135826700860274a47916f00e20f4cbf0816d0c4a5612bf0c17f01b2432488785a70c3e19f4334878f0f1a11245ca57038436330411482892a764abc1b480432e0638f46228c410456030c1d395852b1e38a43728e7cae0733041b49703301a010c04e817302ee54ec8d78267198208a41b4948f04364abc14497e12e16603cc08d4351c65603e299840d2711603610d822905124abcbf483ab300e563cc04c22b1865601e1158c34ae1750d471a5703a35e099cb8183cf2e155c0e9578369291e5fbcc0392af06d2523cbc097872e06193c74b97791cf1601e10d8cc1255e0da4bf498073012602e1158e62b01308ac9a38e60b00f523c021809d198208a420087130c4617dc9c6861f04365fa48d78267255e0da4b8585d70f26142c1158e631c72590c72e5803ae065fde32697f6b003010c62a8c5924514c9ebee815b022d33069578369291e4c9c8d790d72a46095c1e6850b2fca600cc0093d919824412c02ce3f286a38aac00d8012ff5600ea91850b21ae0f34957979f3002391c74a96431ced6006ad19800afcb5f948ce58019c9a394cb218e36a64f585c99357ff8a524162bfece3d1cfa3ea473d532786d24abc9938043291e46bc04e82572ffa44140b997f4affb5ff40b98cc0affb568cbfdce471d1a3ea474a57f59c6e39447d48e52aebb50d47205327a64e585ebe0824526760f4c9d4826704d65d74b0b5327a64e4abc1b48043291e5fd471b8e591c9e02740b98e530a3a5fe482c8e54aff346bc13392af06d238dcb8583cf2c863932bfad327092a100495783690086523c03b91af013a095c0b997f4afef193c74e57f5ab46493c74197ef0bd2508abf9c2572b455fbebf78e46ab33391c7218e3b2b323902b23d6471c795fc6abd8e9caf0f5e1c7235647ac8e39b2bf7ce952ef239dabf0ce471c7a30b461491292f0f55ec7245327a55e0da4882948f06d24abc8d7825719834c9c6605781881a102c74a577dae06195c7515327834250d49938e46aef314bcb215703883e5c0c21385331d2d5c0e72497031c815606a1a8e42aacf14bc82c51059c6e50d47114cc1ab4638ca566c6230c3e17d42c04369959a0da48ce921f198208a4bf59104a20f0ddcab38152a20b46740ae97792f0e3ea493b978127b24412660cacd06d246bc12b919d243e523c04197e12b02577c99f824102da3302566d19d2fca0da456690d7088e178ca4791af079a548c285919d02ba09ac03d807f220e5fb49ec97cf02a6577c116977d286a3d14a1a8f471e82192c542577d9e4a49dcbbe57edafda1502883d19d02ba441abf6c3a92fd25e7438a91392ade492a882c22d202d0da61b48229233a4414bf5d33f041a5f8abb8c2f9051144161b48acd242a178c8ce815d235e095c90f948f220a5de4bb893d9286a5e02bb8c22d2046407481290170be2529e3259226a20b08a41fd90d72a460f3428591070e3e56d4aa695cb0bea16043509104a20f5dc4bdf95bd026a08b407291cf00024904060819706663f8a1b4d107159a0fec2f1919d235e09ac12b921f291e5f8499f80cd01e65fac1209707294e06a489793e506d241740bf57eba43e50a404157e181025f822f1c3d10bc5441e8ce91072fcb4cfc10682452fc703348668288a20f2b34a9d83fb2fc6092438f95b52a9a572c2fa85810d42441abf1d1af04ae523cbf18083026a05047c457e3810604d40a097e4afbf195cb8157bf845a08c47f55625854606ea85ac22905112bd6abd879e8c4b1a048c68af4897712ec3124acdaf7e2b3485a921f2fd608a4b1283d32b265d8ab12d7df159a46bc12b90b5243e523c1e796252136419c2f89435026a104c7b591cf07ca0014000822708fa488c18294af211d589685a83cf2fbe2b3490f948f2c4a5042befd7eb04525efc56690b5243e523c11897df2fc63e92bf5c0812f7e2b3485a921f291e5f7c8ec8fa504825f8eba2974aaf7f2b348d78257243e523cbf1577f99c6339416c575daf7e083401597472eba4cfab0bc20d2f7e00ac99f826707a65714b0b5105a20a01f2566d0ef15993306a1c80f2959b330403f8229235e0834bdf802b2e8e4cfc1358267216a2b34baec3d32b8a201c066943905b12b36114820d2f7e00ac99f8267159a0f4cb0bc807019a5d72660d0b52c2e01fcbb88229235e09ac1338289074e5dfc0bb822d197e330416c577f80fe5dc4a4795b12fd21514bf5977f29595faebb884012a9a5f442f4822d1f2e3e449a48f24ac2f1574b0b57e984925d32bf3c0d907915c36124970cac2f086c1e955ad883e56b47e297031f9952c615194b0ab3317c4326858d07ca18c427292ecab2f19342e350b5a16a4ceca47807f2fce157488e95992b2e25bc4b885b10b6e) (ReplayFast.packedGroup 6 0x489c90a8e5a890f085c24387c917323e345688f57a86a3cf2568d35724ca575a3e4c487042e3d5c3e48ad11733466412197ea95a3010c5689583233205745cc95671e8750d47a04b99ac6a3c94b61823324ee3e249e28f8e95a3192420693ea8f93121c7ab8029042e081c021948f00ee3d0c940873526764cfc106824307ce100c8cc87c915a2560cba5815495a3033408f855d02fe042c013857f088e45bc29f960b06022e645ce8ad10b7642a27a1c20700863e547a190172b06476a7a1cfa90dca403c9328f429eaf3d5c3248ff9043600a40218069081a085c9f58177235e03cc12b830105f21924206957b2432107c396850b0a5e1e647cc53eb883e4fac2978f909ff3086c01480431ff201a27abc21b0052010c0348217040e3d5c0bb958301e60be48ed82430511476e7ca9059a86a3d0a7abc21b0052010c03496cf042e081c7ab8ff984865f8c8cc4f579f2a3fe4bbc9016890f085c1038369090e3d5c727933b0056083482c8e7f2d7e08a411983d32b26030a82cce3d00865b3cb2395832c793d5e0218369042e121c8d78f5720b2560c0bb91052efa4cfc10696bf01e608a4bb850598c921034aad4f5784ae3d5c10383690086523c10d96cf00d241640bb80f306020be4324840d2432107c396850b0a5e1e64bc35059881a52327abc21706d2010c0158e372c12394cac19104890f081c10b836900863a0472b8e45081a4cec29794351c62560c82c948d079e3a6210bc487042e00a41038043291e3d5ca3b9433235e46741ff8277048e095c135806908660334612933326ae584c7ee90af1f5242e2829c24705053d5eb0e8487042e00a41038043291e3f7484d81a11eae42f42b290530116100c85785291f525a8485c95831f09414e114824703760a8c82d4f578052081ca47821b2d9e41fc29794352c863e149ab90b8890f085c2439477235e30c611497f2984b055429a817e8abb3f449c38fc8890f085c0148043184a30c48ce91db07a61574034916f05f2095c2434cc18292030a618c043275258840514c25a35e095c10b80290086086c034919922de0be42434217a91e0da410b82072c3a3a7a381ce4700860394297943508ee38cc22795832fde0f3ca0e4487984a0a2210bc217235e095c2f1820706d2121cb0b93d91861121eb098e451d323ea42f88e8b242a529c7504217840e0da466081f10aba086c10b8e811cda39fc2b38f56842f0da4660855d0436085c0f8848702ee563cc00858d0aca565a243c3691982086caa741a58bd6159c20b81a12c2608bc24483e5277a4c1c0dd96110c1a121c19581a5054a1c0a660c0431982560c8294cc1840e0da466096051cfe3a04b19c22f2d7d58161b4954f840e523cbc0948d2752095cb0b96130a2a416474c4cc186d2553c71e8e7d2c8e1464660548dac0a3a4c72086492919553ea4783692f0206b4103954f04ae585c28a93eb2c0a19241e7941d2cda3912b0bd6131d25581628a93eb0c923914b218e74ab3308bc304554faaf6553caadd3eb2c0a107aaa7c649050e0a0c75083a904a9414e1038369235e095c618d0532c2630c2829d6131c6133061e7966d283930c6a1a8e44984b08a4ad14bb7984a308c16c4bb58e622eea569c0a92d492b36054812b2c6528b65698bb50b862eda2e3c3b307ce0fc4311955b0c41081e2e38043013a46bc1358267198208a49578369291e2b34a9d97e521ae395472c8e37186230bc1e685ab1c9a50d4072858d1c464f640b695851ca611a4103845505120be45164acd8086027456681730b8e4abc1b4961722092b3656685c7255e0da4a4796171cb12b365669052a53b00acba350538b8e4abc1b496171c9e3954ab38e36959b171c95783692f82393c71b8e530a3a5fe22e3c043013a05748d7826b04ce33049578369291e5c0c566817702e64a7482981f1042e1574c00958f0aca56642c6954f2f3e6014b1f85c70c965c2aaa7c1f12a9d56666328c61040d553e2c685c70c9a192c742505386d233048d7826704d65c0c5668177008602740b9929d02ba08a4957948f2b320ff4a9190d72f3e0a2427983cd300a58fcb85977d302246bc12b8043013a01dc325954f074e45bc034801107f217a4829958f987a30e4ac7554faa9e01a400883f90bd2414cbf0c22b1cb95df6ac08e2eac7f49dc7105599808602745668173255e0da4b1f8acd02ee330411492af06d2010ca4782892b323194630980d074e48a2accc369198246bc133826b2e062b340bb8043013a05cc94e92af291e1034bfb97872e1655b6299841ea53b06b411492af253a09ecacc98073012081a94ec2292fd20a24c03980922512b36566855d253a5c0c8d7826b04ce095c66092af06d2523cab687513026391c74a8ea31cee147cb21556da35e2b3494e9703035a09ac66092af06d2523cab69523242a5fb4c05822b1cc24d1cbfd556da35e09ec10b9703035a09ac6608229255e0da40218c451882600cbbe4acda53a5c0c0d68cc104524abc1b4948f2ada391c74197fb301a0ff45669810aadb46bc135948f2fc21d4494e970304ce095c660822906d20a24c098d532e0646bc135826719824abc1b4948f18825ff4bbe95b5074e4a64ab658138b56604ac0ac5f1244d604e0d68229255e604c1fe95230a8208ac2f89815302e2b34c0c980a959b1c7cada905d0d42))) (q (ReplayFast.packedGroup 6 0x83c96481d3029a564c08d8267069a0a02ad9d16105010ac6a478043056243bc6d255b182e6028a158c2b1291e0ed4021928d2d7542d611880828563523c85a83b50c52010cad896090562487c6f342b1841e09142ba82fd080256cc0e986210d3e458415885f505020bd4bd6560980865f32b02c0172b0556c68ff948f216a5f0490f8fbeaab75c1c8f28ee2a91f556c021903d291e356aacbd24d0506099c8945593ae0e483cb89558f846638e2ab3c49b02e6140aaadd0b5076a010caad83d7291e559c021921f1b5a0914b9c958f2af64a446d8558f9b5619342c683b50c5216945c45567a43e47fc94684131fae091495a84212af63f1c28597c51fb5556e85a903d08265044021921f1b5a09142ba92b51b4e01fcad997a4aa9f19243268dfea91b1bb4258533b84825d1285ad33b008642d46ae91ff1c6d42d6877804321694cee021933b06d230048ff8cd4a677523499d83b5008603c41ea91ff0a5e0394b21957b1422359c6b78a0d0a6e111aa47c4132821523699d8043207a356a9f5d79d2fd2156c0f881b8a677104ca08933aa67f0ea4b48533b808640f4bc5807ea66f1004be852918e26187a4fac9f50c0227ba2f1c2b50d46178a69bc2ff0439178ea6082b5055a0bc42ef8669058216b21b4c55106d202ae05593370c5234dc7df8405049606840459291001202a42f197d89a6f02ac99b80391a6e1014125808d0116002499d8149267e00e492e533f9eca32bc7d492411ece3da40bb95e12452082410b533b823e030c0718d3b8546030269bd08701c604e4b008fa91ed6423c8fd80c102925b62055c403278a030c0558fbf049608ac046814b23b63caa055d3c501864cdc01c9241015615a6125855f854608ac0db40aba78a030c69b8d391a76425407182a3034208ac24381bb015215a42af8f6b092a02aa99bc0431bce101412585f1011a022c00493371bc254346f19583013a58ec6c85337a78a052c0618d911fcb08ac8ed436986d247fc71e95b100fd2716a8b8e7a86d3010c9588d628617126c0b9811684b702a400340ab854608ac1b495a3060a0c1c185825b0086029405580a7023a1fcc0b681710f7e082416d81f5055a03bc4e24081845a02020dbc1a1036e3f94ad152d1876a03c48f7c3d511ed476e1848368a35f121409391eea1531bccb784d13800a089a612c40300ee40fc24a814b1a2526be123814929cd154690f89af184a010c8548551216b40f46cf455187fe10cc02180f100ee42d422385670a160ffc2a891af2c26081c7f7c2471fc9154628585ff076a039c7f7847b10a61adcb418551266d46be6d08da7233305149e950b58ace0ed40219215045e5844b8f8db0a15303c42ff83b51ab638dc07385671fde541cacf8e41089e5c642239769144228942eb8647172a406629c8e48984b17fc0218da51f1a5b0461249afa43e26ba7fdc5672d11389637f9630935f26bc02180f10bfe0ed403b80e5286a38941ff8ffb2032111c506885307b25a0c23e8433144a0fe428586472c8611ec35b85511b7614e46e14551944a18a401c948300c2161c31581f11456177c37085510bf9406690a93c526663ce47a382332db93fee1ff943501ca17fc1da8629008601dc2b38fef086210cc28596431ff6111c4298a21144a5a0c2e6847d14460fe4315855114561b842fe4ffb8ace48549e293332e3208bcb088f7e9c4b010c71291ff1ab93896072804301e217fc1da85671fde38942238a0d144228942e68a230c5a584a712c567008648541178e249fdf0f6407c8a129c4b58446b797192a0e3a5a612d613045e4c1ca4149af876a010c1ea80f101ca50d45069683088e11f461293c5018604dc4d780c102960a8c79e4c25876a358cb238e292b3e47ec0b9844f097e140a5ccc69f05692b462f584130c6528b635d85c49113104c398851708aa13ba442c12f28011f262bf81ab25a20f222bec5510bfa199c2be47038d762f022f1d5831e55154e44281b31111121e09b82a30171109e068846886d30684aa0421784925562103c22f1f39010e10b8b99042e121c1b4948f0086550c73b8e47286a38cc9ec96451d29010e2438369291e3a0c7238487291e0da41038e9f0aa63a6c3298043084e3a54ac198108aa7523c24383690e05085e10b8487040e0da4021948f1cb2408c01485ed0bc6154c80391af233a43a4a3b943307fe09acb808277048e18340348fef08661bfc0668c2524ca40422a9d48f042e121c1b48e59040e408c2f185ed2ce6407c2a98f968bc700a41148233010e022c7f7840302924664808963b1e89154ea478217090e0da472c802904365b3c7fd852f286a590c7a29357203112962b084a4890f085c1038043090e46bc8ce85e304d6154ca2d802928ee50cc03583ff045209dc1238069086603342858c2526ae49943e496bf1f263fdcb2190148f933e5480b8fa9201d154e1b48207090e178c3e4820d2a86467499f80cd235e099ca4785ab22de0c0451682f905e600ac0ae826b15a24f64bbe85612d7e08a40e981d10aa615ec89796ef0cce1a6c996831b300a0dbc93b86ff1c492b465688ff9216a5afa7fcce732c8a3a42568ce411c864bc471d4a2d9c8a39d474c858d286a38c49ec8e9308d2115451647c9890e46bc12b85e3042e081c1b48e571caa17ac32287c927b244123e4ce532fea) (q (ReplayFast.packedGroup 6 0x74c742875105e61cc44f241cd809e560c73e880702e24ea41078629039a09e410f82b18eaa57ba12dcc412752099c403816d2b8a083c3238e850d1e44a40e6821f809e57140218c411d0a5614363964a83f3487c73641d58ae64fe20dbd11d0b4a15fc0ea419f8456493a080c20f0aea5eba055c41300860ac40cf81f9043e02ac6d685f1080a092c0468101278a05246d392431b1104066cf855f1b4102ae05582b1033e07e410f8101007249042ae84130be206840db93c51bee34f4402945d0012096c9218ca519523cc49a385e31e5d096e12d8f2c9bef0524a2e91fb1f924d1c7e84d3d9e66490c7e441b78be202ac15881f9043e067c080855d08260ed469e81b704563e947cf84052486022c6fb8f26836f34f415880ab03f2087c0cf81010aba06dc0aa808d080a3e948ed8f32836f34f42f880ab056207e410f819f020215741da81b705463e94202808b1bef0024ac1972c836f02ac158819f03f2087c080855d036d34f615880ab033e07e410f8101034215740218403011a052c69e822b25423c9a69ec3b52e091576114824b048e3e948ed8f3319ee3e946728fc9028a157267bc24700ee47ec042935499cb100c3adc14b207e125400685ef822e046c1c9926a8203104c7ca85f1080a092c045808d0012047c2f78f250152490c7c793c51f120c2404e815d020117be0a595831f1e4d1c7c841f9833e02ac158804303f2087c2f78ce5076a010c1eb9395008633dc6ff8405011600243ad8def0a523ea4b508df72b06365a3add3c50eb6373267bc2290496091c6ff8dcf0aca52c2672c043272a36f23adc22b126d17be07192d08bc705dcac18ee32bc2082410b81548ad30524a2e41f9a3fe02ac10f81f9033e0ac4209875b0bc604e4294938b293a5a84255813908fa0f8c0218fa9034233941118227045208ac182856919ee36645f78d9d2b762fc4bf481770bdd33de0a494af28ba37e22b4c0430ad252bc6e54ce5882618b4b2e83ba8bc70ac4055819f03f2087c8ff875b0826010c6f885e30a664e222f1c2b10496101404680431bea178c1158dc92fd25e740a487152e1a0ea4a63862304d60dbc660c5f70635178e0218df50562092c0d0819f076a18a49f58dc90bc60a8c1ea8aec8eb7010c6df8db9080a092c2948fa901165a846dd80092b06362a2f7d5e1041107e610f81f90562100c05580430bde0234125875b144750d46cc475ba3f65de46fc45699b3215a46c645ef856207e40cf814b278a0ed431480430bc612942f78673a86a36322f7c3b50546010c1ea89488aa308ac49844a5a86a362a10fd511015507e6071804325a1067e05582b10086449c940873507d2100c0cf81f9043e36b49468fd6843f19242a8821f094a36aa10fd28d2c724d1cacf8f31089e087a2a8cfc7251a369a0fcc2b1048600b41079747033e1cd420180ab008607e46d38bf5271636c49a3868f02ee36a20fcc2b1048600b41079747033e1cd42019281023e449c05581f91f921574672938b02ee1a3c7ef41f981560ac40cf81f90c921cd420183e904864a049c596392b3e51b4227821f02aa5d1479b421f82924c847d086ff04665b520fcc0ab0c9217ac01c82b1048600b41079747033e1cd4201928108260ed466c81f91e5a055405497451f9a1544aad855b0c12001c303821f0eb648622a8c649082656b20fcc7350806083c1219281005a18a4021807702923e7c11996c30ab6479496481d50bde069c2d69204833f0ac439a8403224e02ac021819f23fe553c0fc8df12ffe37fa0fcc413293a104c1498dee833f0ac4055912704861cd4201802d041e5d1c8ff8043033e37c4607938b1f5238140fc8df8833f0ac405582430e6a100c8ff92810826010c2f58649033e0554ba2841f0a6614a46fa419f8e6a100c94080430292067ca4e8dc8833f090c016823323be083c8f281d52222067c1b4c257044507e60bb868e815702ac0fc8f8d19aa0da2055c1f90ce6154405547a7848e517a339c1f91982038c3d382b100861014125808b001233dc1b486b305ae0b1433286730d6203bc2258a23145618ac5124cf79ffe575cb0095831e7933060218db718020da23d3c2b1080607e42a880ab04960234158840303f24f1406185510156092c04580092222095c3d38cf70f6f08acad147a7856207e40a583691ead1e968948288815707e415890051a7a02aa0fcc2b10086449c940873507d2100c0fc87a51b4a4a347de47a58f4a379c94690948f4b1e946f28de12d7e08cc0619683029212146c847a5a51a4214b008fa91ed24234b55932083f30ac439a84030486449c01696090ab615dc0fc8fb91f7e42a43d38fc283f358242bb855b05621cd42018243224e00b402181f91bce378485487a71bd507e610782b10e6a100c940811f0486449c01680e303f2421c06096011f520a747b5908f2c0a0742347c20f2b2d07e607180392c1215dc2ad85af05621cd420183e92502047c121802d035a104ca2a959f00c2164c22787a719824c840aa831d01820b7c0fc87a50f6e0a9c34780bb2de202a47b75321829205cc99094ae99835f5c85496112bce08cc66047a7841e5d1492682830186456c12b81d1033e08cc3d3560980860ed4158820f005a01dc12192c923ca17bc314911115c64812a47c6f32e650ac6a478043056240f46b15593892a) (ReplayFast.packedGroup 6 0x238c6508c89234e476c0bd40fb993219fc33680fb123a01d452f8bfd0052477c6098bb7006200f48bf8d2119e2160cafe4bb7881e024c0ae931117de2eda609c24305152fbe14b829b17dd2ff652f80fb081e540c601803317fa47025f7c11d08fa126c9378d46976f540c6584a5f923a03ec16382cb23b605ec8ed840f14be059c65a8bb725f62fba5dbd1db196e01d433d866d058e0af401493c523be32ac656925b1972469c65e8723075a1bd41cf896494bf01d468291c1195a246c5f7491d81f6103c6118ce919ae047cb2e809281f7103c07d891d0206311a48ec0a9263e01d40af840f26a634146018d19123700a48ef40fb858e0b2c07d817b12364f1403a815f052e297c014891d23be0c249858d0294bf057c2078a5f061247045fc4a5f82be338a48dc2c7059603ec0bd815f052e316c48d8c330612247248dc2c7059603ec0bd815f057a246c6098be69237246c2078229048230bc928930b18c230e49d7829318a9246e0af828b185e08bc48d419992ee032416382cb052e0a5452f8bb701f605ec8778c1d02be34f46a182490e3e0dd41b7811f073a0ea40cc8c669a8730cc1848ce29a7b057c07d8c47024e054c4834ce3852e24725dbca5f12ee03245db8ce299d3057414b829b183a308c0b3811d09363132671d0ef183a3bbc6234cd7858e0b2c14b829b022a371cac44c798e2a0dba5dbc0c912ee297c5db8df7029a505460e8b4718f1330e2f992dc976f0b2416382bd059643bc5db4c6d848a0a2a52fc0c912ee092c9578a5f057a0b2c14b80e32a2e03bc63692fb191234f463c830911e531b612592af14be038c66191db245e31b2661d51701c648bc6444bfda62205745fe4a5f97da103c52f932f1805297e14b82951a7a2fe409b8cc314be2fda661cd3d17f204dc97a814b17de057c574c0a92815297e151822b14be2ba40a5830917dd2a961848aa497fb0a5c14d8cb1211a350a4bbcbfd019231c4207897724622fca65fc20f2e8d25de03a802923be19b415e86810596119c22480f311f225dc237842097fb03245fe8c29197e19fc3368c990bb216bc9ca858119d201f487a811f07d2100403f95892b0d32fe9628c2897fb30a4638840f19320914145976d17e50a2e106929c81932ff40648cbf051630a265fc04317e648f4674840d2772335c9e2840319861cd465f8be381ce44fc039428ba1ba01f2064c04317fa2fcc20e804f199202ac674826f019230a490f8ce30be618fc2c3905e81932ff420e804f199202ac674826f081200c4004804317e62f8c04892ad19c60a4c66f80c9197e090c95e40c98cfe19b41458297035a068411785672c2606e42c1895706fe07cc0fa80070f6603249dd50dd823e050c0948cd71bee3292476c1f711d9301eac1815097fb301c86e804325a24a848ff8be7243e55446068bfd18054a8614b829b1872347495a8d19091e50c495052d1a5a2010c8778c472a2e2f9a968d2d1091e0b2c15e841d05920b1c14b92e72642069490f8c6104de5744a1a8bb6a64343bc62d52e7891e01dc93590ef1ba63182968d0ef18994a86021921f25422ff48ff941f19592ff6021841d17fa17ccaa68b4717f14a8669091ff181949ae200931aa313195c8c44c07a1ba010c14b926b223a301ca8b91db1a8549ae02182bd059603dca1a866d0d0211245f7921981c623e286ec41d058e0b2c26d90dd02fe46fc403921902c232e40558caca433201c5fe8043057a0b2c609c0ef01c623aa5fec043182602ac5fe50dda1ba503c90c525f84de17cc31f50dd80860a5c14d84951bee047408f814b02ba147403e90dd17cd48660218c030a3a136c20e82bd0596038c07792058a7e23ea8efc29905360ebc92f51db829637da88ec49b295d423624d811c94fb29f41958a729eb705346fb48f181ca23c2047c253011d3d5e054931e9bef1254ac44d3d829e1c7c129958a93cb0924107857505fa0db40e949d788024b9c38c861e936f013c1d78077283a0f1c451859f29251d06120871f05f91a8e2b992d68d1f048c7ad45e385020b0416683ac8b4b5b8c6e44577a2521e622aec04f2b8a0804105855c8abf159cacc455da67a0272158c79b0f2e1b1c3a082d884b70e9c366421f88ca19e49b141f98aaa169a0e6c6a30d050696a8880ab034a07e20dfc0e328a1069602181a51ac604d490b41a5834a010c90f8e7f01c6158407883dd14265da4a0e86a12279069605581f9008606948778d62834b06fc90f80e3034a545473d41a59c9e310c61f804f094650d471481a52b0639f20dfc043039a06fc055821f1cda27140718c41188a50d4714825b089e590423c850b0a621adc99f8e8484b7013c120941d07921734ac9421f846a06fc120804301c6087c078844713b1087e03f80e3037e58f40558e6d009e31046228241008603c44eb95930b9a27642bb913d079106fe02181bf039b487c6b141bf818608cc0df921f2c7906fe0619197008602ac0fc93a904ce201c0b68171009e560cae2820f0bd618a46208e7d01c604dcac281cd04b618242ad855d2b8a013c6209585026e560c73e880702e24ea41d7820f00ee09e4158821f037e0bcc013810b136d0ac631482b084b731043238e8522521b1c0788303053a03020e6d5c5009e3104ac295831cfa201c0b68171041e17ac314825b0c12156c0e6855d8d1e))))) (q (q (q (ReplayFast.packedGroup 6 0x398a686cd431b963434687822901ae030c6fb976b1dcd37de06b80c3045241346fb8f4ba47a013c7a54df7a72a41426a1cdcb1a1a343c1148d4320a243d46fb8ee725f63e826fbd25f04de173c1414d4381ae030c20694111f41343e687807f1cc5343e6868dcb049603c407388ee9a1b372c06b80c3209e350c32a86490f3e414490f8e630e6a3fa4686822f2971343606b80c31a1e34347d08dc71dce103c01980932e2e48ba6e3d23d013e4de26a1d04f01ae030ca8890510fee108c816840f02c63b9a5efc2510c412eae31e88c323f1035e06b904f07fa3e845d58e6328b64abc956824b1fd2372c004808d023e038c97d80c11dce444491e80bb04ae414400095a3035e018206bc0d71fd2516c5acd21f1cc5035e5ac90431f42035c7318bd3827a08ea06bc0d71b96010c77380290ace08bc2f681a107fe58dc30481f1292210c481683d109b216e482640d797a608bc7d08d0f1a1a584c12b94b925f60eac1d28ee70142444406b932297a72d64821879f0de65ccc7d04bad8cfa511a5d5cb59256a410a5accb591f4110b61e5842c96b32d64a1a8f4e96b33e845ac8ee72666371a5accfa116b2372c9328dc696b32d64816803d23ea3e825accb59029637da5acc49517562d6408d4bab892a0fec03c83af07f21b9c18b8d4316b3003481f8df680a3014405683c501b21caa5abc3c317a64a4a5aac75f14551d763ae8b5516b21dcc5d64b558eb21d9c5ab475d97522d543ae8baa96a7340c5ef8b52a03b051ca00501588ce19f42d4500d87d24fb4a2c940495a319145685003a25e1a8433e84449f27111c07c8a1716dd3d0634d91570b053b66006801500d9003e00b800f00d92f863b18779171d2f7e5ef8be122613956681954697c32f7c5f04d039caa44c45ef8d029cab1d7c3b3875916d12f863b98be097bf1de43b1876f17bd36f6165868108c9285e50b85610aca395a5fec519292926a60ae8d04930b3e4c5fe8e552042400c4c290151f5240344d48f41029650cc6de80e3203a48bc76c501d97fa39548109003029650cc6de93cd26664f2c0468253001208a480e911104ae5ab28d6c44712d144fe39889048c6f18dc0f581f8a043261457d9014a03f1c4c7fbd5cb09a93fae0ad86dc9e87126c03c942299fb55bc30e4985930a39545fed0ef1f2526165fe8cfd19fe3d047a1814f201a12144c2901f1fee4ae27a1cbfd279a4f0a67fc14923f533f65fe8985279a33f47a08149278533f676c901f19fa057c7c94bfd97fa403467f8ed91e86002401495831b7a3d04b008f929e872ff467f8ed9279a022c67b900d1fd631e47a04cff930a407c7fb93cd04c217c404a8003006636f4014808b0452088a67ecff726092ff67f58cfd1f2644fc932814b25fe36f24d4d4351f2526164c289a9201a2ff472a93c51fd633f609b8f9297fb261409a8f92935326149ea811f279a023412381451fd526169e6807d1caa2ff480191b3204247c4b8c900d1f2633f480e8cff0de63fac393839f1342259489289a50ebe26a43a484f528362614238890299ff4f34123808d02923d0a67ed2af24d92ff603e8e5500ea4f3467f8cfd235a40742f992ad0496004487a808d273a2ff436d83f90d364034683929d0e4946b603e8e55235a195481092a1239a4032950c73d279a123c29b92a10f2e1e4c26783ab0d2e1b3a950c537091e49e403a93cd19fe33f4a4f843926f644fa8d6c07d1caa01d49e68841122a4a8480693c5272e052c7f58f412cd646b2950c5ed253a3fac305c6ff0c154a760a48f931e8214a4b50460b8466182a93dc1730a09341e24b849907e61cf49ce86210c7a1c3c683526daa2e36f28e6cff727714706129908d8e2a4e727fbd3cd211a3b6420790030862423476c84151fee103c80183cd246236f2846d1c1202a105c80f816321194706846804f2b0644fe7a18f92a11b3e4c7fb913f201a102480193cd211a395421883d9082240549ab944d1e814236846913f8812400c2089719202942369a0900c8aaf100493641e783ce155c2d44d3d8086176254fc2f929e929ce332976486532a7c54d876115150c8e194832314e629a41908a6a94e70ccc1938a7296d734f45b58b5d0ece2f226fbcfa11b8f43bc7314d43acd60e4c3954b6b8eca1df45b54d3d8ef21ddc3af8b6092f345c44bc4d19a47239ba681c75712c915662fa85588217034c085927a99d344441cb809c99c7338cad48e4299c704e409a8e8899af00ac98e806e997f13c41fc4cbd88021c4c9ce40d5888203540594cb7805a4e3a658c0332a0132ae34b86cc99070e3c1c486ea95a316345684c7986124732611c245041e15d40e94bfd8be64e5a4c7c5f308024e5a4aac4551069252e0218c98905725544a5832b131d208e4138823063e20aa5f7c297052a092463c427f84ea09fa5f6c7530f252ede3fe934a94bf14a48b9932e92ef00a440249478292335a48ec94712a20cac4b24199866e0c9459240fb8cfe19b414c8295048600b452f857b03b103260648977033203ec48e867f0d0219b433d8bb72826320a5dbc91b1932307248dc0751235247607d8c97243e307448e8c9514be31d48d586550c92328464e8bb70b36584c7358257272232425dbcbed0cfe19ec336868123fe320a52fc243005a32fa48ed21f183a0b1c16586531cd64e546488c9d2cea) (q (ReplayFast.packedGroup 6 0x47e254ec3d10b012a5e54e8a8d152e2a2a54eca9d15421dc454d4a9d8eee2a72a43c3d101f151be792822f1e651a3e7d6868f1cdd51b61c7874ea8c3577c8ac8e2b024238faa2cc6e321f1514e17980f2a2b304e48ac544d9c2a39bc9438e8ca88f0fdca435439a9ba38da7b9c3ed07ea135a547cf73151e38bc09e8f30951f2a3c7b942d585aa5722547c1270262390a53bc12d02523a3a282c4e72afa1412532ca7714ca2a3a56dc495099d1fd63fa8adaa853101430e49278a2a45f248fc1371f89139e1f4850489c3139c270892709be247a270c4e109c6261aa05c38d02fd07a61c581e92d6529961978a64a7f334f474e4a9d8eda2a7254bc76b152d4fae2018734a3c334f47218e7f179f39ac7484b8b808634f470c4b898156368a5c3ce47015638ea4bfc3eb2f3524868f080c289cf26444bf84e712412a662ba85e686530ca454b87710eb22a4254bcaa10eee2a3a530cf311c863e8c184823114c1296654c8a9714b216dc52d4a978b862a5a54cca5d153616e454c47f58fea2e2c2de8b88970b056cb5a81509707487c6e741a7834e339a56dcb87170616dc5c245b5af6604522d9c5b30b6a2f4456d8bce979b04fc11c86ff179933166628c2d189204fc61a4cc5998a342c09d8cd8998b04f40a38cc4a7d30ef423347b18f8e1ec29eac1f700c14f36a19811f09614f0e32586bb17b918e61f98509114e18e41cc85390e993d3e1ff808d21aa00247a753bf8a5204f48bb53bb89f618f29c7c56503ee06e29c4c6f30f3d4dee461939aa6f3176473250d38be6027c137925f27c2028432090d30c39410e01e841520854d8e364910d0d2618729afc5f30806052c24a824b229e096431150fb881e3414a0284e108411a2634485bd0d8140c6370874a9f43100424787132f252fee1fe862297f301dc87d40b597f202d46e7840501864d8c9568009247a37442f883e5049602346d08bfb0b4a40c40aa4bfb984a19ca5fcc0b51b9e4ab4202824b011a0024a918da11f42035c7d48dc9266619ca05acbf907fe516c6d981a1045e159cb0982070376095c0f8911101420a1c2198009006205741ce850b2796001c6d0811f016a065a5fcc5ed17f62fe4061935f1b66068411785672c6e584cb16860903e2095c6e88655050e371c3cf535fa6c61cd4121840326be372420f85291b414d8e20684091ba2058c6e2535f97f62fe432486531ba237dc6e65357900e02740258468a6ab0becb935353898a0d9c393534b8d164d2c3fdc7df0ff54cfe99f92e90e1e15cc30f533f8c42188c2b9856d2ee5204620a8810a66b16442c990e6a6634c7c3cf5321875e0f62923c5bf264119de33e8677094148de6e783091e651f8eb1a87e31fad3de627b84f3079207e4a114bcda48e49f2570c5cd0c852b7e33386770b052b763c8854095b716e456f499b82ce057c7bc481184c248da2d9c81113362b742d98ae0933717042dd8bcc8f8b1f1436048118b8616dc2de8ada8fdb09dcbd647e38ac215947ca47cda9de3af21c2c9571286266c3f687cd07091aa631586a88783228c01383c101b611a2354c6a90cb61fac408465f8cb61fa43f187fd0b2a197c3604f838f3e0c247c15323a22e0e44bcb53218366261298fc53923e1040e2078102a63b07dcad552ff8dfe2a02973c123218d41462429050a5a328944e385c3144d4af62928a1ea5730fcc96e52a1845e49425fec16717f947ce3cf97c323b110f621e843b02351f463f187e88f8b4fa432d47018ee60c941d087d123e51b5636a87010f8a0c32178c29505e20b6294fc5cd25314a761a0832f16412c9e190833b06662c9a725cdcf2f1a08bc7254d038ace2612102c72d1a0507be10281eea4db1954b7d51cd848250e25c8c1eb2bb11ab63568b90835315c40d450dd826a43728e0c3fb28a544c620291c097df0ea45f7510f801240fa82dc24505f9415617594ea99a303246684d39819234e2827c41728dd413603c9330a08f589ca30503180f24d52810c3f326bd3fb637083f89f4b2baca6980a09ea74cd402d4eeba472035a733c0a92d5d373e7d2904d1b9e03ac733922f1dd5399e82780c31fda43bc73393331ea53fb68268dcf209e030c81890472262399ca2d8fed1f4a03ac292847708f6113c9178eeb009e4ea4a0e923d0792099c1e595d920b6443c82a90210cfa19a49a386bb088a035c3cf8539172d44c69a08fa4a09b413c061804322620ffc8265131a09e030ca9a9031a09e030c81891311b9e010c7758c99007a399c1ff922301ae46cca7c91f10f3e41547d2850b0d76455e072847aa26340c48ff8fa4a0a31484255504fa09e399c03e904f2852399a827cfa51ea63e94297904f1f4a047c0a58a5f208d413e7d293591cd63bac8fd80d6a09b32647335043a53e18f2816c40f277d40862b2856720a93fa61e584349f4314d47a7d58302a93b9e29c80d69cc7010c7544dcba58a32f26a1c64d0bb12d6608783f881af035c0618b5900863b9ca0a8fa09a1f32f43cf46a38ada1a8a0d4c1a91a1b16842ac4b599a1a2d647738d43209e035c061840f243e398c2018d0e9a87035c061840f0802343e9dc904296b3343c8278b591a86414406b80c30806410c91e804f205a10246e54df7a47a012c13795e12e5d372e06b80c3265e3e826a1cd0f209e035ca8880c29a1f10042029043256a) (ReplayFast.packedGroup 6 0x2884512860114510a5e1ff80750cfe19ec16382cb29ce43540048011013a48f40bf85fd16b103be07d806501de487c5f38c290bc20f2c2da941d052e36f22f0d21f1872487c614806523fe2f9a1c2c0eb25790a5e403941d09ee10d2077d21f0cda17fc33f857b070a03ec0328be7185231542b080ef25f6307414b97190c4a5ca214bcc330bfe19ec3368297052a311c39486ff16262cdc1938b4881df315433685ff0cfe15ec1c282bd052e0a54077836f07521b2c2268c6681df01945f38561185219b415e868105961bb42f686070ca2319c38b80ef0896038c51043858cfe19b42ff83850b0609042ad822901f6487c61985ed0c1a1bfc37a8c47242a319a1c2c385045219d4a8085e1243e30bcb958c548ceb0e1407d921f048208a46198c550bda440c2b086510c1a319c37f9215188d16d697d8c1c870b0e1412085b48bc301942f045b580ca16d42f0d21f17cd16d616582bd00ca03bc07d866d0d02487c2248c2918665da40758137239e0f2c4d880011872056c911971918990e160328385243e2f9c61491ff18710e1611480fb2e3a3fa41f585b504ee09f49d4918b293a03ec1c28567243e30ba1c2c67b058e0a5c14a8995129a250c4af8647070a545429c87528b6b03ec1e585ff0cda5b2c12a80fb0bc23fa41e5866d05920b1c15e86cd075214e41438dbd283a09d207dc0c901f6256a14cc20f03a503ee0648299018617fc33f866d01f6160c67a8567045e091c0328cd117fe0af416580ef01c6277214cc0c90bfe0a6407d8c9119e90a66064895a8517068463f4067847258b2032c0c900ca0a2c6368d3900ce256a145c0670516010c03280c9190a53d4620406780ca0a2c0218c13255e34e40648c85254233d2032c28b0c520a648c6867f0cda16d42c0804300ca4fbc3fa867480cb22440f882c7051618a4164804304ea0a648c6947f0b6a0194033888d1172251c130888f0b1a246cbed8c38928f176462a491b8b1a568c67848b9983a31d464a822d2b552236340828b0c520a64448806700ca0b1c164804304ea19fc33685b50b0201d4957917f089222341308acf1171224614586290532463433f866d0b6a160402182bd0d9e16cc33acc95130a17641308c552c264abc6a745b5851618a402182c9058e19d4aa1820d192e0f449038275086a0a1c3c8889085330af416583d1043603cc038428b8516032414c8d39255e310463694ee85330a2c021829921ae10c41ff94ec853316d4b8c86810cda1114145867f05920b1c15e82cb079a0f442d48c970b020a6448d92af1a02353c079977f01ca159451042998cda0af41e886cf0cfe0b241e685a92e32010c33d8299053632642ec83fd2f9e16cc0338065288e18848a2861c9237318462a8c2f18b61594a9185f307fa22e441d8cbf0c790a2e2da89472e3219b42ff80430cf60b2416382bd0cea246c55395430516083464b824107a21ca421a80710a72506c3668287240e179431d8c9916a6319a553c5b5128e19fc33685ff0b062a9ca80891b2e32010c16482bd0d021b3c2228aab16de0f3464c85a9185e16cc0f88206955731546a28cdf17a62612553c66d057a0f4410d84350bce14e4366491b8b6a251cb8c841d0bfe19fc33d866d05920b1c15e8681052a304c48d9477263e53ec2c1824708961b3439083ad2a0216a45d18b9f17422e94594876b0d0e16dc3e249478bfe010c33f866d058e0b2c0648cd1190a487c6208c130b0633d42b3822f128e05ec6578aab02be030c1238aa6928f03242ff867b0cda1a048ed89471a561ca406186ff08962e92648c1a1045e31fe2b396249327051425545b5819216d44c98d2f192234724c9c5b50596010c1638183019219fc3368681196a264c64e8cad187231fc60992af2792059c2c18d2108920f4455ad501156932b606485b51326324464ecc41123634524c9ccb50b6a0b2c02182c70306032433f866d132634fc6428d1502ce4ebc6998c9719ea16042b28922992f31b41069492932732d42da80430cfe19b416482bd192e0f341e885d919321b3c2d48c6d153a33c42b28992992f0b2c02182c703060a5c14d96e5023a325c64e92e71971325e6568257192d32b621883eb086a19fc33d82c70c7e19043a78789050e36f410d93d122c9325e21883fb21ae0a6c14b82cb00860b1c0c196e5023a01ec6569543192e51840a9957d18e932b663f92ef1959325e03d82cb058e060ca3081532afa584c64b4cb58b6a33446648c9180920f346de83c48b6b16d466d8043247231c22dac2cb00860b1c0648297053659146978c9119f231349858cb5251216d267ccc13255e51dc67c8d470452091c2b381a12c4a035aabec167120d55ce3b9876f1485556e2f68587081a19243195431852e0a6c24d9430aaa316dc456446d87b611b2aa7c6bb0c96290a312c2cb009e48f43124aab990a334416382cb052e0a54657817b02be0c241518aaaa7df19b49f75547809e55caa8ac261194154062b08d02a9eb4b6467a54efa56233d2a76cc9918b5340669c945b1a0153aeb5f8984a9bb0684a5cc309277952be3988455130d224633682bd0d991eae3d5880329d9223e447889122fd527603f8c60a92b0ffc12654938056588a4add21f1881253e4a7831f12b5524627f839b01b21d3c33c846a8f7b0e0c06287bc81ff03fc9de4aa189f6))) (q (ReplayFast.packedGroup 6 0x31d46d992af1b9e4ce406b9631263e4e2263acc6118ea3ce47f38f890272477423f92fb01ae3b3c67b8f4e98eb3f9c9e78f88985f14342918c2e98c33e2467294351e71313624d811698734ae45fb4c33ae3a0402617c79f263e035a037c049079e01ba614c7870e99304ebbd943898133bbc7e44bf79012142ca944b9f829a4dd25c9c45d07912d6663995c519992d5e24b83f892bf0ff42b9895f0c4525f629b8fa0878301d401483c0911733a40bf441f87fa43d2174c59b16ad073e17481cf1c410ba61748d89083e4abca3782e91b12222c798821b083e3c949578f332c260a2c12b90531e4d222e4458f2b12fa388495a93951e5a3cd45ac807e92fb222c79582e91b12010c752840f255e0a4c799441f85d236240218ea511163cac5cf8f27083e3ccc7778f2d0e3e2e4a20fc41f12f92e9606580f2973f107c5a38e209727107c71082e91b12010c64c84011a7a222c7958aff1725107e1748d890e6a100c796928102aa222c79592af1e66047c0218ea5081e1484258841f0de6194c79b933b1e61182e2f6860a8f430ea43ca42e9839e38844458f2b195232945cf8f3305d23a943d08f2528de4c04145962d1e623c9c79a82471bed1e865cf8f33039e38841748ea50bda222c7958ca9194a090c39a84031e5a1e845d28f3517a709bc4a64ba5881a19249c293da8f43073c71082e91d4a1cd42018f2d173e3ccc4458f2b0ab61584798895b1e6a1376206864929450ba64458f2b00664ff44458f2b173e3ccc6518ca7081e00cc02e809300be4d641c180c503ba0ba415d87a102d617b426e96fe973f073c7108ba5173e073c710888b1e562f4c75292ad001248f479a80ab1e525fcc9d44bd383424e3c798803327fa095c1308f350be64b3496e8f28973f073c7108ba5173e047c5a94ba5a24e3c925cfc1cf25e638820e7d21f1e6601fc03e811f039e08a44458f2b16b23cd420684012af6108479b850b203d2e4e9ca8f3496b308d41188f331e4e2cde2f9954c9117222c799897d17263ca459b803d00723a940218d88966f222c7998b3716b22e4c79492231e5e4c7c8f885351e6e142c79686f3279a0f6259bcb5917263ca459b8f2511163ccc1e88d890ace487c01c8e2101e2488c0738f2f263e47c429a8f371e5a111c3798a211e8228a25c9c88b1e662e7c7988ba51b120f345c94ba5966e3c944458f331747159c0fb8206973f222c79983cb17274f244be4b59a792388459b8f25111648847994b4982fe0e6c32186410aaa16a259bc88b1e66516c4bed21f1c41222e1fe952312fa3c944458d89166e3884125808d023e2d245a9c0e7018206bc7a94b499b1203c4073974313b12cde4be92b11e49222e86b888b1e6a0ff402183d12a6a2cda4bed0d711163cd44be8d890086550c1e88b379d4a3ca49438f3092fb516c7108b3712fa3a9259bc88b23723cd2445c88b154e0ff4a91850b0bb23884125808d273a047c37684c509623cb2445caa71d4a0ff44458d89255e54d4a918e211e522ca4796853524723cba445caa71d4a222ca2b8f24954f0ff4a91843104de4ea4869488ba8b63884553945b1c420ff495b857115fe1a6c2f992851e6209146548ca52a9a32f4384920d1e4e3cdc8db823107f2533435d888a9653128caef807c92fb091403d8ca9194a57844a6826704de3cd44be8f2d268e3cbc0bb82d9239a3c9c7a68157046224224becca5048a32a44a6826f1e6a17c412b952307fa5e7c90a8f2f1e6e19ec398897d0aea529c798497d8c3e12f44be4aab8a4e50b2553d2b51e59271e1ee941c92bf1c2c3414101848a04024adc26f03de083c91e80a1050e002400b971a929b444402582832bc25d52260c4c12a3d1dfe3bf939a928f0bec3654943871e47e248dc3ad246a0e2408c48b9872e49ca448c3972c31223e34b9034911b0d7cab246998d324b1a3f6c10d06291f8634c82f505651ee606d93f48e53032ca2946818fc21ee233dd03122c6188a33ac55b2bd119b6014862584365b3a2f0c253029e1c7c7fb45b5829e517207ac40f081a3872077c2cb00ca0af407b858301ea03bc33682c90d020a5422485b5181a2fcc5f3824b01ca516c4ec89eb17ee06bc0da89c7144208742ed93c88b6b0b2c03282bd01ee19b4340844901ce23e22c1d0dd00f9081625e844481eb03bc064806517fe34e433682bd0d020b2c14a82051882092c07a912719ea1124073976907ba27644f581b5035e28842ed89c6840b43bc66840fb8b7a25ca077c0fb01de01942da82bd05920b2c16382051812516c10e95010cfe19b42ff85830d021b3c07a844927ba16cc9f492d1172611c45d145b580ca03ec077945b057a0814a80867f0cda17fc2c18681059603d4224829781ce2882102c0fb01de19fc33685ff28b6160c03282bd0d020b2c1028bf70ace03d42248a2101ca2fca102c0fb01de0b2c03282970cfe19b42ff945b0b060af434080f5089208142da824701ce2884512860313b116d607385e0840b17fc33d866d058e0af49e2971923e214ec366874f0e460eb40738a2b040a33b46a6935119410a5e07d80ef0cfe19b42ff945b0b06019415e8681059603d422480e70bfe19ec3368297263e5c6439085b4852f0ffcb8e85ff0cfe19b416382bd05960a5c12385e123b648540bf86cd014246fc3f645e18bfe19ec33687290b6b) (q (ReplayFast.packedGroup 6 0xbe48b646a7a982525c64d88431026211435382eb20aa33dc401462f83120c7c79a418d90363cbc1ab83e70022022c123879f1e62022420e862f105a06240c68f359026525c412462f87ce004404582472196211c410879f07e209f41c488410c824c8c3ee862f207e211485986ff2185063640d802500220064011818d066e20dca7188449e630f9c008808b048e09e441682af103606244099497104a0c7c19b882929ee2112157c3e7002202243f68829064a0c7c42288250e4e0abc0a5916a86af0f9c0088019013a444404580890e6a09e41ab8247105a20a43cf8325063e21145cc88249e5f107400c83af1f6e3f7c7978ecd247a02ac7f04f2f9e5e09847f083af1f6e0fc496e4f2f87ce584c39a8f9886c70f9c008808b06c6022262ac3f118a93cb681296bf204d3c9e9468ea29aab33b470f4ca787e20f9c1248ca69a670bac6994ced875e39e41f790fb17ee3a5a650c12900f931569058d54970b0ebc1ea883094fb17aca80860894f3004400c94a89113111c41947d780925e123a3c26127e118e653e8439863e0cdc53c43b980f2125493540bf8aea0ee474880bf1e623a2205fc5750ae21f5c127840127ca02fc9ce8e9a817f15d41dc8e91017e2e1471740bf8fae15c42ba93e508020ee47488c5918aa15e405f94711e4e4cdc0a6905d0e5610e40ae86391d3a14ec57d8e7e8c7318a43a388891ce6013c1e493b327510ee62ba8c5918aa15e42b887d7017e46dc6768e2f00f20ee47449337131e14d429b8e9b2fe239fa1dcc57519da38bc3eb8c590af215c405f8f271c8631548db9471194218e409c944b07721d1c74d930307fa3cb21dcc4a300f2125c0b983b88c7301e4182849702ba3134721811f029a0d6c74491dd07be0f8c7978e1907733cb41fe919d16ae35a431c8e7300720ee42278f33888e110a797cf2f04c23a6c79685f31e553cbe952822699db15d4ac04ca18aea3284bbe463988ba18e48844ca18aea316462a85790ae21f5c05f9471092e46dc793811b2da605340ae81731d1238643a38e9b26060ff467647479c321cee130973a817f093c62c8c550bee1c2c6508f2f1d123cc474884990dd61cec3a187471d3a3ccc7178e4319c614ac25583df1e6a5b4cafa800d0042029405d80bf01c60a746b4961f03a13cd674d815d02e64c1470c4f338a465a82798cfa91c853cbe2fb824f29653286189977c970b1b94721485d9e4e4c3a408d4351c5d1f5e2ba87d70c22185c7328e430ae215e44088e890e123994721813718b2315490080791c5e054418c830910b920463768575026e316462a84af08fa12147178cc900f23a746508c968faf15d47328e43026e15c42bc88111cfe3cbc3eb8e890a5245cc79647d79cfe390c7328c5918aa39ac74887d70a1614dc5c247d7a41a100426787d709a93cbe2ba8e7f1c86505470c4f2da77239fa408c5751cca390c09b83fd10223a247d48cc91d2246cc74e48118aea399472188110a1614ec5c2ce9d073e57c2408c57518b215c42bc8c55241a0ff472184cf09aa3cb43eb8e19102239cc9e092fb1ad11f5e0a880792ace1f5c0b9843922864b5c0118b849023316462a920d07fa13540a884cf227a112428183b102ba4c0c4088e9a9e5b15d462c85710af2315490683fd099e399472181371d2215e489e80e50a3215d423b84551ce641049478d689e570ff4a5f4f298e8a40a2793c29b016251c2792c47f25f1351e20597de9a73351c09b8d389d4b33d48a8863c8f1b1e344a34e21893251c2494c92912e2170c4b94c41896a131412c45838192160c62045e5843617926c4c5a90b5615543a486409a9f1604122857a83db01240f685a89a9b45ac91a47cf85ce1a243e787d09a8f570469c81451c7d351635097b49a7f08440158071001e0bcc0e84d399a7204d409c8e609a73570471c4d33ac5207fa3ebc49b24f51a0617c838b11220b6406885088a930e341c580a0854f0a9c34085488f3b1e743eb43a18ee60e82697c61924210d5e1ab87ec8fa30dec1d046ab8c5a1aac3e8865a9a57231c30f4d21891e135268ed315079134060948e2a99f34c940514cf7818a51a267ac63d03d619025bdcb7d158e16e45bd4cf1848e51da676ceef1cfd337e2f9863c99b7487c8404cc98a565e4265cc13517f932be1fa8bf892ff135c4bf83ef195d32d624986db09ad04a609a8129039d2f0e5e08bc30ede2d6a657c3f50c3932b690695ea9953024464c4ca58cf2199c374926883070b0c15f8182992f184430b83f887eb12441fa86a298e3325c63883e70022326470582470115325e6388ec907ce004475e8c99192e022c7054c7385de0bdc0eb4c719946382c1f883e70766007c6398c71194a188430e92c1045232746544ca59946382c1f883e707660ec46398c71194a188c64e869b1d7a1a0c38491d31d8532966518ca499532e340414ca38496328a653cc9d0c4532969628e0a99470f9c008808a99431c1438791b6993b1c2c38d91b6992f487c705822904860a2c75d47cb828a1bfc25783e30c0d1e8e36d91a089fb188c37684ac87034b14a59430d89fa51220b5c381061a05ac3d187ca992b0e340c14c8588fe12a263fc5f307fa4d8a630d519095130be7c48c2f018631847f38c7f1b66010ca818ece98ff3184a8b8fe698eb143c2124c2f98c23f9c7c48139185e) (ReplayFast.packedGroup 6 0xac2222c4912ad50d8e1f48d0685bf0b0cb7b42c787d64082153d74f240d07ae09c91ce836b04e452f41af88025e820c6c4170911062e00f84451086062c17d86af03d60ecc1d781af031a0eb416382cd071e0e2440991b72596225444d85ad0d0a1a5419588b5109e0a9a0d7c69703160bec0f583f107de0f9c011831d1062223442785d10bae4b2c36688530c3a1a1433382a7071e224c614863f244a09e464c83632fba44140d7887d10f206d443b42a791c2220c46b88d3112a180416f81b3054d1a5e0c582fb19561a5c00f46a782d2073a34bc8b70ee222ea0c5c18b105911163b5884083d7111442281eb003d111600f8697117a1d6445d418b873a007c0c58445117a1a5e1d8887e888b007c44088870d4e111400f8773117511161d8869710d621a4222486b876212fc435489387365422446ca792641221e08f801f073a2234443818a911b007c3b984471175221e1f783e7076221fc26b48819102237c3be88c891031dcc3ba88c48d4f1a9c00f486b8d2e1112434c01f07de0f9c1d8886b09ae1dbc434887f8d2e1122429c02500220becbad484d86c24402409c3f10aa70e2cbab41ffab4e57320fdc1ff056e07ea0d7c553035e06c444942058d3a08123f6c39b22811a9e3b7884286af1ac436c91b683d71d5c42141c38d2a16020c6c3f107de0bec64183ac8317062c46f88db0ede22820c5c18b11521dac452418b8ef21dcc472401f90fe1a9c0c6881307e2070c1f38623109a062c2d786a701de007c20e807d0bb202ac62a8357193a1fb200fc18b07e2070c1f386210aea213400f88870862575200fc0ef03160fc40e183e70c4215d4311884d0b5e06341d9801f0b9a1764912885303d630646e18c9d257e08b4440485380323e647f085c7a5aa44420f5d1ff0d4d062e0c6818b03d635bc74e887f1d4231a463383af0d4e070c1f883e70762188431185c728e21b647528f2683d7063443f86a703d6204e70291ff1fbd07ae077881310a607ac0c688b10386221c353888d251a19346f5485390fe070c1f883e70766007c7ed8d51217e4d0431192bf2159204e42981eb875e063443f81c307e20f9c1d9801907ae204c85f85d90c4644446748aa71082450457181ea90270ebc0c683d7075e21fc1f383b30032204c64c9111013a210491e843315c6430c575828a90271a9c0778813119a00e4920888d98aa2232466c87f031a3064702888d994e5f0a440c79f23ae37d243fd21f109b062c353818d1ade47fc72446a783160ebc73c8cdb075e062c73c8fb71a4e34941f883e70766007c35392bf268241d2409c1c3103d1a9e0e183f107ce188a0c6c3af031a010c77d8fb710265054835418d902606347e190ef0d4d06360219413031a31c2409c18b0766004400c83af21d24fe44188a791082210c2e185b7103a459441f47ed82761e7a353c18b0fda062c3538e1f102622240c586a71c3e5b240c588130a6a48e474b4813831633b474246a783160ec41d793d91d2e118c4aa41c39066111c0c592c503861a9c0a687ed9c6a50d472446a783164b140e183b3076231a4633870d07ce0fbc26a83af1cf21fb429a84630d4d1fb672494131d091a9e1d7818b1cf214d44aa8e9683d70a2c86041c38d4e08a43cf919703861a9c409921f04ae08a47f08fdf048a568c7cc41c390261a9c42081c30f3e08a40c580110032444442690e903d64fe43f6820d2aae31c47cc92511fc1213600c911111021a9c2ec85af26411fb62d783b3109a21fc2df85c3119a1fb446a48818386214e1f38430902721040e183f107660ebc429888d1102204c31f91650b520b0416683ad050d204e1f383b3002200641d7827704d210c42d48813223201a499048818d4e220400c88ce911b1a9c00c85af111a233e88885d8911b16bc353888184de1762429c6a707e2161c912863f04ee14b435388410bb221361d985b70b7216c444087ed10f907ae1d9801100320ebc8b285a900d20b340f5941b050d204e1f8863f11aa09dc2e1887e8d4f062c42081c3076600641d786a71c3e444404e923d2d922b8c575828b1d451a9e353884103160fc496e97371d451fb634a8d4e8d4f1e7c114818b075e4742145c83f0c56211a0e1c1c305161e7c114818b0d4e555c6aa46a7831601fc724428b845201fc1454357875e3edc1f88043015636c47f0835720bd18be09d952c86af161c912428b83160ebc7248e79008647fc6b741c38452062c742879f232e3f0a0c5c1c30316328c84e83e70022022c1148735048e4024145879e8387328ca2d81c307ce004404580892d9208a4123811f0a161e7c1ab8f99204a4f4ca1a901302963d1a1abc79f01e20a2c7ef8e0501c60a8c4268853055f1a9415a41c383861e7ca19814f1111070ea3b822928660fc41d9801100320ebca2d92ad21d203e41ab827722ca070c31f862f055e3cb21abc019002243a418e80692232525c1ab862fa17e0a2c4c2435781f20abc8129501119e21f42e188d0855f0a8c2b2889283170044956818a831b0ebc7db83ef21f62fdc7ea418b87ce1cd41ab83e70022022c04482470f3e062c3f682af105220b44468d4d104a40fc19587271089062e797835707ce004404582470f3e3cc44108089004a0064011881b031a20a4317882d04fa210440e81dd0d4e2094195884526a620dc0c588132836)))) (q (q (ReplayFast.packedGroup 6 0x17b4b0781cf02e654346d448018dd20c623fec2192e490fd63298984818b00442f9840517f201d44c780c507ea165ca1492a926f6337a3fdcc911d791fe68168fc48fd74ee476147db8292073a3e7c6b32dd51f1e91e80091bee022c1f5920a8f7f091c53147bd987243ec72047ab87aa20ba3d4c5f324be482c2cb80c48f2308ac9284711845652c2383d0fb1f891c067ee80ab24b63b2236fc2931c851b062ec8e428d571084354c50b07e11a3639e8ea48d134cf467c4661a77238fa32cc2451846416c107826f2b6518b61218bd28c03123c9bb45cfaa0e3f422cac1a1045e17b481c9612812740f404944e3a4ee073a049c0931f62138c2ca8f8b28ae3afc91e803121fd149e32a91a48127024c71d859507074ac47c540c5802217cc03b8401195e4b02049c5271f66138c2ca8f8b1996331c06485670b9e3afc207803300be48bc049809503e607d406283830f7e1f1c0d0822f0bda4ef464880ff29aa18322e7cccd1bee091c6488f9a8a4f004403a84e30b5e18a42ca8f8b199a332c66380c90bfe092c6fb8ebf245e103c019842300be07cc0fa8093012a4d643de87e70cb2149c28d8fad131e3eba271cfb509c648c475f45c18c9a4e7a2cac5951c76487c7d985c10be601fc1188f9b2a9a4ad47d645c18b823ec49ca8fb48b83165471d921f1f6609142d7820f20b6308c2ec84e31f6a09bc8148281071e1e0c4264595819248c475f84e30b2a3ed22ddc52122e51656137809116b2090c4a644e3883a02ac2dd85c10be2138c7d8864d0b2a3e2c89391031f65165620e80ab09c63ec42dd931c89c716ec2e0841d0156138c2ca841d0156173c7d996c32c5a156c7c5820f23ca44422e7d2ad001244422ddc629083a16ec5c385cf0c5916ee20e80ab081a17c42dd45cf883a02ac2e7841d015608d47d9807b0aea18047d682312b6a3e6a316c41d01564e547d846018c52107495a8b868b9f08b47c545c18c52107403f8b868b2b165420e80ab0be202445ac826f2b5e09ac13382570b76568c7c591270e6a3ecc20186492d8659cc7d68c750ab63ec47d7829902ee5acc92645bb8b823e2c117822b1f663e6c9e2945d029216ec7d645c1a502449c39a8fb3080608cc7d68f9b029216ee92181ce8b2b1074055826f04524b145c384e38486092c7c5962d1f65137e0218b891b5d112e0f185cf22a10fc638983efa58a5ee21f3c65723450ece35091ec81ff17b40d083e501fe001a1d8c2a301ca03021d7d0610a1a418a1d0c65708450df6227904086f31254a90435da912134a1abc7790f9d0d4e00891f91fda1d3a19ac9950b82267a175d3dd22a22b2a171c12901050ae602793a904ae556c1e442958ca6238a145c6610b2908162e18d3283ff42448528f151fa6040c7be41fd85de0ab20fdc38f05f61e1c1d641c39b3237c46d681031b05062e8438fbf2a2e379a036d73f1c9d009690480c2803f052404740198d0e0b9c3fd86c0802320cc10281c3105a22240368011099620ca008c88900da0fbc1f3881709a21a7400c801f0e2e1c1c0128825066a03bc008402580da222438387110e2e0ecc1d882950d060b14aba40238db21a4c94b40199072070c416877d1081004601280230022006441b806d07de0ecc1d883570d06211c8c8818b01ad070e1f3801103fa022403683f107de0ecc01283b10032008c0fd87830f1e0ea40778833106e211c40b88410d3a062c0ff86830d66482c8c881c283ff0fbc01186df0e0e046c7a641fb80da03bc419869d06ae211c0fd81ff1071081603683b1040907fe03683b1040a20ca0fec06d076220cc34e84cb089507ee00f87651081070e1458d4a8317062c0e141d785d6077c2dd87ab03f9062e26d84df031620d20e1c4e3103506c635786b10f29062e1d883af01b211aa036c06d108a06c410d8b850b5e062c420875507ce107421885db0bba175441e8843107e1804355865d10421fa413d87fd105a0b9c34441b187ce0ebc0d897092b9906c61d783b300da459441f8841041a06c42db85b11086070c41e41b1808601b410683af07664594422884107e20f9c00881b104ee207c04586230c0a176474c41b1907e21041f88011104218fc31685d91d364ab407c90bd0c0220f2036c81d108a01b4421884107ce0ebc82a85c30ff220340eb86a900ae2e1421881b107b1075e0c5875507660ebc15c81dd03be1ea4410883f108e2b8c31493a683634154401915510021fac2e1868705d6062c3aa83e7083a5b2421887c50cba14e43148601107a17341458789253620b41d0882880db062c3aa83e703ae16bc420806d170a1074b6484310f221e142e8882d108e0df441f406d8b5e2074008801900ae01b42eb85d1107a20fc346860103f606c40d9881f104a07fc0d694c083ff0d741a9882d10520b8c1bc870083f71f6c0fd41d7802200641d781ff2986209440e83e7004a004400c83af108210c41ec80690b0a1a5441e81d7248d1ea61d983af03ba077c4108ae5107d03360668c948d530bac0fe87a920a90e861718379064a0e821bec6d306fa1aa2429ce3f0dfe38e20e1c3b3038520c61f9937e85bf0b2c16f4439866a10e2409c3b116ad1e3612494b68d2f1ac4a2c4685880a546a05ac04301690cee19d929c84e30fec8fe41ef84e207ba244c6930f190c3621f830c83171bb40c542b1adae) (q (ReplayFast.packedGroup 6 0x17040c54a5da86a3dd252dcfa91d25295e52b8a5b080a092c7a54a5b954e010c2e08d631cfe4bf47274a57848a2712497cea52ade341c3a7492d94b6295c2de8a5c925724b449585bd125d343e9e78e3098bb17047808d7b25fa3b4a4e2c5c1138a317470d945b1e05317689385c11c2617cc79586ed1c2a382ca91850b2c6127162e08043138a3174a2d818a98bb09bc62d8c5d1299271602185c1154e03bc43e8d63138a38f2683c2cd22a2230a67bd5171f7933b67358df88a0f1a5c2834cdba5d20fe2665c4012a5d07be13781ef041e460c1d383a30f9e1a22664c7550a89331e127943a917b100445e4cbf95f6359a65ac6f71b9d23962fb88e4995f10fc2314cad8cae466a653ce9710723a3a35fc6bf0d72439a652ceef1c35328e6b680431c3926a64d491a6993b22346df4c9b9b82010c76e4c978be632f4aa6879e91a323447864c8381525a8a63cd5071c2d31d6327898a84b3003412c4c719dae010c6dd4c679daa010c6dc4c559e3a193c78d4c3984d21b1cab44c2995f6385a5fcd3b91c292fde32a956c97a7161c31e4ba5994a0c5a5c6c14b092a100c99b84d50c2a453c12c4b89822e003481f4b87836a024a5c2d0cb02312d5e735809295d732447aa41078256041a572cdc1045602d2565d1f5012529e6a1a809294c702d46bb4a5f8a52024a4cacf09008637ba4c7cafb1e0d25560af8309024a041249dc2391275252e115972a8b830ed42e048b991723b5a49cced519223b92472c49907f1238e6e08c911ba123868088c912091237e37f879e91b70e6c81441e9802e01140f481d091af50d475748d5893217ec1fc48d38a52519a468c0431be5233e0c0847a919b0b5c168817b23292326b228e16918b14cc28e8e96912b50d444a48bd8be64a9a45dd10f247922e664880d6916f17cc90580c4916b03c407591ee9163505404948a9880601d441448a58a66147480d48a1aebe0a9a44dcadf1a5d22560218ea6851f091c0a4828e911b010c76d429185221652444c7911b9d221e13787ce91071bfc8cf4881a7c6464243fc6db070521f6202824b0f8e3d2a2cbc13f199115662cb85588b83504c0494383a41643e41fc41ff827e344205fc13f024e3632049c0bf070602fc43e8fad03fe170443f80931b46010c75f840f048a32f41d08fb687073ecc05f887f0ca6024c6d18043273e3afa0ffc1ff017e0e0c71d45c1817e3ed404980bf1b4621fc02185c11d7d21fe05f80931b4607fc69e8e3a90fb07fc05f92b51c7521e6120974c90ef0904b87486b8256073a0b5c26d05060a1c1d18254818f001c063816a8023004464b4869802232d2423c01119591e8e00887a2898300442604845802249c2421c01111711ca600887288f7300443dc484180222e921e0c0110781032e00880ca907f0044981483d802232fa41cc011131d1a8e00886a2838300440e0483780224b5a41ac01129e120ce0089464905b00448bf46db80221b6a414c011272d2096008904c9043004487b481f80224b92401c01121e51fde00890ce87f300441fc40278022009a3dec73d0a7d02fe05f921f017e07fc0498d5b2a22391c02187bd1c15137e13a82d328a651ca05fc093100620a440180bf1042200c05f84df00861fdc2f992dd2eed1fde40180bf09be34f43fb864d103d137e04984df0be65534b9c48218e3e4b14a94850b2f71200e0ff8e4503fe024c6ad80431c1610244108422817f200c04980bf104a20a64a58dac904b20944148d3d048a20b465e87f70cae47ca416c5f3008601f496e8b8c9053209469e807d0fee19340a08fa6904b024c26f85f3048a20942008cbd250a36c43fb86571b55137e049841d09be36bc6b992870bb120960498da123a6369a40fd2b51f9502fe40181ff1c8a07fc0498d5b017e391c0218cc31c1502fe0218e0b007a02fca9892411c8502fe0218e0b041a091471c815b1c7e31e40e792871c8602fc82d92c910374df412c4817841a010c122857526de0a0c0d390e2900707fc049881b1006209440b80431a7a207c64c4825968e3e2240dcd5b1c6e010c705881b1c712086b9b8cc31c8d207ea01807f272a1fdc7d382290cae343a40ec0a100960e6c0bf481b845649443de8e469007200c40d80431a7a4e5403e8b8d2b7e43ec61c940301ad206e0498817a8063682401cf8923a63e3a3f5d0ed0b721362068c0d10a8e140a0ffc1ff278a100c39a880301261fac6d18f9b1f164abc6488fb28fd74f1420187350fd6499497b92af039e047c40b87fb007a206c0838c91256611f45fb8f909037497461747fb8ff63aea40bcdcf222a3e523f5cd731b42367c40d87911b5d1c1e57d8ec48e032bec6d441ff8fd6103c40b87eb03fe3bbc61c870683ff207401492ad0fd6103c40181ff1f66543c7da41ff80524ab440f8701048e0a3c045814907d2073c20e880d104258e45fb81fe90432fdc7e8470180524ab4380925b1f4e08cc6488f970486111c49c4701883a1c0240fd25b1f951fae4018ebf08121faa40ec8030126368c6b9925b1b5e206e61c90fb1b511fe63fc840f281e45f42104817a7723eb2406c1691a09200e049841d0086137c91e8009255a36b44018da708064f1481f8735011636840e78d9f04525372401c0930086107426f923d00124ab46d691bf02ba368c4018da1048e021c0a484e29007) (ReplayFast.packedGroup 6 0x4b342cd826d19be0b7c1e4874304125d0422e914d0bbe15648c348a582fe03644e346b9820a1ae4452818b1b6a36e40b18eef1ae9229635c88a5124225568058e6b1f1d248635c88a512423b5472885d927f6095cacd95492025248645286b90316058c7f948a58d724ad445292311c19229635c92b50316058c72646b9a5621ae23fcc4ff07911ae635c81050ff235944528e150066515c74492cd04ae4ff2452cafb0ff21ae445295631d1122963fc81051aca3a1c03b925f2b3a161c8c48ca6911713fc4e347f98d72058c35c80c90be6482c3fc940f110a3bbc70b8e192316166c5fc825704d209b466f82df07c214848bb81a10e7a0b64630811f1c3e1bb437b8223044e383c1148305074e0dca442d45728a203ac70547f9820a3bbc6ab46b9a562062c5c38e6e820b010c0824381a6823eaa11bc88b013904169579021046e0ee408286b907011f7e73f86bb1d090e061c09021046e0ee4082807d2c790e069578105204208dc1dc83810d732cdc4904381820a01f471e4237a55e041411b8fff256239ea11bc237020a40849d78381268239fa1c0c237020a04e41c083a180fa393a1c0c38109b608dc0c585ff23ba120424185250962039469d83a0870308dc09c807d046e04141c043a18a4a473cb209157014e116c35d86b90fbe1f521c0d3391cf908de9578105044338f495a8fb8820b4abc082412382be059c79f4105a0421fe40828123166e0ee4110941f1d4e413475442219d76073c4428b371d79048e08290210ff20ee47058e0d1c1214bc59b8e0f024a08ac18491e30841041681087f9275e17cc082812304420e04bdf807e844325f459b9415081e08841d08f988247041481087f9077208dc69e8b37044225540918cc3114a4d624aace6b1e7d08de08290210ff20ee49d781cf046e261459b81cf110a3e8a11bcb37044246c47c442219b9608da082d0210ff20ee49d78105282a20e40e78e371c8615940d0883b2ade2cdc18c8e3904560c24110889704ae195cacd8e48820b40843fc83b9275e05f40828bcf20424ebc3fc83b902fa041459b840f1cd6108c71680d70cae3a5c65e822912a904160e78e371c8639042b286a7166e38e46a38e49197a22f438982292ade0c640d08309155a06ec1a181048ff31fe482a905f277e4ac476a505fa0aa1fe40da8e14a0ab1fe475d92b11c151fe6a0a87f8a09b04eca0047f9881e40849d787f9209a3bbc7e384230cae3f3421083a90e2a1cf42858796a09b3bbc7c78f9f280638fa821c183246940e6299851d20f940de7358e70803f00a400f5021a55e062c81090371cda02047d55037a55e062c0499037045a3fda81bc093255e062c03f8ff7a82a38427f1cff71c9a08c47f150219c9a43bc7c54ff7845a5f8211bc23700fd14460a1851092f314f42238978846f103c11b8ff6a03f0c341e44ff787421e7a7f6ce111dde39ba7d0cafb1ce13d3e8a886429e97102c2078ef49e8309241d382849e7307dc5b64d51841a00ac0f493ac8a2314449454cc3aa5a32f21b1c5f306c60fe25b9cd5f165e35a239fc5f30c7e40a40f3873f108a43425b6c22b2b552d3690d80af004d2cbe2b2871094af093cab846598bb2355a239c61f26fa40da0c5c659224e196420280ef10fa01d42e085f308e6062caa6882926be030c6a88b2f1dfd11ce32c840501de21f42e085f308e63b045a6954d14ae3bf25a6c0ef0cb221f42e08ec1080a092c9ce807521ea1a6c2f9856d10fe3bfc0618b4d1dfa04fc289847f09f92d362e080c30cb203bc43e840504964e7403a90f50d3617cc2b6887f1dfe4d7c597cacd1d5911ce32c840504964e7403a90f50d3603bc2f9856d10fe4abc1da83d508e65534898853f088e2c0e8b88b6c88e71964202824b273a01d487a869b01de17cc2b6887f198614fc2e080c3255e0ed41ea82b5088e03c45818b6d165e28341998b4d29ca11cc5b94cc38cb21014125939d00ea43d434d80ef0be615b443f935f1aa119662e083b50be63d2c1228f391986384c03b826f205219640c58401197a20cc68392b69e733d2c2e085f31e8255340c58f391e9617cc7a0954d0316083c12282fd18460d8414085752f3a4b2cb5490429e7316bc32c8f389e9717047a585f31e9e55342e092b12e7d3d4e04885d89aa3341435385c11aa13d3e7a085c11e9738f46618e13008647fc6b14b8589362e148144f418b82555279cc5d91c253cde46a914d21e93cd620082b50d4a1c6426b4f318d425f2c2244d519aa23eea797c25329651a9e0b386a69287250c3204f2d8ba22e5278dc8d507053bee94a939c9aab295c760418b8b82062c6aa8de123fe3ee26aac18b0b824abcbe38e7a970b056c5c24d51807a1704988930b1ecd062e661818a9a5f002491e418b8bfe4ad40c54d259f1a3d5c79e4d118cee1284335858098bb1d0c39c8540938b1b643c087248f131e049cd418b83161e2470d85c11e06516c56780f92f911e263c48405255e062c1da89c52e1231724e2c7890496271252bcfa9279e3bfc41f8eac8f13062c2e08e1307fa385470581392672385c41f93cf1c11062e52b8077076a010c137818b2222027c0508009006234441ff90d5279610cc123815502e6043c1fc85f90b52190ca858789050e07c469291d50b9d34969118df89a2309bc8888031008601cc6b5418b8086))) (q (ReplayFast.packedGroup 6 0xe3c142406d8a3a143c7cf405f8be6482c02f826d11b5017eab493150789016e021826f221240a41cd805b114a09bc81491090086222a02dc05304de40a48659109073648ac12285f3241603bc0b9920f04160a041d581fb0a864e6c02f8d3902b6016c8ba8a6480bf09bc8849029073605cc9cd879f00b734e40ad8a9680a7023c59b818b00be014c68b8d1500da023c02d80c500a6030c0c5805f1fe208ac778806d00ea023c41c9063080a092c9ce935f0d4e44ec7ac817d1549023e029818b00be3454036840520c2016c047825322624e741e1906b0dda3c94831408f80a6030c02f818b20c23454036840504960d8c831847f028a3bea02dc05f00a6062c83280530316017c7f881051baa07dc0478ef100a604140c5805f1baa00cc7d580e300b5023e029818b00be345427e405f80da023c02f48278d5a0afc1c4914706ed1ab61ba837305de451a047c0ef011d017e029806d00ea101498d805f0be6482c966825708fa092cab190f5273a03bc1e185730ada1bb497992c3023e12bc7b28efd25de420a02fc10500a6017c6f0806d00ea101498d847d04964e7497986ed023e12ba1c1cabf158a0ccc561405f80a601b420280ef10fa017c7ff8ed3070621bc41f8d24870701b4077805300be3ffc1b190011f523e3202fc06d01de21f4029805f28ae33dc842405f80a601b42028d551df9014e029806d00be0e0c0c585f31e5e032445b807510724d7c1258093197a40e441393590d59017e1c1818b00da017c0828db5019221f404992fb1da1017e0298b37070601b40298105031601d441c80c9080a21f49af824b273a024c0be8cbd2072017c6ec8d8f1af205a4419405f926a07dc413805f0d5b1b94755438380da0324029808f80ea101498d88390be6092c9ce920b197a4afc2d08baa80a70324036818b00a60e0c129808f1fe61ab44c283c312611ab68988aab1ff9023e03683832262094c064840500ea4c6c04783c31241023e03683832262014c08289850d5a023c6ba95491b85023e356805300da0e0c03a8405263611f412980c9273a21bc43f86ed0012023c08f84af1daa4bec7c743838316014c1c1806d1fe603241b18931a81e3fd2374c6e9062d0e0e064806d06c6014c0368075080a4c6c23e824b25e64e7408f86ed095e2552029c06d080a04140c58053226224c441f83831266375c6ef96f51b1d24ce1c1806d0192014c1298931078610142f98075020a062c43e90f51d4a024c1eb883d12664bec77949338a5225aa43fc4050be601d41fc8253273a1c6c43f85a127762dda1c1c0c900a624c4036825307060f0e20285f300ea0fe424b920b1e6d0e0e03684050be601d449883f911aa014c12980c9020a4e7438d83830b4218f427d83dd078524c6082818b126624c46eb940f1bb124ce03680532262062c498893320da41d428dc40b0a36108249ad0770dca3d7a499c9312a2e024a498c06d10de014a490c5f30b362eaa437c075080a4c6c89882530be643d49ce8bab0e36166c2d085809067363c6e2822b22762a92029c0c900da014c1b1c4050be601d41fc88d50496482c1b1405380da101412590f5273a1a6c0c580530f520ad411582a31261209e9ac8ef48f5340aca0780d68d5b032427ec87d00d90e8686594cf062d0d8e1b1862122be572a0c2c2b50605014e036810500a6032497980750be6482c202824b2636572c36d86210d361c941b1811f080a11f40c283819bda39ac6d3418589fa14a4b2c405380da4bcc08f806d019201d42f9920b080a092c98d95cb0db6188434d872506c6061468884a1259a166c029843f087609b466f85d707921e2401886ad00b9061620285f3049618842ad80c900ea482c98d95cb0db61a6c43e847d093a4b0c8a6854f0c7e095c94a93fb1e12252c772406d830a0e04727818b1fe201b41dc8129030a0e041d0455987364e6a036c381030a01b21c0c18b030a15640828dd51a2a209c1c087a924623bc21c0c559030a062c736818b07024182413c185020a062c2ac8e6d031641946ea81a1045a4e3a2acd2b1030a04146b185591c264bec71e4559aac615623ddc03107911eae961931a8d7324c4499831f126915660c281052562358c73f816328ae384a0c2c18b030a156435c8aad1c9915660c286b9019204142ac8d5d0f564b343d4825727f638323d5c105030a15646ae80c90d72058c70680330772388c95993fd1ca6095c49045598d720ee465041858d720324082818b0f5606146b088270f5214b20c2c7ab0d72032408292b1104e1ea46ab85f30b3618f4461883300260f240c2801d0f760ee46ac8b370ab253646b3816910dd042608480010131209e3d592b10d72041459b8b728f571ae408292b1104e062c7d087ab1071209e95886b90192209c3d4859b0192337c2f988c31066004c00e92cd04ae156457d93fb1c2d209e41392b10d72058c59b8b6d205a3862413c16325621ae408280c9166e209c0fb805f1c2e383c4e381a104565ea2413cb37077203247488e2f1cca20e44908309296a209a5b6c1f700be2db47074aad966e3f8c03f48338be6482c20083f91066075445e4921938e20e4009848f0be6482c20090290c7e1d0c2d089210e321a841ee84cf09ea0f124e3c839003a004c2f9920b0802187438c87091a1a2486341845d07ba0f122acc5f32416) (q (ReplayFast.packedGroup 6 0x1ee423541898bb239ca057c7f1128e033a047c7a90185016e029805b28c6023c2c1859b19be1b642f988c3241615d40d480af05be1cf40ed85df25961a4ca0b8b930d0502be2f9859b1186337c9058575259a06a49cd87890efe1e0cb5483630426076c22f8d1c811f016c82d805280b702bc032805b011e20e4057805303221c4ca66871f077244ec3848719003601dc2478049109206a4341845d265612f4281916b1a9a06220c8c05b00a6100457f4189913e55d4411879e825f532426740cd918a390428b8e48811f02bc024884900a600ac02d83b9080206a42f98245255e2cdc021820d18da2bfc066808f10ca32f40be92bf273615149b1801d1156325c970802b003a07441798151032206240e7812f1c91033620085f3048a2cdc95b920b0aa632f42bc83ad04160332057c05b0802014c05792b6819b06a415e82ef241a49ac00581c0815f014c2bc805b035202bc06680ef241903361ee805b105e49aa057c5f32415016e029805b10de00ac0248849019a0d7c057820d049e17cc0e992c922c20d34223957f09324cac82340af80a6331c2a3802b049e576c0248849035202bc3a48311034e1a0c22e94a0834f093c155871b06de0e4c28240af80a6331c2a3836d042200ac12795db034e012442481a905b2187c38d870b0d06125c057436d80a600ac12795db009206a452b81d3055601a4079916f08c2141c43f43118be61c2c188849886bf014c066805b198e25e2066c86f00922124029802b00b6093c0d48579019a42343b18897221a151c106824f0be65d1c46d9423003a01d40e8946106da0d7c43848b78d4e5e8c760489780a6016c12780cd211a21bc01591710af2225c2a181a90ec64abc57f8367116d225e437890b041a014a1b6c24f211a17ccba388db284600740e884470c46227c1b6889710c50336029857900b6185c066854712121b3c0ecc3a90f79033643780cd00a607641f4820d121902be23080af1e652436024802b00d203cc43fc461285d0766029805b10de033401580490c2e10142bc824f0352084415491eb06ee0dbc223910702a6139ca219142819b14fc029805b10de242448683a922e2010c2bc802b0092460420283e907da21240d4844703b20334420802110fe045ca308a8283b3014c0ec886e921b014c02d886f0092185c20283ed049e242c0e487f706de0ddc08881529217014c02d824f0511242602d91cd00a5206e40d89090ee61de44d2490992c61dac4b248db892e3882433c7f12246074a3b8c77110cd22dea308912914b530c3ca489794ee340495a8e349117267c4d18757134121fe0a9834f2da5016e029912700b51bae3758b5090fb2bf4576831f15ed21c622388628f7b1e6c3de87948ec70124424807923be1d8a3d5c00d2c051d8e03c87aa8b87170c3b187790ece269a3b1c99f0ec6268a1cbc3970f3d206e4d0899f0ede258235cc81b0d7103ee4b880fb12d921be22383dd12d1216642c8b4516460cc459948678eee1df45b44865a196533c88b485f9786217c5e3877916bd217e3b987710ed62d7242dc7590ee22d8242cca8114ea0cac53646398c7229a4538832514d5126624c965290931ad45ba4833912e16f444c481b90360c9ca03481b928a0ccc4a845c392c2258c3af8966866b24ac19a85c30b7e265a375c33306422c920ccc19916720c7c5a54397923a253c192833712890d8e3cd873925550cee1cd83970c81016e0ad805a81ab01f473d8e7d267238f202dc05b00a6091406a887d0c3d0766106883280b734e402d886f0185070600e81d081ab1a7c8ad94372ae903165b5913717821d8c5ad405f80be24b2036ca8d0ebe2a4202fc05f0b862a4a02fca9b0b7e2a5202dc06d00b603bc0298245035217cc7a68157011e445c02f8579067603140158049041a111c1b192e103a245ac34c887122b64c5c14081891e3607041f480d52c9e07621b1c5f32416008400e8f1b07d2185cb299662818b01b40ab8f4d01890cee02f806d00b6044a0c4c84910ce219442c885b10be170c0c48a60822705f40ab8f4d00a621f4483886f0f9a035c0b3888a80bf016c047806d0be6482c0778053048a4df4089805f0676082cbaa846105be142431d873d075a0a1219dc053048a577430f41d98c7a0ef4284405f80a6091430f808f01de45ac0bd957505a6074c02f820d07b9044e0ab8f4d124e0d8a047c053048a023a036c06d093620fc2f9920b01de014c0ad833b0af2185c42e87430dd6206c0ec81130d32456c27387950a8d206e02980ef02b60cec43e805300da22dc2f9920b02b6126c077833b10ba1d0c67a811702de0b6403c88a5107e185c69c8245051244a417d881a906700acb74481b90de245448c89170ed61e7a19dc245103621fc0ec40cf9066033c19d8b2b064e2cf245bc26d02ea2e12452c20b262a1fda0ecc5f3241609140068021015a02c40e881d928e2082cbaa97411e51222e77292b51c1d01b6029815b00da21f443fc2450c3e206caba820b259121f612285790392456c144481b9036187a036c15b1a7201b4437c053048a2424047890b06820c9c48c87dd121907ee13681fa90670e7459380ce89fb14746d343c3926e25241a0832712ea1f744a9406d81ae01b40ad8d3906c7111c29f8a8283f740a41c78280820b34e40ad80c587ba243a047c26d2052) (ReplayFast.packedGroup 6 0x2be16480ae831304d4ae04159892e4caa089c4091e9504162b6895e81f7100495f40d58b6e197a057c2d305a9016e290917680a7016c029802320b64584611408fa596212c10981d280b7014c9b7802383b6014c122818b00b6035405781130e1e1c5401187830756023c814827b2a89023e08980230316016c06a80af0f060b7a011c053048a062c02d80d5015e044c38287150e2617cc04792b707da0e84905802323ee09bc92f828903c6082c67c873f241e0562011c1130be6014c122808f0316016c06a80af0e1e1c54011873d0c7a079c67383d70312041488d80fa8047044c0298245011e062c02d80d5015e1c5438986ed034e083467381e719be008c2d981c1205d069e047818b00b60f5c0c481a701f505660e38159064606f20d3c5f30316016c06a80af02261c54029870507420914389878b126e254c4ae896b0642035c061850f205504160e9869927b9023e089805b0be61a34029818b00b60354057824502261c5438986ed034e0834140826d04d21f7404781c107a6454417586990209070683290771ce641bc23f850f028e12b20d3c11300b6071422596cd00a607241eb818b01aa02bc12287150e260702089c053224e062c02d80d500a6044c2f9824504de482c4a64113834e062c02d80d5015e014c2f982450aa6482c089802b041a0aac426863f03ce0742089c1130316016c06a80af034e122402983d7031203ec2f985710af2185c78d88b3115e23742db887b089622b2089c1a70316016c06a80af00a617cc12281cb041a044c0e985531099044e029820d005609140d3818b00b603540578113273621340e881e70c8607b415541cb80a609140d3818b00b6035405785f307ae06240e583630aa609ecb6f41cb834e062c02d80d5015e044c9cd81cb089609ec32141cb80b6062c06a80af034e12240e541a780a6449c0d3818b00b6014c12283110086083467381d303ce1fc42d9818886230c442f9920b00a609140c5805b01aa0db4137925f0512078c6c4820b0d110db602d8053034e09141eb818b03120d8c06a80af11ce03ea1b1c1d30fe24f72188c053224e069c029831108024ada1abcb7f17c22d3a188c18b00b6035405781c511ce069c02985f3048a08341eb831104de150c8b88b190c822df45828b7f16f22d3c44e835706422cfa188c05b038a014c10683d7034e062c06a80af11ce062429e917116fa2dfc2de8b7884230e640504201880a2f7a0e2d36d00a5069e0c5805b01aa02bc02985f30ae215e430b81a71e360e4c03b81c511ce112c10683d711660624aa888ae838b014c0c5805b01aa02bc30c85f30c2e15c42bc81a71e3601dc1c9828104d20f4c1b141a78316016c06a80af00a618640d3820d050209a41e981c483db345c68f8e6b199907161068043255e0d8a0d3c05b031607140c5805b01aa02bc1eb81ed11ce069a0f6c05b0316035497580ae838b419483b8e6b1f61069e02d844b12e225cc2db896e820b21f41c186eb0b722d041938b3081ab032468a40af80b6014c2f980af01aa1cf4752831081ab014c57f80530622014c1f680af00b60b7c3a486b1034e1d0ca3880d5020a186c2b8802b0be60aac31f81e703da074439483d3262d069e0298aff00a60c440e2805b015e041416f87490d6210042029125031609bc92f854722a20b0467c817302a6069ca308a96838b014c02d8105038a1014892818b039507162f9824504f60804967861e820b02bc02d80530be6071439e87970f2a3a9467a863d0a6e530c3428cc70b5219a41e985852236335c08241c580a60c4402d83d30422010c02985790ae20844057805b0be6482c7528d070e8651c41c9836d038a03541f6939c872717cc03a84051e350db6029805b03160914140826906c74434175818886bf024c7d5421180a60c4402985790ae202bc10880770be63c6c30d805b24be112c144421180b60f6c02983110422014c02d818b038a231c9ce84050802206c0d3421180a60844188c2450c3d08460298245221a4e74202805b03160624140826905d506f672e92b5205502be0298245015d044e166838f07163d3a06ac02b042206f45a6961e815f014c05785f32416016c06a802b041a044c18883ab055618fc0f392e08623014c02d80af0c3e4e7416f8113219603541068405197a062c140863b011e033c34c8d3902b62964188411380a602bc06a820d0c3e016c9ce82df080a32f40c5970f0c7607643c291e107a62dec49383ae81ab014c05785f32416187c02d939d05be1ce4683840507da572c65e818b01aa432c08982890f0e0eac0e5826f24be33e48a882d302fe056c42e41cb87ae24a40c4411380b6014c0e581bd2eaa112c42295f524be044a06ad39d080a187c0298cbd00b6062c1d4828903920ddc08f80d4840700ac16982c1040651cca299256869b24f449f87571281035603e80d51ce24e1c737419188820642188ce73256a41ba16fc5f31d49076e8938052834f41d495a8e78815f016c029818b0be6091457f861f0802482c2b885791d4a22740ed802b041a150c8b880af034e0aac31f81e70b5207b40e882d307a6514c98b42ab80a6091402d8d50834f217c8359075281e41f2057c7f1128e02bc0d341db80a6091402d85f30c3e3a94683874f15fe10041eb853d223e2c0a0e0c3c3011d069e1b7808e8323)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b2418981cc8bc3166c3fc86428b73095c9c845b784d611ca2c2c20f15321a64611435593ca09041aa4583aa0203e449145638dfe159c25783e30c1905a62e08e6e8213122c0b481088883102c2204553a2324b2c891910d281914f62e08e4c8a37103c2058e168a0f1aec2b18bd08a0b11545da44fd8d865262256c6ed0f2d126657d90a4892f121423f8f5c888b170473b4441881e5e621d9c3b317d910fe20c969487ef06ec00280bc87b7194c5be43c39ae605846b8406f842a01ba164d23906bd015616582c900aa20b21e0c3cf0fae51f49a783c087671e6c1c78792874310fc220811a86c7039c19fc0e51b590cbe4c282a320890bae28784fc85bf4d349ab42d585463ffa169c63707910aae07888fa84db04dc4d641918c7e0cec8a440218042064212dc0f11465088629086ff18c107fe29081450961078e9cf8f0683971cc428b8755178a59ec8b181cb10bd069e09a81391d19064e30a92c080db069c3aa806d0802078c12581ff1f760ecc06b839f27063eec06b8137255e378c071805321223d9c0c98fbb02ba057c77f80ab100e418a0ffc1e300da092c20081a700a607fc9c1853308021d54110980f049609b439a85c1255a41ec00483da8443092c38f954d2b6a526c0a786ad104e33020f1c1a704423eec73e81e32aae035a0f1c1a704423eec73e8d3100da1d540f1941f1ecd08860d381ff00a601b41108755073255ec06b95571d2907fe0d3805303fd078e077824903c508860d3805303fe603c74a941f1ef907feabd8fd280db069c3aa805322e2150c0ff8405255e092c33d822104b6420c6f182ab0272038c036814901ae0e7c0ce406d8eaa2a2c0368a83111e26ca155d5912bf63d9a136d3591e29096e9578c75214a545c6fd4221834e014c7e98fbb27163f120ffc1a7044207fc84193411cf907fe02981a7044207fc32787550a8645c44c54221834e014c7e9957b1f7507fe74a93bf2149078e200871f19960534a59861f088a1a8497441a783c61004110851f0a361d5402981a701860e7c0ff824b04da1cc412d80ab0e6a4ab4046800902960f6c3728f5884b71004029824b0cf6030c12d8495029632dc8a78f350e56060c91a8a7f16020cfc596425b8186014c09b88b702fa0b7c12d426d811a052c16941ff8442146c0f181a701860e7c200851f0eaa014c0ff873104da01dc02182ab0c5e358c22582d48557078c28d822100a6069c06182ab03fd0b56071854516c2457451c42ab88021d54398851f0a8a0fda136c0530a3608840f181a7018607fc398839f08021d5415585af0c960b54122826d0786059c70994031da50b56061840100a619ec16a83c302ce08c470942ab99920aaa16fc4010cf62aa452984c50c462af4b35832f155d0aae02981a7018607fc1558229048a176470992511c9d096e45b817d04b659ec55842ab80a6069c06181ff0e620e7c200851f0eaa19ec5b085d906c6384a12dc8b702fa2ada0ffd5571d05069e3aa80530a3e07fc398854508021d54124867b0e3e572cada82ab099e2f2c350876b034e096c5e441ff8a8a014c99b86e51ed9078e110851b03c6030c3aa85430a3e014c16f8405049607fc844873105d6125a1b1c16720862ada175c73504563ffa0ffc0c30dee07fa16fc2210a36078c06182df2aae39ea16fd3470a3e014c844847f027e1bdc25641e38eaa150c110851f0a36014c12481e305561cc416f42ab8eaa0aac5e2839d22c6534c42f8d2b0501078e110851f0a36078ca2e811f02920d8c25595e485bf014c7d4908883c71d542a182210a36014c1d081e3093202ac175864b0a3e1d540299347210a418416f8249162208b47ff89e5026a2a4224cc489268e3bf2244c41702ce4c120f1c05303c50e8628f87310eb24224741847f2889088628d82210802014c7e087310eaa0e8424c8489255e092c6d285051d8200cc02991691f81126620080531f82105c66a8cd10e3e0924aa695b507660b542f485f71c7a08b47c69471088a0534aca81ce874308840298fc10eaa192c7de83a10912145c3aa80531f82100412584990a0b02ac39a835f011a013c0a583da89331d542008053049619ec760824b018610040298fc10e625d840e78495029632dc7c68f3504562bca244c7550442014c7e087310a8a145c3aa8488892f19ec58844899c7a4b1420083f780a619ec4c843a199aa33440298fc12a9a0fdc2f483a12692073a110cfb908fe1d548b8822108d7092c202808d08bf047c255444ba0621d2c37183f8876715141d943db80864ea4403823704ce509416180d921920a24a0e85d504390f0e55d904316cd0ece20085e0875f04e494543a188021c7cada814d088a1a8a1ccc545266d0e0ead18e5286db46c406b4363ab22122c7b2432384ae6052190c04f0be2413a188c23105c50bae9a38e7a85bf534c9d442d58cf62c5a169cacd1ed90aae5e2967b16b506ce8868b3b15ce06cc5ea426da0621d2c8b18cfc84271e4406141ed9c3a3bbc74641e78bea16b2062cb6b018a079c3bd876917b9079e0628b6b16ce1d845b1406d80da1ddc3b28aa283c73a0c95a908883b71ba488b807907f1072e3a8874b057e199c36541c9ab8a5ae20e3d66b10c907161f98942838314948ab40198ede00620c8c00d032106f68868866834f1dcc42d418b8d6a0eca011cc7f0045) (ReplayFast.packedGroup 6 0x526ca528ebd2cd6537c2bf43db9d923aec2b3822f13ba499c4ec42959ba60a521b9c1d30d32177c2f3859b07a90d5620e835507b632642ec805306e612644118e6b1d95126620e8053272a3c521edc355246230a21aac0a306aa32642ec837312fa10740299395195a3c8a1b9d77500fd0d561aa92311c36382c20e805301ea50421aad21f06e6382c1aa96071c310d5690f85c106e63844a888e1d1c16028c077859b0a5e03ac90186551c3e14dc8d3873d06aa23ec895879886e7487c207829306e64bec721437386e603bc051921f2a221d642cd939f0caa0f6c29b91a70e7a18049c8835511020364134857687b74bec7244355a34e18049c896cd187105a607380c0824f490c79f40a382d210742e081270146014c0b1907107b646fc2e08163083a014c0b98093279e3d82051c127014605a40778355083a14fc49394ac87b7503c83c435586aa2e1c403815d009e560c1aa81b509c50d560bb85c11a360d548389073080a092c956808d001233a4771958302aa4e541d3951d20dd0d561aa9127215e374c7e443558b82346c0278ee319d205dc1aa8247074e0f6c7e590112a3a038ca2890aa87b7170468d804f1dc60e9c12393a904ce095cac18ce902ee107420683db2a3a551c2f8858725325e74adc863287b729747e44355809e560c18990af1eea403c7f28dce824f028c0b480ef024e0d540b18b8686ab0d540b185c116ae41b21aad1bf02c617040bc8093036a48f4025809f04de058c68d82d90c5a3fcc3c28c910ffa40aa093c12706aa55e4a0781b51fa50d56a888498824f028c0b48355024e33fc5c3880702ba545c271412787b6165409343db8a4e47ea093c3db024e12b65758f44824f0f6c02d81270e723e9a1edd63911a6073a1aac16906aa54447bb94351f950d560b99583100e00c456541ed87aa46b20b4c41d02d218a40f683db06aa545c30b4355814605a40f683db095a0d542cad2810a4f047c02d4355883a014c5678354895b12b4a0795171d8912b65c3859b095a149c2db965b00b6195408f8ecd230a32da293c5b71d7512b629385b71d9a16e4b0943e199223ba21edceef03d90d5607c83dd12d907b60b49231131e107402992311e163b0ca0883e103da3c243298561274210a4119850b0a663b9478786070e7a0ea425641ed8b823bcc2cd852f06a9017602e8037006a16520b4c16903da0f6a3b0d40f265e3b121edd579036a3b2a14ad5111d9107b6777816982d207b4a088ec283db51ac4134169881e103478640a3814605a490f81ed052a10740299341281e3f4214ac0a302d207b414a841d014605a40f68053193209bc884817316510a569a0809283db487c20e8053193217040b1907082d3028c0b481ed07b60a52347c65308510f6e0b185c1281e39c214ac5c102c639ba0f6c5c104de107402981ed052a39d4722910902e6343a14ac1ed0d1e17041ed8093052a39ca1edc1ed0d1e09bc8848173083a0f74a0e84f70a42016c1ed8a8e8d1f2e1c2f0c26f009e178488441ed8b8209bc20e80531d1638fc737804f2212178474495470526194c2b0858707c210a428585330c0e171474786ed0d6e45e20b4c1ed083a028c02981690d1e32943a5d65b1dde194c70c468f8b821a3c708950301251a3e2cd8eef1c1616de294835581d611dc22787bb00b907b60f6851b277107b670a874b26b105a620e80a300a638540b48e8b081e0a4c744859b2226095c9c896971d1d04ce2f8848502660c2468991c2814707b440d87f9256a208405190ef1f95028e2e08761105a170420e92b11fe615d4051806d20ea01fcbce82312055028e1228575041e4b248f2868f06aa05cc2db80a28ec320bc41b8761272a39ac85048378e0a518403e482faf824ac48778f8e905b4e548374821a1de3f223fcc8212af21fe2410ce8d1ba638fa0f6c82103da4ad4413d2311e1907b60f688219042208e9ca85d8904355e4a358e149037487ca888e8d0ff306d472347dd8b82544473b457f8466274a085d54707ba15fc085941c8f931dbcada47b9a43e35823d4c2a311e11e264f98a07063e27f23c3c6532ecd1c3e2f8870e8e17355c3858d6c8f0b3fcc980906e8f07431476d477f82b24cfa3bbca19065627e2347c5c10d1e01f22cac59500c515ae05184cf806247d2097c2a313a1042e200804f00ee123c22e88e507f217d431b92e90ad6442438c817309ee133c09788210216062c0a89447005e09240e9476f809e01dc351845d2d0a50723b4c40d2d61133e247845d09ee20dc38c84ce8ecb14dc89482b08ec759e46904761881a4e4c7e3459583ea16523acd2fb1c8d0dce97d809286df09241d4970d06e653441b7465798aa193432b8f2286e7531cbdd9146865b4a6c196871506e5145628a852f1fa11d5e3538cb08e9714548bd47498722076a39fc48511051ce609f8133039d1ca64518465093a045a38dcd5f1ab2583c6b5470f84c2489a385cd6b034a356a382c173100d1baebdb8d6a8dd3522c6cc46e7828a04e46d046e384c2000404a468d8d1a373236ec79101ad0f0e35383c28d97092438a88a506ed076e18b86e703b51ab602793a9100e099c0b687c88d1b1e444c246858de6237a32fc0631cf207c4b87462f9d6e014c75a461b9df2014c77b46179d92014c7654313849610140aa808c839b313436e80b10f56)) (q (ReplayFast.packedGroup 6 0x4cc029855d038612642b585290e7d126601a84988abb36840e7968f1b5904ce01a84bb09ba04cc2ae856baa0635c22aec03509761374099855d020636122aec40d291504ce6b98daf1b42073c130813289bb170405a831309ba058c0498a5f1bb61cfc6c744dd89ba15746cd88d31b311576294855d0e7e380a2aec485081a4f6c37444dd9b5a13746d745339932356a25dc035083a12ec02982a9006a12ec20e8053017e01f438d4527883a014c28acd5b09ff487c6d644bb817e12ec03e8d64897712ec294956100fa35b225dcd5b1b4246c40e744999b4236340818a6287870f0c6d48d9502be35fa05fc0bf1b92369c0928d92817f1ce405f8da08883208c6f98d852a0636ba084c309021110a62148d991b1658b46cd442987b6238cb1685eb1b760c24245812b23d10f6e5668df88213102c1308108871b08e492c428d8dea0a321abcb831abd0aa66b28291a43e37c2146c2390c1d09ce6b2940f1acd09662ec8d6883df016c6f9419b880a01d4472817319fe44749a180a082eb0e343cb40cd88020fe424884490cd21a8496040a38e7a18f2031c14700b500d620e80ef014605d401a8063019906162018495029640fc12c84d4819b22d40494063a78a100c03b841d02c6013c9d4880719d2309413380630496023402e817f01b24324a0e929f25225094033863709760fe2033c5d505110176956800d0806092c04693a911520174ae2876f13ae187c265815880c74f14612816308061cd403180cd01e2019c0c29697286a3e12033c04f19d2445ca888dcf01ce23cc1848066819b018c9e28c2502c6100c39a841d00b2066c0f78769019907bea1a84ac83374f140278ce9100e309420e805902fe036420682b9019b1454210406388061cd49e281632752095c0668062830b430c8138c910f3d019eabd8f870f3e019c7a3406380c60614abd8fdf00ce3e620c2d7231fb903369e28c2502c6100c39a841d00b24ea412b804f19d2201c0bf81cf01b2033415c9722819b373c5668fd080b34ea4133804f19d257149e284030e6a22a40bb8ee30a6e44a4078805900bb18dcaa3405984121b1c3618184806b05d405180ef006a0174877805900ba107402997812821017602c805d083a01b40668afb1fa9033620e80530d5610342058fd280bb00dc02cc05921de01642e0841d00a601746e98e7680bb016420e80532b8a042c3b795b521de1074029804f00ba597c3cf957b1cd101762008713180e397a02cc093083a014cae2810b0ede56d402c805d12fa2d1c031caf51f4d017671c8be31c6d0166ae2876f080201dc24783f911ca09142ae905b2522275c964845d02b212f44184035806a01742e0806300b2170490f903680c705d401a805d00c643bcb46406381de066c735841d034a487cae28e911d2a038c14993a10d1e09bc11480cd22120574890945100c638b472981f102da48acaae419b883a069490f804f15f63a54074d64d2cad037ea838e76817b541c713405dacca487c01bcafb1c8100d60ba80a301de0a342e08035006e01642e0841d243e069473b826f01c6017473993a10d1e08a411985330cbe397202ec5c1083a069473b826f00ba05cc2b5405d9c4e10740d28e7703de39740e38309083a0f545a1852f0caa2cfc29b8e78806f0a34877805d02ea03bc01a855d2b8a0a346e980371d3d01760ba841d01de00d42ae95c5035a0a3490f81a500ba00de137922b0bc200da02ec05d2c0e3a6a02ec0e30b5e01cc2979361000210a409b8655119e02f201bc2730d12442426d8091083a14bc07583dd283a13dc27f8a11158e2c645c08301225607741ab8736806b0a342e08175006a00dc02cd0ef1ce900d61468175006a43bc72b80e31ba63a7c2f094511d3100de2e08091083a487c0d28e4d187630dc02c4035883a03bc0ba828d009e5714048921f034a017413785e12bee4424aa38a1701f205742d1868905b6107429780eb23ea0f74347819b006e00d458d8c5718a651ea02ecc631cb2317c02cc22f03420174b1b80df01d201640f98290851b05d405180ef0882024c02782a90482560c14681cf26d63912154c093009e17040488b59083a126415483db1c8a560c65042a9809e09bc91585e12bee4424344954702e65c1c15483a722a6153c9f286672e91126614697631c890a36049921f1c7208cc9d08e430bc20a32220c17508823914609807e8883024c20e921f07b638dc2f095472cee390a1edd21f051b5444723417582ea48c41468707083a014c1aac44128210a36051835502ea48c43838403051a1c1c0718afb191e324c7898ed72a22017214ac8b91e2505d60518355246205d414a824b083a014c2018dd32706126214ac41d0bfe123c20180750c2e0fe4073957b1d9a14dc3898b8d1cbe58540e74175a4620d540ba824704860a546e980eb0a4e0f6cb2f8dce8a4f597c61743db9ff631dc63d805c852b1fec764417581460d549188295080603c41ed8175051b32dc08f936082eb123c20185c101d61074293814b294a00340048c4d023605d40ed828d0aee186c6408c7d00ba3b422bbc5771db614bcb20844f2cae514478c4577a8be14bcb20868f089e595c4c2428d9e3e327c146805d1db9149e0759435083a18bc7538c6f18d6017224cd4351d6d0f6e247840300ea024c7658ec92846039c2fc83db005a) (q (ReplayFast.packedGroup 6 0x1e3c14441098b823972074ce930ca63a4202ece1100ba3972031c6bb1d7101763c88e4c80b70e9cba8405989360fe201ac10900c6024401a805d00b2042c02d85c104e5016e08580e900b20424031840f00b6091ca4d814f0526517c4c2410b81d201640848063081e00d402e8dad1bfe17046ed805b0806053c73584231bf259843c340e9806a018c2e0810b01d20164084809100ba09ce64c8d61048e526c0a783aa821703a408580ef00b2042401a805b0b3601d420182470f7e526c0a7800d0012595c424827315f60f6a139c829091e235422e85f90d061c3416384d709ee13d4352872b0c8653441ba40e982160164084803500ba36b42e08ddb00b61efc00480e8821700d40858daf282a018a084c0350212018ca0a8da682133bbc031c05902124f14139803500b2042415482b91afa018c3b042b9848e48f48df80090096021c0a495e102fd0aa6139810900b200d40858dfb1b5e4f147d488d084e7016408493c5006a016408485c104e635e46eb8cff14be5a846c74273821600d402c81090b8209cc0b18d73036a35f2139cddd1b0a013c67f809d278a366c0ae927711a107be0a584951711042e0848059278a544401a805d1b5a06d46f841098b8200d402e805b07010176084805902164cdc285841d00a600d402e95b70841042e01a805d0b8229e46c7410980ba00d420e80532b6e0ae202ec05b00b215a402e8035083a014c6cd94351b5d017602d805d0b6a016202ecdd3006a1074029805c80b700d402d810b197e07bc08484fe83df32fc380841d00a639ac6fd840d301e10843548dfc8217016c01a8273006a016c08584ff277e0aa2085c273083a014c02e810b265e04f420681ee821739ac6f6405d9b4e55e46d7405b80b200d4077805b0216017464c837280bb042c02e852709320bac90f86ea80bb017420e80910e16487c6d68dd31c05042e20e810b07ce0dce1b98d5a87cf107402985d912fa4e546d783e71c0d042e02995c50f92042a02dc03508820aa4214805b0a661266027826f2b61016e154946100b5110620e8053085310a42208da7026a3592220c143036a356a214c1ef081a016ca088da687b7517c6dd43aba8be36d215cc5c12772375a031c40f00c5099e017802680c7102c6bf405d993235b4a888d6a80b3018c02e8059006a30941d582b904ce052c2018cb707b63244a0a8d7487b732446cf4267883a014c201814b196e099c6d643ab80c601742018059029632dc01a83ab14c637446d9833f04c2584c6e743ab984a100c0a58cb7067e0eac1338c912a2237021d5cdaf1ae60d5e3c88d9e867f100c0a584950496453c2f742679b7e0cfc099c2a3026e030202ec5c1006a107402e80530702107402e805300b200d41ab81330976099c1b9d4151aad099e29481338a4e555c137804f2b6232fa084d21f19d901762e0803500ba35845a38dc480bb00d424c805d1ba6374202ec03500ba32fcaab8498820f00bc4db405d80b200d402e84990e0a50546bb405d8e0a1264a0a8b471aad016601a805d00b2099c0838afb1b29041ea1a841d00a636a46d6848b020d016602e80ef006a018c09980590ce6368202cc0750806107402980590b8204240e78d8f1ae236640ba840f17ee3672084d43502110c56184817ba612000c1124175891e233429b8601234e1cf4230845d02f6527c0ba4109880601d4414966b0bf2235420e805300b235cc6d6840f061208cc6488d9f04862bdc1ee8423041e195457c83731b62062c300405d81de00d4031813300ba0424133cda11b1a1b9406b410980b2099c02c94351ae636bc0848da880bb03bc01a80630266016402e826685733684a0a8a6284cf073ca0a8d7080bb016402e94351b5e54446d6405d880601d424783f9049623942fa9435091e35cc6d783ab0a6e4a442ab874703164f5a02cc4030b8202d439a805902c6017202cc0b50b8201641338d8f159a3762133c4030e6a02d402793a9100e08dc133831505860364156941d07924a7c220842915ca0ae41ed8d988883092c94894250d7101662018735016a170402c805d9b1e2b4c6da405988061cd420e805d00b21104a8888e28883380cabd8e04875736bcabd8db08703358490f8dda826700d409990ef05d750d46ac4133806a1262031c03501de04cc03184411b4e17046eb82eb02c650546be42eb9b9237cc17583811afa37cc20683ab2a1e37c21d5c5c11bae103460284051e861e446dc83ab272637ba1d5cc2320b6111c34f944325d10bae2e08dd71b4e30146e4804f2b0633a4ac28ded05d6603c6fa83ab0ad6519c6f8456b84961014893828903b651d435c4441806a1b9c02d4063806a018c6b28b471b91018e099803500c61104299c4bb0a52540c6ab4529883a13760298c98897710740298532888309bc2e085270a524d046b0804f2b62549c6b34063806a12ec03184411abd018e01a80630a5213749ac8d5689bb137403144bb806a12ec6d08d5f2e6a016a25dc091026600d424c84bb09ba328c2aed3471acd137609f807c8977126409f85c100fa1c146b044999ab65e9403f41c3a2525472031c0631ab504ce01a84bb0266364c6e483091b4e10740e18d7d081e057c3a38df300a637c4119967d2611070e2e08dd71b26372418481630626201c6f98df1062a19244ac4133897600d405f841d09ba) (ReplayFast.packedGroup 6 0x3a40648037083a021c02985ff036a3c349df8616836b00dc20e8087019203a42ff8617083a021c0298355083a00dc043805312fa195c8d54113808600d2074c0350086032401b841d010e014c70e8035255e021a064c035010e4abc01b93951715024e35d8731134d00dea0a8037010e024c207841d00a64ee47e54037806e024c207841d010e014ca9b84210d523f8201bc037010e449c20e808700a6024ca0a8e46812750540648093006a021c01b92af083a014c40b8e49195a390a049c0350126012401a8037247e021c122820d01221074029828305120e9426f4037a82a024401b939f2562107404380531a863e5a064c091104500de01a80370192024c1e08112806f00dc064c035273e044c2078087255e024c01a8049079e0f1c2cf85990fae11742308849010e032420e80531c8e193c72480e90cc1044e9cf8087006a4abc20e808700a6391c3268e42810f00d40218c99006a077c10681ad0226010c04381b51b9e04dc1028e1b04861cd429780e508063c2c4c983df03fd0816a0a811283bf00d40218c990226021c0ef8dcf036b06d401a8043010e505470d827f1e15077e0898137010e00d407280c1054650544464113806a010c64c8087006a077c015820502261efc1479281039e3f2408f9050840b00d40ef820d035a010c0438dcf02264a041218735023e100c76480931f92103c024923f01ba07fe290803500ae07fc0608425088e1bdc37e83411582081423d41df806a010c04381df022600a43df8c091d91077e08980350086021c0ef8eef1d91077e01a8029010e373c0498f951f92189420187e3011608a4a584113810e3912081c2a31906073a07ac13f0761021e90f808681d344a429b84fd0ec9021e074808703be040c07a803501d2021c01486250442024c0898035051e0c743728372822703d404380e90206088401a80290c4a010c089809300ae0a4c14a803500863244b4a8ee4852b319c9098c2e852703d404380e90206088401a80290c4a010c04992650b823b84ac68eaa844300d402180290c4a044c10d809317ee3c5c45c81e3848e5d320efc03500521894049873508064a0408f82430756077a081c0e9010e00d40148625116103a657d80e880b7016c14440e9810e00d407a80430a3600d42e08e71275e543c74a408781ea03a4043810315f61cd420182212141040e0438035008603e4a8081e305260a54183851d075e00d402b8995208a059c0814307806a3f1c7d1850f2d420a7e14781ce852b021c07c81e3052626140ba8318852700d401484030f7e499497b811f08160a4c93a8f50852739acb2481ce83c7021c01a80431e22078c77790a083c7021c7e7803500863c44932817d1336160a043c0350086021cb06873508060884b8a8f06810f583432980350052010c14980d70f7e091c0f18087023e0f9a149c31d0ca600d4021939f052905d611c81450ac503a607a817515f603a20bac035008603d428d969b0a360a4c748410392460a3c0be40f581ea05d4081829f060e0eae01a96f9170d0c1e14f8221836a00d420e838107a6012491f80dd2502047c1108035017602a40e7828f07e90a7e01a9281023e090c1d596f90126077e01a80432df214bc2d781ad088e505477984092c82473c07280c108b2001400083bb08f648740c0820d053a074c2ad8043190e322c2f6823315820a7c0ef93bd04460c1c98387b2875700d4940811f083a0e041e98049247e03741ed8035008610a41d5828f1dca5c5482243ab806a010c1d544299f3e0a3c206d1c5039d0f6e01a805707b65054b38899487b759c47e343818486083401480751a7e01c40078840820700d40ba802907b6189407a80930702297c0818bcd2a0600d401486250086015c9e78373051e3b84204962b027203948e781c12c622fdc060800500021a2c302963703ae0eea1b9c0350052189410d80431cc63aac123840917ee5d3475c4103806a3894617828f02060dca1c0c03500860e0401a8043063a1032211c0e52d0d1036a0a89388207040c2e08f3a87b703d41ed43f59f46194c1f3c5bb08450f6e07c95012f910e061c0828f0757505446b4381a82a3b9218cd501063224ec4c296071f1d0c66114950119220fd487242eb8f3a116a0bac0f502ea00d42e08043088e25a41e78fec82eb00d402180f50e9600d40218e152e2a3a22084c6f32c6103d607a80c9006a010c08480750052100c3df92650e6a2354414808b063217a411482eb0702103c1d593af02ea03e4a8089572ce62fdc7c143ab905217a42e083ab286a3d221d5c5c1081e0c546488f3a870300d40218373192250d47544373912a00d2175c8290bd200d404993af2a0259cc4c287111f45042601a80f502124ebc17583732c0e2e2a1b9c0f5006a04249d7941505d700d40218e0b081e1b7a084c093006a010c2e08ff681eb00d408480f504ff00a43df4069841a00ac034817b81e60904106804305820afc1d3827e821300d4247810901ea01d401492650806189439a83f901f259aca8884ad2a02255c1848c2f2602415a07ac03500ae05ec01a804301ea543a0bdce47282a328a084c10927d61f72084c093006a010c084802924ca100c04582292a2217042f68ef91ec6103c0bd830920650426084853d047258b422242b9859e532a154d3f329d109ce35d81c08217)))) (q (q (ReplayFast.packedGroup 6 0x161cb5342af855e56d4aa685f521ae2a743508ccb250e2042157c3b504264a840bd405d80de0fec157953500b90abe15792870f223992157c3b502f5084e9438e9882f70c1c4c2406f80de08148dc865680df00dc10982af2a621a242f5802b043608143148423088201bc1308327018650d432995f902f5108e07294350ca6098411193ed01860574120814d25be1caa109c03704260812206c2390ace17ac20d803d247249f437d86f107ca501426c84530b224c1c3ec809902be1f02109c3c704260f1c950868886eb08e421142af855e195c1ee930c855f0abc1028375048a100431480e5286a194c2f88261064e030c38f814d2d8e142c206870b08f5103638f84010752397c19686ca864f0394111c137239e03040028223064e089a1bac20d0762106c34485eb0c8a1584072943507ca1824329847d04524b7c1308233012e030c0ae9710855f0f1c1d88565055e1a242f586452b310abe1e3820504271e4406182490be209840d0871f044e50d418286531996053421e87b506e900de01b8103055e0884761873f1f5a111c109824719e2539c6d3811f0292039c2064213a8b63e3c7cf82131f924abc1258da701e2039c11589d8842748e41098fc5263e3f32388cded2472375a157ce3f020700dc38882af02051d2e29a82710f463482157c2af0e7f0f2c9e442af8cda0aba1fbd23108150abe2058403278a1cd407880c307b6039c15182af0b9608e41fb42afa78a030c201873507b60a8c125873f13a20abc4ec474784e2348434e913d03bd1c366d192391b51040e388810328b64f14b8c870d1d7e3b1475d8ebd0e8e10d486b853b1d92084c766474787a2541c6b9470dae3218a43a5870d21ae1d1a386c02904361c34874474bae324f14a2d83d10e8e092ca73814b039e1d2c6d196671f351d2e3a58759901a2b4c06b474b9b3e599c6174747a78a516c3a38da31f663e2c7cd80e704720a8c1fbc56707ed1d1ea2d874724723f423a3c747278a48e42b38da901ae039c11c82a307ed1d1e91c8f9082070e34081835e8e7f0f6c2da822b01851ce60618c9107b5040e01e810300e6102a081c02927d61efc1ed92650206030a388ce0b0caa0fec38887392a6a0d5239cc65523821cde720871ba47238ea388ce0b0caa0f441e58d5b27ee01ca386c0710a07011c02288a083bf077c28142d59aae31e47084035806a0b52385c0350fbd1c1e01a91e6804b00d401240d5806a0352380c0350f891bf601a96ec8dd300d490446df806a2ffa361c03521351ae601a90968d5700d460040c3806a030a354c035187d1a6601a8e828d1f00d46214689806a3a02341c0351a59198601a8d288cbf00d47e0465d806a333a32dc03519a5195e01a8d628cab00d471e4653806a38a2327c0351d09193601a8d408c9300d466a462f806a196a312c0350cb9186e01a90948c2f00d46f3460f806a40122f7c03520cd179e01a908e8bc300d484e45cb806a3efa2e2c0351cf5170601a90868b7700d484245b9806a422a2dbc0352105168e01a8e7c8b2b00d48494583806a3eea2bfc0351bc515de01a90908ad700d46f44557806a422229ec035213d14ce01a8f688a5f00d47e14529806a3ab2293c0351ed5148601a8f6c8a3b00d479e451b806a3d92287c0351edd140601a8d9089fb00d47ac44f5806a379226fc0351f79135e01a9098897700d469a44ad806a41a224cc03520c5118601a8dd4888b00d47f84441806a39b2214c03520c1109601a8d16884300d4835441d806a3782207c0351bd5102e01a8da4881300d480043f5806a40221f3c0351b6d0f6e01a8f8c879f00d47ff43c7806a393a1e0c035200d0ec601a8e7e875700d462243a5806a3c121c6c0351d810dce01a8f0086d300d47694357806a3bf2149c0351af5081601a8e12840700d478141ff9ac248e46b3403783fe00dc71f8fc71d86080c6d3820505263eb2102d2fd28b63e3a101cfc7250e01ac7d64087a462359201bc1ff006e08141014037840649940e7806b006e3ec4763880d2dc23f3a01bc20300d64abc01b80868407382c1018355a462356a1a2c72d2351080e1a283cd242a435c10143459c86382c9438e3a86334a1c73a4307a50e39320ffc221006a38f401a81ff1d810a560de80928527516c0358da71d863f1ca2b8f8e851b0d041a2816884ff0f34aa190d71f25088601a8fb8840b0fec9e2945b040a5e7ca91824b011a0cfc26284bf0c3e188c971966b01e208840be80e7145226f44f589fb06561f32110cd7306ae3682102d21528b64f1407c87e3040a3f5c7d18fdb130a084e323828c840b03c490a945b278a084c285820501ce11ec35d8a3b0c8a3f7a102cdad0c8a0812109c3fb086508166d68da11b3e17ac1c642039c86392432586bb1c8a1584b5f82290b8a172c2c3947f1ab603c407381f708f211ec71b844f0a1606f45ca8d45147907fe01a84030e6a3e349e2821283bf1fb42804113840609d2074d2871c85032694392f11c2d021e9e2945b1f361f8c7d98f8b0bd6191411c8608806f00dc8258ec6806f4f14a2d8037250e3b2201bd6bf251a08a4a3b8d9f0472368201ac037019216bc69e8034806f03a401b841d010e014c01a8113255e3872074c035008603a429680c881d3044c07441b58be20684115836881d3374c01b8087006a4abc70540c98226) (q (ReplayFast.packedGroup 6 0x4b642bc458f8f223e8a2c4d403018515e64c283db07f654d49438f8a89eb030c37e91d889cb0ff4029426d8296030c27a826c87c300dc02e831507c21394078971902fa4bec07288eb02ce057c6ca457581ca048c47544e589ca052c2ba87bf001a1cac0ae873a8aeb03c40a580c3052a114427ac403056a1a7c35295f289cb48c4252d4350a01121e4f189d5064a274a228c0e504d90f8603194fb00524abc3df926501861bc43078fe50a4d018e9f58062876750d42944373a86a4d8428041b7a5f61404863857e826703940994063880618a40db92af04960ecc1b9979f062a539c90a93c5023e19eca9184c50c3e4b8c886845101e20f840758063238a3aca031d1c71d623ae4031864b245911466ba91c71d4d0dce078837305260da41ee85652ed23cc424343b3a55e0c549e283b325f611421d9d2fb09490a9e1ee80f109ea03942b28a0d1e62284a0dbc1b7054e4f1418a83b31b023ba475980eb0ae90ece15383b301f22b3c24393c501e20c5427280eb03ee27245099215109e28f435d80630f3e15d609291c489cb360c53182390689121e1b9829307ba07dc0758ac9226a284a1f0c7a914c50ece1538d7501d64f146178137062a471475342a7880600a497b87bf207e022c11482a7023e0ecc9b28eb487670f841a2c64514f90a9e2018029011608a402b94eb193906de0db8315278a03c41538344862b4f1467242a781f20a9c18a92fb1bfd0c562f583b304520c54075950111f90c5618a8dcc854f0a9c22bd2fb14450a9e32282a708a31e4433943b3876603ac68188fc87673734a8080e5047227721a2d3c501e2100c3ad80f9094a03ac47e95010f050c5620d83151b2d0a9e0758900852b48c41f3428da86a149a097c0e5025d07fe97d83e6836f100c014808b045240fc3df8261036e3e04b098984836f5afc6e7879120b103263c8860e80bb01740378c471c2a31242e280370c52032410792fb1aca00acaa190eb07a243a40c68e6f29b610d40098047008a3a1c22a84270a8244a4153816715660a1c3638842831b083c015954321d60f4487494db086a011c29c82a72eb61b1481a40c980ba385401b80c900ba3a2403785c50c52550ca26406f80ba385401b806f031a1714a9d80c8831b01742e283fd1c2a00dc3148e89019254d4a2640c9a5f63592037c05d1ca201bc70a408f9a323a1a037d2a11d15017601b806f00ba03241fd8629048a023c0648245031a0fec3148e19036e385c1a28e1f0cf60a520dbc18d1c3206dc6ab80c9048a03ac29a81ff1c3e06f4298864b0e0507fe29a83fb0e261d8a0c6c0c907f618a4122818d011f083c2ba905b250a1d04948808f0bea2a642ef83cb03fd06360c680c9036e18a41a2824507f646e41464345848a14ec389929117f615e42fb83b322721b3c17d97ba851b359c6b486290cf606f4131c0931add063606481b70a6a06320ffcb910bc616b20c6d1b90be2098407294351ab24cdc1118d5e8193032470d83fb0c52063470b81ff119238441e596c51c3e191c39888af08962e3a0ffc0c9031a385c70d85eb036e355c07583fb1c321914881856126925bbc70486ed051a5bcc707973d1c3d06360db80c91aae03ac0c691c10796437c708418d8a6a032470d81b71aae03ac1fd8e190ac25bbc3768762819307fc0db83fb068a03241e596c524621d82064d231068a06dc6b480c91ace14646b585eb17d22f9420d80e508ee0f94272845108ae0634318863508f616242c782630d7d0d160ff8487237206dc29a841b1ad603242f58261012e18d40ae834483ff06dc0ff81b70ecb4fdcb7080731ac11bee47f89010c5624120efce55019e1e7a0dbc02b0c520834aa182af03be0914bcf8289036e4854892967b0e1e1bec7088e1717b2387a387c245041a0a0c144838b00ca316408946fba50e39c40498e7883bf0abcaa1820d03be386470d8e112d7e08a48708ad083bf0abc37d954303be496c73946fbaa8608347fc92870df639d473888790c8a1c3c73c46fba50e39d472e86f18bd6122607282d584c2088a0efc02b242a154c29a9543250e39d473c85610a621aec5ce8d4517790176037803700ba18a40ef82d51aae03ac8ff8e1109120f2c8e096c51c2e387c3988d571842307407897691436214481880cc89130b547068d571c32108e0fb91ca85ab4bec0ef8d5d05aa12246b342d58a6a50d43c88d59266e357a0efc3fb0c52077c7068d571c3603ac2118e1705aa1bc41e596c51c3e191c39886fb28321d445c746f183be383470d96331c31108e6ab80eb084638648e083cb23fe3842211d4511aad077e1fd81df0de2108c1e596c50ec203c407583cb11ed1d863148d6b1ace35bc323873101e2039437dc8570896291a378c1df03ff4bec0ff41df83be108c243c3cb2381108e21192fb1ad603241178a7c88474bec6ae41dfa7ee14d4247880923ea3582064cd690c8a35aa02ec06f006e01741578e0d03be032470841df87f654d2064c0e51c320fec314924101924bb4a1a8001091e14d42278e09090e48540ef96c71c1d0c1e29a8d2080bb01bc02e82af87a25e5202ec06f07f618a415783072f3e54d4739805d0e3e56d4aa69215221a40c473c83278c96222a157c03700de0abc02e4307860e26149508e98860f0fec1839535254239d2183c41b1c9a395ca3f864504c2) (ReplayFast.packedGroup 6 0x1414e850f044e0ea438e41278a4a389207ac40b255e172c2f59281023e090c08181cf051e030caf486ff0ab608cc306402d80de00640488037005a4abc07a402d848600b420e94a5094903d69f585c10bd64fac07294350a360a3c16a80c280df006403782450cae0834048805d0caa149409c80f5291a416a07ac6550122017409c80e50056149431483b12c820304227829d03a651cc0e892872532005c1e4844080df01bc2d786890032024402e8655035a032609c80e50a4a58c406086f30dfe06040e0406f8836024402e86550d1217ac1d8856107ca5bbc25386e3239d006606485af01ea01bc39f94fb02b2103409385ff0496539c00c8525023e039425585f104c212141118d8b029236ca093c34500321494251819f2bfe11fc1f08e250a9a091ca738149024e4c7c6ce454da66216921a2c4a3088e03c40728dbf1b6a289491c8647068a36ea206d4fb0e7e368c6cf92391b524c7c8f88db10a165a840e783e11b5a092ca7381490f2236821f0c5672151056607a806f019253ec078873f012200dc1f08db9088e0394a1a8a251b26056412594e702921e446e441599be21c44323931f1be901be048806f0946031c29280c901ea16bc22381591aba03c40728a1f081a006222dd14d2f4d103609c948f24c235bc29c8d6682b354ec10d83d100e210d4048806f018e14942d781590032086c1e88ed900e25b9421a80910c52159c0cf95ff08fe42a4712817b04265f748b797ab0ff9084e71685391c6905ee773879e82b3024403784a3088e031c72b813924c2394c29c8e5b0c8e1bcc5d48819101d03d607a80c90b5e0564251844702f6084c1f380f101ca04e44d8801906df12940ba832f8292030a109c5250b5e086c10980190ace57fc8548e2501860a3c0f1850e84274abc292860f02061474b18819d851e1bfc061417b8f76102a0acc0f50192024401b83e10cc21a0c1e7845b255e19b42e08429286a10342a6851a81eb03241e3809100de031c2d792a1003304e40728525095658c406084830546070400c819c819303bc06480f502f6128c2238213065e092c95694e7001a047c0ac93cf06de1a340a48d9686df092ca73811f0a4a12c4376861f07fe188c2fb93cf24c2024431485690266163c0a4836f01ca5bcc6ce458f8dba4c7c139879e8ad303946dd96f3068b4c7c6e14159a4c20ffc03a8bf51b3e36ac6d48565250e4c7c6d1881f1b62056432586bb25d22e8434a8ba6865f03c4251844701f20cbc2b4858f1bfe03941a2458f81e21594510863106c515a607c80e51b7e0d16a808a20865f36b46cf87c11b55084e0358cf1255e51dc114821324a22612109c213065e0d14244c1331b9d0cbe1098c2f054f17c424442138fc6084c2c78984842753f49438fb282f7032407a8091006e0f84223817b01e237bc6dc80e50aca04cca1a8a211b92364c2b480f882f733c49579477286608a408f80e502f65afc19780c082f7222480740f58122031c03785250946032422380f51ad203c40728fa9143e359c29c95771add03d604880c700de149425182130bfe354c0bd82a719c6315c6298e73095612c407291cf018203d40e084d90906120405382a1054a00642c98591032e198c0b287c2854f4a1c0728fa92aee18d4be78e788427024403784a3054e084c13f8e74854f024403784a3088e031c29280f9142e2e5c1538ce324c23a44a4785391d390a9e50b80f9088e18c2064c0c907ce0a9c205445b81220f8420e40c988b64abc3da87bb0f8a0a3c06187830ede03223e2c7c50f934f3c29347c58a4a57fc28e85330f8308bc1a247bba55e0f6c2e5817502060a7e14f80c28f6b116c048803707c20f3ca1a851b0266153614780c288b70244063806f078e0ec49438441009211042b285250d521a3c7d480e5027212acb2081eb01820f8c2418481089e001405382a508b60f243ea85870a9a1fca074c0e91c75140e1e890e90a06536a3d9c3fd18651ea6918841c84eb011c13a41e5841a091401581e525c1125e286847f0956047c0a2808d048e373a093c5eb0836049c2b3819f090a56ec24b90f1215205d40f88f7f03c6035a3cec24729cd072e31481ca8f2f0f44a6d47878ace08e43064785828a4d6a0f2c1e504e91e0e4c281750c351dbe2d795010c8a1f2a0c8c7cf032103fe11780fe8d970ea436545638472158a2a9c02b0aa51da620887fe8ec7136c03644e587e62eaa160c4e5211902be16080ae8ec3139457f475b89ca4e7239dc4e5256d1c0e24e94408043006c01046fd954e014a20fc41f00a51bc69cc80528d8f139441f46c5aa46014a35fd0fd00a51a9686b80528bc701e4094916700ea0484716807702ce3822082c1052a9507a600481e886330c6474c410388364952063c1030a5a031c02e93471c81067e20d9252818f040c29684db0836017471b85e31ab600cc13085f10342067c113809907ca121424180c68bc738dc02e81030bc61a94a9d8e448d4b0f442b38435215240622d6d4571b4d040e2f1810325b226149438f8b1932354c2d641038bc6040c71b8e43250e38ec13f94571ab51a7e1e689688cf7192c35d8731133e4ed44d14635a50e39c2318c6451741178e1ed92d90ca9172691886568af3192c35d85c8820715e4251852d020515e62bc85ad09464ac408145ada462367a2bcc4a30206))) (q (ReplayFast.packedGroup 6 0x32eb8c8034813301e401a83fb092a0fe42fc85fb0bd243bc07280f101de02440a68099246235ac6b3851902ce02b491c8d5d1ac20904065818302de41742688a250e2e212c4498d6f16aa289a0b7cd6b02de44bc12c89db0ac214ec51d86511add05be1e582e8819726ec4e089bd137e181425e89c2815b053424a8567045e068430681bb277a1bb414e83052bda046c1b880ad192902660a6807907f612541fc85f901ca14d413891c123220c1c163876508ba10f41e592a3114e0c3c1ac8351225e20d40b782812eaa285c51889b5031e2812043c137036d00d68778003010e026401a90af0aae3a34a2d8cf111c100d604380cb006a1704a2d8cf10912403a01ac19d01ca50d428d828f018604dc8e780c1000a00d412195e90ab617b411993bd065618320ced45b19e253ec035950101f206740cf8ff3026640aa0cfc44702d248e45d0900b0ca24c7c809419d930a04cc82240cb8196021a0b4c5ed0ac208bc0b440cb81ca111c2e294351c56032c744827f2de639bc747803d244605ec74340cb8b8a02441e8821b275e53e450684352dca3b6473783eb264e136419d953909f22f4a04cd0ef010e000c04c80cb033a1b0ca2d8cf128ee53ec8118dcf045242f415181a1231e06ea0cec525033e149400193cf2c620674290419f8006516c678943328ee01aca7d811f045254049e99033185e415c2f6816983421fac30440cb819605a409c80e50a4a4f3c25591cf2c62030429383e3000a0a3c0618341065608920b4d45b19e250cc6e7811f02d24c7c7d48133202d05a66e7852501ca58c406086f727fd032e29280cb279e05a40cf8e2501860a3cb18827303821bb428786b703b1067e299828f024e030a0b4c525019616bc10d852502d2030c5e680c882d3111c292824703c6151c064822f1611032e1ff8cf1286610cc08f84b124c2056204cd0ef0006026474f80030a4a032c1d78e9481971a6429296310dda1bfc3798e691d4614e41d4879b0d6e070204cd0ef01321a2429296310dda1bfc37980c30c9e0ea40e086b70f790266877809914b602648778087088e149402b800301ca04e47d496312c8203042558c4b189e1bfc37986ef0df2113c24090411ce213640e082e103ae032c7fc85610b16081c1544099a1de021c04c85252c82113c8208e7509b207042c386b702d253840bd8ea082d30f442f2409989b6111c292809902b604e4541853902b21c9c544409989b6111c29290ef279e02648ac81532c622a0c3798212813343bc0438447093605a410682410506095c09c91dd239e0f7c0528001033e02620b4c52503ca5904b18844f0de605a472d41e58ace149400180e502725904b1881eb018207049b4844f0df200141509041019603e40bd8e9d1742535c3f58e78819716bc1e8870116e1021e065808701e21ea4a2d81e51b72089ea1a8d93026626bc6e441e5888e4862065c0cb03ca14940788447044e039429f8a1e844f4bec1ff84330a824f3c3aa8227135e1b9c11f8fa91bf108fe97d93cf044e26bc29293d30a9a12aa113cfa91b29079697d80f1088e079430b80e5027226c41b783e70486276411993cf0186052428041e589b64bec29283ff236610cc9e781e51b323814b1889af196907962928109135e0564b18410982123672065d2fb1ad6032c21f8d6681974bec6b586570a4a03c422380e50196287a0e9c98d221a26220cfc15d264d05ee39e85392366139c21a83e907d633d493c83cd0c7a036480a41698a7249e20acc6ff0de605ea094c21d0b6503cea0f852081d304dc5fe401982722ff2001c01921de000a063c4472811025629885250b7101a6106824505060a2407482b9074609d40344003a372006404885d9003201ec04880c702b203bc20d809507fa03ccaa18bf50be2000c2238da700fe490c9a397a5039e36a403c944311ca51c4bd3400384c217c420d800281e7056400c807b0122031c12280ef0c524a1c6d18ccd0056083414182892f560ae41c580f324ad025600c841b0be2098400192b50441000e03e8097012a047c094815d0006586caf6415999520062089c49d093e51c49be410381ce2d4c4ec40f5854605a2037c44711f1011ea2d8f89048e490c3ed94e6803348c400c402d8a1214e41ca4019808e024400c802d28b601740378525094606b422380f101ca04e44d8815b063a09044ec80f51ad608fc4f284ab0f5a28946b48483101658c4060864b27cd03d60488019005a516c02e806f0a4a011c07884a3088e039450f813924c2359c065c539021235ba023c02d0032550c106809128b603bc31480cb008e0914144828307161c3c9438c3d022503a61c597ab03c9032eaa1820d0056140a023c019005a550ca2d8319003200b4a2d804700de024402e81ad0272024402e92610a4a0394b1896410956473c06086f30902029c0e0818129d24a1c175404781220064016945b00ba128c2239543041a00ac0378629063a04fc0ad886301d20f4487590e929b6032c02388a081d3024400c802d28b6017403785252a86389418c406f81220064016945b00ba18a46ad95431c7617c4a868e41031a03a2016c01900de00b407a81590946111c07880e5224e04e44d885250c2e040c28081491c4a030a0acd3cf2502047c957852504860a9c061828f0a4e0394b1891cf018217ac13086ed0de6) (q (ReplayFast.packedGroup 6 0x139400e84630246130425c8f2d0de1048e2f994290b9a1a9204bc0050be6014c1fe800b00ea0fe400c8123088e03a40aa82532262107ca3b875b0a82008c272801f01e2025a05fd2fb017d048e00285f300a60ff4005807507f202cc074c0050016014c066c24b29cd02ce25b86c4815b13ec5ca4099a8c254aa005c01900160196a30815280ab024400c817d088e29440af816723ba3dc200fcea51a0e4e6a005c00500a65c6400285f300a6006400f8b3702a2023c005801d012205f41fe9285005e0264384871900aa0194052c41f030e51b413c902880cb0014384801902a202440be861900ca17cc2ed85cd03f652ea02ad20b07f201549ef84e48133007c00285f30016014c1fe9285005e006459b8151011e0074048817d0c3a15cc04c8f73089219e403285cd030e51b431e40998be6014c90583fd07f201540ea401d8796498a005c005003e014c00597288027014c1fe85f31e5624bc30e400b800a006400f8b3702a2023c01180f100261c2438c809900160074056946d205209e4052841e815b001400c8b3702a202440be8186814b17cca36915b205218f413d85a103a2160204cc05307fa17cc1fc84c109ca12e404bd6db0de1004e00c8005166e054402983fd0be61d6c30e809700263dcc350913d16ee353a04bc0050be6014c79583fd0c3a55bc00c801f166e4b8c01781c702a2023c01183f9092213949a7809710b24bec3394097877e009c05982c3059e0eb43a78e55072d00b6249805307fa17cc016861d096a1b12016c02d1d49023e02983fd117a1c4c29d805080cb21842f1887280a313542698a0f08761122016c74f09ca0b348a8401f800a014c2f98019012254ecaa6921500ca5e7c0a8802302fa007c2f9920b026e20540668910803f024406b93790f3e059c35d89248033007c07880e500de0c5400c401f800a4abc00cc019003e43bc056401f8032007c0478003034e01f40018019003e069c028849b012e39dca028d05239e113c0ae80a5101200b408e40979aa60012047c003034e2ff4047405180061a649a08556803f007c002801900a25e7c00180e9011f43bc74a4051863a000c27a8698803f00640028003003e014429a933721de39a2028d0ef0032007c00180911cd202640a68050803f000c0b74019803e006400285f300a60ff403c83f9092a11f43638097000a048c0478ded123e4d82047c51902ce023a091c00500a650cca3b811f04a22ff4099900a803f00142f9805307fa01e41fc847d0032007c04bc13f23b9007e00286c70be6014c1fe807907f2125400f408f8832025c27682570e5a40a200fc08f003e48c46f6401fa6a232e46b24019800a17cc02983fd00f20fe400c80f1092a031a00cc0050be6014c1fe807907f2125423e86c7042601ac00f80d70032048a109d67f011f023c8778e86811f111c002805317fa04d434f808e83ff014c1fe85f30f1a150436240ad800602b20f2c0e503c907ae09c81211eed079622389b082a7054ca9541d98122075e0be81b711d5026600180991d29074e29a8746839b000cc0841b782be059c7be419f826a0484719416fa1de1a62091d2392055032e28c85250b6d021e1e8896880a30f34820805111464d743944035a1de1102002c035000a021c03a8403019605bca2d93c5062a4854091874a82df05bc00192310ad506762bb80c32b1a1482065c087000a00d4001809102de060ca2d93c5062a03c40be857501964bec701418380064bec2b5416f88064fac97b93c524ca048e08f800301ca47140608f5505463d12051d4350a41021e002803521de021c00180a3015b4bec6b640a380063a7c34c8535055e485474d8ea30ac214c435d81d2813348e473b408780063a5400192fb1ada146434c92392c820df473b4005806a00140439719013203c4056828d0146030c09b8372814702640a7949b0f4e0a52043c005006a0244043945b278a0c540be80a301e215d422b80cb8ace4beca1a83751b19028e9e484030866485418a93c528b601d4a7d92f700d651dca4384bf096e08a41fc85e90146373c099905881475404051860902661e7c06b978f0ca248e4aca8f5e8147048c55a4087806a001404c80a301e202b406580870185032e0a7949b0f4e07fa056c09901ca028c201814b196e0a543d3826c81474bec30b4099a7d64f1493280c3286a00ee099851c800b03bc01a90ef0122026434480e50b9250d4329803b0b4614640b392392c8211ec220844f0d6e01249d783c90e16028c0618137239e03040cb8005063e0ccc9de40a3814618ec2f680ad078e083443b40a38e2e1e8201dc0e50b920eac01d83eb01460ec4b79864f0c02469c39e844f01b233d423c91290d6e58ba051c3eb01ca50d432983ab04364ebc22084d90b0e028c31f863d04ae1d0c2f69613201a088c1e384c31126030c2b78241039900ee2e494350ca601e407280cb007611020b2c2330dea183202dc24100b5032e1d593af07625bcc32786010a6e1cf4227845d08f2527c35b87928077136c32984950d521a3c2518003082a26a44048d0509b2501486d926f0076193c285816503c2114cb79847b0d7a1f0c3f2828b0919026601a90ef07f6026415792152e3210cca9a850b1ff20394b7984771d2e115473c4099a1de0264a1a92311ab102668778099019648c46af80e91acd) (ReplayFast.packedGroup 6 0xf4296803d000e17cc0118045003a004c00280910d82012402d805125ba3e2a02dc01d07fa17cc0029457203a36843c6824901f61bb43ad405187fa17cc03f8b29045208c403c86c7083e1d6c7c49423012e1e3427240498b5a3e3a01ec01d000e0ff42f98023008a00140098e3f1ab638dc0d0803d271e390ca9f92dd1c7500f62f9822904561d6c71c86ed0f1a03fa003c045000a304c048802300b6004c01e921f000a000c6138c2b1ab638dc2f680330342159cb1b927d2c264e3c30481f303ea1bcc12e80070c5e1fa405382ba807b487c71f4023807a012400e95230a1654ec6a983fd0be6004c002802326e6073c03c86c707f207fc23e84ab028e3bac7cd40238a1600741fe85f3002600147218e3b2472390426c817b0d8e161c0118e49039e18fc31e88c30d76121412b8c5d107a0c6c25593ed01fa2262024c0050122016c022803d003a01242d796d1275e02442ec8005182638dc02885ed0a7249f43798e4880930074022800501221b0400280130122326471b816904fe38ea01ec045000a007400980911c7e3e3c0d0822d0092354c2ec8fad0aca020c01e81bb016e001a022c00501de0074009809101e6011402d85f307fa1d84122873b24161bb408281cf090a048c3c68f4d095d048e242800501fe04c4257410580f2044c00840fb9b62148c792937301f636a207fce490a463c942548e41090a03ee36381ce808b011400980052462369a079c045000a02442ff8c9906a9011600e8013000a024402280f30b5e54ec2ec8e4481e703bc015805b99323912015c20d2a8600ac2f995230ec2091439d8ea50d360a242b88c5d225a1a5c4e283610d7e0742022c20d003a00ac02b81ad01de004c07985af07a253e487590e929b65d3c1f68447008a2104baf805b219a0bcc0ad8d3914f629bc5428a55150e1a2c3bc8d3281e7024400280130bfe012436080f31932563c2ff8c990ac2214cb4540f38d82083443c85ff1932158472480d18bda02fe37986510c0d012664c8e3e803b00141fb800500a6172c024801d275e0d7c20a803d01a202fc1ed40d181fe324414f40bf800a004c1108049275e0d7c02985cb0bda54342c1801d0c92334410a873504860a2414183e907d607a4134927f0d020be439e975911220342024c005003a004c26f80530b9608842b080bf07b601241ee80e98816037622380f12ed102fe6489613045e3e747f780c28093137c3248cd104861cd4940820d07020fa41f5811f07a649840248583247e0374abb852f0e7a46ec1448cf50d0102b6029802d8b96487c32a4013805a001400180132e32197a009c005000600b47e98003000a00b432f801324723ed403580a481332b4c061402da462004c04c808f0059026691880ad017e004c2018005013236acb8e870c8133004c002926529f601ac04c81ce817f0014205858309be4ebc16440b3800a36ac1e5870c815b48c401685af00260014048831528b64f140e7817d242a02b4957806b01f21f8c0598f910eb23eba059c0050d4e48e455c8fb30ca23eda056cd9f165e3682016c013000a102c02985cb00524fac3df87388027000c0028013005a02969188dae805b000c00280130cbe00b4723809101475e7c64c402d800600140098fd3000600140098e470006001432f80911932354c91c8fb48027004c048802d2e321372009c0130b5e3d4c01640999f9e20347d84013802600b404c83d90d4a32a204cc013005a001404c8ca9039e2cdc051875706d9028e0778b370be6482c048817d1b52368435381412802367c3b0824503525e9443680fa81330ee4654402d800a004c1aa401f80f212541fc4013803a0264a9d809901460074052979f0be60fec00281cf166e354c90a802d0046004c1fc801f227620ec39d8d3d0aca20cc1848f88814b026400e979f000a026400e8e41000a354c38d4099803a0fec04c40a3892a007403c83fb07f217cc04cc0912a6a5c6464c8051800a1cda00ec0050122014c64c8654803317cc00f892f049e1d6a005c0530be654ec90a8d5300261b1438484c50982007c05240058032002c002801d00a2000c7ab93b71be5014600192fb1b350076005801d000a060c028808f8a6a47c2028c01900160144002c01d255e0012028c00301ca03c40ec401d8032007408f800b00fa073200ec00b0032000c00e808f286603c402881eb03c90146001800b000a007400c808f28660394078809100a2075a047c00301450076002800b00320074047809900a30ff4247805103a5023e00c800b012205f400181b7033e241a028c3fd0e2614ec26a805126cd007600180f30d31002e00285f300a60ff4005807507f2482c00c801d091e204c22380e902aa094c898841f28ee1d6c34d80f1015a041415e86cd011e18f42e693c8815b1d6c029841f0be60ff403a83f90046023c31e945b012f1a6c2a78580811f13c4056401d800a17cc02983fd001601d41fc8019012e007402a815504a644c420f854109ca173437840558be6014c1fe807501660fe200ec00b000a014c04b953b01e217cc1fe807507f2023c22380550a82139400e86f10ba232bc5ca4055800a002c04b80532a7603c4047913100aa001402980972a76006405f4055800a002c04b80532a7603c404785f307fa01d41fc847d00a9023e2f9805307fa01d41fc8491011e))))) (q (q (q (ReplayFast.packedGroup 6 0x7a6001835683cb000c64641d9800632220ebc003052507560018c1a83a7000c10241d1800630720e6c0030405071ea1a86528377010c08441b7960e27642388b0c8213000c084820500fa000c0848205026a069a0d4c003094618a40394109800606a41b492af04060424061823902ea0d5c93294dd0a51042600181088353000c94093eb06ae069c0d48149279e14a20d4c00327d60d5c957820301861bfc940811f048617b411986750c19069e001838c8347148405584fc833f069425641878b0606942bb40ff800605bc30b82930d561b7c20e840b02724f3c7d493690a0215fc207870501fe060e04f826f2722058c6e380a123761554143933d043216a20b7c00300a601ca0b4c8bf08962eea0b3c0030202010c1ab862902be385469e8c991aa63bcc2c6806918ce15949788f072f9e3c3c3258a2c80d3010c034415f8006010c1ab945b255e33c449c8f0a8203057c6b2841d0202548c148415f820247c420e4101820237b4285815f1bae1154b208da6820304046f885eb083a14e46fa8647083a487c6b2945b0abe36e2080c0031afa04046b28da702ce066ca1a8d9282cf000c6be80f11b4e057c6eb8ded05be111c22a80e5143904060b380031bda35f420e83fd02be375c16f8169020236e4a9280030b8e35f20b4c00302be375c22a8d7d015e18a44ca85ab0b1a26020b3c167000617c46be841d07fa057c0578c03180a04046dc81a1045a493caa08257060a028488e933d1b263d048d88dc882cf107486b83d902bf000c20e8d7d015e01dc314804f100e057c6f8952307fa54fc0b48d6502ce3de46f64169883a0ff439a8db9044e369a0b3c00309b610746be815f1be2435ca91804f19d2201c0578c030c52059c118822d1b92319c8e695690a820f2494f979c82cf000c20e8d7d02be37c426d95230be24ea412b880718063014ad18c67048a05949a48d9282cb02bc907816d0a82082c3d2415f800635f420e93a904ae487cb098d6528b6319a0acc0032f79054e031803682a351d415682ef0511051e2b096ee8263121409684ae82471b6cbea401b8536006c05892c319b503a60018f1880e701cc065809506ae03a41498109851e0ecc1c640e9aa2e0e32039c0cb012a030c1ab814500e6080c37f84b10a4a0e32039d2af00e60a4a065c09506ae4ad41024095812a155c0748043083a042438282210a7e032c07580f10261042628d9435044103a60558428816f1b0c05585ee812b042404a804303d9025602181230a4a039407880950e0a481204ac043024603c40728525009e33a4ae280ef01d2111c09880c3012a02dc29f81770412078a074c12301d204fc29293d30f91048e403815d008603c420580e709c61c14223853f0b06143450f40e98086111c09183d501e259bc0744123a55a111c006824b080a03bc02195c50246149407280f1026202dc04a877f0a7d048e202824b011a047c8938043081603c408183da821304240908123028d048632a8689034a1a62084c1090241051e9a080fc8213042402180f10246195407285250272051c1248657088e040c05b89b113ca0f1a0a3c04301e2013c0ad89b3136214fc88f81732b6249247f54123a682048a098c447143d048e027810902864984ac18582824303f49a081138d3202ac22040ff808603fa084cb290caa4f3c32940ff8ad602ac23040fd8cbe02ac1af40fb8aee02ac24c40f381d6035204ac0950a8e287a06ac0f100dd02de1ee8a0c80e701cc0008784816704840b089aa814f0524a1940a5a9e60f3a048c41f22be1d6a03fc245022501866ce852b021101262f68164808f04dc43540459be637040ba8dd0807b3a946838352806759ac40083f880471bd437f85b8802719ac605400787b210d2002c56301ad000e0018005000e004a00ec0f10205004e052801d000a000c0038013255e391a009c0050026000c0038fcb003a024403492db1f2d00760028003000e02940018005000e197c6548e47003a53ec7ec401d803a16bc00280130006001c7ee865f0ac2008c6d7945b01f2111c07882968047001400180070cbe516c0358f9702d23ed200ec0050006001c6548e46800f001c011803d006600741ff80750be60fe49e495230496016c077841f0eb615cc2b685db0b9a0e4c144878f09c900ce0038023007a0074009800528b6111c022801d000a516c009844700fe1cfc1ff84330a164f24078804909b646cc04b8033008e3f7c1b18fb3144a11ec03096a1082a0eec35b875f0ed607c40e78587145628a44d785df0d362712023c50b0bda011c2b381a12c2608bcb1b860d04ae07c48298158808f516c0028f8b2332105402340979b5a367c6d885ed0ace08bc379860c8093142c009800501e2516c1ff8003016615040198755012e3ebc0248f911fa210541dd8a2508f6018411785ed034607d406a4097883211fc937849680ff03c46d580f90fc60a5a022c0f11f9201147c78c91045e3e7c12389d8807b0074009800529f650cc7e3811f24c23f3c0bd92af29f63f1c7ed85232866047c9d284b08047007400385af007a008c02dc3ff00ea17cc1fc945b2792548c12592ad07b2107c3ad8009012e0f2431e88c30f022a82028c0e71b6101260738da8808b039c6d3403d803a001ca3b824b0047004c00e80070b5e0014a2d844701f21f8c4bd40078122) (q (ReplayFast.packedGroup 6 0x422007c109007217fc00783d104860df2007c041021200e411483ff005201d402e842f0a72159c2ad805702ce04242b096fd03fe003c113405d80ba156c084802900ea15842b38203001e084a02ec55b00ae01040b3810907fe01ac01480750ace00f4126800f0a4a1584712828a8083042403d84a3006e0abc031400f87a208543cb90d9001e21041799416807b07ecb2281ea807351dc084400b80720d5c01e8295001601a402082a706e61494712933b05d5010602082a900ba0b84209803d052a17ac00586450b1a4a34b5f8633054208a412b955280d30104154805d05c2086c01e829500720d5c14f86f300820aa4323805d05c217ac0058079054201a410796550452181ca41855b0b0e54f414c407983a60104005818d00d1017602e8039088e074c01e8295054e158402082a90bd600e41ab80bf053e01e414985390c8a2e6c292837280bb034402e82a081a35be4005405d83a60f2c01c835706e61494197404183a6010402e8539052601e601c831906ad017601c83570082142c01e8295053e1bccb188372808300e41ab803d052a074c02e82a100f20a9c2b0826d079a0b8402082930bda02fc0bd829e80f3017415096d103a501761b9805d06e600e41ab803d052a0344153852501d6389423d957705d61adc14f83a90f361e64376873d00f103460e983cb04d901e6642829280d30a9c01c8357007a0a5414f856101a1016636d8af0807b00e41ab800b03a20a7401e82a90ec2091439d86ed020a04c41a2403d8016074c3d981d32a460a9c1b9862903a6002c01c806905420d5c07596f3053e14e49a382928073128c0ea81c105c200f4150803903a65c649118292807b07041708079052611540e98059054e0fec0059215041a0a7c2a986bb01b62ee44608ad50ca216fc14a8bb30be600f206dc42708d2036c91f41c183a6002c0e095430541070602c82a701ce070414f86bb00f20a4c28b847a838348540e94079ae32074a038d5130dae4cb202cc1d307f6016415081d306e65c7402ed1ff05c1016615781d2801701c417081d306e6002c0208293040e0a54be7829f00b2165c175405980160dcc292963104160dcc03882e10016010414985252bfe0174154820703a60a541a2824903820ff4218807900b217a420983e5094e5f3c14f8b5305420f44153858d0af1070618e81a10a4a128caa095a304be111c09c80e503820304b1882a516161dac36a420784160dcc03882e10016149402082932bfe017415481d32c660f84153829f0a725b448ff82a080bb0d1431486c7052a159c5e681a10bda08bc10393bd2c2618340ee837f29aa1ec4132400b86e601c4170820b03a60d5c02e83fb05520dd415082af242a5c64153829f0526159422a8387052a17cc005801f02f90e1e2ff865101f22ec4a55850686eb01c417091ff06e5086e149804100b901c603882a106e603ac10580710542086ca2882a6843701c410d837306ae0a8429281d307960cbe0758477089e47d401883c48437074c251807105420dcc02e82a90436133ca62421b84160a9c03888850541075602e82a880e3082c03882a70aca074c1e68d5301f22dbc21883fb088d01c60e99041079a51f42cd82a9043601c454f828918620a1a020c1d506ea00fe22a84110a1a11fc91183b70ed213a423a84770952000401f8041070e1b4c34382ed2a1a10dc3e1854b0cc50c667d4837284db10d40e9423984063ea40f540a58b82008c05241cd845652f20ddc1bb01fe08e430b81cd01864f1490f86568473073406190ef0cae16d407f41cd839a06ec07f83e727d6555c32b4225ab8a10920e6c1cd037603fa0e6c1bb039907a603b8828839b073430b8239034217b40f48707044907a60e68617035a0c7407280f104da04dc90b8656839b0c740e6833f0cae0c742c441cd8a02014c7f2856a835306a487781d2835306a40f481cd026e4f1406141cd82124d840eb41a98352128c00184a3039a010ca8b80fe839b014c09c84a30212073407f80e3088e03c487785251362074c9e9832e835306a4a1a84a30632148402180ff076647fc27e43b382c60c62039c4032705000e00180728197000c06543af800651ea1d5c0030cb10e960018c70872f000c53143938006328a1c6c00318cd0e2e0018c9a8703000c5ac437d80062b3a1bac003183d0dce0018e0a86e3000c75c436f8006360a1b6c0031b090da60018f0a86c3000c7574265800609921acc0031d910d5e0018e1486ab000c776435180063aa21a2c0031c110cee0018eb6863f000c6b8431b80063aaa18cc0030a510c3e0018ea6860f000c759430580063ac2175c0031c1d0ba60018ee485c3000c70842d580063bca166c0031af90b260018d76858f000c76742bd800635d215dc0031ae50ae60018ecc8553000c70e42a780063862150c0031aad0a7e0018e1e853b000c610429b80063c2214bc0031e1d0a560018e1a8527000c70b429180063b2a147c0031e190a3600183a48517000c774427f80063af213ac0031d8509ce0018ec484e3000c7884269800635fa130c0031e0d09760018f1284b3000c78b424f80063afa120c0031e3d08fe0018d80844f000c78e421380063b1a105c0031c1908160018edc8407000c75d41ff80063b7a0fdc0031da107d60018ed483e7000c79041ed8006361a0f5c0031dad) (ReplayFast.packedGroup 6 0x19e20580671ab602fcb8c8da680cf025c6d7840b05760ffc033808d011232dc11480091b3e5fcc8884067823e102c15d80c7039e019c0ae80c915d23682064c14f24ee369a033c40b0576031c04e800921aa091c03340c787fe05cc88e8cff0e92028204bc097018e36b42f682bb04de058c0508da302e636a4064950d1b4d032615d826f2222002404b80c71b5a40fc0684097818e102c15d80c901b603d413791110142012c04b83fb2e3210c4219817f2a1605ac2ea913281eb025c0648d9f018e073c0d08dad045e4f14a5c8da0812f031c06480db012e369a06dc1cf0816036c8f892150a165a846d340db818e1452064c0c91b42102c06d945b1ab5036e063823d1b59034690f8d5a8193102ca4a8d5b018e36b411a82e2818f1bf415d40bf857601dc20584ff07fa23940bb814317ea2fcca9190d7015e142c04193730452073caf09583223a0b6418b95e30432085a059c74d02f20842048ce931ad6541c73a403ba24e01a402980370076197c0e78fe507b500eea1a8037007601a60b7801d006e0c746124067ae32055201bc0370bee101403a86db0496188a01bc03700ce16d40614067806e00742da9333242a092c02186fd019a548c86b80af255a5e7c26280090c3e027411b929f284a036486482890bb65ca201bc067006e016e00e819b062500de0488067003a016c01b85f301ae01e4059806908fe144c22f80cc80d317cc8248167003a449c7f3904503ee015c2b280b32a46342c68485f50496435c05792ad2abe0c4c0788b910012038c04e8069241e09ec17f84470a821e543088a2081673e7c2f985f501ae11fc00e91270166013c9d4880727660f2406c84650cd6160412580cd023e4a5430f40b3a55e0f649e4409180ce007402d953b2a7e02cc0cd80f101ae031c04840b380b6019c05940919b42541c7cd4079a71a08443a94067803a016c01b85f50be60fcc202945d100a0524006800922220274033823705960b5c06c90d717220f2403c8f3308b501e64bb83d880cf00dc00e805b100a002404e91110bea17cc033953f27660f2427b952280cf00dc00e805b100a002404e945d029200344bb85f307e61014033952321ae03bc27b844707b2110c22d8cbb286a33aa033c05b003a20140049111006e17d42f98ae3013a0574a2e814919d200344bb825307e61014a9190d72f9e13e427b80f1088e0f642218067039e03bc22d927719b1019e28580670432176c30f86ed2c6203bc77194351965019e2d784470bfe085c14483672756187c2eb807900ce059a03cc0eb145601e40488a4513e6290c369934a8123189431587e914822edc4f84079911628ac315875f1481019e0778ee3279e2fc202dc0370be6000a01bc16f080a01d41fc8037102612741898253080a47c431187150a8100de202807507f2016c01b91f121ae1014125954b0c46176c085915e806f101403a801d07f200dc957824b255a435c05780670012188494f901f100d01ae1da806787b2435a02dc01d28ba20140a4800909420274279952280ab059c6f940378dfa007600e840500ea17cc1fc8055093e007c035803700f2092c9e495230eb602443c0878f00b6019c31e4055880a0074035803700f2015403a85f3105202ce0aa80cc80ab01ac95780db00aa02cc97a92e301a205f405f81370546293c0789421078502ce06d805502fa01ac00e85f3255e107c10080c901e203d422882c906a2035c07180b280ab01ac00e805502a903d618781eb2b1a0b1a06dc06b039e09fc5668272803b00dc00e91270409007601b80f501b6053c129811f255e00741b640db806e4abc1b6829101c606b406d835503fa525c5cc82ad056a0afc333822b062e092c24340f5806e033403c40db806e036c1aa85b528ba0a44147814901e74f3c19d40db806e449c10282a304961542064c5f304a609445cc92e32851016e957805a80f3014c1464037807201e4b8c806b067e516c06480370406034618786e503d5032613f80bf81ae1b941a8403780d601e419f80392e324abc05f82a3045601ac03c80390946516c1258151255e01ec078803701d6274205fc31f05922b3413440798072516c125806b02a24abc03c803d05920a8c115844715dd01e60358039019a047ca2d807904fe03d410140798072516c125806b02a24abc071807903ea0ba4151822b01e2274203cc06b01c600e4a2d824b02a2033408f92af2a46142c22380f113b227acb18834102060b1a035c039255e26bc035831f286a0aea035c039255e26bc9e2840501e6073c13a96a10a1610ca00ec447003901a64e789cb0c562732031c4a300f6054a02ec2a30399010600780398352069a007c041007200a4007805d02ea4f3c16489af063d01760208039005201744d7813902ea523c3cf931f2672035a02ec0390052580401c8029027200e4014948f26720c1498f8370808300e4014800f007a0104a2d9601061d0106a2d8039005226bc61786ff028e032201ed45b057900e601c945b040500e6014803902ea26bc13f40398052073c24285eb025a12bc379934905724c7c139402980524f144d78275286a0d82014d45b00f600dc014816703ea3fec174402980f600dca2d831500c61cfcb8c803d026650d41a8400f807208a408480570bd601040b3800f00521824322860d0dfe53ec145402999e2))) (q (ReplayFast.packedGroup 6 0x261416182fb036e0f2c23441238102025c0dd95230a6a1bf47d2803d0f6606f407f8d6d1ace1cc49e18d6881ff08c40914081812e555c0684047812e0e74023839f0102034e01f8245049236ca040c097073a011c1cf81bb07fa00fc04082bd1b661bf4a918431015e1c7c29a8fa5051239542ee8d3681030e749b7839d008e06f40408097073e0b2411f871f01ca1aec07895731491020607781bd008e025c0dd83fd00ee1bf4a9184310a6a3e941ec95e319d20a2472a95c5100e5d5438c84bd098212d406c80d32701011e04b81bb07fa00fc6e181ed182e306412280770862253414495e126de5d541ec95e3100e036406983c90fee18dc310403f825e04cc09e808100aa00fc1fe80772a460fe4285847d008e019c40195fb00c1011e07f953f027a020402a80972682011a040c03f01fe03bc1fe813d2a9a04cc03b92152a4610c40f483f90896130425b84b30c3a25fc2eb82c505a230641d68e54807f025c04080ff027a54fc01f80552a4614d404b803d1ac259146b3403f8bd203fc07783fd027a00f4099953f015e05ac5f48beb17ca0e4c6b08413007e0f946b3848502ee03d46ac82d90412447410b804482d705fc04b413d81fe1bf42d7803d075503fe95880fe820302bc38a82490f1a0ea40b597e881ff04bc08083fd01fe06b401e800b1abe1bf438a813d04921e341d497e9015e05aeaf085f7043a0bfc925413d825e5f3c080c12f01fe00f40808d5f027a00f46b48d6f00161bf46b6864b17ce2fac1fe9523086202bc0bb80f502de0b646b085ab0d76085c2c6884f17ad04f601e81011ad235bc00586fd1ada192c07f8d5f035a359c12480af0646557a080c22d027a05ac9228100827b025c0b580ff031a0b2416681ed06da09243ad86ed0a5604f48da95d304d21b1c030418d82d61bf402a817f827a4c620b5c12f02661bf41fe80ff2a46485429a8fa5086205ac0bf8dcd0f3e035c398864b27861fc442781b282ff05ac099812f2a4614d490a86fd1f4a00f4ada910d02fe35a41318d6682ff04cc05781ad0492557c12b92d302d704cc09792150dfa025c07f803d072638046e88e072b6a092435d822d221a039407889e0826703440408096825f06ec04b4123a32e025a07fd403007a002c32b94030dfa435c01e8d6d2bc606d488840cfabc610c205ac13900cd022e29d83f080eb01dc1fc405b8be6079a023c03d1ac22fa45f28d65007e359a022c1db02e20e44050403d807a011401d8616807b016c01e807507fe516c02380372a461bf4066824b255a0c7402a9719242a052c0a8800900660234a12809c808f516c01e805b008a37c46df93c5242a0c5405a8e051b32011c04b82a304560e7c184834680b7128c07f945b011600dc125831d01e2025c0a8805b1f520e94060c22b025d022e04584a301fe011401e93471bf2019c063817c811703bc25180ff28b600f4022808b019e1bf43e38dbf012e0d8c123813901820a8c05a40cf894603fc1ff808b2e3a01147018c151822377401b803f063a016c6fd408b894603fc9e4945b007a01141ec81631c06370401b8133012d0116045803d019e03fc02a8045016a26bc123809721aa01840049698808b033c07f945b0116015418e804502d6048c98f9347074905ae2f586ff0f0d048e6e186470c15033e18a8097286a018205fc12309810236201808d098a033a045c5ff011606ec05f408b807a48f400483ff007a022c114816b016a516c21884330a16025c648818d2a0203940bf418d992217b430680490dfe370c90a838c82d700f491e824728f100f600e836f02d600f411781a10ace3244b0981b91fde0e5a0bfc1bb079650d423b8db51b1611540638dba82fb4f3c030417987fa548c057816f80ee013c40384f709e60f240fc97b082d704240eb4169a56a002a0a9c07d0015053e64c800a828f487c005414182822d741768a0282830b941738a3482631a4c390411787120d3c0ed410b826e0504724405180ae03ac028405d9faa045c80d810b1bfa04b485b81f7026201743cf413182623a5c09a81172632406a098c10b1bfa16549e289af214e58047bf412d8262429c7ea81390b2a04b483e83cb022e406c39f90d71d2e08ec85d4131825a41f42ca83fb2e3904b67ea810b23fe37f208bc59528b63a5c8778fd48217010c12c40618376018465093c91ab1018608b80611b3232846ac8037063a0c4a030c10b022e364c0dd80611f524c7c6ca4117863e06ec90a83fb086614d46ca81170796363c0969525222104b60dd83fb086614d46ca831f242a045c1e58d8f08aa0b7c6ce826f29a6366c3988986822f36546ce831f1b2e0f64af186bb2752058c11b94d31b360b0c32587310da22f72085cca11ab1040e22a816881eb05e4ae340d1803a0a8204bc40b017e0ff4219850b017e019c6d480971b5e102c06887311b6248546d3847f256a11ac6ad40d18a16102c05f83fd012e36bc0338da9082e0aec0688dab2a7e368c22a84ef09d2057423e847f0916028404e8da7039e005408e8117072205340ed40d181a2102c05f83fd012e36bc0338da9082e0aec03b85af25e2368c02793a9100e036e0ae84ed09de11f422782d32f61034620590d7017f02fc6d680971b5e019c6d394ff1b5103263988647134502fe04b8daf00ce36b490f8d5b0bd636a49a48315039d) (q (ReplayFast.packedGroup 6 0x2ca02bce791e4e3a7201cc001223a47ec088803880830004090921f21de172a01cc001061605340b9849b023a011486584c309cd00aeac180008053201c0ae8ae8803b073c00e97190caa4fac9e2809907b5007600588392e32006690f85ca801f091c0aa93ca801701dc000400589821872000c0050082006414d80010016003c04080068033002c01c8041000a09d400380e301ba0f2c86f82d480170014020800b0536015c031800104ea00e40bd80a3052d002e0028041017209d2002c001003a010401c8005000e003c0788447012e002c00c91f0803b545c00380058072000495a800b003a4c7c0028029011e4a0c15c8525096100a60478039005250d401586f30d0a0dc40538152805703a405181f280530d6437982b8800b00a400580050b5e01040334029816a001601c8041000e03c400283ff005210b42238385012500a60208447000e03c40029219003300e40008539003a010415c835901ce1bcc7338a29039e26bc39340058002003c00580a9012d00060008029001600640029261007204e404780072a0e1cfc1274005807253ec0038e67060a54140a289af01ad000600c8029001600ac0008007003a00e4a2d8cf124c208e4002825c800300e4073926104e202eca2d800127aa08e2015c039023e051409c879d04fd00a695a80198052002c00c85d8805300e40208019053609841ff94fb000e541cb8e82d4803300a40208081000e0064015815f001500ae04080070b5e076401c802b1931006602080290102001c2d781f501a2002ca0182e9007232646a98249083e0b0400c40d1808200a4040815f000d0206040842303e9020601c808128b6002a040c1e503b24dac1b08c99048a1d6c082841e80530104014800b21de0202047c039023e050ca19800a8053007401c828f00520da2020c0db01a60344047803905220074020800a81b7034c00e800b01a200e41fd85f3166e007c188827e81a703441ac814f0072516c9e28203192209fa068c08f21de002c18a90ef001600e406886e52c8a0c6c39f921501a21b9418380a306e10346a1a8304817343bc00580b5a9f600e2054d0ef0015028e07296f2811f023c00580a30071025e9b581cf0d8e3262049d03d049d023e047803881174a6c27040879caa21541a94081a56a09d2033d2b5088e0424043829a80c7059c147404184e61764045867b0571003e01c800f0b5e0104033808100160074014806306d10206040804102b1020690f80390a6a003c2d7806721de0d644be92b100e20ae410183ef0c961aec122871f162a08c413f400f807201040338093001e0202049c09306d2007404040938a6a47c4040c5d9001501060b480670102007402080070946111c073835901e25a02040c067023e0074020835926c2001a033c067001602041478093012e0d540a480f30521025e00e8241024e0a42049c06700160204147801d04820a34a2d879d040a05d41aa4081800e019c005828d01ce516c9e28315040a0d5419d82a3015204ac05c4067a1de0a4201fc135136500f633397d2800f00fc01e80070dd501861e584ea800f487c0698007007a359c0308d6d02c648f4a928d6080c3018401e8d65000e1572030c12f000e00f4030921f1acd018606983fb0866142c2188097015e485401f803d01de487c5f5806104de058c0508d612e52542c20884551bee4f842ea934512b60a1c6ac973104a9018601e80d30862487c6b784330a16001c6b687310c8e01546b082df02050156398841700ee013c40393a92e3a036a003c0d3243e019c0dd971900ce06ec04080550e0a001a02ac067007a2fac5f380931ade05dc05791290102015405a8d6d01ea0b6403080d104ae584c6ae9755239a4c8c6af81572d3d034601e911127520a1c0188d61043249046b440938126020603381bb01a203fcb8c808081ff00f40a340d181a2034e01e800b007e3262068c067037600f413780a102e6018406892331add03468dd83eb23650206033826f014205cc030803d0102487c6b24081a35e019a003d719007a015400387b900aa001c040809380ce523c02a408180aa001c01e80810a72487c6b74081800e17b407a8177015e00f42198435232603bc1ec921f041235b46b784132252490c1588289050e3564a7b911c800f02bc01f80930102381429c8006812705dc07a80af007e303460782d9007a35ac0a18209216a020c6e782292ab1020601f8e031bb616ac4ce8dfe808f17dc03a403f8102025c01f8093008e36e401e93411ab9024e04b80470126011c068809703760ff437e9523086201543d980ef2bc60f6404e95c502ca05f2068c09703760ff406886fd08621ecc0bc83d881a3025c049c2cd26820342023c09703764854023808184520914069803f007a47646ae4047812e00fc0238b3701020af40f6836d0e8203c407281bd2a9e08fa040cb37012e06ec01f803d2a4614d47d280811aba370c1c58dbb0e62039407881350dca26e40a680608103025c0dd95b5166e0ff421880af253e1d048e680ef2e52578cae288072fce48a2023c097037600fc023879f059236cc37e95231ba214d47d287b301ae06f40498dcc808f00f402380ff1add011e023809703760ff401f803d01021bf4a9184310a6a3e94af081231aba5dbc1c58dbb02761cc458b8b0114ce192c1d6941b097e) (ReplayFast.packedGroup 6 0x11c0b6802700561d4400d80af0086150421a83d92b8a0b648e6872702b634e402d8541065244943ae40458002578c21a403d8002011c0b6804301e2011402883fb0862017c1fd801f0036015c01e86c880bf578c000405780020c541fd801f0036009c888806704ee09e412a830306d64172028c001008603c4015854123e210d4af183d900a24442022c001008603c4023816d005602bcaaf809b008a15048f8843507b2014603e80b111460f245c886690d920ce2022c0010016010c05780f1004e00ac3a8801b000e0fec00f8315086607e4033803d0d9201140a683a710d217f433e84650792170c000804301e2001c028805711de304c8ff9782808b0004005801f007a1b242be8045017e0ad40ef82f70b66017c1a6805113be42fa02fc9850456392a023c00102da00ac05780432526011a02dc0010086001c3cf810b00a2018a023c001005e15045d684350b4e01ac1ec402f80020fec00f972903f2570a00dc001004e02bc02186fd07fa548c86b801b0056016c0b6804700be00bc2a0801f2b6a332c7ad85f503f2062cb94806babc60f22023c00107fa127c023405f8016000402d816d0056009c00d90d72a46142c1fe86fd015e010c02f844b0a82007c18a849503f201fc077808300d60914baa81bd05125ca4af196b307921eac22788251882047c04980871c920c9c72340878002010c0038087064e014423b4087a16a3e9a035c00b000201ac37e8027003600ac02d805f07fa112c05795230a82007c0fc807f0106010c078831502da001c04b8fb71f623e6c7d78fb51f16021c151864b0e620bc459d40978002013c000802b004e006c37e83c9114601f2043cfb1010e3e2a035c001004e006c021806a810f039c4764083810633ba03fc0010086016c1fe95230056017c2a08027003602bc37e801f03f2125418a816d02ba435c28580072e52578cae283c91b7a228c412811f00fa0914baa8289073a03ac0cb407d8002002c02186ad04cd017e000805b0056009c00d90d72a46142c1fe86fd015e010c90a83d92bc657149d48257010e01d423e810f061a03341e4929f231a188430e807f045209dc376878b012e017c254807d02760cd4744407d8002010c0038fe7037e411202fc05f00f9025e25495a4810f000486b8043004e006c1ec95c52bc648541fe804500b605b401595230a161bf4057800707e617d40fc83c91b7a228c2329129104a19ac08f80870b02056c01b824b01e20ad4144861f0c4e1bb404c84b11f8e039c04b40998002010c078800701d6025c0608984812f1e2404b85b10b7a290204bc9dd13de0ccc50240878002016c0159523048a059203ec093010e01f474440939c8642d47d14087a6824ce4748405b8002009c00d805b0139020e1c08cdd19d62f64670405b80020ff4067402f80021bf4021810117de5fa438a83a903625d52013c00104d605c4050401b8056435ca91801b004e02642ed97e90a824e8c66540278002021c04e816d0086006c16280f70d621acc888802b2a7e0b7c3d983fd0dfa001c013802f2f1256f407586fa805f1abc041801f274606dc13b861326e1009e0008087013a05b4021801b058a03dc357911104ae00aca9f82df0f661bf4003802714e600bc02d822b036e092c04b405b806e30d2017ccfb2a0e33ca013c001010e02740b6804300360b1407b86b100561bf40038315242a30b46288c6518d24e8c07587311455006e000953f0f66021c04e80ef02da0ff4057804305b2082404980a30016007c2fa85f700b600bc0d580270162006c8a69650814700040498087013a05b4057953f0f6603bc16c8209042e444412b802b2a461bf402180070a8244a4a8e8229012e020e0c48082812f025c05183831d29028ea8392611cba04fc71d40938002021c04e816d015e03bc16c8209042e00aca9193330496070c2a04087810e03bc04940878002002495690d72a460ff416286650cde028c02280a7010e09e413e83ad01424dc490a861314e6331403a810f1221021e000952321ae028c1fe86af002a00aca9f8043000e02a42a08c41010e33bc8ff8d2681530024956921514e633140ad8910814f000400a80a70bb6187c2398c410e4a026c3c78284814f000400a828905060eb404d878f2b960472051c001002a00ac12480990bb65fa42a08283092a026cbee4099849256d4a1d8540812700041fe804b015e0b641048217008a024c00492ad002a00ac3d995230dfa150489482872a3a095c04d8229023a04541f9847d093a127c08f914d0c3a1bb42578083012f394473087b71d19024e000800b07fa085c0228015005654fc16f9523015e007c24a937500b6047425f809b0e060a1c3519692802f0004057826f247a024c1438009002e10d49f08c7281274894000408fa43e3f72040c0010086001c07380d480ef066421c89f480cf0004057914b0bfa19c433f922880cb00ac03240638002010c989403986b64aea015c001007200ac04a8173237d00ae00080390056012c00a849b02e64654a1880f5018e018c104932680c700040b980a104de126c0158015023a012c02795e32ea60e54b4e80010056012c0278173014209bc03184670cfa578c86b866b0af60054185849b023a03d418b834f06b65adc063874d0d921fd472a8e9d243e42fa031c001093605ccab385090a72)))) (q (q (ReplayFast.packedGroup 6 0x5602d80008007000400a8003002e00348b8854301de014c13787cf00d6071402e86430c8216741f5807d057e0e9c17787270186076c415407d801a03bc16c83a302b6246a02ec00b002e014c006838f080e0d4a00ac0010016000c006801701de01a402e826f0f9e48f43e3809f00d615240e280150012091c1b296b3018601f444e8353010a046a03ed1710a8619041f58089022e20aa02ec001002e025202bc0ab0841013600080ef057e09ac0e4404780021b8407792250e8a1674031403f834a178201ac001002e03f400684210ec601f2009c00100860c0400b805f01de01ac07b40038002005c00691710a8616bc0778043000618a4029826f0f9e01ac00992cb006a00fc9d88020807f000400680170006014c1378013006a010c2a1917101de1f3c03592cb007e18a400380eb01c2197432d82210a5e172c3798b1f16be0ebc0ee81e115b2174c5df40219466279c50189ed004228da01ac1310db200d2010c37b066e1dcc010403f800e0b6c07680f714060b744f640138002005c077800304de1f3c0358053001a45c42a185af0086001c009852f01d6011c01f82db01ee0502023c0010086096a009c85f018a004c9cd86d908ca5064390869d172900fe0008017000609bc0298629001a45c42a18043000e16e4297805d0bc218bc23f80eb0fce1ebc01f87010df212a201fc001008628d45ae8b1d11b20dec56b81dd04c900d62fd8640804318bc3f387ef0f5e455413282b70fa10036000801701de0034001826f0f9e01ac015853f008648f40b191bf013e01349a6817100ae018a006c001002e1254010803f006a011c0208403029640fc0f7800d02e2046c6208ba4808f00d400b803f278a010201ac03f00561c4c01a82490752053419683770d961e8417e87e0806b005c01d80c300fe00040218017018600d400380eb0042142c09b819502ba011a01ac001002e010c003803b23fe00d203ec001033e0162023c807000100fe00080171176010c00380ad007e011c8ff8440808f00040218017004222ec056800701d6142cb34403f8002005c45d90ef015900be0008043000e03ac09080f1007d00b600081870bcd0086000806f0056005c0218021029a03c4061802d005e201c08680470002010c078807d00ff2d1c32a407d800203bc01780af2b8a44a40008043000e03ac47d88f511e61464192818712061c4c2f3402f8002010c00380fd01f603ac28c88fa805b000400b80ef00a609bc04f80470f9e02848948171005d0086000802b002e03bc021802102da05c4016826f247a058c04f82df0f9e013490780578412236417f846c805b000424a9533004205b4037801701de010c003807d2b8a02bc8948057005a03ac47488fb031e23d203ec001002e00ac021800701fa03ec07585190555008600084950056005c403872b02320054010923d011603ea037d3c503090136000804d2e4101ae00082c3059e05b467c4067800205b4afa40638002483c67c40618c1e3ce430d405f8002089405588870c99016e11280ab0c99016605b8000807b173c7d9402f850e0a14baa8254804f18e419e834306622c8200bc001008603c40008043000e039c00b401ba0e23ecc7d49078802f005c90a806e802f03bc000802b005e09bc01e87cf02c6011c00d8027015e0b646fb82090ffa0164031854104aa10cc1f5801680b300041378047015e1f3c01382d90ffa37dc050801b07f60c54218843304aa542c2e6895a807b00040b1923d00865ca401e40458dee1bcc6e7402f8002011401740578002011602180f0805f00bc013802b0ea2011c00d804505b6015c02d83fb062a10c4219971d08d2017c030806700b2487c72040598002010c00380eb243e313c74a8c4b0c8e291c51787330e5e114c22c805914864b2c2e885d713e628fc51d86912669016600586b7111601645124067a43e39c2030c00100be010c00380c92a0e487c73b405f8002010c003805f00ce0184a578fb280cf03ac8ff913f20fd017e7e891ff20f1016e0008057003600ac0138751005e010c003806300b6017c2a094271fd20b7c0338fd121464d0474940678e622ebc51c80eb1f65017e02d802b00c6015c00d90b91d3e1444857405b8056018c02b80450036009c3a8802f00be000402180070a820184075853100b628e43af8767146a0bec5014061811e391a02fc0010056191c2a08fe91316240416f846f1305016e07585310a8228ca02bc001005600bc096801b0086001c02d805f00c20f2c02b80638a8247c2030c02b0a8210d202fc0012162430c23f850d2a0e105c030908080b7000400d8043000e0fec18a971d00ae3f7c8ff908080af014490f8e7880a300040219507000d0116000802b004e00bc0778047015e010c00382d92b8a011409695071a4d01160008047015e006c01580270ea203bc16c80450d6a5dfc1c08cdd19d6191c2824045808a011e000804b02da0272022c001004e03bc057914b05b20004357802700561d4400d8043000e03ac2988045008e352c6a48647243e28cc62883150a81011e00095c50e62541c6914045948e28ac5258a390ed62bc4526402f81de00ba01ec541008900be000802f013a0114015803d07f6150201ec001005e201c0219708805f00040b6803d00020fec00f802b003602bc021821f005d00f6000803d28b6) (q (ReplayFast.packedGroup 6 0x68400196132c6e095c0f88011a2220a1c050804b28150036008800d0002000c00a8019003a058c9d48257003e00849e280c3002e008c56681ce8047030c001819d01ca17ac1114021800200740b18094803f00040b18020803b000400c801500be03bc001801d00b2149c2e591bf247a027c009804b05b25784123958d0185007600c8015003e1f4c93a801c803f000400c801500be03bc0018043000e09bc8df923d013e004c02582d92bc20e6c12386430186161c00f841128a9007e1af958d09f90066000801500be03bc00185e7003203ec8df923d0c5a027c009804b08120b64af082471922030a00cc00102c6008400093a904ae584c20440158002005400f80190185007e0008015003e00869f58094803f000400a8003002e32441ed83c10a3a02ac09280290889007600080030345005e00080030086001c29385cb237a183a00ac001015e017c07780f502ee0b64001826f0c5a005406180170a4e2b4c3074017800202bc02f80ef01ea05dc16c826f0c5a00540618003030648f400b87c70452007437a8009003e48ec1ce834906120d2c28e401f823e40ec374401d87ea2b4c28740178002017c077862d0306010c00380170bc20fd45d184d6802f00040b1804307ae02bc02f80ef01ea05dc16c826f0c5a005406181830006001c00b80a5004a055439392ff00c1005e000816300860f5c02f80ef04de02bc0c191bf000622a400e85f90b52542c00f40158002010c3fe82472abd004e1619328802300ec006c655038e000e0008017002600840018053002a201c00080170042004c001800d0c9e05cc0364003802e004c010800307620034327801101861a242b080488043005c00884f4803f03c4072944e8027007c121801700d200440618003001a008418a872700250086000801f0486005c03480110186000c0218061000d007e00b806900220034039801f0b9617842e080452e65007e00b80690022003403987270186000c01180210ac2007c8018233161d00860008017001a000c00880c300d201cc393801301de12ec26b85bb04665bf431686b8803f008c1198b128027008c07c9501133100460008011002648f40a482472909004e0008013002e195400f8441008647fc003401f8002058c008c001002e004400cd3c501290046000801102e6005c009800d0242151499b80ca8023000440380010026000c00b8043003e005403493c500220f5c67f8001003e005c07e800d01f6147c2a18b7c802b044c0004013802643bc00b80530031004e03d8003001a005c009814d0056008400a802d0022151428b81cb005e197a010c017002600ac0068398802701ec00b80ca802349b4361864b0c35000e00080130022005c07e8003001a010c003802b0a8a03ec03791ff0069007e000800d002e015c29e40158002003400b852f007e14f2008c001009e005c0098003001a00ac2a2806f002250741e485cd0b32167c2e8804d003e0054020933700da187c061864f0452476200ac00b00de005c00a80ef0996131c34e8847008206bc21e401f800200ac00680170a8a010ca154011800200ac451800d002e15140098015000603bc008826b008e016c01c8465041219ac33c801f06f20e8401096bd0511007e0008003001a005c015854500de010c003814d099a03c40618723003e01b430a852f0c9e08c4a1f4039800212540b6806700721caa023c00111461254949816d00ce1cac0a684c903b50046000802b1146005c0098015000603bc035910908ca4a4c0b8867d041200442cf83bd03920174023805a80bb0004001800d002e00ac2a2806f00864cdc2c28106808f19e4335800d0e460084a1e40118016000400b8013002a03bc035910902e20824001800d005615140378495008e016c008804080b7003400b802b0a8a01bc56d84010081011e3358003001a005c015854500de004c00a80ef0bbe1b3417d8281008e56840204047801619f40c980218cf219ac3918875173d004e000800d04de004c027859b2212595c885864280270004005801701de09bc3e7806b0006014c24a800d0086001c01580130042190c320859d07d6011c031805d241e11a42a2805b01e20e9c3d18b9480c70004023826f001a000c24a802b0026008400b8043000e5af402dc545018a016a023c00104de003400184950056004c01086410bf60fac32187cf002e014c07786930ba6472439180b1029a2e7c9aa88750501008644e855900b9004e000802b002e03bc13787cf00d6000c45d8629092a16bc0068063008e004c03e83eb0c82489444e85d100ba064417a82fb015a03942a28a0100421df450a407d800209bc0318047002600ac001800d002e01f456d8cab057e5b1c96581db00fd018e0008017001a010c003805b8a5e47fc2104047800200ac13787cf00060034077805b008e007c2fd946d0c8616740418389062e0e9c0314083800209bc006802b00b6000c023801f0bf651b4321859d092a005c07787cf00d601740b8920f2d660e9c17c807f8186000445d8017008602b407283d50eee27a2023c0010056016c13787cf0006125400683eb0c822274a36805d008e524417c807d06ba13245ca407d802e00342a2405b802e00342a2805a80bb573c000405b90be1dc402d87750eda2d8a02dc77116ca1dec5ed40038056000400b80030129) (ReplayFast.packedGroup 5 0x435ca9180af0006010c00c83d9000a000200cc00d07fa000cb8e80230002010c0039507003100160278807275200141e480d9046d008e7138e710dca38ea010c0010006010c0038f7b202e46f47e8401780160004a2d83ff0006548c01b80cd255a092c00e831d001205540198151013a4854a12808c800b002c1fe929f03f2001400f4015802a008c01040158046005400b80031d0e38b49e78e40802300442ea950a804700540069719002e0066001975d1c5900460008003002100560008017001a02bc00184db002a013c0b18807046e004c06c941d21920f2c2c3929f0b4e19a4367801907f64854219850b00463a6c2268ea28047000400683cb2752095c021841700aa3a7432296a68033000400184db001a00544038013009e08dc06c941d079602bc0b190c90b4e19a436780ef27525714448801f175a10ac5ca4015802e01440068019005238ec0b08027242a39e41fd84310a32122c01284db002a39340158023082e4f1a015c00104de2b844ad4029802e000c7139645039d0096000800d09b6005c0018043000e009413794d3242a02f4a8380279c764f3c73740258002000c40e91108033136c00c8001015e000c137923d0142012c5a440238002010c06f80068033000400b800d0006010c00397292a0e0062010c01700c900667138e6f1cee17ac20b9242802f003400b800128b60ffc2ff80af0006010c9e491f1003a006461793c5048e003c0049111247a027411b801f0026036486480210046261407c8128804700049e491f100060074a2d8019185e4f14123800f001208dc04e80d907fe444491e801f21920084009804301e2001c2d785410eaa0ea40f185db0046039c01381810049008e00082b31196199c0114027947a27843018a42804b27444f7860313e50086000804315ba0f642ee8288803b5c6404040198016000400183ff063a00cc02193c923e203c4a2d85ff000e006400e800f02aa0024a739111247a027413b827900260ab41ec80210a8203ac00f80250bae1e2c01380771411009600085df15be226c011c0790f29007e0008b910aaa19dc03a401d8016000400c85ff063a010c8f880f128b60ffc0039215003a1bd4010801f098a02fc69793ca803f0004005839f01d6007c5048fa506a61d14a3640218002010c0038f8b2a0e3e4200fc001063a03ac1cf8a4d148a28243af8549075a0bec524401d9f323ff4b22901a8033002c00085ff00060ffc18e803323e24f24a2d80af009e1cfc0b18807275208dc4c280f92a02004c06c90c9055a2e440fc80750cee12d490a96e71669005e00680812e320052007c003001e435200ac001045e))) (q (ReplayFast.packedGroup 3 0x27411b80d92792007c1e4803d0036541ca1a8f7a80170034002801d002e516c00a8003278a373c010800b1f0a1b947ee400b80020054002800d28b6005c00e93c51b9e008402180f1000e039c90a83ff0006002c7c38fdf237a4092005c00b000200cc6e7844b284e1cc451c89ff017e48dc526839f0656282c4fb85492201001600a800d000a006490a8ea100465384012853500e25204722402580020054002800d003248547508e9f00463a6432580431d260244398832080470004006801907f6001400a80432e325c740484019800a000400a8043000e000c7188e671d15001600680052f3e0192002c001001a) (q (ReplayFast.packedGroup 2 0x60038001001a001491e800904de02840b18043279247c4007801d242a0044b9440078002001c002826f014248f401886fd02c61f3c00a80af18b639d499e92231d25001e000800d000a48f4004826f0142000c0099719001e0192002c00100160034002801d002e0ffc00a80030086001c00780092222) (ReplayFast.packedGroup 0 0x80031941)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39077 : (runProg 6 (evenMask 217) (s39077,get4 s39077 0) p39077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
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
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h72 h74 h80 h85 h88 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u177 := (R Z3773 u202 202)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u149 := (R Z3517 u193 193)
  have u158 := (R Z3601 u198 198)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u169 := (R Z3697 u193 193)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s39077 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3862,Z7541,(R u1 Z9 1)⟩,⟨(R u88 Z1016 88),(R Z5002 u36 36),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u101 Z1939 101),Z6000,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2764,Z6879,Z2764,Z2764⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),Z4304,Z7795,(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134)⟩,⟨(R (R u88 Z1249 88) u120 120),(R Z5155 u36 36),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R u37 Z2281 37),Z6135,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2944 121),Z7013,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z639 u5 5) u141 141),(R (R (R Z4747 u8 8) u72 72) u120 120),(R (R Z639 u5 5) u141 141),(R (R Z639 u5 5) u141 141)⟩,⟨(R u91 Z1430 91),Z5463,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2429 u103 103),Z6390,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3180,Z7148,Z3180,Z3180⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4878 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1565 27),(R Z5773 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2591 u98 98),Z6744,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3293,Z7392,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3996 u8 8) u72 72),Z7563,(R u65 Z31 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u149 149),(R Z5023 u42 42),(R (R u21 (R Z1063 u5 5) 21) u149 149),(R (R u21 (R Z1063 u5 5) 21) u149 149)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),Z6032,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R Z2802 u120 120),(R Z6917 u80 80),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4540 u120 120),Z7833,(R (R Z350 u72 72) u103 103)⟩,⟨(R u10 Z1321 10),Z5190,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2325,Z6166,Z2325,Z2325⟩,⟨(R u121 Z2980 121),Z7035,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u10 Z672 10),(R (R Z4777 u8 8) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1502,Z5587,Z1502,Z1502⟩,⟨(R u44 Z2446 44),Z6590,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3205,Z7171,Z3205,Z3205⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1628 u24 24),(R (R Z5803 u42 42) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2632,(R Z6782 u80 80),Z2632,Z2632⟩,⟨Z3463,(R Z7439 u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4036 u8 8) u72 72) u120 120),Z7711,(R u1 Z104 1)⟩,⟨(R u88 Z1132 88),Z5048,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u121 Z2106 121),Z6070,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z6941 u80 80),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),Z4638,Z7851,(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1380 91),(R Z5318 u42 42),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2369,(R Z6296 u80 80),Z2369,Z2369⟩,⟨Z3074,(R Z7074 u80 80),Z3074,Z3074⟩⟩,⟨⟨(R u10 Z688 10),(R (R Z4812 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1518,(R Z5667 u36 36),Z1518,Z1518⟩,⟨(R (R Z2484 u80 80) u108 108),Z6624,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3247,Z7316,Z3247,Z3247⟩⟩,⟨⟨Z918,(R Z4933 u120 120),Z918,Z918⟩,⟨Z1811,(R Z5847 u120 120),Z1811,Z1811⟩,⟨Z2662,Z6804,Z2662,Z2662⟩,⟨Z3575,(R Z7466 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),(R Z4150 u36 36),Z7770,(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨(R u21 Z1164 21),Z5090,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2214,Z6094,Z2214,Z2214⟩,⟨(R u57 Z2923 57),Z6986,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4720 u120 120),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1398 27),(R Z5408 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2389,(R Z6336 u80 80),Z2389,Z2389⟩,⟨(R u121 Z3142 121),Z7119,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z728,(R (R (R Z4855 u8 8) u72 72) u120 120),Z728,Z728⟩,⟨Z1539,Z5737,Z1539,Z1539⟩,⟨(R u34 Z2553 34),Z6722,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3270,Z7367,Z3270,Z3270⟩⟩,⟨⟨(R u27 Z954 27),Z4963,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1880 37),Z5872,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2696 u120 120),Z6857,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3780,(R Z7488 u80 80),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,Z7545,(R u65 Z19 65)⟩,⟨(R u88 Z1022 88),Z5010,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u37 Z1959 37),Z6014,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2776 u38 38) u182 182),Z6885,(R (R Z2776 u38 38) u182 182),(R (R Z2776 u38 38) u182 182)⟩⟩,⟨⟨(R Z295 u72 72),Z4348,Z7806,(R Z295 u72 72)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),(R Z5163 u42 42),(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨(R u37 Z2290 37),Z6146,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2948 57),Z7023,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u141 141),(R (R Z4753 u8 8) u72 72),(R (R Z644 u5 5) u141 141),(R (R Z644 u5 5) u141 141)⟩,⟨(R u21 Z1455 21),(R Z5474 u42 42),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2434 u103 103),Z6510,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3192,Z7159,Z3192,Z3192⟩⟩,⟨⟨Z783,(R (R Z4883 u8 8) u72 72),Z783,Z783⟩,⟨(R u91 Z1580 91),(R (R Z5779 u36 36) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2595,(R Z6764 u80 80),Z2595,Z2595⟩,⟨Z3300,(R Z7400 u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4004 u8 8) u72 72),Z7697,(R u65 Z62 65)⟩,⟨Z1095,(R Z5027 u42 42),Z1095,Z1095⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R Z6042 u80 80),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168)⟩,⟨Z2806,Z6924,Z2806,Z2806⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4548,Z7837,(R u10 (R u1 Z411 1) 10)⟩,⟨Z1344,Z5221,Z1344,Z1344⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),(R Z6236 u80 80),(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7057,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u10 Z676 10),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1506,Z5602,Z1506,Z1506⟩,⟨Z2450,Z6605,Z2450,Z2450⟩,⟨Z3209,(R Z7298 u80 80),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4903 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u88 Z1647 88),(R (R Z5812 u42 42) u120 120),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2644,(R Z6788 u80 80),Z2644,Z2644⟩,⟨Z3512,(R Z7443 u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4050,Z7721,(R u65 Z118 65)⟩,⟨(R u88 Z1136 88),Z5054,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6080,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨Z2862,(R Z6945 u80 80),Z2862,Z2862⟩⟩,⟨⟨(R u27 Z528 27),Z4668,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1384 91),(R Z5376 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2373,(R Z6314 u80 80),Z2373,Z2373⟩,⟨(R Z3099 u108 108),(R Z7079 u80 80),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z705,(R (R (R Z4828 u8 8) u36 36) u72 72),Z705,Z705⟩,⟨(R Z1524 u158 158),Z5696,(R Z1524 u158 158),(R Z1524 u158 158)⟩,⟨(R u57 Z2490 57),Z6680,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3257,Z7344,Z3257,Z3257⟩⟩,⟨⟨Z924,Z4946,Z924,Z924⟩,⟨(R Z1817 u103 103),Z5851,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2672 u36 36) u180 180),Z6833,(R (R Z2672 u36 36) u180 180),(R (R Z2672 u36 36) u180 180)⟩,⟨Z3593,(R Z7476 u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4180,Z7774,(R Z188 u72 72)⟩,⟨(R u88 Z1181 88),Z5115,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z2221 u108 108),Z6100,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2932 121),Z6990,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z582,(R (R Z4733 u8 8) u72 72),Z582,Z582⟩,⟨(R u27 Z1402 27),Z5431,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2403 u175 175),(R Z6342 u80 80),(R Z2403 u175 175),(R Z2403 u175 175)⟩,⟨(R u121 Z3150 121),Z7124,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z739,(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72),Z739,Z739⟩,⟨Z1543,Z5750,Z1543,Z1543⟩,⟨(R u34 Z2561 34),Z6727,(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨Z3274,Z7373,Z3274,Z3274⟩⟩,⟨⟨(R u91 Z979 91),(R Z4981 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1891 101),Z5955,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2700,Z6861,Z2700,Z2700⟩,⟨Z3828,Z7517,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,Z7555,(R u65 Z23 65)⟩,⟨Z1029,(R Z5014 u36 36),Z1029,Z1029⟩,⟨(R u37 Z1969 37),Z6021,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2784,Z6892,Z2784,Z2784⟩⟩,⟨⟨Z300,Z4404,Z7810,Z300⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5177,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2307 101),Z6150,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2955 57),Z7027,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z650,(R (R (R Z4759 u8 8) u42 42) u72 72),Z650,Z650⟩,⟨Z1477,Z5493,Z1477,Z1477⟩,⟨Z2438,Z6529,Z2438,Z2438⟩,⟨Z3196,Z7163,Z3196,Z3196⟩⟩,⟨⟨Z796,(R (R Z4888 u8 8) u72 72),Z796,Z796⟩,⟨(R u91 Z1590 91),(R Z5789 u42 42),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2606,Z6771,Z2606,Z2606⟩,⟨Z3309,(R Z7406 u80 80),Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4012 u8 8) u36 36) u72 72),Z7702,Z88⟩,⟨(R u21 Z1103 21),Z5036,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),Z6048,(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,⟨(R Z2827 u183 183),Z6929,(R Z2827 u183 183),(R Z2827 u183 183)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4576 u36 36) u120 120),Z7841,(R u65 Z450 65)⟩,⟨(R Z1356 u74 74),Z5261,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),Z6270,(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7063,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z680,(R (R Z4800 u8 8) u72 72),Z680,Z680⟩,⟨Z1510,(R Z5612 u36 36),Z1510,Z1510⟩,⟨(R u44 Z2454 44),Z6612,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3219,(R Z7303 u80 80),Z3219,Z3219⟩⟩,⟨⟨Z896,(R Z4912 u42 42),Z896,Z896⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5824 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2648,(R Z6792 u80 80),Z2648,Z2648⟩,⟨Z3538,(R Z7457 u80 80),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4082 u36 36),Z7725,(R u65 Z129 65)⟩,⟨Z1140,(R Z5064 u42 42),Z1140,Z1140⟩,⟨(R u44 Z2171 44),Z6084,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z2870,Z6953,Z2870,Z2870⟩⟩,⟨⟨(R u91 Z548 91),Z4684,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1389 91),(R Z5383 u42 42),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2377,(R Z6318 u80 80),Z2377,Z2377⟩,⟨(R Z3103 u108 108),Z7086,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R Z4838 u8 8) u72 72),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1530,(R (R Z5713 u36 36) u120 120),Z1530,Z1530⟩,⟨(R u121 Z2519 121),Z6700,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3262,Z7349,Z3262,Z3262⟩⟩,⟨⟨Z930,Z4953,Z930,Z930⟩,⟨Z1863,(R Z5857 u120 120),Z1863,Z1863⟩,⟨Z2681,Z6837,Z2681,Z2681⟩,⟨Z3619,(R Z7480 u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4210,Z7784,(R Z192 u72 72)⟩,⟨Z1193,Z5125,Z1193,Z1193⟩,⟨(R u44 Z2233 44),(R Z6110 u80 80),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2936 121),Z7004,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R (R Z4738 u8 8) u72 72),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1422 91),Z5441,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2411,Z6366,Z2411,Z2411⟩,⟨Z3167,Z7137,Z3167,Z3167⟩⟩,⟨⟨Z764,(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),Z764,Z764⟩,⟨Z1549,(R (R (R Z5757 u36 36) u42 42) u120 120),Z1549,Z1549⟩,⟨Z2574,Z6732,Z2574,Z2574⟩,⟨Z3278,Z7383,Z3278,Z3278⟩⟩,⟨⟨Z989,Z4986,Z989,Z989⟩,⟨(R u101 Z1899 101),Z5968,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6871,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3833,Z7531,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3982 u8 8) u72 72),Z7559,(R u65 Z27 65)⟩,⟨(R u88 Z1033 88),(R Z5019 u36 36),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u37 Z1973 37),Z6028,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2797,Z6897,Z2797,Z2797⟩⟩,⟨⟨(R (R Z326 u5 5) u135 135),Z4502,Z7814,(R (R Z326 u5 5) u135 135)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5184,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2316 101),Z6160,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2976 121),Z7031,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z668,(R (R Z4766 u8 8) u72 72),Z668,Z668⟩,⟨(R Z1498 u85 85),(R Z5544 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2442 44),Z6578,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3201,Z7167,Z3201,Z3201⟩⟩,⟨⟨(R (R Z801 u8 8) u144 144),(R (R Z4892 u8 8) u72 72),(R (R Z801 u8 8) u144 144),(R (R Z801 u8 8) u144 144)⟩,⟨(R u91 Z1597 91),(R Z5797 u42 42),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2623,Z6776,Z2623,Z2623⟩,⟨(R Z3315 u120 120),(R Z7410 u80 80),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4024 u8 8) u72 72),Z7707,(R u1 Z92 1)⟩,⟨Z1113,Z5041,Z1113,Z1113⟩,⟨(R u121 Z2093 121),Z6066,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2847,(R Z6935 u80 80),Z2847,Z2847⟩⟩,⟨⟨(R (R u10 (R Z480 u2 2) 10) u138 138),(R Z4600 u42 42),Z7846,(R (R u10 (R Z480 u2 2) 10) u138 138)⟩,⟨(R u27 Z1371 27),(R Z5299 u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2361,Z6286,Z2361,Z2361⟩,⟨(R u44 Z3066 44),Z7067,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u10 Z684 10),(R (R (R Z4804 u8 8) u42 42) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1514,(R Z5648 u120 120),Z1514,Z1514⟩,⟨Z2469,Z6618,Z2469,Z2469⟩,⟨Z3239,Z7309,Z3239,Z3239⟩⟩,⟨⟨(R (R Z906 u2 2) u146 146),Z4920,(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),(R Z5832 u120 120),(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,⟨Z2654,Z6800,Z2654,Z2654⟩,⟨Z3568,(R Z7462 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z149,Z4122,Z7729,Z149⟩,⟨(R u21 Z1160 21),Z5083,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u44 Z2179 44),Z6088,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R Z2881 u24 24),Z6957,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4710 u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1393 91),Z5401,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2381,(R Z6328 u80 80),Z2381,Z2381⟩,⟨(R u121 Z3132 121),Z7091,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z722 u74 74),(R (R (R Z4845 u8 8) u72 72) u120 120),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1535,(R Z5724 u42 42),Z1535,Z1535⟩,⟨Z2537,Z6715,Z2537,Z2537⟩,⟨Z3266,Z7362,Z3266,Z3266⟩⟩,⟨⟨Z934,(R Z4957 u42 42),Z934,Z934⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5865 u120 120),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2688,Z6851,Z2688,Z2688⟩,⟨Z3739,(R Z7484 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4264,Z7788,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u88 Z1229 88),Z5136,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),Z6126,(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2940 121),Z7008,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z4742 u8 8) u42 42) u72 72),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1426 91),(R Z5445 u42 42),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2418,Z6382,Z2418,Z2418⟩,⟨Z3175,Z7143,Z3175,Z3175⟩⟩,⟨⟨Z770,(R (R (R Z4869 u8 8) u42 42) u72 72),Z770,Z770⟩,⟨(R u27 Z1554 27),(R Z5768 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2585,Z6739,Z2585,Z2585⟩,⟨Z3282,Z7388,Z3282,Z3282⟩⟩,⟨⟨(R Z1011 u24 24),(R Z4992 u36 36),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R u101 Z1904 101) u103 103),Z5986,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u101 Z2738 101),Z6875,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3858,Z7536,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3864,Z7542,(R u1 Z10 1)⟩,⟨Z1018,Z5005,Z1018,Z1018⟩,⟨(R u101 Z1940 101),Z6006,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2766,Z6881,Z2766,Z2766⟩⟩,⟨⟨(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134),Z4312,Z7803,(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134)⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),(R Z5158 u42 42),(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨(R u37 Z2284 37),Z6136,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2945 121),Z7014,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u141 141),(R (R Z4749 u8 8) u72 72),(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨Z1446,(R (R Z5464 u36 36) u42 42),Z1446,Z1446⟩,⟨(R Z2430 u103 103),Z6498,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3181,Z7149,Z3181,Z3181⟩⟩,⟨⟨(R Z775 u80 80),(R (R (R Z4879 u8 8) u72 72) u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1570 27),(R Z5774 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2592 u98 98),Z6745,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3294,Z7394,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3998 u8 8) u72 72),Z7564,(R u65 Z32 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u149 149),(R Z5024 u42 42),(R (R u21 (R Z1065 u5 5) 21) u149 149),(R (R u21 (R Z1065 u5 5) 21) u149 149)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),Z6038,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R Z2803 u120 120),Z6918,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4542,Z7834,(R Z352 u103 103)⟩,⟨(R u10 Z1324 10),Z5191,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2329,(R Z6233 u80 80),Z2329,Z2329⟩,⟨(R u121 Z2981 121),Z7036,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z673,(R (R Z4778 u8 8) u72 72),Z673,Z673⟩,⟨Z1503,(R Z5588 u36 36),Z1503,Z1503⟩,⟨(R u44 Z2447 44),Z6596,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3206,Z7172,Z3206,Z3206⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u88 Z1634 88),(R Z5804 u42 42),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2639,(R Z6784 u80 80),Z2639,Z2639⟩,⟨Z3465,(R Z7440 u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4040 u8 8) u72 72),Z7718,(R u65 Z115 65)⟩,⟨(R u88 Z1133 88),(R Z5051 u120 120),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2112,Z6071,Z2112,Z2112⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z6942 u80 80),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z512,(R Z4658 u120 120),Z7852,Z512⟩,⟨(R u91 Z1381 91),(R Z5342 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2370,(R Z6306 u80 80),Z2370,Z2370⟩,⟨Z3089,(R Z7076 u80 80),Z3089,Z3089⟩⟩,⟨⟨(R u10 Z689 10),(R (R Z4820 u8 8) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1519,(R (R Z5668 u36 36) u120 120),Z1519,Z1519⟩,⟨(R Z2485 u80 80),Z6654,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3251,Z7317,Z3251,Z3251⟩⟩,⟨⟨Z920,Z4935,Z920,Z920⟩,⟨(R Z1812 u103 103),(R Z5848 u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2665,Z6805,Z2665,Z2665⟩,⟨Z3579,(R Z7467 u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R Z4154 u42 42),Z7771,(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1168,Z5091,Z1168,Z1168⟩,⟨(R Z2217 u108 108),Z6095,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2929 57),Z6987,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 Z576 10),Z4722,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u27 Z1399 27),Z5409,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2392,(R Z6338 u80 80),Z2392,Z2392⟩,⟨(R u121 Z3143 121),Z7120,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z729,(R (R Z4856 u8 8) u72 72),Z729,Z729⟩,⟨Z1540,(R Z5747 u120 120),Z1540,Z1540⟩,⟨Z2554,Z6723,Z2554,Z2554⟩,⟨Z3271,Z7368,Z3271,Z3271⟩⟩,⟨⟨(R u91 Z971 91),Z4964,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1885 37),(R Z5895 u80 80),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2697,Z6858,Z2697,Z2697⟩,⟨Z3787,Z7513,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,Z7552,(R u65 Z20 65)⟩,⟨(R u88 Z1026 88),Z5011,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u37 Z1960 37),Z6016,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2777 u38 38) u182 182),(R Z6886 u80 80),(R (R Z2777 u38 38) u182 182),(R (R Z2777 u38 38) u182 182)⟩⟩,⟨⟨(R Z296 u72 72),Z4358,Z7807,(R Z296 u72 72)⟩,⟨Z1254,(R Z5174 u120 120),Z1254,Z1254⟩,⟨(R u37 Z2291 37),Z6147,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2950 57),Z7024,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z645,(R (R Z4755 u8 8) u72 72),Z645,Z645⟩,⟨(R u21 Z1456 21),(R (R Z5477 u42 42) u120 120),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2435,Z6512,Z2435,Z2435⟩,⟨Z3193,Z7160,Z3193,Z3193⟩⟩,⟨⟨Z784,(R (R (R Z4885 u8 8) u72 72) u120 120),Z784,Z784⟩,⟨(R u91 Z1584 91),(R Z5780 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2597,Z6765,Z2597,Z2597⟩,⟨Z3302,(R Z7402 u80 80),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4006 u8 8) u72 72),Z7699,(R u65 Z64 65)⟩,⟨(R u21 Z1100 21),(R Z5028 u42 42),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2048,(R Z6043 u80 80),Z2048,Z2048⟩,⟨Z2811,Z6926,Z2811,Z2811⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4550,Z7838,(R u10 (R u1 Z415 1) 10)⟩,⟨Z1351,Z5235,Z1351,Z1351⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),Z6250,(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7059,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u10 Z677 10),(R (R Z4793 u8 8) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1507,Z5606,Z1507,Z1507⟩,⟨Z2451,Z6606,Z2451,Z2451⟩,⟨Z3210,(R Z7299 u80 80),Z3210,Z3210⟩⟩,⟨⟨(R Z878 u85 85),Z4904,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u88 Z1650 88),(R (R Z5813 u42 42) u120 120),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2645,(R Z6789 u80 80),Z2645,Z2645⟩,⟨Z3515,(R Z7453 u80 80),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4054,Z7722,(R u65 Z125 65)⟩,⟨(R u88 Z1137 88),Z5055,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6081,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨Z2864,Z6948,Z2864,Z2864⟩⟩,⟨⟨(R u91 Z541 91),Z4670,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1385 91),(R Z5377 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2374,(R Z6315 u80 80),Z2374,Z2374⟩,⟨Z3100,(R Z7080 u80 80),Z3100,Z3100⟩⟩,⟨⟨Z706,(R (R Z4831 u8 8) u72 72),Z706,Z706⟩,⟨(R Z1526 u158 158),(R Z5703 u120 120),(R Z1526 u158 158),(R Z1526 u158 158)⟩,⟨(R u57 Z2499 57),Z6684,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3258,Z7345,Z3258,Z3258⟩⟩,⟨⟨Z925,Z4947,Z925,Z925⟩,⟨Z1850,Z5852,Z1850,Z1850⟩,⟨(R (R Z2673 u36 36) u180 180),Z6834,(R (R Z2673 u36 36) u180 180),(R (R Z2673 u36 36) u180 180)⟩,⟨Z3595,(R Z7477 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4184,Z7775,(R Z189 u72 72)⟩,⟨(R u88 Z1182 88),Z5116,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2222,Z6105,Z2222,Z2222⟩,⟨(R u121 Z2933 121),Z6991,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4734 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1403 27),Z5432,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2404 u175 175),(R Z6344 u80 80),(R Z2404 u175 175),(R Z2404 u175 175)⟩,⟨Z3155,Z7125,Z3155,Z3155⟩⟩,⟨⟨Z747,(R (R (R Z4861 u8 8) u36 36) u72 72),Z747,Z747⟩,⟨Z1544,Z5751,Z1544,Z1544⟩,⟨Z2563,Z6728,Z2563,Z2563⟩,⟨Z3275,Z7374,Z3275,Z3275⟩⟩,⟨⟨(R u91 Z980 91),(R Z4982 u42 42),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1892 101),Z5956,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2703 37),Z6862,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3829,Z7518,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3976 u8 8) u72 72),Z7556,(R u65 Z24 65)⟩,⟨Z1030,(R Z5015 u36 36),Z1030,Z1030⟩,⟨(R u37 Z1970 37),Z6022,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2786,Z6893,Z2786,Z2786⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),Z4448,Z7811,(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5179 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2310 101),Z6151,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2973 121),Z7028,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z656,(R (R Z4761 u8 8) u72 72),Z656,Z656⟩,⟨Z1483,Z5497,Z1483,Z1483⟩,⟨Z2439,Z6531,Z2439,Z2439⟩,⟨Z3198,Z7164,Z3198,Z3198⟩⟩,⟨⟨(R (R Z798 u8 8) u144 144),(R (R Z4889 u8 8) u72 72),(R (R Z798 u8 8) u144 144),(R (R Z798 u8 8) u144 144)⟩,⟨(R u91 Z1591 91),(R Z5790 u42 42),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2613,Z6773,Z2613,Z2613⟩,⟨(R Z3311 u120 120),(R Z7407 u80 80),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4016 u8 8) u42 42) u72 72),Z7703,(R u1 Z89 1)⟩,⟨(R u21 Z1104 21),(R Z5038 u120 120),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),Z6058,(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,⟨(R Z2829 u183 183),Z6930,(R Z2829 u183 183),(R Z2829 u183 183)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4578 u36 36),Z7842,(R Z455 u74 74)⟩,⟨(R Z1357 u74 74),(R Z5269 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2356,Z6272,Z2356,Z2356⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7064,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z681,(R (R Z4801 u8 8) u72 72),Z681,Z681⟩,⟨Z1511,(R Z5615 u36 36),Z1511,Z1511⟩,⟨Z2455,Z6614,Z2455,Z2455⟩,⟨Z3220,(R Z7304 u80 80),Z3220,Z3220⟩⟩,⟨⟨Z898,Z4914,Z898,Z898⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5825,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2649,Z6795,Z2649,Z2649⟩,⟨Z3539,(R Z7458 u80 80),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4088 u42 42),Z7726,(R u65 Z130 65)⟩,⟨Z1141,Z5072,Z1141,Z1141⟩,⟨(R u44 Z2172 44),Z6085,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2871,Z6954,Z2871,Z2871⟩⟩,⟨⟨(R u91 Z550 91),Z4692,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1390 91),Z5392,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2378,(R Z6319 u80 80),Z2378,Z2378⟩,⟨(R u57 Z3106 57),Z7087,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R (R (R Z4839 u8 8) u36 36) u72 72),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1531,(R Z5716 u36 36),Z1531,Z1531⟩,⟨(R u121 Z2523 121),Z6701,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3263,Z7350,Z3263,Z3263⟩⟩,⟨⟨Z931,Z4954,Z931,Z931⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5858 u120 120),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2682,Z6838,Z2682,Z2682⟩,⟨Z3620,(R Z7481 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z4214 u36 36),Z7785,(R Z193 u72 72)⟩,⟨Z1194,Z5127,Z1194,Z1194⟩,⟨(R u44 Z2242 44),(R Z6112 u80 80),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2937 121),Z7005,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R (R Z4739 u8 8) u72 72),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1423 91),Z5442,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2412,Z6368,Z2412,Z2412⟩,⟨Z3172,Z7139,Z3172,Z3172⟩⟩,⟨⟨Z765,(R (R (R Z4865 u8 8) u36 36) u72 72),Z765,Z765⟩,⟨Z1550,(R (R Z5758 u36 36) u42 42),Z1550,Z1550⟩,⟨Z2578,(R Z6733 u80 80),Z2578,Z2578⟩,⟨Z3279,Z7384,Z3279,Z3279⟩⟩,⟨⟨Z992,(R Z4987 u120 120),Z992,Z992⟩,⟨(R u101 Z1901 101),(R Z5970 u80 80),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2729 101),Z6872,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3835,Z7533,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3984 u8 8) u72 72),Z7560,(R u65 Z28 65)⟩,⟨(R u88 Z1034 88),(R Z5020 u36 36),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u37 Z1974 37),Z6029,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2798,Z6898,Z2798,Z2798⟩⟩,⟨⟨Z343,Z4512,Z7815,Z343⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5187 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2317 101),Z6161,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2977 121),Z7032,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z669,(R (R Z4769 u8 8) u72 72),Z669,Z669⟩,⟨(R Z1499 u85 85),(R Z5545 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2443,Z6580,Z2443,Z2443⟩,⟨Z3202,Z7168,Z3202,Z3202⟩⟩,⟨⟨(R (R Z802 u8 8) u144 144),(R (R Z4893 u8 8) u72 72),(R (R Z802 u8 8) u144 144),(R (R Z802 u8 8) u144 144)⟩,⟨(R u91 Z1598 91),(R (R Z5798 u42 42) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2626,Z6777,Z2626,Z2626⟩,⟨(R Z3316 u120 120),(R Z7435 u80 80),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4026 u8 8) u72 72),Z7708,(R u1 Z99 1)⟩,⟨Z1114,(R Z5043 u120 120),Z1114,Z1114⟩,⟨(R u121 Z2096 121),Z6067,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2850,(R Z6937 u80 80),Z2850,Z2850⟩⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R Z4608 u42 42) u120 120),Z7847,(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨(R u27 Z1377 27),(R Z5309 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2365,Z6288,Z2365,Z2365⟩,⟨(R u44 Z3069 44),(R Z7068 u80 80),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z685,(R (R Z4807 u8 8) u72 72),Z685,Z685⟩,⟨Z1515,(R Z5649 u120 120),Z1515,Z1515⟩,⟨Z2475,Z6619,Z2475,Z2475⟩,⟨Z3240,Z7311,Z3240,Z3240⟩⟩,⟨⟨(R (R Z908 u2 2) u146 146),Z4922,(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),(R Z5834 u120 120),(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,⟨Z2656,Z6801,Z2656,Z2656⟩,⟨Z3570,(R Z7463 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z4126,Z7730,(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R u21 Z1161 21),(R Z5084 u120 120),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2196,Z6090,Z2196,Z2196⟩,⟨(R Z2884 u24 24),Z6958,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4712 u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1394,Z5403,Z1394,Z1394⟩,⟨Z2382,(R Z6330 u80 80),Z2382,Z2382⟩,⟨(R u121 Z3136 121),Z7092,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R (R Z4847 u8 8) u72 72),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1536,(R Z5734 u120 120),Z1536,Z1536⟩,⟨Z2541,(R Z6716 u80 80),Z2541,Z2541⟩,⟨Z3267,Z7364,Z3267,Z3267⟩⟩,⟨⟨Z935,Z4959,Z935,Z935⟩,⟨(R Z1869 u108 108),(R Z5869 u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2689,Z6853,Z2689,Z2689⟩,⟨Z3741,(R Z7485 u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z247,(R Z4274 u36 36),Z7789,Z247⟩,⟨(R u88 Z1232 88),(R Z5139 u42 42),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),Z6127,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2941 121),Z7010,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z618,(R (R Z4744 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1427 91),Z5452,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2420,Z6384,Z2420,Z2420⟩,⟨Z3176,Z7144,Z3176,Z3176⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z4870 u8 8) u42 42) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1558 27),(R Z5769 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2588 u98 98),Z6740,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3283,Z7389,Z3283,Z3283⟩⟩,⟨⟨(R Z1012 u24 24),(R Z4993 u42 42),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u101 Z1933 101),Z5988,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u101 Z2740 101),Z6876,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3859,Z7537,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3873,Z7543,(R u1 Z15 1)⟩,⟨Z1019,Z5006,Z1019,Z1019⟩,⟨(R u101 Z1941 101),Z6008,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2768,Z6882,Z2768,Z2768⟩⟩,⟨⟨Z293,Z4320,Z7804,Z293⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R Z5161 u42 42) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨(R u37 Z2285 37),Z6138,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2946,Z7015,Z2946,Z2946⟩⟩,⟨⟨(R (R Z642 u5 5) u141 141),(R (R Z4750 u8 8) u72 72),(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,⟨Z1447,(R Z5466 u36 36),Z1447,Z1447⟩,⟨(R Z2432 u103 103),Z6501,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3186,Z7150,Z3186,Z3186⟩⟩,⟨⟨Z776,(R (R Z4881 u8 8) u72 72),Z776,Z776⟩,⟨(R u27 Z1571 27),(R (R Z5775 u36 36) u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2593 u98 98),Z6746,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3296,Z7395,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4000 u8 8) u72 72),Z7565,(R u65 Z33 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u149 149),(R (R Z5025 u42 42) u120 120),(R (R u21 (R Z1067 u5 5) 21) u149 149),(R (R u21 (R Z1067 u5 5) 21) u149 149)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),Z6040,(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,⟨Z2804,Z6921,Z2804,Z2804⟩⟩,⟨⟨Z406,Z4544,Z7835,Z406⟩,⟨(R u10 Z1327 10),Z5210,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2332,(R Z6234 u80 80),Z2332,Z2332⟩,⟨(R u121 Z2982 121),(R Z7053 u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z674,(R (R Z4781 u8 8) u72 72),Z674,Z674⟩,⟨Z1504,(R Z5594 u120 120),Z1504,Z1504⟩,⟨(R u44 Z2448 44),Z6598,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3207,(R Z7293 u80 80),Z3207,Z3207⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4901 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u88 Z1641 88),(R Z5805 u42 42),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2641,(R Z6785 u80 80),Z2641,Z2641⟩,⟨Z3509,(R Z7441 u80 80),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4044 u8 8) u72 72),Z7719,(R u65 Z116 65)⟩,⟨(R u88 Z1134 88),(R Z5052 u120 120),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6072,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2860,(R Z6943 u80 80),Z2860,Z2860⟩⟩,⟨⟨(R u27 Z518 27),(R Z4660 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1382 91),(R Z5363 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2371,(R Z6308 u80 80),Z2371,Z2371⟩,⟨Z3093,(R Z7077 u80 80),Z3093,Z3093⟩⟩,⟨⟨(R u10 Z690 10),(R (R Z4826 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1520,(R Z5670 u36 36),Z1520,Z1520⟩,⟨(R (R Z2486 u80 80) u108 108),Z6658,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3252,Z7318,Z3252,Z3252⟩⟩,⟨⟨Z922,Z4939,Z922,Z922⟩,⟨(R Z1813 u103 103),(R Z5849 u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2668 u36 36) u180 180),Z6830,(R (R Z2668 u36 36) u180 180),(R (R Z2668 u36 36) u180 180)⟩,⟨Z3589,(R Z7474 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z177,(R Z4174 u120 120),Z7772,Z177⟩,⟨(R Z1173 u24 24),Z5095,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2219 u108 108),Z6096,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2930 121),Z6988,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4724,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u27 Z1400 27),(R Z5412 u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2394,(R Z6340 u80 80),Z2394,Z2394⟩,⟨(R u121 Z3144 121),Z7122,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z732,(R (R Z4857 u8 8) u72 72),Z732,Z732⟩,⟨Z1541,(R Z5748 u120 120),Z1541,Z1541⟩,⟨(R u34 Z2557 34),Z6725,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3272,Z7371,Z3272,Z3272⟩⟩,⟨⟨(R u91 Z973 91),Z4965,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165),Z5953,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165)⟩,⟨(R Z2698 u120 120),Z6859,(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3792,Z7514,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,Z7553,(R u65 Z21 65)⟩,⟨(R u88 Z1027 88),(R (R Z5012 u36 36) u42 42),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u37 Z1961 37),Z6018,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R Z2778 u38 38) u182 182),Z6887,(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4388 u42 42),Z7808,(R Z297 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5175,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2299,Z6148,Z2299,Z2299⟩,⟨(R u57 Z2951 57),Z7025,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z647,(R (R Z4756 u8 8) u72 72),Z647,Z647⟩,⟨Z1470,(R Z5478 u42 42),Z1470,Z1470⟩,⟨(R u44 Z2436 44),Z6514,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3194,Z7161,Z3194,Z3194⟩⟩,⟨⟨Z787,(R (R Z4886 u8 8) u72 72),Z787,Z787⟩,⟨(R u91 Z1585 91),(R (R Z5783 u36 36) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2600,Z6768,Z2600,Z2600⟩,⟨Z3303,(R Z7403 u80 80),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4008 u8 8) u72 72),Z7700,(R u65 Z67 65)⟩,⟨(R u21 Z1101 21),Z5031,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z2058 u103 103) u120 120),(R Z6044 u80 80),(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,⟨Z2813,Z6927,Z2813,Z2813⟩⟩,⟨⟨(R u65 Z443 65),(R Z4570 u36 36),Z7839,(R u65 Z443 65)⟩,⟨(R Z1354 u74 74),Z5256,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R Z2353 u38 38) u174 174),Z6258,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7060,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u10 Z678 10),(R (R (R Z4795 u8 8) u72 72) u120 120),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1508,Z5607,Z1508,Z1508⟩,⟨(R u44 Z2452 44),Z6607,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3211,(R Z7301 u80 80),Z3211,Z3211⟩⟩,⟨⟨Z883,Z4908,Z883,Z883⟩,⟨(R Z1655 u80 80),(R Z5816 u42 42),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2646,(R Z6790 u80 80),Z2646,Z2646⟩,⟨Z3534,(R Z7455 u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4072,Z7723,(R u65 Z126 65)⟩,⟨Z1138,Z5056,Z1138,Z1138⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6082,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨Z2865,Z6950,Z2865,Z2865⟩⟩,⟨⟨(R u91 Z544 91),Z4676,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1387 91),(R (R Z5378 u36 36) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2375,(R Z6316 u80 80),Z2375,Z2375⟩,⟨(R Z3101 u108 108),(R Z7081 u80 80),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z707,(R (R Z4832 u8 8) u72 72),Z707,Z707⟩,⟨Z1527,(R (R Z5708 u36 36) u42 42),Z1527,Z1527⟩,⟨(R (R Z2511 u33 33) u177 177),Z6686,(R (R Z2511 u33 33) u177 177),(R (R Z2511 u33 33) u177 177)⟩,⟨Z3259,Z7347,Z3259,Z3259⟩⟩,⟨⟨Z926,(R Z4948 u120 120),Z926,Z926⟩,⟨Z1851,(R Z5853 u120 120),Z1851,Z1851⟩,⟨Z2676,Z6835,Z2676,Z2676⟩,⟨Z3614,(R Z7478 u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4194,Z7782,(R Z190 u72 72)⟩,⟨(R u88 Z1183 88),(R Z5117 u36 36),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u44 Z2229 44),Z6106,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2934 121),Z7001,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4735 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u27 Z1404 27),(R Z5433 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2406 u175 175),(R Z6346 u80 80),(R Z2406 u175 175),(R Z2406 u175 175)⟩,⟨Z3158,Z7126,Z3158,Z3158⟩⟩,⟨⟨Z761,(R (R (R Z4862 u8 8) u36 36) u72 72),Z761,Z761⟩,⟨Z1545,(R (R Z5754 u36 36) u42 42),Z1545,Z1545⟩,⟨Z2568,Z6729,Z2568,Z2568⟩,⟨Z3276,Z7375,Z3276,Z3276⟩⟩,⟨⟨(R u91 Z982 91),Z4984,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1893 101),Z5958,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6869,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3830,Z7519,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3978 u8 8) u72 72),Z7557,(R u65 Z25 65)⟩,⟨Z1031,(R (R Z5017 u36 36) u120 120),Z1031,Z1031⟩,⟨(R u37 Z1971 37),Z6023,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2788,Z6895,Z2788,Z2788⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),Z4468,Z7812,(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5180,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2311 101),Z6154,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2974 121),Z7029,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z665,(R (R (R Z4764 u8 8) u72 72) u120 120),Z665,Z665⟩,⟨(R Z1494 u85 85),(R Z5503 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u44 Z2440 44),Z6570,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3199,Z7165,Z3199,Z3199⟩⟩,⟨⟨(R (R Z799 u8 8) u144 144),(R (R (R Z4890 u8 8) u72 72) u120 120),(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨(R u91 Z1592 91),(R Z5793 u42 42),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2616,Z6774,Z2616,Z2616⟩,⟨(R Z3312 u120 120),(R Z7408 u80 80),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4020 u8 8) u72 72),Z7704,(R u1 Z90 1)⟩,⟨(R u21 Z1105 21),Z5039,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),Z6060,(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨(R Z2830 u183 183),Z6931,(R Z2830 u183 183),(R Z2830 u183 183)⟩⟩,⟨⟨(R u10 Z462 10),(R Z4588 u36 36),Z7843,(R u10 Z462 10)⟩,⟨(R Z1358 u74 74),(R Z5279 u42 42),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2358,Z6274,Z2358,Z2358⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7065,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u10 Z682 10),(R (R Z4802 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1512,(R Z5639 u120 120),Z1512,Z1512⟩,⟨Z2463,Z6616,Z2463,Z2463⟩,⟨Z3233,(R Z7305 u80 80),Z3233,Z3233⟩⟩,⟨⟨Z901,Z4915,Z901,Z901⟩,⟨Z1765,(R Z5828 u120 120),Z1765,Z1765⟩,⟨Z2651,Z6797,Z2651,Z2651⟩,⟨Z3540,(R Z7459 u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z139,Z4094,Z7727,Z139⟩,⟨(R Z1146 u85 85),(R Z5079 u42 42),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2175 44),Z6086,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2873,Z6955,Z2873,Z2873⟩⟩,⟨⟨(R u91 Z554 91),Z4700,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1391 91),Z5394,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2379,(R Z6320 u80 80),Z2379,Z2379⟩,⟨(R u57 Z3112 57),Z7089,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R Z4842 u8 8) u72 72),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1533,(R (R Z5721 u42 42) u120 120),Z1533,Z1533⟩,⟨(R u121 Z2525 121),Z6712,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3264,Z7351,Z3264,Z3264⟩⟩,⟨⟨Z932,Z4955,Z932,Z932⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5859 u120 120),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2683,Z6848,Z2683,Z2683⟩,⟨Z3718,(R Z7482 u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4226,Z7786,(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1200 u85 85),(R Z5128 u36 36),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),Z6114,(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2938 121),Z7006,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4740 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1424 91),Z5443,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2414,Z6370,Z2414,Z2414⟩,⟨Z3173,Z7140,Z3173,Z3173⟩⟩,⟨⟨Z766,(R (R (R Z4866 u8 8) u36 36) u72 72),Z766,Z766⟩,⟨Z1551,(R Z5761 u36 36),Z1551,Z1551⟩,⟨Z2580,Z6734,Z2580,Z2580⟩,⟨Z3280,Z7385,Z3280,Z3280⟩⟩,⟨⟨Z1003,Z4989,Z1003,Z1003⟩,⟨(R u101 Z1902 101),(R Z5972 u80 80),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2732 101),Z6873,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3840,Z7534,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3988 u8 8) u72 72),Z7561,(R u65 Z29 65)⟩,⟨Z1039,(R Z5021 u42 42),Z1039,Z1039⟩,⟨Z2011,Z6030,Z2011,Z2011⟩,⟨(R Z2800 u120 120),Z6899,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4526,Z7816,(R (R Z348 u72 72) u103 103)⟩,⟨Z1307,(R Z5188 u120 120),Z1307,Z1307⟩,⟨(R u101 Z2320 101),Z6162,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2978 121),Z7033,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z670,(R (R Z4772 u8 8) u72 72),Z670,Z670⟩,⟨Z1500,Z5569,Z1500,Z1500⟩,⟨Z2444,Z6582,Z2444,Z2444⟩,⟨Z3203,Z7169,Z3203,Z3203⟩⟩,⟨⟨(R (R Z803 u8 8) u144 144),(R (R (R Z4894 u8 8) u72 72) u120 120),(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨Z1606,(R Z5799 u42 42),Z1606,Z1606⟩,⟨Z2627,Z6778,Z2627,Z2627⟩,⟨Z3339,(R Z7436 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4028 u8 8) u72 72),Z7709,(R u1 Z101 1)⟩,⟨Z1115,Z5044,Z1115,Z1115⟩,⟨(R u121 Z2100 121),Z6068,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z2853 u103 103) u120 120),(R Z6938 u80 80),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R Z4616 u42 42),Z7849,(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1378 91),Z5312,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2367,Z6290,Z2367,Z2367⟩,⟨(R u44 Z3071 44),(R Z7071 u80 80),(R u44 Z3071 44),(R u44 Z3071 44)⟩⟩,⟨⟨Z686,(R (R Z4810 u8 8) u72 72),Z686,Z686⟩,⟨Z1516,Z5661,Z1516,Z1516⟩,⟨(R Z2482 u108 108),Z6620,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3245,Z7312,Z3245,Z3245⟩⟩,⟨⟨Z913,(R Z4928 u42 42),Z913,Z913⟩,⟨Z1799,Z5840,Z1799,Z1799⟩,⟨Z2658,Z6802,Z2658,Z2658⟩,⟨Z3572,(R Z7464 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),Z4142,Z7731,(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u21 Z1162 21),Z5085,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2207,Z6092,Z2207,Z2207⟩,⟨(R Z2885 u24 24),Z6983,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z565,(R Z4714 u120 120),Z565,Z565⟩,⟨(R u27 Z1395 27),(R Z5404 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2386,(R Z6332 u80 80),Z2386,Z2386⟩,⟨(R u121 Z3137 121),Z7093,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z724,(R (R (R Z4849 u8 8) u36 36) u72 72),Z724,Z724⟩,⟨Z1537,Z5735,Z1537,Z1537⟩,⟨(R u34 Z2544 34),Z6717,(R u34 Z2544 34),(R u34 Z2544 34)⟩,⟨Z3268,Z7365,Z3268,Z3268⟩⟩,⟨⟨(R u27 Z941 27),Z4960,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z5870 u120 120),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2693,Z6854,Z2693,Z2693⟩,⟨Z3763,(R Z7486 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134),Z4292,Z7790,(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134)⟩,⟨(R u88 Z1238 88),Z5146,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2276,Z6133,Z2276,Z2276⟩,⟨(R u121 Z2942 121),Z7011,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z621,(R (R Z4745 u8 8) u72 72),Z621,Z621⟩,⟨(R u91 Z1428 91),(R Z5454 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2421,Z6386,Z2421,Z2421⟩,⟨Z3177,Z7146,Z3177,Z3177⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4875 u8 8) u42 42) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1560 27),(R (R Z5770 u36 36) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2589,Z6742,Z2589,Z2589⟩,⟨Z3284,Z7390,Z3284,Z3284⟩⟩,⟨⟨(R Z1014 u24 24),(R Z4998 u120 120),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u101 Z1934 101),Z5994,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R Z2748 u85 85),Z6877,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3860,Z7538,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129),Z3874,Z7544,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129)⟩,⟨(R u88 Z1021 88),(R Z5008 u120 120),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1957 u98 98),Z6010,(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨(R (R Z2774 u38 38) u182 182),Z6883,(R (R Z2774 u38 38) u182 182),(R (R Z2774 u38 38) u182 182)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4332 u36 36),Z7805,(R Z294 u72 72)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),(R Z5162 u42 42),(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨(R u37 Z2287 37),Z6145,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2947 57),Z7022,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u141 141),(R (R Z4751 u8 8) u72 72),(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨(R u21 Z1449 21),(R Z5473 u42 42),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R Z2433 u103 103),Z6503,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3187,Z7158,Z3187,Z3187⟩⟩,⟨⟨Z780,(R (R Z4882 u8 8) u72 72),Z780,Z780⟩,⟨(R u27 Z1572 27),(R Z5776 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2594,Z6747,Z2594,Z2594⟩,⟨Z3297,Z7396,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4002 u8 8) u72 72),Z7566,(R u65 Z34 65)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u149 149),(R Z5026 u42 42),(R (R u21 (R Z1068 u5 5) 21) u149 149),(R (R u21 (R Z1068 u5 5) 21) u149 149)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u168 168),(R Z6041 u80 80),(R (R (R Z2036 u8 8) u36 36) u168 168),(R (R (R Z2036 u8 8) u36 36) u168 168)⟩,⟨(R Z2805 u120 120),Z6923,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4546,Z7836,(R u10 (R u1 Z408 1) 10)⟩,⟨Z1329,Z5216,Z1329,Z1329⟩,⟨Z2339,(R Z6235 u80 80),Z2339,Z2339⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7054,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z675,(R (R Z4783 u8 8) u72 72),Z675,Z675⟩,⟨Z1505,Z5596,Z1505,Z1505⟩,⟨Z2449,Z6600,Z2449,Z2449⟩,⟨Z3208,(R Z7296 u80 80),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4902 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u88 Z1643 88),(R (R Z5811 u42 42) u120 120),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2642,(R Z6787 u80 80),Z2642,Z2642⟩,⟨Z3510,(R Z7442 u80 80),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4048 u8 8) u72 72),Z7720,(R u65 Z117 65)⟩,⟨(R u88 Z1135 88),(R Z5053 u120 120),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6078,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨Z2861,(R Z6944 u80 80),Z2861,Z2861⟩⟩,⟨⟨(R u27 Z524 27),Z4662,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1383 91),(R Z5375 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2372,(R Z6313 u80 80),Z2372,Z2372⟩,⟨Z3096,(R Z7078 u80 80),Z3096,Z3096⟩⟩,⟨⟨Z691,(R (R Z4827 u8 8) u72 72),Z691,Z691⟩,⟨(R Z1521 u158 158),(R Z5694 u120 120),(R Z1521 u158 158),(R Z1521 u158 158)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6678,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3253,Z7319,Z3253,Z3253⟩⟩,⟨⟨Z923,(R Z4943 u42 42),Z923,Z923⟩,⟨(R Z1814 u103 103),Z5850,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2670 u36 36) u180 180),Z6831,(R (R Z2670 u36 36) u180 180),(R (R Z2670 u36 36) u180 180)⟩,⟨Z3591,(R Z7475 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z183,Z4178,Z7773,Z183⟩,⟨(R u88 Z1180 88),Z5101,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z2220 u108 108),Z6098,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2931 121),Z6989,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4726,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u27 Z1401 27),(R Z5414 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2401,(R Z6341 u80 80),Z2401,Z2401⟩,⟨(R u121 Z3149 121),Z7123,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z733,(R (R Z4858 u8 8) u72 72),Z733,Z733⟩,⟨Z1542,(R Z5749 u120 120),Z1542,Z1542⟩,⟨(R u34 Z2560 34),Z6726,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3273,Z7372,Z3273,Z3273⟩⟩,⟨⟨(R u91 Z977 91),Z4972,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1890 101),Z5954,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2699 u120 120),Z6860,(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3826,Z7516,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,Z7554,(R u65 Z22 65)⟩,⟨(R u88 Z1028 88),(R Z5013 u36 36),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u37 Z1962 37),Z6020,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R Z2779 u38 38) u182 182),Z6890,(R (R Z2779 u38 38) u182 182),(R (R Z2779 u38 38) u182 182)⟩⟩,⟨⟨Z298,Z4402,Z7809,Z298⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5176,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2304 101),Z6149,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2953 57),Z7026,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z648,(R (R (R Z4758 u8 8) u36 36) u72 72),Z648,Z648⟩,⟨Z1476,(R Z5479 u42 42),Z1476,Z1476⟩,⟨Z2437,Z6516,Z2437,Z2437⟩,⟨Z3195,Z7162,Z3195,Z3195⟩⟩,⟨⟨Z793,(R (R Z4887 u8 8) u72 72),Z793,Z793⟩,⟨(R u91 Z1586 91),(R (R Z5785 u36 36) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2601,Z6770,Z2601,Z2601⟩,⟨Z3306,(R Z7405 u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R (R Z4010 u8 8) u36 36) u72 72),Z7701,(R (R Z87 u74 74) u98 98)⟩,⟨(R u21 Z1102 21),(R Z5032 u120 120),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z2059 u72 72) u103 103),Z6046,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨Z2815,Z6928,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4574 u36 36) u120 120),Z7840,(R u65 Z447 65)⟩,⟨Z1355,Z5257,Z1355,Z1355⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),Z6262,(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7062,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z679,(R (R Z4796 u8 8) u72 72),Z679,Z679⟩,⟨Z1509,(R (R Z5608 u36 36) u42 42),Z1509,Z1509⟩,⟨(R u44 Z2453 44),Z6610,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3213,(R Z7302 u80 80),Z3213,Z3213⟩⟩,⟨⟨Z894,(R Z4911 u36 36),Z894,Z894⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5822,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2647,(R Z6791 u80 80),Z2647,Z2647⟩,⟨Z3536,(R Z7456 u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4078,Z7724,(R u65 Z127 65)⟩,⟨Z1139,Z5060,Z1139,Z1139⟩,⟨Z2170,Z6083,Z2170,Z2170⟩,⟨Z2867,Z6951,Z2867,Z2867⟩⟩,⟨⟨(R u91 Z546 91),(R Z4680 u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1388 91),(R Z5379 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2376,(R Z6317 u80 80),Z2376,Z2376⟩,⟨(R Z3102 u108 108),Z7084,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z717,(R (R Z4836 u8 8) u72 72),Z717,Z717⟩,⟨Z1529,(R Z5710 u36 36),Z1529,Z1529⟩,⟨(R u121 Z2516 121),Z6690,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3260,Z7348,Z3260,Z3260⟩⟩,⟨⟨Z929,Z4951,Z929,Z929⟩,⟨Z1854,Z5854,Z1854,Z1854⟩,⟨Z2677,Z6836,Z2677,Z2677⟩,⟨Z3616,(R Z7479 u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z191,Z4206,Z7783,Z191⟩,⟨(R u88 Z1184 88),(R Z5118 u42 42),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u44 Z2230 44),Z6107,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2935 121),Z7003,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R (R Z4736 u8 8) u72 72),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u91 Z1421 91),(R Z5434 u42 42),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2407 u175 175),(R Z6348 u80 80),(R Z2407 u175 175),(R Z2407 u175 175)⟩,⟨Z3166,Z7127,Z3166,Z3166⟩⟩,⟨⟨Z763,(R (R (R Z4863 u8 8) u36 36) u72 72),Z763,Z763⟩,⟨Z1548,(R (R Z5755 u36 36) u42 42),Z1548,Z1548⟩,⟨Z2571,Z6730,Z2571,Z2571⟩,⟨Z3277,Z7376,Z3277,Z3277⟩⟩,⟨⟨Z985,Z4985,Z985,Z985⟩,⟨(R u101 Z1898 101),Z5966,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 Z2714 37),Z6870,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3832,Z7520,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3980 u8 8) u72 72),Z7558,(R u65 Z26 65)⟩,⟨(R u88 Z1032 88),(R Z5018 u36 36),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u37 Z1972 37),Z6026,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2796,Z6896,Z2796,Z2796⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),(R Z4498 u120 120),Z7813,(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5183 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2313 101),Z6158,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2975 121),Z7030,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z666,(R (R Z4765 u8 8) u72 72),Z666,Z666⟩,⟨(R Z1495 u85 85),(R Z5505 u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u44 Z2441 44),Z6572,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3200,Z7166,Z3200,Z3200⟩⟩,⟨⟨(R Z800 u144 144),(R (R Z4891 u8 8) u72 72),(R Z800 u144 144),(R Z800 u144 144)⟩,⟨(R u91 Z1596 91),(R Z5796 u42 42),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2621,Z6775,Z2621,Z2621⟩,⟨(R Z3314 u120 120),(R Z7409 u80 80),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4022 u8 8) u72 72),Z7706,(R u1 Z91 1)⟩,⟨Z1112,Z5040,Z1112,Z1112⟩,⟨(R (R (R Z2086 u33 33) u42 42) u169 169),Z6065,(R (R (R Z2086 u33 33) u42 42) u169 169),(R (R (R Z2086 u33 33) u42 42) u169 169)⟩,⟨Z2845,(R Z6932 u80 80),Z2845,Z2845⟩⟩,⟨⟨(R u10 Z465 10),(R Z4596 u42 42),Z7845,(R u10 Z465 10)⟩,⟨(R u27 Z1364 27),Z5297,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2359,Z6282,Z2359,Z2359⟩,⟨Z3052,Z7066,Z3052,Z3052⟩⟩,⟨⟨(R u10 Z683 10),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1513,Z5641,Z1513,Z1513⟩,⟨Z2464,Z6617,Z2464,Z2464⟩,⟨Z3236,(R Z7306 u80 80),Z3236,Z3236⟩⟩,⟨⟨(R (R Z904 u2 2) u146 146),(R Z4917 u120 120),(R (R Z904 u2 2) u146 146),(R (R Z904 u2 2) u146 146)⟩,⟨(R (R (R Z1786 u33 33) u36 36) u163 163),Z5829,(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R (R Z1786 u33 33) u36 36) u163 163)⟩,⟨Z2652,Z6798,Z2652,Z2652⟩,⟨Z3564,(R Z7460 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z141,(R Z4106 u120 120),Z7728,Z141⟩,⟨Z1148,Z5082,Z1148,Z1148⟩,⟨(R u44 Z2177 44),Z6087,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨Z2876,Z6956,Z2876,Z2876⟩⟩,⟨⟨(R u91 Z555 91),Z4708,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1392 91),Z5400,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2380,(R Z6326 u80 80),Z2380,Z2380⟩,⟨(R u57 Z3118 57),Z7090,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4843 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1534,(R Z5723 u42 42),Z1534,Z1534⟩,⟨(R u121 Z2529 121),Z6713,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3265,Z7352,Z3265,Z3265⟩⟩,⟨⟨Z933,(R Z4956 u36 36),Z933,Z933⟩,⟨(R Z1867 u98 98),(R Z5863 u120 120),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2687,Z6850,Z2687,Z2687⟩,⟨Z3724,(R Z7483 u80 80),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4256,Z7787,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u88 Z1228 88),Z5131,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),Z6125,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2939 121),Z7007,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R (R Z4741 u8 8) u36 36) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1425 91),(R Z5444 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2415,Z6372,Z2415,Z2415⟩,⟨Z3174,Z7142,Z3174,Z3174⟩⟩,⟨⟨Z768,(R (R (R Z4868 u8 8) u42 42) u72 72),Z768,Z768⟩,⟨Z1552,(R Z5765 u36 36),Z1552,Z1552⟩,⟨Z2582,Z6737,Z2582,Z2582⟩,⟨Z3281,Z7386,Z3281,Z3281⟩⟩,⟨⟨Z1005,Z4990,Z1005,Z1005⟩,⟨(R u101 Z1903 101),Z5974,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2734 101),Z6874,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3841,Z7535,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z3992 u8 8) u72 72),Z7562,(R u65 Z30 65)⟩,⟨(R u21 Z1043 21),(R Z5022 u42 42),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u168 168),Z6031,(R (R (R Z2032 u36 36) u38 38) u168 168),(R (R (R Z2032 u36 36) u38 38) u168 168)⟩,⟨(R Z2801 u120 120),Z6900,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4538 u120 120),Z7817,(R (R Z349 u72 72) u103 103)⟩,⟨(R u10 Z1319 10),(R Z5189 u120 120),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u101 Z2322 101),Z6163,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2979 121),Z7034,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z671,(R (R Z4776 u8 8) u72 72),Z671,Z671⟩,⟨Z1501,Z5570,Z1501,Z1501⟩,⟨Z2445,Z6584,Z2445,Z2445⟩,⟨Z3204,Z7170,Z3204,Z3204⟩⟩,⟨⟨Z830,(R (R (R Z4898 u8 8) u72 72) u120 120),Z830,Z830⟩,⟨Z1622,(R Z5802 u42 42),Z1622,Z1622⟩,⟨Z2630,(R Z6779 u80 80),Z2630,Z2630⟩,⟨Z3341,(R Z7438 u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4032 u8 8) u72 72),Z7710,(R u1 Z103 1)⟩,⟨(R Z1121 u24 24),(R Z5047 u120 120),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u121 Z2102 121),Z6069,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z6940 u80 80),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R Z4634 u120 120),Z7850,(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1379 91),(R Z5317 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2368,(R Z6294 u80 80),Z2368,Z2368⟩,⟨(R u44 Z3072 44),(R Z7073 u80 80),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z687,(R (R Z4811 u8 8) u72 72),Z687,Z687⟩,⟨Z1517,(R Z5665 u36 36),Z1517,Z1517⟩,⟨(R (R Z2483 u80 80) u108 108),Z6622,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3246,Z7315,Z3246,Z3246⟩⟩,⟨⟨Z914,Z4930,Z914,Z914⟩,⟨Z1801,Z5845,Z1801,Z1801⟩,⟨Z2660,Z6803,Z2660,Z2660⟩,⟨Z3574,(R Z7465 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),Z4146,Z7732,(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u21 Z1163 21),Z5089,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2211,Z6093,Z2211,Z2211⟩,⟨(R u57 Z2916 57),Z6984,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z570,(R Z4716 u120 120),Z570,Z570⟩,⟨(R u27 Z1396 27),Z5405,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2388,(R Z6334 u80 80),Z2388,Z2388⟩,⟨(R u121 Z3138 121),Z7094,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z726,(R (R Z4853 u8 8) u72 72),Z726,Z726⟩,⟨Z1538,Z5736,Z1538,Z1538⟩,⟨(R u34 Z2551 34),Z6720,(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3269,Z7366,Z3269,Z3269⟩⟩,⟨⟨(R u27 Z945 27),(R Z4962 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1879 37),(R Z5871 u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2695 u120 120),Z6855,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3776,(R Z7487 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134),Z4296,Z7794,(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5147,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u37 Z2278 37),Z6134,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2943 121),Z7012,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z637,(R (R Z4746 u8 8) u72 72),Z637,Z637⟩,⟨(R u91 Z1429 91),Z5462,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2427,Z6388,Z2427,Z2427⟩,⟨Z3178,Z7147,Z3178,Z3178⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4876 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1564 27),(R Z5771 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2590 u98 98),Z6743,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3291,Z7391,Z3291,Z3291⟩⟩,⟨⟨(R Z1015 u24 24),Z5001,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u101 Z1935 101),Z5998,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2753,Z6878,Z2753,Z2753⟩,⟨Z3861,Z7540,Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39077 ok39077)
