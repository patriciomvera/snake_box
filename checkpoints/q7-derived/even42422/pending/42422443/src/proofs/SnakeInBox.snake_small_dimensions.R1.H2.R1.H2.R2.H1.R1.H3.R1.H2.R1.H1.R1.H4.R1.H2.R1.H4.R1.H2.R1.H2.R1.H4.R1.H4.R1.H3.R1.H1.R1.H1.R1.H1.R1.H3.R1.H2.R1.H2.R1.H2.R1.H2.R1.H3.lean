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
private def s29704 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 117658348077086) (lf 155655) (lf 155655)) (node (lf 10920940896786378440740) (lf 891811141637423112) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15101206729) (lf 8707754992490189996044) (lf 15101206729) (lf 15101206729)) (node (lf 2105577) (lf 8707908146763358076998) (lf 2105577) (lf 2105577))) (node (node (lf 2953019405) (lf 8412471985918548705304) (lf 2953019405) (lf 2953019405)) (node (lf 1433773) (lf 1071955128343183392) (lf 1433773) (lf 1433773)) (node (lf 68175962783772) (lf 8707754993589701623822) (lf 68175962783772) (lf 68175962783772)) (lf 2072701)) (node (node (lf 120409073885339) (lf 7084387486198430908456) (lf 120409073885339) (lf 120409073885339)) (node (lf 105016045559963) (lf 8190984947447971807240) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345490593) (lf 8707863086577828479002) (lf 141302345490593) (lf 141302345490593)) (lf 3473717)) (node (node (lf 8191210140627843104918) (lf 116561655840826) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953559201) (lf 8560280116893024223240) (lf 12953559201) (lf 12953559201)) (node (lf 15638257865) (lf 8707755005684329529380) (lf 15638257865) (lf 15638257865)) (lf 1144021519279570988))) (node (node (node (lf 1597587) (lf 102266661453876) (lf 1597587) (lf 1597587)) (node (lf 15637881001) (lf 806234502648332300) (lf 15637881001) (lf 15637881001)) (node (lf 6376054807) (lf 8781650055176219508748) (lf 6376054807) (lf 6376054807)) (node (lf 1859795) (lf 8781695128555888640080) (lf 1859795) (lf 1859795))) (node (node (lf 86871016292486) (lf 1026930676404617240) (lf 86871016292486) (lf 86871016292486)) (node (lf 4094074917) (lf 891816092325429308) (lf 4094074917) (lf 4094074917)) (node (lf 9298154428528259072156) (lf 8781650056275731136526) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 139104664527069)) (node (node (lf 51131384569883) (lf 9150611973642008690728) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860061) (lf 5903651732698609958920) (lf 68723570860061) (lf 68723570860061)) (node (lf 15772475619) (lf 8781388857392947822624) (lf 15772475619) (lf 15772475619)) (lf 3482023)) (node (node (lf 123708011454623) (lf 136353670561912) (lf 123708011454623) (lf 123708011454623)) (node (lf 1035945575395639430) (lf 7674485122781442850828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 9445732855025110859812) (lf 16040960235) (lf 16040960235)) (lf 1135014321366990912))) (node (node (node (lf 10134560903) (lf 139650862661696) (lf 10134560903) (lf 10134560903)) (node (lf 7315365933) (lf 1153057303689166860) (lf 7315365933) (lf 7315365933)) (node (lf 8053768216) (lf 8707556835206096961550) (lf 8053768216) (lf 8053768216)) (node (lf 16443547861) (lf 8781713156148537688168) (lf 16443547861) (lf 16443547861))) (node (node (lf 3489890328) (lf 6641602571436743295004) (lf 3489890328) (lf 3489890328)) (node (lf 2023609) (lf 1153057307581481030) (lf 2023609) (lf 2023609)) (node (lf 140202699579551) (lf 6936714446720102334490) (lf 140202699579551) (lf 140202699579551)) (lf 140203773386943)) (node (node (lf 121508719730843) (lf 8412580083304722071596) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905971869) (lf 8191075019440519381000) (lf 139100905971869) (lf 139100905971869)) (node (lf 1099008067021611234) (lf 9445624766435030515744) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 13087653934)) (node (node (lf 1017911383462019235) (lf 1144031967324389462) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1794253) (lf 9445426597056309575692) (lf 1794253) (lf 1794253)) (node (lf 15906676941) (lf 8707800054874742849596) (lf 15906676941) (lf 15906676941)) (lf 1026938375871692886))) (node (node (node (lf 92919001325701) (lf 136354475212896) (lf 92919001325701) (lf 92919001325701)) (node (lf 1062952877763625100) (lf 1152999578523328526) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16846135515) (lf 8117306060842591354894) (lf 16846135515) (lf 16846135515)) (lf 9445854497302812360888)) (node (node (lf 101715631349897) (lf 1035944472997576732) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120639513) (lf 1062971569863491678) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329633) (lf 7674737332057157451802) (lf 70925010329633) (lf 70925010329633)) (lf 70926620958785)) (node (node (lf 88521357615255) (lf 8486367060699206123566) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114341567) (lf 8707709954294892953608) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266394310) (lf 8707908125872637149216) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 1035935126880305176)) (node (node (lf 8412526040113556504708) (lf 9298194964217533874272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436465167) (lf 8560027917512914272268) (lf 5436465167) (lf 5436465167)) (node (lf 140203773485231) (lf 9445804925813288452156) (lf 140203773485231) (lf 140203773485231)) (lf 1144052856904466556)))) (node (node (node (node (lf 1106053) (lf 13423149096) (lf 1106053) (lf 1106053)) (node (lf 10920940896786378424328) (lf 990890333439754248) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 14698586323) (lf 8191291194421656813580) (lf 14698586323) (lf 14698586323)) (node (lf 111830139851395718072385586) (lf 9445795924111591833670) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 112711552966797) (lf 6641602569237720039448) (lf 112711552966797) (lf 112711552966797)) (node (lf 1581229) (lf 990890335318802468) (lf 1581229) (lf 1581229)) (node (lf 139103053766813) (lf 8191291195521168441358) (lf 139103053766813) (lf 139103053766813)) (lf 70926889492541)) (node (node (lf 8043618171440365453450) (lf 9371810772940340330536) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126003273486450842) (lf 9445363544462503018504) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 141302345375905) (lf 8781695098869074690074) (lf 141302345375905) (lf 141302345375905)) (lf 3424567)) (node (node (lf 1318945) (lf 1135017070146060352) (lf 1318945) (lf 1318945)) (node (lf 141300197695649) (lf 8707863076682223829000) (lf 141300197695649) (lf 141300197695649)) (node (lf 15638241449) (lf 8560226089090658467876) (lf 15638241449) (lf 15638241449)) (lf 116561320247348))) (node (node (node (lf 11074084997) (lf 136351522422836) (lf 11074084997) (lf 11074084997)) (node (lf 3959791651) (lf 936825693676134412) (lf 3959791651) (lf 3959791651)) (node (lf 122609976533143) (lf 9445777877827245113356) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 9445804936808404729936) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 1008922874964869144) (lf 1204243) (lf 1204243)) (node (lf 134702859493557) (lf 1062952878165819452) (lf 134702859493557) (lf 134702859493557)) (node (lf 69825498701911) (lf 9445777878926756741134) (lf 69825498701911) (lf 69825498701911)) (lf 9445872513900345131196)) (node (node (lf 33537319477261) (lf 9371981909726180720680) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738221912093) (lf 7674539163777948139528) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047258211) (lf 8117414157129253093408) (lf 7047258211) (lf 7047258211)) (lf 3506547)) (node (node (lf 123708011454617) (lf 1144031966519083094) (lf 123708011454617) (lf 123708011454617)) (node (lf 128107132035209) (lf 8707502790911056789516) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846282987) (lf 8781713118765142343716) (lf 16846282987) (lf 16846282987)) (lf 117661167542358))) (node (node (node (lf 11208351879) (lf 16644636792) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 846754803257671694) (lf 59926403915789) (lf 59926403915789)) (node (lf 6376104027) (lf 6936696425724523053070) (lf 6376104027) (lf 6376104027)) (lf 1040503)) (node (node (lf 10268893319) (lf 954858788983521308) (lf 10268893319) (lf 10268893319)) (node (lf 1564839) (lf 1062963873282097232) (lf 1564839) (lf 1564839)) (node (lf 1144037465621446814) (lf 8560027925209495666714) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 9445881518900173848766)) (node (node (lf 121508719730829) (lf 1135017068803883052) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808194401632412) (lf 7305649318299359805448) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1099008066820260004) (lf 8707800039481580060704) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1638595)) (node (node (lf 29140078370853) (lf 1135030265627770976) (lf 29140078370853) (lf 29140078370853)) (node (lf 1925339) (lf 7674566187574735667212) (lf 1925339) (lf 1925339)) (node (lf 139104127590605) (lf 8560280145480326545468) (lf 139104127590605) (lf 139104127590605)) (lf 1117015862219309152))) (node (node (node (lf 756688309476966532) (lf 136354743648356) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61027123585039) (lf 1062947928685772826) (lf 61027123585039) (lf 61027123585039)) (node (lf 14967070875) (lf 8781388847497343172622) (lf 14967070875) (lf 14967070875)) (lf 8523849851)) (node (node (lf 101165338640520) (lf 116561655611422) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711622837) (lf 1153049059969204328) (lf 16711622837) (lf 16711622837)) (node (lf 70925010313297) (lf 9445624763136495632410) (lf 70925010313297) (lf 70925010313297)) (lf 17249018081)) (node (node (lf 88521357582479) (lf 8486529190285791756334) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819226783) (lf 8117459179931387346952) (lf 12819226783) (lf 12819226783)) (node (lf 9076870067985174806694) (lf 9445795903220870905888) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1116978478823964700)) (node (node (lf 6912548903) (lf 9298276031209849946212) (lf 6912548903) (lf 6912548903)) (node (lf 7449862223) (lf 7305757406889440149516) (lf 7449862223) (lf 7449862223)) (node (lf 16040927441) (lf 8707800060372300988486) (lf 16040927441) (lf 16040927441)) (lf 102264782405656)))) (node (node (node (node (lf 1138823) (lf 138549740404776) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 1062947927477813256) (lf 15637749927) (lf 15637749927)) (node (lf 134155184283858) (lf 9445669791436188024844) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007251) (lf 8707854109065387671632) (lf 2007251) (lf 2007251))) (node (node (lf 918828892453707914) (lf 954857689203441688) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 483379) (lf 1044933530847346724) (lf 483379) (lf 483379)) (node (lf 123709890863261) (lf 9445669792535699652622) (lf 123709890863261) (lf 123709890863261)) (lf 114852675792889672658288700)) (node (node (lf 18143888236557) (lf 1117002670025932840) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738222026797) (lf 6936615357632695353352) (lf 35738222026797) (lf 35738222026797)) (node (lf 1153045214564843680) (lf 9445804907121590779930) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3440961)) (node (node (lf 53330676293661) (lf 9150593972437638709312) (lf 53330676293661) (lf 53330676293661)) (node (lf 1728707) (lf 8781713103371979554824) (lf 1728707) (lf 1728707)) (node (lf 15638012073) (lf 8191345250811324891172) (lf 15638012073) (lf 15638012073)) (lf 1144021519816441908))) (node (node (node (lf 1006706695) (lf 125356808634426) (lf 1006706695) (lf 1006706695)) (node (lf 58278008963116) (lf 990890333708189708) (lf 58278008963116) (lf 58278008963116)) (node (lf 1108007568553853078) (lf 5903651735997144842254) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7852564533) (lf 9445732885811436437596) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403111059) (lf 8486466127796380549144) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296319140) (lf 1112503470458011718) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825364451359) (lf 6051252716781923729434) (lf 69825364451359) (lf 69825364451359)) (lf 9445872510601273245884)) (node (node (lf 6241361933) (lf 6862999537914772619308) (lf 6241361933) (lf 6241361933)) (node (lf 68723570810925) (lf 8707556831907562078216) (lf 68723570810925) (lf 68723570810925)) (node (lf 59930430971941) (lf 8781496943784004911136) (lf 59930430971941) (lf 59930430971941)) (lf 3391869)) (node (node (lf 1008911880453079196) (lf 1035953272043389028) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127556839325832) (lf 6051225687487578062860) (lf 127556839325832) (lf 127556839325832)) (node (lf 59930498072620) (lf 8117459208518689669180) (lf 59930498072620) (lf 59930498072620)) (lf 136352865214584))) (node (node (node (lf 1122313) (lf 15034122336) (lf 1122313) (lf 1122313)) (node (lf 15906218149) (lf 999877188910473230) (lf 15906218149) (lf 15906218149)) (node (lf 6376087635) (lf 8191075022739054264334) (lf 6376087635) (lf 6376087635)) (lf 2089207)) (node (node (lf 14429708439) (lf 7084387479601361141788) (lf 14429708439) (lf 14429708439)) (node (lf 2023575) (lf 1112519963803762768) (lf 2023575) (lf 2023575)) (node (lf 53332690051153) (lf 7305757414586021543962) (lf 53332690051153) (lf 53332690051153)) (lf 70927023841377)) (node (node (lf 990895282651873420) (lf 9150593961442522431532) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523358271) (lf 8560027915313891016712) (lf 8523358271) (lf 8523358271)) (node (lf 61029942616135) (lf 8560280130087163756576) (lf 61029942616135) (lf 61029942616135)) (lf 15033983072)) (node (node (lf 234211372563734562) (lf 9150593984532266614870) (lf 234211372563734562) (lf 234211372563734562)) (node (lf 15906513101) (lf 8707583855704349605900) (lf 15906513101) (lf 15906513101)) (node (lf 567514583058399310) (lf 8707863105269526151228) (lf 567514583058399310) (lf 567514583058399310)) (lf 1144037463741677664))) (node (node (node (lf 900812294652502150) (lf 139654889193596) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12819226767) (lf 846775146974248992) (lf 12819226767) (lf 12819226767)) (node (lf 1810525) (lf 8117414147233648443406) (lf 1810525) (lf 1810525)) (lf 16980599019)) (node (node (lf 50031738724379) (lf 8486276985408123666472) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622825) (lf 5239505895649074839560) (lf 16711622825) (lf 16711622825)) (node (lf 6510223393) (lf 8707800036183045177370) (lf 6510223393) (lf 6510223393)) (lf 3490079)) (node (node (lf 122608365609119) (lf 9371981913024715604014) (lf 122608365609119) (lf 122608365609119)) (node (lf 70922862567457) (lf 9445624753240890982408) (lf 70922862567457) (lf 70922862567457)) (node (lf 66527500754985) (lf 8191201135623248773156) (lf 66527500754985) (lf 66527500754985)) (lf 878307491728326696)) (node (node (lf 15503515811) (lf 9372063008604333998182) (lf 15503515811) (lf 15503515811)) (node (lf 6443114574) (lf 8560136003903971360780) (lf 6443114574) (lf 6443114574)) (node (lf 1958097) (lf 8560280150977884684358) (lf 1958097) (lf 1958097)) (lf 123155503644696)))) (node (node (node (node (lf 1204363) (lf 14228488236) (lf 1204363) (lf 1204363)) (node (lf 15637749925) (lf 806222408020246540) (lf 15637749925) (lf 15637749925)) (node (lf 16376365269) (lf 8781641047976964751372) (lf 16376365269) (lf 16376365269)) (node (lf 2023603) (lf 8707863116264642429008) (lf 2023603) (lf 2023603))) (node (node (lf 42884040613894) (lf 9371756720948718764056) (lf 42884040613894) (lf 42884040613894)) (node (lf 1466531) (lf 1112518861339328548) (lf 1466531) (lf 1466531)) (node (lf 9298167940976811344076) (lf 8781641049076476379150) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224719069)) (node (node (lf 4093878299) (lf 1117009267095699496) (lf 4093878299) (lf 4093878299)) (node (lf 33539064504349) (lf 8190993954647226564616) (lf 33539064504349) (lf 33539064504349)) (node (lf 477437642305986594) (lf 8117306070738196004896) (lf 477437642305986594) (lf 477437642305986594)) (lf 3539287)) (node (node (lf 106113677910173) (lf 117661972889686) (lf 106113677910173) (lf 106113677910173)) (node (lf 47284235067398) (lf 5903597691702104670220) (lf 47284235067398) (lf 47284235067398)) (node (lf 7449976939) (lf 9445723847825856102436) (lf 7449976939) (lf 7449976939)) (lf 1008911878976176192))) (node (node (node (lf 4764852231) (lf 123158187999296) (lf 4764852231) (lf 4764852231)) (node (lf 4094009381) (lf 1062947927746248716) (lf 4094009381) (lf 4094009381)) (node (lf 8120885273) (lf 7674539167076483022862) (lf 8120885273) (lf 8120885273)) (node (lf 16712114357) (lf 9445795936206219739228) (lf 16712114357) (lf 16712114357))) (node (node (lf 28589181566994) (lf 9150611964845915668504) (lf 28589181566994) (lf 28589181566994)) (node (lf 1515699) (lf 1044943977214443590) (lf 1515699) (lf 1515699)) (node (lf 4649011904371877330974) (lf 8560009910810986151962) (lf 4649011904371877330974) (lf 4649011904371877330974)) (lf 115457138711704186634616894)) (node (node (lf 103914654638235) (lf 9297969755648862617644) (lf 103914654638235) (lf 103914654638235)) (node (lf 139101174472891) (lf 6936696422425988169736) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852564517) (lf 8191246169420499304480) (lf 7852564517) (lf 7852564517)) (lf 3441023)) (node (node (lf 303139) (lf 1008923978503028822) (lf 303139) (lf 303139)) (node (lf 876623) (lf 8117261023746805940236) (lf 876623) (lf 876623)) (node (lf 15906726117) (lf 9445624781828193304636) (lf 15906726117) (lf 15906726117)) (lf 123159530987616))) (node (node (node (lf 21991843241990) (lf 123159664394326) (lf 21991843241990) (lf 21991843241990)) (node (lf 103915460010125) (lf 1112518859862933518) (lf 103915460010125) (lf 103915460010125)) (node (lf 8255135771) (lf 9445453619753585475598) (lf 8255135771) (lf 8255135771)) (lf 8658034793)) (node (node (lf 270361) (lf 1008916278163537948) (lf 270361) (lf 270361)) (node (lf 8120639541) (lf 1062970470351863900) (lf 8120639541) (lf 8120639541)) (node (lf 8657838175) (lf 8560136011600552755226) (lf 8657838175) (lf 8657838175)) (lf 70927023611969)) (node (node (lf 52229017165851) (lf 9371972904725949218860) (lf 52229017165851) (lf 52229017165851)) (node (lf 8523341855) (lf 7674692286165279014920) (lf 8523341855) (lf 8523341855)) (node (lf 108203214782563847118798886) (lf 8560289137286418513952) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 16913031292)) (node (node (lf 6641602578041397330052) (lf 9371981935014948159574) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15906480269) (lf 7305649320498383061004) (lf 15906480269) (lf 15906480269)) (node (lf 17114718439) (lf 8781695117560772362300) (lf 17114718439) (lf 17114718439)) (lf 1135033563021803622))) (node (node (node (lf 1269899) (lf 6420178589958019465240) (lf 1269899) (lf 1269899)) (node (lf 131404458745999) (lf 936847139521822752) (lf 131404458745999) (lf 131404458745999)) (node (lf 68725987057693) (lf 8781496933888400261134) (lf 68725987057693) (lf 68725987057693)) (lf 17114816731)) (node (node (lf 405355854314037266) (lf 8412499016312405999656) (lf 405355854314037266) (lf 405355854314037266)) (node (lf 4228358203) (lf 6936606350433440595976) (lf 4228358203) (lf 4228358203)) (node (lf 141302345490653) (lf 8560280126788628873242) (lf 141302345490653) (lf 141302345490653)) (lf 3457321)) (node (node (lf 122606218043535) (lf 116561655791668) (lf 122606218043535) (lf 122606218043535)) (node (lf 17248559295) (lf 8707800026287440527368) (lf 17248559295) (lf 17248559295)) (node (lf 65977744916520) (lf 9445579732637779984420) (lf 65977744916520) (lf 65977744916520)) (lf 1135014319756378152)) (node (node (lf 8486285992611741450374) (lf 1112466082901360648) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6443114574) (lf 7674737324360576057356) (lf 6443114574) (lf 6443114574)) (node (lf 17248919761) (lf 8560289158177139441734) (lf 17248919761) (lf 17248919761)) (lf 86871887822876))))) (node (node (node (node (node (lf 286727) (lf 123155906297886) (lf 286727) (lf 286727)) (node (lf 10920940888539839889416) (lf 936847137911209992) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 123159329734856) (lf 8781541968785162420236) (lf 123159329734856) (lf 123159329734856)) (node (lf 1908945) (lf 8781695123058330501190) (lf 1908945) (lf 1908945))) (node (node (lf 2953019405) (lf 8486258962213521129496) (lf 2953019405) (lf 2953019405)) (node (lf 1433769) (lf 846775147242684452) (lf 1433769) (lf 1433769)) (node (lf 68176164134940) (lf 8781541969884674048014) (lf 68176164134940) (lf 68176164134940)) (lf 70926889607277)) (node (node (lf 6862900449933387776138) (lf 9297996775047603634216) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855787295844221082) (lf 8559919828922833928200) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 141302345474257) (lf 8781650062872800903194) (lf 141302345474257) (lf 141302345474257)) (lf 3522869)) (node (node (lf 8191210140627843104910) (lf 1135017069743407162) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17248559293) (lf 8707854069482969071624) (lf 17248559293) (lf 17248559293)) (node (lf 15638257833) (lf 8781541981979301953572) (lf 15638257833) (lf 15638257833)) (lf 878307492130979886))) (node (node (node (lf 1597603) (lf 105565196386356) (lf 1597603) (lf 1597603)) (node (lf 15637749897) (lf 846775145632071692) (lf 15637749897) (lf 15637749897)) (node (lf 5839052823) (lf 9445732841830971326476) (lf 5839052823) (lf 5839052823)) (node (lf 1859763) (lf 9445777915210640457808) (lf 1859763) (lf 1859763))) (node (node (lf 95667109314694) (lf 1117002668952191000) (lf 95667109314694) (lf 95667109314694)) (node (lf 7852171301) (lf 936852081955274803) (lf 7852171301) (lf 7852171301)) (node (lf 9298167940976408625308) (lf 9445732842930482954254) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 139104664395965)) (node (node (lf 2214830093) (lf 9371972902526925963304) (lf 2214830093) (lf 2214830093)) (node (lf 35738221977645) (lf 6051225685288554807304) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504007331) (lf 9445471644047699640352) (lf 15504007331) (lf 15504007331)) (lf 3359091)) (node (node (lf 106113677893785) (lf 138552693817468) (lf 106113677893785) (lf 106113677893785)) (node (lf 128107132035271) (lf 8117206980551277395980) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726115) (lf 8707908128071660404772) (lf 15906726115) (lf 15906726115)) (lf 1144019867797536832))) (node (node (node (lf 11208302727) (lf 1736904) (lf 11208302727) (lf 11208302727)) (node (lf 7315234829) (lf 806232303759261710) (lf 7315234829) (lf 7315234829)) (node (lf 65977140822040) (lf 8781343811501069385742) (lf 65977140822040) (lf 65977140822040)) (node (lf 16443547829) (lf 9445795942803289505896) (lf 16443547829) (lf 16443547829))) (node (node (lf 2080579607) (lf 6862963500321660567580) (lf 2080579607) (lf 2080579607)) (node (lf 1564851) (lf 990906275217506384) (lf 1564851) (lf 1564851)) (node (lf 1144037465621479638) (lf 7305649328194964455450) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 9445881521099734106334)) (node (node (lf 103914654638221) (lf 9298023798844391161900) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100905906333) (lf 8707583853505326350344) (lf 139100905906333) (lf 139100905906333)) (node (lf 9003074085041039229092) (lf 8117504229121800667168) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 13087703092)) (node (node (lf 1351717) (lf 1026943874570682464) (lf 1351717) (lf 1351717)) (node (lf 1925325) (lf 6051252709085342334988) (lf 1925325) (lf 1925325)) (node (lf 15906676909) (lf 8781587031169715273788) (lf 15906676909) (lf 15906676909)) (lf 1035945575126450262))) (node (node (node (lf 110511187370117) (lf 138553498501216) (lf 110511187370117) (lf 110511187370117)) (node (lf 1433647) (lf 806232304564568090) (lf 1433647) (lf 1433647)) (node (lf 14832853147) (lf 8191093037137563779086) (lf 14832853147) (lf 14832853147)) (lf 1153058410315284664)) (node (node (lf 828750302635278472) (lf 1117009266290393116) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526453) (lf 1112518865231642718) (lf 12953526453) (lf 12953526453)) (node (lf 6510321745) (lf 8191246166121964421146) (lf 6510321745) (lf 6510321745)) (lf 17249067261)) (node (node (lf 88521357615247) (lf 116561655742510) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819325103) (lf 8781496930589865377800) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394278) (lf 8781695102167609573408) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 878296495806578716)) (node (node (lf 8412526040113757855876) (lf 9298276029010826690656) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6375989319) (lf 8707601870102859120652) (lf 6375989319) (lf 6375989319)) (node (lf 1144045712696983726) (lf 8117504250012521594950) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 85772107743256)))) (node (node (node (node (lf 1204357) (lf 125355600674856) (lf 1204357) (lf 1204357)) (node (lf 11342766245) (lf 990866692798906376) (lf 11342766245) (lf 11342766245)) (node (lf 14295916691) (lf 8560226075896518934540) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 9445804931310846591046) (lf 2023669) (lf 2023669))) (node (node (lf 774704907278172292) (lf 6862963498122637312024) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1581225) (lf 999897534573559844) (lf 1581225) (lf 1581225)) (node (lf 139103322218709) (lf 8560226076996030562318) (lf 139103322218709) (lf 139103322218709)) (lf 70926889361469)) (node (node (lf 8043618172539877081226) (lf 116561655693352) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126004372998078618) (lf 5682236760618164142088) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1153045214564942032) (lf 9445777885523826507802) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522871)) (node (node (lf 18144022470681) (lf 1117009268706312256) (lf 18144022470681) (lf 18144022470681)) (node (lf 17248559265) (lf 8781650052977196253192) (lf 17248559265) (lf 17248559265)) (node (lf 136904835899561) (lf 8707800041680603316260) (lf 136904835899561) (lf 136904835899561)) (lf 1008913530995081268))) (node (node (node (lf 11074117765) (lf 138550545711156) (lf 11074117765) (lf 11074117765)) (node (lf 3959808035) (lf 936847138179645452) (lf 3959808035) (lf 3959808035)) (node (lf 1108007568553951430) (lf 8781713105571002810380) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389599349) (lf 8560289170271767347292) (lf 8389599349) (lf 8389599349))) (node (node (lf 188435) (lf 1026937273474383896) (lf 188435) (lf 188435)) (node (lf 846777897163571364) (lf 1112518862949941308) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53332690001951) (lf 8781713106670514438158) (lf 53332690001951) (lf 53332690001951)) (lf 9445872513900345000124)) (node (node (lf 51129505521677) (lf 9298275998224501112872) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311917) (lf 8117261021547782684680) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315693667) (lf 8191201133424225517600) (lf 7315693667) (lf 7315693667)) (lf 3539315)) (node (node (lf 864779649745649816) (lf 1026943873765376096) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 127557309112518) (lf 8781289767206029213708) (lf 127557309112518) (lf 127557309112518)) (node (lf 1126030764565946594) (lf 9445795905419894161444) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 123158725681248))) (node (node (node (lf 13355835527) (lf 16913072252) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723149) (lf 936847138313863182) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241869907) (lf 7305631307199385174030) (lf 6241869907) (lf 6241869907)) (lf 974951)) (node (node (lf 14429659287) (lf 6862999529118679597084) (lf 14429659287) (lf 14429659287)) (node (lf 1564823) (lf 1062963869255565392) (lf 1564823) (lf 1564823)) (node (lf 1144036915530088606) (lf 8707601877799440515098) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 9408965512754617893054)) (node (node (lf 846764701413228684) (lf 1135023665873649708) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9298010295745849426076) (lf 7674584199774221926408) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1099008067021611172) (lf 8781587015776552484896) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 1736899)) (node (node (lf 55528357437477) (lf 1117018066141511780) (lf 55528357437477) (lf 55528357437477)) (node (lf 1925259) (lf 8117288045344570212364) (lf 1925259) (lf 1925259)) (node (lf 9298226494919463764140) (lf 8707854098070271393852) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 1117015865977405536))) (node (node (node (lf 900803497552822404) (lf 138553766936676) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11142328850567594819598) (lf 1112518860668239898) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14698569883) (lf 9445471634152094990350) (lf 14698569883) (lf 14698569883)) (lf 8389615707)) (node (node (lf 828750302635278472) (lf 954857690277183528) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526425) (lf 1071986465699643500) (lf 12953526425) (lf 12953526425)) (node (lf 53332555735073) (lf 8117504225823265783834) (lf 53332555735073) (lf 53332555735073)) (lf 17249018049)) (node (node (lf 122606352326807) (lf 9150611976940543574062) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114325167) (lf 8191246156226359771144) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 9445804910420125663264) (lf 1908841) (lf 1908841)) (lf 1144021518205829148)) (node (node (lf 6912598055) (lf 9372063007504822370404) (lf 6912598055) (lf 6912598055)) (node (lf 6375989263) (lf 7674692288364302270476) (lf 6375989263) (lf 6375989263)) (node (lf 1958121) (lf 8781587036667273412678) (lf 1958121) (lf 1958121)) (lf 105563317338136)))) (node (node (node (node (lf 1204359) (lf 98967589650476) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 1062924286836965384) (lf 128104447402121) (lf 128104447402121)) (node (lf 14765695186) (lf 8191345237617185357836) (lf 14765695186) (lf 14765695186)) (node (lf 2007219) (lf 8781641085360360095824) (lf 2007219) (lf 2007219))) (node (node (lf 7527046286980775231620) (lf 8412490000317058220056) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 417811) (lf 1044925281490239524) (lf 417811) (lf 417811)) (node (lf 139103322218653) (lf 8191345238716696985614) (lf 139103322218653) (lf 139103322218653)) (lf 141304224768221)) (node (node (lf 33537319477275) (lf 963886879764824104) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738222026781) (lf 7305550239107557474312) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214430625952) (lf 6936714450018637217824) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3522881)) (node (node (lf 432363708182921240) (lf 9298167925027583557696) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 1859779) (lf 9445795890026731372552) (lf 1859779) (lf 1859779)) (node (lf 136904835670185) (lf 8560280132286187012132) (lf 136904835670185) (lf 136904835670185)) (lf 1135014320964337722))) (node (node (node (lf 1543577607) (lf 136351925076026) (lf 1543577607) (lf 1543577607)) (node (lf 58278008946722) (lf 999897532962947084) (lf 58278008946722) (lf 58278008946722)) (node (lf 9076798001593970114710) (lf 6051225688587089690638) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 8707908158857985982556) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161240211) (lf 8486511163792654336024) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675319574692) (lf 990900781685899334) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 69825364418591) (lf 7305631313796454940698) (lf 69825364418591) (lf 69825364418591)) (lf 2089087)) (node (node (lf 6241624093) (lf 7084360466799689891884) (lf 6241624093) (lf 6241624093)) (node (lf 68723570745373) (lf 8781343808202534502408) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047258149) (lf 9445579730438756728864) (lf 7047258149) (lf 7047258149)) (lf 3416479)) (node (node (lf 1008911880453079192) (lf 1117018065336205412) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1044949476249747592) (lf 6936669403027247153164) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68177036656684) (lf 8191246184813662093372) (lf 68177036656684) (lf 68177036656684)) (lf 138551888470140))) (node (node (node (lf 21991843241990) (lf 15302557796) (lf 21991843241990) (lf 21991843241990)) (node (lf 12684992653) (lf 999877190588547086) (lf 12684992653) (lf 12684992653)) (node (lf 8255168603) (lf 8560009904213916385294) (lf 8255168603) (lf 8255168603)) (lf 2023655)) (node (node (lf 14429642887) (lf 9297996768450533867548) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361316282518) (lf 1153035865829670992) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010329693) (lf 7674692296060883664922) (lf 70925010329693) (lf 70925010329693)) (lf 70927023841345)) (node (node (lf 990895282853224588) (lf 8486529189186280128556) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341807) (lf 8707601867903835865096) (lf 4228341807) (lf 4228341807)) (node (lf 61029942616103) (lf 8707854082677108604960) (lf 61029942616103) (lf 61029942616103)) (lf 15302418532)) (node (node (lf 450384154677518370) (lf 9371954913417183887446) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 14027432077) (lf 8781370831999322030092) (lf 14027432077) (lf 14027432077)) (node (lf 499957839600140334) (lf 8781650081564498575420) (lf 499957839600140334) (lf 499957839600140334)) (lf 1117018065000661092))) (node (node (node (lf 900812294652502148) (lf 6641530511643681980440) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16040583343) (lf 1112492472791433248) (lf 16040583343) (lf 16040583343)) (node (lf 68725987057755) (lf 8191201123528620867598) (lf 68725987057755) (lf 68725987057755)) (lf 16980599003)) (node (node (lf 261225272941174802) (lf 9150359772062875484200) (lf 261225272941174802) (lf 261225272941174802)) (node (lf 16711622809) (lf 5682227753418909384712) (lf 16711622809) (lf 16711622809)) (node (lf 8657838113) (lf 8781587012478017601562) (lf 8657838113) (lf 8657838113)) (lf 3375401)) (node (node (lf 87421577519247) (lf 7084387492795500675124) (lf 87421577519247) (lf 87421577519247)) (node (lf 96718788228421268288241696) (lf 8117504215927661133832) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66527500738601) (lf 8560136017098110894116) (lf 66527500738601) (lf 66527500738601)) (lf 1008913530189774888)) (node (node (lf 11745419399) (lf 630578718045208584) (lf 11745419399) (lf 11745419399)) (node (lf 6443114574) (lf 8707709956493916209164) (lf 6443114574) (lf 6443114574)) (node (lf 17248919785) (lf 8707854103567829532742) (lf 17248919785) (lf 17248919785)) (lf 125354526933016)))) (node (node (node (node (lf 1335435) (lf 125355869110316) (lf 1335435) (lf 1335435)) (node (lf 101716168319113) (lf 806229005090111500) (lf 101716168319113) (lf 101716168319113)) (node (lf 1761367) (lf 9445723834631716569100) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 8781650092559614853200) (lf 2056419) (lf 2056419))) (node (node (lf 42884040736783) (lf 9371783742546483036184) (lf 42884040736783) (lf 42884040736783)) (node (lf 1466515) (lf 1071955128611618852) (lf 1466515) (lf 1466515)) (node (lf 8265136760400524181660) (lf 9445723835731228196878) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304224653533)) (node (node (lf 6241361947) (lf 8412724196293774934056) (lf 6241361947) (lf 6241361947)) (node (lf 68723570860085) (lf 8559928836122088685576) (lf 68723570860085) (lf 68723570860085)) (node (lf 15504023779) (lf 8191093047033168429088) (lf 15504023779) (lf 15504023779)) (lf 3490139)) (node (node (lf 123705863954589) (lf 123159531028576) (lf 123705863954589) (lf 123705863954589)) (node (lf 56080328089606) (lf 6051171644292049518604) (lf 56080328089606) (lf 56080328089606)) (node (lf 893035) (lf 8560289139485441769508) (lf 893035) (lf 893035)) (lf 1008913531800387648))) (node (node (node (lf 4764917767) (lf 125357211287616) (lf 4764917767) (lf 4764917767)) (node (lf 3020201997) (lf 1071955127001006092) (lf 3020201997) (lf 3020201997)) (node (lf 8120967193) (lf 8117261024846317568014) (lf 8120967193) (lf 8120967193)) (node (lf 16980549861) (lf 8707908159957497610334) (lf 16980549861) (lf 16980549861))) (node (node (lf 1879244818) (lf 9372080980121890029592) (lf 1879244818) (lf 1879244818)) (node (lf 1564857) (lf 1062958375723958342) (lf 1564857) (lf 1564857)) (node (lf 4649011904371608895518) (lf 8707583863400931000346) (lf 4649011904371608895518) (lf 4649011904371608895518)) (lf 141304358985951)) (node (node (lf 121506840682651) (lf 9371756731943835041836) (lf 121506840682651) (lf 121506840682651)) (node (lf 103916399599773) (lf 7305631303900850290696) (lf 103916399599773) (lf 103916399599773)) (node (lf 130307497681061) (lf 8560181050895361425440) (lf 130307497681061) (lf 130307497681061)) (lf 13087473688)) (node (node (lf 11208532131) (lf 1026938377012543574) (lf 11208532131) (lf 11208532131)) (node (lf 876635) (lf 8559982881516640485388) (lf 876635) (lf 876635)) (node (lf 16980484331) (lf 8117504244514963456060) (lf 16980484331) (lf 16980484331)) (lf 125358554243172))) (node (node (node (lf 2684551177) (lf 136353804124246) (lf 2684551177) (lf 2684551177)) (node (lf 130304812884133) (lf 1071955127135223822) (lf 130304812884133) (lf 130304812884133)) (node (lf 104576584825608357357961242) (lf 6936714440123032567822) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8121032761)) (node (node (lf 204809) (lf 1035937875927810076) (lf 204809) (lf 204809)) (node (lf 4362543145) (lf 1112518865097424988) (lf 4362543145) (lf 4362543145)) (node (lf 6510338081) (lf 8707709964190497603610) (lf 6510338081) (lf 6510338081)) (lf 70926889590881)) (node (node (lf 52229017165839) (lf 9150620983040286703660) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953575611) (lf 8117414143935113560072) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777095) (lf 8707863089876363362336) (lf 131407277777095) (lf 131407277777095)) (lf 17047249022)) (node (node (lf 8412526040113757855906) (lf 9150612004428334268512) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5436465223) (lf 7674584201973245181964) (lf 5436465223) (lf 5436465223)) (node (lf 16040911023) (lf 9445777904215524180028) (lf 16040911023) (lf 16040911023)) (lf 1135043458626453624))) (node (node (node (lf 1155085) (lf 6420223625954293252120) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 990890335050367008) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68176164135002) (lf 9445579720543152078862) (lf 68176164135002) (lf 68176164135002)) (lf 17114816699)) (node (node (lf 87421711769747) (lf 6862999535715749363752) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094124059) (lf 7305541231908302716936) (lf 4094124059) (lf 4094124059)) (node (lf 123710025212065) (lf 8707854079378573721626) (lf 123710025212065) (lf 123710025212065)) (lf 3522857)) (node (node (lf 122608365592719) (lf 963886880570130484) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197744801) (lf 8781587002582412951560) (lf 141300197744801) (lf 141300197744801)) (node (lf 15638257893) (lf 7674737337554715590692) (lf 15638257893) (lf 15638257893)) (lf 878300894926897196)) (node (node (lf 1384489) (lf 806229004821676040) (lf 1384489) (lf 1384489)) (node (lf 786513) (lf 8117459182130410602508) (lf 786513) (lf 786513)) (node (lf 2105581) (lf 8707863110767084290118) (lf 2105581) (lf 2105581)) (lf 94568469331996))))) (node (node (node (node (node (lf 286739) (lf 136350046027806) (lf 286739) (lf 286739)) (node (lf 89464347826474012186542088) (lf 1112503466297262088) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 49483795292178) (lf 9445624755439914237964) (lf 49483795292178) (lf 49483795292178)) (node (lf 2105553) (lf 9445777909713082318918) (lf 2105553) (lf 2105553))) (node (node (lf 95118293049477) (lf 9150341748868272947224) (lf 95118293049477) (lf 95118293049477)) (node (lf 1581231) (lf 891811143516471332) (lf 1581231) (lf 1581231)) (node (lf 139103322218715) (lf 9445624756539425865742) (lf 139103322218715) (lf 139103322218715)) (lf 70926889558125)) (node (node (lf 8043492070650799079562) (lf 8265006128515753967656) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1126004373065261234) (lf 8707493781512778776584) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123709890896033) (lf 9445732849527552720922) (lf 123709890896033) (lf 123709890896033)) (lf 3359031)) (node (node (lf 8191210140627843072142) (lf 116561655889984) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953526433) (lf 8781641045777941495816) (lf 12953526433) (lf 12953526433)) (node (lf 16712016101) (lf 8117504231320823922724) (lf 16712016101) (lf 16712016101)) (lf 1116999921649516590))) (node (node (node (lf 7158066364012550996100) (lf 13423247412) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 891811141905858572) (lf 128105521160329) (lf 128105521160329)) (node (lf 103367511432038389123694614) (lf 8707908114877520871436) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1728691) (lf 8781713142954398154832) (lf 1728691) (lf 1728691))) (node (node (lf 95668115988618) (lf 1144024266716463128) (lf 95668115988618) (lf 95668115988618)) (node (lf 93091568025198314593337380) (lf 936852084572684348) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1826911) (lf 8707908115977032499214) (lf 1826911) (lf 1826911)) (lf 139104127525053)) (node (node (lf 4093911069) (lf 9150620980841263448104) (lf 4093911069) (lf 4093911069)) (node (lf 35738221977629) (lf 6936669400828223897608) (lf 35738221977629) (lf 35738221977629)) (node (lf 8634112179769926238370) (lf 7305757417884556427296) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391859)) (node (node (lf 123705863938201) (lf 139652205445246) (lf 123705863938201) (lf 123705863938201)) (node (lf 114912455614601) (lf 8190993956846249820172) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846266603) (lf 8781695104366632828964) (lf 16846266603) (lf 16846266603)) (lf 1144021520621748288))) (node (node (node (lf 13355786375) (lf 15302459492) (lf 13355786375) (lf 13355786375)) (node (lf 33538124849165) (lf 1112477078420455438) (lf 33538124849165) (lf 33538124849165)) (node (lf 8053850136) (lf 9445426598155821203470) (lf 8053850136) (lf 8053850136)) (node (lf 16443416757) (lf 9445804950002544263272) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268893331) (lf 7084324429206577840156) (lf 10268893331) (lf 10268893331)) (node (lf 1466535) (lf 1044949474772582480) (lf 1466535) (lf 1466535)) (node (lf 1008928926708973726) (lf 7674584209669826576410) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 9445881521099734106302)) (node (node (lf 121506840682637) (lf 116561655726124) (lf 121506840682637) (lf 121506840682637)) (node (lf 7084401006900703232156) (lf 8781370829800298774536) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1062977070778040484) (lf 8191291205416773091360) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 13087752250)) (node (node (lf 24741763391523) (lf 1035951073825439840) (lf 24741763391523) (lf 24741763391523)) (node (lf 1794243) (lf 6936696424625011425292) (lf 1794243) (lf 1794243)) (node (lf 16980484301) (lf 9445669817824467091516) (lf 16980484301) (lf 16980484301)) (lf 1026943873429831776))) (node (node (node (lf 110512261111941) (lf 139653010145376) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449468967) (lf 806234503587856410) (lf 7449468967) (lf 7449468967)) (node (lf 14967070931) (lf 8560027918612425900046) (lf 14967070931) (lf 14967070931)) (lf 1121531563521933496)) (node (node (lf 87971199107208) (lf 1135023664799907868) (lf 87971199107208) (lf 87971199107208)) (node (lf 12416622761) (lf 1062977067421630568) (lf 12416622761) (lf 12416622761)) (node (lf 8657838173) (lf 8707755000186771390490) (lf 8657838173) (lf 8657838173)) (lf 141304224751809)) (node (node (lf 105014166282395) (lf 1117009267498352686) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325087) (lf 9445579717244617195528) (lf 12819325087) (lf 12819325087)) (node (lf 9076843046387410583718) (lf 9445777888822361391136) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 878304192388087836)) (node (node (lf 1368103) (lf 9372063005305799114848) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 8781388846397831544844) (lf 7449731143) (lf 7449731143)) (node (lf 16040960209) (lf 8191291226307494019142) (lf 16040960209) (lf 16040960209)) (lf 86871619387416)))) (node (node (node (node (lf 1335429) (lf 126455112319016) (lf 1335429) (lf 1335429)) (node (lf 92919941079177) (lf 999897532694511624) (lf 92919941079177) (lf 92919941079177)) (node (lf 14698602707) (lf 8707800028486463782924) (lf 14698602707) (lf 14698602707)) (node (lf 2056437) (lf 8191345275000580702288) (lf 2056437) (lf 2056437))) (node (node (lf 918820095354028164) (lf 7084324427007554584600) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 105564794618024) (lf 1112511164757819428) (lf 105564794618024) (lf 105564794618024)) (node (lf 123709890928797) (lf 8707800029585975410702) (lf 123709890928797) (lf 123709890928797)) (lf 68726792364093)) (node (node (lf 1286173) (lf 1026930677478359080) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 5903597689503081414664) (lf 1548349) (lf 1548349)) (node (lf 1013431976714698912) (lf 8781713113267584204826) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3440955)) (node (node (lf 35736342749209) (lf 8486466149786613104704) (lf 35736342749209) (lf 35736342749209)) (node (lf 9445602264933595545760) (lf 9445732839631948070920) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16712016073) (lf 8781587017975575740452) (lf 16712016073) (lf 16712016073)) (lf 1026927929504596020))) (node (node (node (lf 90169349832837) (lf 105565599039546) (lf 90169349832837) (lf 90169349832837)) (node (lf 31888924573730) (lf 936825696293617676) (lf 31888924573730) (lf 31888924573730)) (node (lf 1108007568553951382) (lf 9445795892225754628108) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131061) (lf 8707863122861712195676) (lf 8121131061) (lf 8121131061))) (node (node (lf 221203) (lf 1117009266021957656) (lf 221203) (lf 221203)) (node (lf 9002857885867424759972) (lf 1071960077420576828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825498701855) (lf 9445795893325266255886) (lf 69825498701855) (lf 69825498701855)) (lf 9445872513899808129212)) (node (node (lf 51131384602653) (lf 9372080988917983051816) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723839311901) (lf 8191047997842755108872) (lf 68723839311901) (lf 68723839311901)) (node (lf 6778806309) (lf 8560136014899087638560) (lf 6778806309) (lf 6778806309)) (lf 3408249)) (node (node (lf 1008894837821505688) (lf 1117015866312949856) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 114362699792520) (lf 9445372553860781031436) (lf 114362699792520) (lf 114362699792520)) (node (lf 1941613) (lf 9445804912619148918820) (lf 1941613) (lf 1941613)) (lf 125357748936804))) (node (node (node (lf 13355901063) (lf 17047289982) (lf 13355901063) (lf 13355901063)) (node (lf 12684992677) (lf 990869989521514510) (lf 12684992677) (lf 12684992677)) (node (lf 8255152219) (lf 7674566188674247294990) (lf 8255152219) (lf 8255152219)) (lf 974935)) (node (node (lf 10671546515) (lf 7084360458003596869660) (lf 10671546515) (lf 10671546515)) (node (lf 1368215) (lf 1112518864292118608) (lf 1368215) (lf 1368215)) (node (lf 1843297) (lf 8781388854094412939290) (lf 1843297) (lf 1843297)) (lf 2105473)) (node (node (lf 990879889489084556) (lf 8412724198492798189612) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9298023808193998979228) (lf 8117306057544056471560) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892455) (lf 9445669802431304302624) (lf 1892455) (lf 1892455)) (lf 14362894422)) (node (node (lf 55528894308389) (lf 1135032464651026532) (lf 55528894308389) (lf 55528894308389)) (node (lf 1053962173263921290) (lf 8191075021639542636556) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 1957999) (lf 8781641074365243818044) (lf 1957999) (lf 1957999)) (lf 1135030264486920288))) (node (node (node (lf 900812293645844612) (lf 138555109113976) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11745419407) (lf 1071955127940530202) (lf 11745419407) (lf 11745419407)) (node (lf 16846119067) (lf 7305757407988951777294) (lf 16846119067) (lf 16846119067)) (lf 8389615675)) (node (node (lf 101165808427144) (lf 8264916056523206393896) (lf 101165808427144) (lf 101165808427144)) (node (lf 16711688377) (lf 1112519965682810988) (lf 16711688377) (lf 16711688377)) (node (lf 70925010313249) (lf 8191291202118238208026) (lf 70925010313249) (lf 70925010313249)) (lf 3547567)) (node (node (lf 105014166282383) (lf 9371972905825460846638) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325151) (lf 8707754990291166740488) (lf 17114325151) (lf 17114325151)) (node (lf 66527500755045) (lf 7674692301558441803812) (lf 66527500755045) (lf 66527500755045)) (lf 878296496611885096)) (node (node (lf 15503532199) (lf 9372081021903331885156) (lf 15503532199) (lf 15503532199)) (node (lf 7449731087) (lf 8117414146134136815628) (lf 7449731087) (lf 7449731087)) (node (lf 17248936145) (lf 9445669823322025230406) (lf 17248936145) (lf 17248936145)) (lf 13423018008)))) (node (node (node (node (lf 1335431) (lf 102266124582956) (lf 1335431) (lf 1335431)) (node (lf 12416524453) (lf 1112518859460280328) (lf 12416524453) (lf 12416524453)) (node (lf 16376307922) (lf 8560280119092047478796) (lf 16376307922) (lf 16376307922)) (node (lf 2056439) (lf 9445723872015111913552) (lf 2056439) (lf 2056439))) (node (node (lf 1171471) (lf 9297933715856727310360) (lf 1171471) (lf 1171471)) (node (lf 1482931) (lf 1112516662316040228) (lf 1482931) (lf 1482931)) (node (lf 139103053717661) (lf 8560280120191559106574) (lf 139103053717661) (lf 139103053717661)) (lf 139105067180253)) (node (node (lf 51129505521691) (lf 1008922876038610984) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723839311931) (lf 7674485120582419595272) (lf 68723839311931) (lf 68723839311931)) (node (lf 6913040483) (lf 7305649331493499338784) (lf 6913040483) (lf 6913040483)) (lf 3547567)) (node (node (lf 432380750814478360) (lf 9371954901322555981888) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 1630279) (lf 9445804897225986129928) (lf 1630279) (lf 1630279)) (node (lf 9150634525732254580904) (lf 8707854084876131860516) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 109964250579008))) (node (node (node (lf 2617319431) (lf 138550948364346) (lf 2617319431) (lf 2617319431)) (node (lf 58278008963106) (lf 1112511163147206668) (lf 58278008963106) (lf 58278008963106)) (node (lf 8120967255) (lf 6936669404126758780942) (lf 8120967255) (lf 8120967255)) (node (lf 16712114405) (lf 8781695135152958406748) (lf 16712114405) (lf 16712114405))) (node (node (lf 945853788618670227) (lf 9150593950447406153752) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 466983) (lf 1112510067527876678) (lf 466983) (lf 466983)) (node (lf 4649011904371877396558) (lf 7674566195271317061658) (lf 4649011904371877396558) (lf 4649011904371877396558)) (lf 70927023726687)) (node (node (lf 51131384569869) (lf 8264952087519248678956) (lf 51131384569869) (lf 51131384569869)) (node (lf 2361457992901419434012) (lf 9445426594857286320136) (lf 2361457992901419434012) (lf 2361457992901419434012)) (node (lf 7852630117) (lf 7674737335355692335136) (lf 7852630117) (lf 7852630117)) (lf 3539325)) (node (node (lf 1008911880453062808) (lf 1117019164847833190) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 127557309112456) (lf 7305604284502109274124) (lf 127557309112456) (lf 127557309112456)) (node (lf 558506284292014124) (lf 8707755018878469062716) (lf 558506284292014124) (lf 558506284292014124)) (lf 117661972848726))) (node (node (node (lf 1610686470) (lf 16644735096) (lf 1610686470) (lf 1610686470)) (node (lf 15906349229) (lf 1044933529370951694) (lf 15906349229) (lf 15906349229)) (node (lf 6376087579) (lf 8707583856803861233678) (lf 6376087579) (lf 6376087579)) (lf 2023639)) (node (node (lf 1253401) (lf 900825489059872796) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 999920075568562268) (lf 1515577) (lf 1515577)) (node (lf 53332690051105) (lf 8117414153830718210074) (lf 53332690051105) (lf 53332690051105)) (lf 70927023808609)) (node (node (lf 1302559) (lf 9150611975841031946284) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 8781388844198808289288) (lf 4228341791) (lf 4228341791)) (node (lf 61029808365639) (lf 8781641058972081029152) (lf 61029808365639) (lf 61029808365639)) (lf 15436636262)) (node (node (lf 450388552724029474) (lf 9150621006130030886998) (lf 450388552724029474) (lf 450388552724029474)) (node (lf 15906611405) (lf 9445453618654073847820) (lf 15906611405) (lf 15906611405)) (node (lf 567514583058202670) (lf 9445732868219250393148) (lf 567514583058202670) (lf 567514583058202670)) (lf 1135032463510175844))) (node (node (node (lf 1155211) (lf 900805697581842456) (lf 1155211) (lf 1155211)) (node (lf 16040452239) (lf 891811143248035872) (lf 16040452239) (lf 16040452239)) (node (lf 53332555816989) (lf 8560136005003482988558) (lf 53332555816989) (lf 53332555816989)) (lf 16980598971)) (node (node (lf 405340461017030674) (lf 9297933724652820332584) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 9150449853405299277976) (lf 5903588682303826657288) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010214945) (lf 9445669799132769419290) (lf 70925010214945) (lf 70925010214945)) (lf 3408169)) (node (node (lf 105014032031887) (lf 9297996781644673400884) (lf 105014032031887) (lf 105014032031887)) (node (lf 11806492703664705568800) (lf 8191291192222633558024) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 65977744932964) (lf 8707709969688055742500) (lf 65977744932964) (lf 65977744932964)) (lf 1026927928699289640)) (node (node (lf 15503581351) (lf 806221308240166920) (lf 15503581351) (lf 15503581351)) (node (lf 663630) (lf 8781496932788888633356) (lf 663630) (lf 663630)) (node (lf 15906709713) (lf 8781641079862801956934) (lf 15906709713) (lf 15906709713)) (lf 138548666662936)))) (node (node (node (node (lf 1597579) (lf 13423198254) (lf 1597579) (lf 1597579)) (node (lf 128104447385737) (lf 1112473779751305228) (lf 128104447385737) (lf 128104447385737)) (node (lf 6376054867) (lf 8560289126291302236172) (lf 6376054867) (lf 6376054867)) (node (lf 2056403) (lf 9445732879214366670928) (lf 2056403) (lf 2056403))) (node (node (lf 351306061715726342) (lf 9371810764144247308312) (lf 351306061715726342) (lf 351306061715726342)) (node (lf 1482805) (lf 1112519960850972708) (lf 1482805) (lf 1482805)) (node (lf 9298167940976811344028) (lf 8560289127390813863950) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224653501)) (node (node (lf 33537051025421) (lf 9150593959243499175976) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064438813) (lf 8707502788712033533960) (lf 33539064438813) (lf 33539064438813)) (node (lf 15772459235) (lf 8560027928508030550048) (lf 15772459235) (lf 15772459235)) (lf 3514795)) (node (node (lf 106113677910169) (lf 125358554284132) (lf 106113677910169) (lf 106113677910169)) (node (lf 963880284776317062) (lf 6936615359831718608908) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8255299691) (lf 8707863092075386617892) (lf 8255299691) (lf 8255299691)) (lf 1035935129564659776))) (node (node (node (lf 4765048839) (lf 136352327729216) (lf 4765048839) (lf 4765048839)) (node (lf 7315234853) (lf 1112519959240359948) (lf 7315234853) (lf 7315234853)) (node (lf 8053850198) (lf 8191048001141289992206) (lf 8053850198) (lf 8053850198)) (node (lf 16980549845) (lf 9445777922907221852254) (lf 16980549845) (lf 16980549845))) (node (node (lf 3489857554) (lf 900812294920142876) (lf 3489857554) (lf 3489857554)) (node (lf 1515687) (lf 1112518863621029958) (lf 1515687) (lf 1515687)) (node (lf 123710025162911) (lf 8781370839695903424538) (lf 123710025162911) (lf 123710025162911)) (lf 141304358887647)) (node (node (lf 103914386186381) (lf 7084387488397454164012) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557138589) (lf 7674566185375712411656) (lf 106115557138589) (lf 106115557138589)) (node (lf 134705812644005) (lf 8707755003485306273824) (lf 134705812644005) (lf 134705812644005)) (lf 13087506460)) (node (node (lf 15235063971) (lf 1117010369560117334) (lf 15235063971) (lf 15235063971)) (node (lf 7114276942) (lf 8707556834106585333772) (lf 7114276942) (lf 7114276942)) (node (lf 139104127639781) (lf 8191291220809935880252) (lf 139104127639781) (lf 139104127639781)) (lf 136353670520952))) (node (node (node (lf 92919001325703) (lf 139652339056726) (lf 92919001325703) (lf 92919001325703)) (node (lf 130303739076749) (lf 1112519959374577678) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967087323) (lf 7305649321597894688782) (lf 14967087323) (lf 14967087323)) (lf 113643749955258445950943288)) (node (node (lf 2214797321) (lf 1117002669220626460) (lf 2214797321) (lf 2214797321)) (node (lf 8120705081) (lf 1044957171353976926) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329681) (lf 8781496940485470027802) (lf 70925010329681) (lf 70925010329681)) (lf 70926889590849)) (node (node (lf 52228882915343) (lf 9371981911925203976236) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575599) (lf 8191201120230085984264) (lf 12953575599) (lf 12953575599)) (node (lf 128108608413863) (lf 8781650066171335786528) (lf 128108608413863) (lf 128108608413863)) (lf 116561320017944)) (node (node (lf 8412490009117514285188) (lf 9298185957018279116896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6376005711) (lf 8117306059743079727116) (lf 6376005711) (lf 6376005711)) (node (lf 17114718383) (lf 8781713131959281877052) (lf 17114718383) (lf 17114718383)) (lf 1144050654123114616))) (node (node (node (lf 229389) (lf 6641584554839210524696) (lf 229389) (lf 229389)) (node (lf 11745468585) (lf 1062947929088426016) (lf 11745468585) (lf 11745468585)) (node (lf 52782799994908) (lf 8117459183229922230286) (lf 52782799994908) (lf 52782799994908)) (lf 16846250171)) (node (node (lf 102815008792731) (lf 7084360464600666636328) (lf 102815008792731) (lf 102815008792731)) (node (lf 8254890043) (lf 7674476113383164837896) (lf 8254890043) (lf 8254890043)) (node (lf 141302345490641) (lf 8781641055673546145818) (lf 141302345490641) (lf 141302345490641)) (lf 3440943)) (node (node (lf 7010483411371519295630) (lf 1026937275353432116) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953559225) (lf 9445669789237164769288) (lf 12953559225) (lf 12953559225)) (node (lf 128108608659657) (lf 8117459195324550135844) (lf 128108608659657) (lf 128108608659657)) (lf 878304193461829676)) (node (node (lf 31338833158153) (lf 806232303356608520) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027432137) (lf 8191246158425383026700) (lf 14027432137) (lf 14027432137)) (node (lf 1941713) (lf 8781650087062056714310) (lf 1941713) (lf 1941713)) (lf 102265050841116))))) (node (node (node (node (node (lf 2281848838) (lf 139648580960286) (lf 2281848838) (lf 2281848838)) (node (lf 10920940896786378440712) (lf 990866690986631176) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14430150867) (lf 8117504218126684389388) (lf 14430150867) (lf 14430150867)) (node (lf 1153052362330144976) (lf 8781713137456840015942) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 112711552835717) (lf 9371702677753190219800) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417385) (lf 936847139790258212) (lf 1417385) (lf 1417385)) (node (lf 139103053766869) (lf 8117504219226196017166) (lf 139103053766869) (lf 139103053766869)) (lf 70926889492573)) (node (node (lf 8043618172539944263818) (lf 9150449844055423057960) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9224227824150620029082) (lf 8781280757807751200776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345474209) (lf 8707908122574102265882) (lf 141302345474209) (lf 141302345474209)) (lf 3408183)) (node (node (lf 8191210140077751713934) (lf 1008916280579457088) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559289) (lf 9445723832432693313544) (lf 17248559289) (lf 17248559289)) (node (lf 15638241481) (lf 8191291207615796346916) (lf 15638241481) (lf 15638241481)) (lf 1135014320159031342))) (node (node (node (lf 9463472261) (lf 125356405981236) (lf 9463472261) (lf 9463472261)) (node (lf 8560118005452542083208) (lf 1112497969007476748) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 122609976631495) (lf 8781695091172493295628) (lf 122609976631495) (lf 122609976631495)) (node (lf 9224480056518695862450) (lf 9445795929609149972560) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 783713206178758790) (lf 963886878691082264) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103916265447589) (lf 1044938479656304700) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825498701915) (lf 8781695092272004923406) (lf 69825498701915) (lf 69825498701915)) (lf 9445872513900345131228)) (node (node (lf 6241394717) (lf 9298194933431208296488) (lf 6241394717) (lf 6241394717)) (node (lf 68723839311925) (lf 7305604282303086018568) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876069) (lf 7674692299359418548256) (lf 1876069) (lf 1876069)) (lf 3424627)) (node (node (lf 123708011454621) (lf 1035945575461994582) (lf 123708011454621) (lf 123708011454621)) (node (lf 128106595147913) (lf 8559928838321111941132) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943843) (lf 9445777891021384646692) (lf 16040943843) (lf 16040943843)) (lf 14228717763))) (node (node (node (lf 10134610055) (lf 15436677222) (lf 10134610055) (lf 10134610055)) (node (lf 59927477723173) (lf 846754799298174990) (lf 59927477723173) (lf 59927477723173)) (node (lf 1794139) (lf 6051252710184853962766) (lf 1794139) (lf 1794139)) (node (lf 991351) (lf 9445804952201567518828) (lf 991351) (lf 991351))) (node (node (lf 10671562903) (lf 900815593455075356) (lf 10671562903) (lf 10671562903)) (node (lf 1466519) (lf 1062963868517138483) (lf 1466519) (lf 1466519)) (node (lf 1144037465621479582) (lf 8191093043734633545754) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 9445881521099733975230)) (node (node (lf 121508719763613) (lf 1035937877001551916) (lf 121508719763613) (lf 121508719763613)) (node (lf 9298023808194401697964) (lf 6936714436824497684488) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1099005867797004452) (lf 8560226086891635212320) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 13087801408)) (node (node (lf 29140078338083) (lf 1117015867118256224) (lf 29140078338083) (lf 29140078338083)) (node (lf 1925315) (lf 7305631306099873546252) (lf 1925315) (lf 1925315)) (node (lf 16980484269) (lf 8191345264005464424508) (lf 16980484269) (lf 16980484269)) (lf 1035951072684589152))) (node (node (node (lf 110512261243017) (lf 126459138850916) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449468943) (lf 891811142845382682) (lf 7449468943) (lf 7449468943)) (node (lf 16846151899) (lf 8707601871202370748430) (lf 16846151899) (lf 16846151899)) (lf 1153058410315186360)) (node (node (lf 101165808427158) (lf 8486511165991677591580) (lf 101165808427158) (lf 101165808427158)) (node (lf 12416622745) (lf 1071984266676387944) (lf 12416622745) (lf 12416622745)) (node (lf 6510321697) (lf 8781541976481743814682) (lf 6510321697) (lf 6510321697)) (lf 17249050817)) (node (node (lf 122606352326811) (lf 9150593962542034059310) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114325179) (lf 7674737322161552801800) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266164902) (lf 8781713116566119088160) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 116561320050716)) (node (node (lf 3154452519) (lf 9372081019704308629600) (lf 3154452519) (lf 3154452519)) (node (lf 5302181903) (lf 9445471633052583362572) (lf 5302181903) (lf 5302181903)) (node (lf 1958125) (lf 8560226107782356140102) (lf 1958125) (lf 1958125)) (lf 92369177608216)))) (node (node (node (node (lf 1597573) (lf 136350717116456) (lf 1597573) (lf 1597573)) (node (lf 11342766217) (lf 1062924286098300936) (lf 11342766217) (lf 11342766217)) (node (lf 14430134419) (lf 8781587004781436207116) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 8560280156475442823248) (lf 2007267) (lf 2007267))) (node (node (lf 918828891447050372) (lf 900814493674995736) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 434227) (lf 1044925280483172388) (lf 434227) (lf 434227)) (node (lf 139103322218701) (lf 8781587005880947834894) (lf 139103322218701) (lf 139103322218701)) (lf 114852675792889672658419772)) (node (node (lf 2214830107) (lf 1035937876733116456) (lf 2214830107) (lf 2214830107)) (node (lf 35738222026805) (lf 6051171642093026263048) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564941984) (lf 9445795899922336022554) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3506491)) (node (node (lf 53330676293663) (lf 8412724209487914467392) (lf 53330676293663) (lf 53330676293663)) (node (lf 1630403) (lf 8707908112678497615880) (lf 1630403) (lf 1630403)) (node (lf 16712016041) (lf 9445669804630327558180) (lf 16712016041) (lf 16712016041)) (lf 1135014320561684532))) (node (node (node (lf 1105927) (lf 14228602938) (lf 1105927) (lf 1105927)) (node (lf 58277203640354) (lf 1112503466565697548) (lf 58277203640354) (lf 58277203640354)) (node (lf 1108003719927611542) (lf 9445804899425009385484) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566517) (lf 8781650099156684619868) (lf 8389566517) (lf 8389566517))) (node (node (lf 679955) (lf 8265105198911463276568) (lf 679955) (lf 679955)) (node (lf 1098981675520925874) (lf 936857586157355078) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 69825364451415) (lf 9445804900524521013262) (lf 69825364451415) (lf 69825364451415)) (lf 9335178535360133824700)) (node (node (lf 4093878285) (lf 8412499018511429255212) (lf 4093878285) (lf 4093878285)) (node (lf 33538661785629) (lf 8559982879317617229832) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315726437) (lf 8707709967489032486944) (lf 7315726437) (lf 7315726437)) (lf 3449251)) (node (node (lf 8265006124671624773784) (lf 1135030264822464608) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1044949476249747592) (lf 5903651734897633214476) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68177036656740) (lf 7674737350748855124028) (lf 68177036656740) (lf 68177036656740)) (lf 126457260564582))) (node (node (node (lf 13356032135) (lf 14363033686) (lf 13356032135) (lf 13356032135)) (node (lf 11611185293) (lf 990869991333789710) (lf 11611185293) (lf 11611185293)) (node (lf 6241869851) (lf 8117288046444081840142) (lf 6241869851) (lf 6241869851)) (lf 2040055)) (node (node (lf 14429642899) (lf 954862087518453788) (lf 14429642899) (lf 14429642899)) (node (lf 2023591) (lf 1071971072536854608) (lf 2023591) (lf 2023591)) (node (lf 6510338141) (lf 9445471640749164757018) (lf 6510338141) (lf 6510338141)) (lf 70927023841401)) (node (node (lf 990895282853224602) (lf 8486511174787770613804) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4362592303) (lf 8191093033839028895752) (lf 4362592303) (lf 4362592303)) (node (lf 61029942616163) (lf 8191345248612301635616) (lf 61029942616163) (lf 61029942616163)) (lf 15033524320)) (node (node (lf 55528894341157) (lf 8486511197877514797142) (lf 55528894341157) (lf 55528894341157)) (node (lf 14832771277) (lf 8560009903114404757516) (lf 14832771277) (lf 14832771277)) (node (lf 69826438291503) (lf 9445723861019995635772) (lf 69826438291503) (lf 69826438291503)) (lf 1144037459983581280))) (node (node (node (lf 7379454317793297612932) (lf 139654620758136) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040452263) (lf 806234503990509600) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956933029675162) (lf 7674692289463813898254) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114833147)) (node (node (lf 32437673631771) (lf 8412490009113151242280) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416524441) (lf 1153051258992459884) (lf 12416524441) (lf 12416524441)) (node (lf 8657838161) (lf 8560226083593100328986) (lf 8657838161) (lf 8657838161)) (lf 3383707)) (node (node (lf 122606352326799) (lf 9150620984139798331438) (lf 122606352326799) (lf 122606352326799)) (node (lf 1581121) (lf 8781541966586139164680) (lf 1581121) (lf 1581121)) (node (lf 57731273498665) (lf 8117414159328276348964) (lf 57731273498665) (lf 57731273498665)) (lf 878300894658461736)) (node (node (lf 11745419427) (lf 9298276032309361573990) (lf 11745419427) (lf 11745419427)) (node (lf 1712209) (lf 8191201122429109239820) (lf 1712209) (lf 1712209)) (node (lf 2105583) (lf 8191345269503022563398) (lf 2105583) (lf 2105583)) (lf 14228324376)))) (node (node (node (node (lf 1597575) (lf 105564659515436) (lf 1597575) (lf 1597575)) (node (lf 11342749833) (lf 1071955126732570632) (lf 11342749833) (lf 11342749833)) (node (lf 134155184283858) (lf 8707854071681992327180) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023651) (lf 8560289163674697580624) (lf 2023651) (lf 2023651))) (node (node (lf 42882966872070) (lf 9371720692151699734552) (lf 42882966872070) (lf 42882966872070)) (node (lf 1532083) (lf 1062947929356861476) (lf 1532083) (lf 1532083)) (node (lf 139103053652125) (lf 8707854072781503954958) (lf 139103053652125) (lf 139103053652125)) (lf 139105067049149)) (node (node (lf 1946378253) (lf 1026937274548125736) (lf 1946378253) (lf 1946378253)) (node (lf 33539064504365) (lf 8117206978352254140424) (lf 33539064504365) (lf 33539064504365)) (node (lf 7181492323) (lf 7674584212968361459744) (lf 7181492323) (lf 7181492323)) (lf 3408215)) (node (node (lf 88521357631641) (lf 9298185939426093072448) (lf 88521357631641) (lf 88521357631641)) (node (lf 56080865017927) (lf 5682236762817187397644) (lf 56080865017927) (lf 56080865017927)) (node (lf 1925227) (lf 8781641061171104284708) (lf 1925227) (lf 1925227)) (lf 116561320345664))) (node (node (node (lf 4764803079) (lf 13423345728) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 1044933529236733964) (lf 1417261) (lf 1417261)) (node (lf 6510272537) (lf 7305604285601620901902) (lf 6510272537) (lf 6510272537)) (node (lf 16712114389) (lf 8781713149551467921500) (lf 16712114389) (lf 16712114389))) (node (node (lf 3557007385) (lf 9371954879332323426328) (lf 3557007385) (lf 3557007385)) (node (lf 93696104730989123072213014) (lf 999907980940656710) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 3542202753600629358622) (lf 8117288053041151606810) (lf 3542202753600629358622) (lf 3542202753600629358622)) (lf 69827243663455)) (node (node (lf 88521223397517) (lf 9150395803058917769260) (lf 88521223397517) (lf 88521223397517)) (node (lf 4575080794195117834268) (lf 6051252706886319079432) (lf 4575080794195117834268) (lf 4575080794195117834268)) (node (lf 7315693605) (lf 8117459193125526880288) (lf 7315693605) (lf 7315693605)) (lf 3383707)) (node (node (lf 1335331) (lf 1135033563357347942) (lf 1335331) (lf 1335331)) (node (lf 745551) (lf 7674539165976971395084) (lf 745551) (lf 745551)) (node (lf 68177036607532) (lf 8781541995173441486908) (lf 68177036607532) (lf 68177036607532)) (lf 123159530528864))) (node (node (node (lf 2684428294) (lf 17047388286) (lf 2684428294) (lf 2684428294)) (node (lf 15906218125) (lf 1062947927880466446) (lf 15906218125) (lf 15906218125)) (node (lf 6107586587) (lf 8781370833098833657870) (lf 6107586587) (lf 6107586587)) (lf 8121131113)) (node (node (lf 2214797321) (lf 116561655595036) (lf 2214797321) (lf 2214797321)) (node (lf 3825639465) (lf 1112511168515915868) (lf 3825639465) (lf 3825639465)) (node (lf 6510338129) (lf 8191201130125690634266) (lf 6510338129) (lf 6510338129)) (lf 70927023808577)) (node (node (lf 18144022454287) (lf 9298185928430976794668) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228243487) (lf 7305757404690416893960) (lf 4228243487) (lf 4228243487)) (node (lf 61029808136231) (lf 9445723845626832846880) (lf 61029808136231) (lf 61029808136231)) (lf 16644595832)) (node (node (lf 450388552992464930) (lf 9298194958719975735382) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 14832738445) (lf 6936714439023520940044) (lf 14832738445) (lf 14832738445)) (node (lf 17114718443) (lf 8707908141265799938108) (lf 17114718443) (lf 17114718443)) (lf 1117019164512288870))) (node (node (node (lf 1171595) (lf 954848893110288408) (lf 1171595) (lf 1171595)) (node (lf 131403384938639) (lf 1112497970349654048) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725718605853) (lf 8707709957593427836942) (lf 68725718605853) (lf 68725718605853)) (lf 17114816747)) (node (node (lf 405355854179819538) (lf 9371720700947792756776) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 1531963) (lf 6051162634893771505672) (lf 1531963) (lf 1531963)) (node (lf 123710025212113) (lf 8191345245313766752282) (lf 123710025212113) (lf 123710025212113)) (lf 3424553)) (node (node (lf 122606218076303) (lf 9298023803242437673012) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575585) (lf 8560226073697495678984) (lf 12953575585) (lf 12953575585)) (node (lf 57731206381608) (lf 8781496945983028166692) (lf 57731206381608) (lf 57731206381608)) (lf 1116999921246863400)) (node (node (lf 15503515783) (lf 630578722608611336) (lf 15503515783) (lf 15503515783)) (node (lf 6443114574) (lf 9445579719443640451084) (lf 6443114574) (lf 6443114574)) (node (lf 1941737) (lf 9445723866517553774662) (lf 1941737) (lf 1941737)) (lf 139648178307096)))) (node (node (node (node (lf 1335443) (lf 136351119769646) (lf 1335443) (lf 1335443)) (node (lf 12416524425) (lf 806232303625043980) (lf 12416524425) (lf 12416524425)) (node (lf 6376054855) (lf 8707863078881247084556) (lf 6376054855) (lf 6376054855)) (node (lf 2056371) (lf 8707908152260916215888) (lf 2056371) (lf 2056371))) (node (node (lf 783713206178758790) (lf 116561655562264) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4094107701) (lf 1153019921904435236) (lf 4094107701) (lf 4094107701)) (node (lf 9298167940976811278492) (lf 8707863079980758712334) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304224522429)) (node (node (lf 51129237069837) (lf 9298167911833444024360) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860077) (lf 8781289765007005958152) (lf 68723570860077) (lf 68723570860077)) (node (lf 15369789603) (lf 8707601881097975398432) (lf 15369789603) (lf 15369789603)) (lf 3539303)) (node (node (lf 123705863954585) (lf 126458065911910) (lf 123705863954585) (lf 123705863954585)) (node (lf 1035937878814244998) (lf 7305550241306580729868) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909419) (lf 8781650068370359042084) (lf 909419) (lf 909419)) (lf 1116998270033264704))) (node (node (node (lf 9597689991) (lf 138551351017536) (lf 9597689991) (lf 9597689991)) (node (lf 4094009357) (lf 1153019920293822476) (lf 4094009357) (lf 4094009357)) (node (lf 6443155480) (lf 8559982882616152113166) (lf 6443155480) (lf 6443155480)) (node (lf 16980549813) (lf 8781713150650979549278) (lf 16980549813) (lf 16980549813))) (node (node (lf 3489890322) (lf 954855490448588828) (lf 3489890322) (lf 3489890322)) (node (lf 1515671) (lf 1153030368271532102) (lf 1515671) (lf 1515671)) (node (lf 122610245099679) (lf 9445453626350655242266) (lf 122610245099679) (lf 122610245099679)) (lf 141304358756543)) (node (node (lf 121506572230797) (lf 9297996777246626889772) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472877) (lf 8117288043145546956808) (lf 139101174472877) (lf 139101174472877)) (node (lf 134706081079461) (lf 8781541979780278698016) (lf 134706081079461) (lf 134706081079461)) (lf 13087522846)) (node (node (lf 15235080355) (lf 1135024768069632086) (lf 15235080355) (lf 15235080355)) (node (lf 1679555) (lf 8781343810401557757964) (lf 1679555) (lf 1679555)) (node (lf 16980484325) (lf 8560226102284798001212) (lf 16980484325) (lf 16980484325)) (lf 138552693776508))) (node (node (node (lf 110511187370119) (lf 125359358771296) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304812884109) (lf 1152999578522771470) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832853203) (lf 7674584203072756809742) (lf 14832853203) (lf 14832853203)) (lf 1153058410315284712)) (node (node (lf 88520954929289) (lf 1008922875233304604) (lf 88520954929289) (lf 88520954929289)) (node (lf 3825541145) (lf 1112516666208354398) (lf 3825541145) (lf 3825541145)) (node (lf 53332689952801) (lf 9445579727140221845530) (lf 53332689952801) (lf 53332689952801)) (lf 70926889394241)) (node (node (lf 86441664369572614550798358) (lf 8412580084404233699374) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953575583) (lf 8560136001704948105224) (lf 12953575583) (lf 12953575583)) (node (lf 131407143297191) (lf 9445732852826087604256) (lf 131407143297191) (lf 131407143297191)) (lf 1026927927625547800)) (node (node (lf 8412526037914533249156) (lf 9150621011627589025888) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7449747535) (lf 8191093036038052151308) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994799) (lf 9445795918614033694780) (lf 131407411994799) (lf 131407411994799)) (lf 1144050657881211000))) (node (node (node (lf 360461) (lf 7084306412609045069848) (lf 360461) (lf 360461)) (node (lf 12953444525) (lf 1112518861070893088) (lf 12953444525) (lf 12953444525)) (node (lf 558499136593936412) (lf 8191246159524894654478) (lf 558499136593936412) (lf 558499136593936412)) (lf 16846119099)) (node (node (lf 102814874558611) (lf 9297969753449839362088) (lf 102814874558611) (lf 102814874558611)) (node (lf 94905178124558541550665754) (lf 8117197971152999383048) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025113761) (lf 8560289133987883630618) (lf 123710025113761) (lf 123710025113761)) (lf 3391797)) (node (node (lf 8191075032088930599054) (lf 9298023806540972556346) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557171361) (lf 8191345235418162102280) (lf 106115557171361) (lf 106115557171361)) (node (lf 16712016103) (lf 8560181053094384680996) (lf 16712016103) (lf 16712016103)) (lf 1026927928967725100)) (node (node (lf 57727112224777) (lf 806234502379896840) (lf 57727112224777) (lf 57727112224777)) (node (lf 15101206733) (lf 8560181039900245147660) (lf 15101206733) (lf 15101206733)) (node (lf 17248886993) (lf 9445732873716808532038) (lf 17248886993) (lf 17248886993)) (lf 14228357148))))))
set_option maxRecDepth 524288 in
private def p29704 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b2632886c8816b0a6c05a42af852a0aba2b2c6530ac9392e3298e4a8ad3194c2b445618ca61582724c6531c91158e32985628acf194c2b3439d871e0e72292c3930a49070614c81c0814301dc050408f80ea023a046c0750119088632a82208857195421544338caa10ca216c655085910c632a84309d8718647614f6b8486045c0414f698b3639aa7b3c6590af13d966378b591ec7036c7b0c03100a93cfe2308f3e9e8737047a18f5717d53d7e070821f00d13d761368e7a813f01dc0b186b10362004c0588377070a027c7adc26d05a53d6635a85d49d6b117427d8eb49e8701d41eb81451e853d5e7a58dc09eab107c1cc4f439d9a02440158f429ea7045c6694f5182ce131216fc1e705bd3d3e124807e9e9b015404b80d502aa06b27a3c0411e8d3d2e121807e9e9313bc1f84f4780860b4a766c07507ae3b32382c5990ba90b7e02b805505be1c127a2c24301053d0e11b8e5d9ada14dc39b490380ea0f5c0a2890284ef036c02a4073844601c6038800900e5078e15b86091cba1c1a0edc1e3001a076a051c077009209dc0514f4182e60b4a79fc45f0c4d3cf600280f69e073c0c1f183e51c35089611282d28e170adc38a870a925701dc234817712553cee01b8f329e73118c1e64e4d852e3932496c45d093524ae08280130141247e495891f0daa24b277fc68b1dfd3cde1d884029e6b196460e4307852e0d941834f3381ba015241cc84110721b5441e4f3189da11fa797c297060d3cb60978133180d3c8e0048f229e57035405d4f29880e189a392c7250c113c8679080f69e4f0bec5944f25802a0772791c01503b11bc638e86f09e4300141194f1f8a4e16c278ec4e708f93c6e0638ea89e33005c1e64f17825e020276fc13500f93a1676f86bd098619547424f1581b202ea217c4c30caa03442174f13815a03da776c0db00b53b2e03b8ecb098a02842038eec860b0a5c1824e9d88ba3a72788c03f004e01b239ac6550e693c3e06b8f0d815a02ea785c02f00a9029603b80a49e130bec07b4f07893e3c1608680809e0737f46f583e91bc937f61ef83dd1bf93c0605680b89dff13944e44efd879e14142014ebd8a023af2360c6c1098d3bee01480e1043601ca77cc48907993bde33a83049deb0e4c3134903804e023247fc903061e23fa779c4d308fd3bc608e80809ddf00fc7394eed808e10ba775c655085d3ba603b8ecf00120282773c4f107f53b961318ee385f608c2770c45d098d3b7e22e86bd09f2131a76ec4e907f53b6e27a83fa9db318f43544ed380ea3b4a76bc0771da53b5627783fa9da700fc0504ed182520202767c3d700ee3b360a2808c9d97195432884ca9d930f04763c6550ca2130a762c52f0a6636a2761c2c50c46158a760c53303fe15da75fc14703693af635e84c69d770934146437b86f60e241694eb985360a640124eb789c613c46a74eb582de1312759c3f31d630edc23e4eaf9d5e3ac426b84e31c613ac67578e15099e3872757c4d909de13947064ead8032002c1ec80929d57048c03e4ea980da01ac17780e69d4f05a40b682d29d4b13ac1fd4ea3879213122ebc5d707993a86067842c8d8f19441b386c69d3f0a5417382ae86070a5c1814187857e0aec0c34e9d89f6127a181c3650605198e32786629d370f841fb45938c9e164a333c64f05da16343334e998c9e199a72fc2f31cbd3a5e06380e685ff0a4407782fe9d2b0a4417f4e93857e0aec0be4e9188aa057407a44198cc610623cfc0ad01e9164e2c9879e9d0b034439ac407085d1c4e38987150e69162e327858b0cc11e8e3278e848f3318ec2df86a688331e6420c470584020adc38286f28f331e643d14e8f82662ee2381c3671d1d1bb637687028e43194433786c28df31c8437c4e8f80f21f3e14b867b0615171e2e386ac8f471e8c37087ce85670a5415947998daa1b5c3cc41838dfe1cb20bfc17f0596060a746c11b175d3a2e31d85bf0a82186c3534e8999f230540888d508e47146c2a047118c9e18e417486608ddf1bbc39186088dff1ccc37f46c78cf61b1a37bc7110e5e1bda743c1f50bb6159a742c6330cc13a0e32182b0855b0a5415642b1852a0ac2740c66f0d8939fe0008131017539f606280e89cf706ec0fc4e7780020a8405e4909880e1052358c46302090aae14a82aa8d5b1ac430686ac920f0a5c181454b8c9e39da2a2c65303e2148c2b140ed8a8a183c2a540e581da0afc07249059212241436a89068fbb0bbc07582cd044d0e1e320854086f30e1c1bc82d284bb01d412e83d90056023a37ec2ed0ccd09ae13582b70dfa1cbc384439f871e0e7a3e4c64f0f3f0bc433344198fba1f2436c879e8827104c30884189ceb093c04741ed83da159a456ce75115939e617986669cef0bcc3324915922a10d44894e759152229e21a88a69ce701dc0514e7183ea146c2b14e6f8c6a197a736c0770142028c036806b01a20da41778e4e9ca301d47284e6b8a5e16c2734c2e30719399e0ff80569ccb16841e64e638d42189a730c03700ad397e31986629cbb1ccc39247378b3616c2382c7370e09396e10b806c8327035c0c94e598072026272bc21d00d939562a889469ca7037c1694e5187a6023a727c65303da0b4a726c3670cf60c1a725c1f50ad139260f685628443032c2164211844208441694559809a0e8228ac5150ab1) (ReplayFast.packedGroup 6 0x2fac1d5872f02aa05bc0b18dbd19a63fb622a879e9f9b141c24f4f39883615341d04e7f87ca15441cb472b8b4a168c31341b79b7e3ce46dd81b717d61cac7be48c982ce04120dbcdbb1eca2fac6378f05010e00a412885e7042e370c1338f571b5e01147ba80d501c2104c7f581311cfe232400f81b70376001c13d8369015a0d8c0818cd29ea735b439581b91f993ce66378beb07560e3c0438f531ada3ce47f38dc29fa702b408b8e909e730f542d0872b0106045c66980791e713d4e7b2804517d63c14043802904a2179c10b8f751b86035407083ed04ce3fa42cf83bd088e3fac0db8fd3046a000417b80bb02123d4a7f5c1d903ba14fc1574fd3800e02740568fd29fd3007c05481d9053a02f27f3c23b1fcb167c7cb4f659fb23d92731c3d5079a127c2d28e629fc33cfc31385a507993f6e0dc823b045d3d967b28fdb1fc2012c3978e73073e0e747b9816f02d209b47f1c5630c4210b27f0cb591b7e021c6d780371f7e179c6e14fdf85d2198a7eec01f03b93f4e0aa8fd29fb70ed47ecc5f7010d3f5e23586269fab167c1de479f822e1e7a7e9c6b119a53f46098807c9f5308ec03f4f05810e3ea47828fcf87b2009c7ddc257011d3c165f58fbb1e093f360fd822303a614cc6df46cb86ce19ec3654fcb8a36158a781c3ed1e053f26050804705a53eee04382371f760f647d48027011d3ea67d48b589f8b17dc2a34fa99f8a35b47dd813719a602b40a28dbb089e06e47e38daf1f9231bc7d4872e9f933eec7e28d6d037204dc66980ad0062001a7e3c037000d3f167dd825d010d3f0e22a80f49f8300dc7dfc3e51eed3ef63228e9e9f773e245f54fb9889211f2729c0e11ca53ebe2248fa29f13043403e4f818cb2271a7abc3ed00723dda7a1c4e509051cae11d8d6c810f3d0c6dd8087076e3d5c637872b02aa058c7d38cd29eaf37047ab8beb1f5e3e2404383ed1b863d0c6dd83b91f023edc7d98d6c9f6f00ac127808a9f6b08740344fb38a6e16d2395c72b010d3ebe7ab8beb010e0edc7d48fae9f63102c05a4faf810e3ebc3958c6e9f5f021c1f68dc3021a3d0c6dd8087076e37047c084809f571af42614fa7815a046c07a40879b823e9c637808702de36f40b18cd308aa3eb27d4c1551f553e9e0438fa71f5237047d6c59b07793e2611b823d1f12022a7d5c10d026e1e7c6694fa9889e112466981671b793e9e6dd8f5717d6240c5ac8031010e3e960aa80969f3f05940848f93860a1c7430e8f8f8c1a3e3620a84a09f1705141eb8090810f3d5c5f58dc11f3e021c63780a10026002472f8cd30ff7166c7bd41c78c821522043cdc11f3e166c0438b59038e1fec7ab8beb004e022c6e08f9f1f4a3e2a3fdcf5717d637042cd8f8f1f3d08ae3438dc4810f37042cd8f8d1f3e3d5c5f5822b1f4e071c0438f930ff53e9e6e08f9f1f163d5c5f5808b038e3e961278d6d0a6e3e042da4f8d9b823e7c7ab8beb0b363e9c5ac8fa518de028400980091cbe3e327d3cdc10b363e7c7ab8beb004e3e3c0464fa59b82166c7cf8f5717d608ac7d2800b077a111c227810519a53e967ab8beb1f3e0234115c031021a04dc66980ad000e3de411580989f47133c23e4fa1808a00927cfcdbb1eae2fac4818b591dd231bc018814507ae0234005802b0d6235b46698f9d815a3e460dc80069f1737046e185991e8636ec7c58c6f1f220ef4227844919a624ac6de4f919eae2fac6e08f431b763e446e14f9b801202827c5cf8b1b853d1e7a380689f33113c2cc83bc9f2f099c7cac1b9045d3e462cc8f8e9f1737042cc8f8b038e39ac6df8dc10b661a1c3008dc4838f3d5c5f58237038e2d640138f910115071e7ab8beb046e3e4c01881c69f270434048808b0782002c082811b19a5071e7ab8beb046e3e44048808b0782002c01581051ada334c05680bf038e001a7c8cf5717d63e3e09b8f8d9ef6334a7c5cf431b753e260158d6c9f0f090c7be4f858c3a3baa7c1c3bb08fd39ee2af8e7a9d7b11a475e4f818d0e17bc6e24f7f81be083a7bec13101013dee22783bc9ef3113c7894f778aa20e6a7bac029042e01a27b9c2751ce53dc620f87309edf00c404b4f6d84ea0292781c03104ce026277bc03101311a4638986909d43012c0534e75898e39b633d8367060937f60ae8e91114f000404b47338ab60e7a107c20f043e0b4a398c03907311cbe02580a08e57029405082750096370c1f28dae88331b3420c4729807e39b235cc3db07e9197632284148c9b01d473a464b8876229a28ac64b0a29109632684248c93191c32e42a58c921ae2147c28f05491c7614b8ef68e2b3c0c1ed8dfc8df71c5437d47098e5e1c2215bc72f056d116e38e845a8e4b1ccc39247278e661cc2304c72b0c111c6e39486088e131c9c304445b8e36116a15bc709056d1c1e38382b69cbf04dc04683c1020939661f38e588dd7193c72f46678dd6199a740c40f1d41162e3288e8085e30bc42c54e878ca63a1a358c0790d6139e63278e789cdf193c73746fd8c9e1bf2738c6531ce107b632981ec820f01e4083410380f2040a084c0790211042e03c810a87430e3c1d040a780ee029a2acc38f0ab11b0e32886c286170a5c1854309852e0c22365c6510d951b1632886c4820b01e4082409180ea0242049c0750125022e03a808a8ccb193c33246618c9e198232fc64f0cbd)) (q (ReplayFast.packedGroup 6 0xa844394111822201f2855c04b073942a6175838ca14f032c7754fff80123ffa852c3e12141428e1ed90a189e20fca84fc4df07e542767ff8068a1370bec07950998622208a7b7c3e70e61250e0ae8f6e926704bc462c2450105230e20f89988d471a94351854091830db436446478c8e31942978c668c8f14cc29b8ca487670f5c0a48092856f191c17080c3056d0cbe033859107650ca6216864a863b0ca4197831d12e50c66461831311820c3c462431391860c4c18c8932927b090c11f8dd6926310b41d048c3918624c4192893c927f051c1a44939819224e411f823917c524e612080c98192250c49c830f127d0326064893d063624ca064c315064e24c2062c0c9018a0092797c1470d3e12726fec3eb1bf90c1e1838f2f0365425e018803915f542560678024a127194c32885e2a1231914158508f819a00921a7cbe10a6e3092103c34f03ce081a81cc03907ce02724dec4d707f30f741fc49b98c5a40e2456c12f00f9192e456864b137a10dc4e3464b8c9610e44dc508d8b320f7c1de508b82ee3b5a844c1550989421e0988be0a10b3d2c6d144a3894636241e98be1079e41f67e88d92894741f42518d1d07c20f741ed8c651b3635fc841c16f0e5d128e27884a2a1031a3424144a387e642042518d92a1030edc093847ca0ff113c08a8f1ca0fb128c8328d9289470f546d183d71e962f8224ec49d0782128a83dc3d3011941e61b4836b098d40960bb9025002e028225cc6b5097141de0a4907584a60242839c00b011941c609d86b09ea311a47a8506f8d1a1202836c44f1f4d40761d284029f3f0f8c20f901c9def058c050435782c63b5a16fcf9f0209015e0188ef7012e015c02a835701860b7a835c4d707e541a62cd8232a0cf00dc1cc506589c60fca16dc11f00f9081e16d8206a0c70f647dd506183b207742c287108def176c339c1f50ac50dd6234810683df009475c81ef05a5081e10386f706e919c633886730799417e004801503c141760b680a48e670e9c0228732a0b70f5c0a2849a9e5f0d6c79746e3809639ca1b9c6e306d617742c543518da60d441b949b18bb21b22488c5d70d890c1e07e8306921f26c4488890f0ada24324d8d05b0ae615c44d8505b936a15bc4d943b99cd60ee41fa505987c20fd2779c4491de5415e22e83cca0ab0f7c1fa5053849e024a828c4e907e1413e23985aea09b04fc048464d80561932380cea309860db436246f98df21c02825c16f0365027e09d809ea093117426250478276118c24d504589f23eaa821c1451f694106227847c919311a4464503f822e01f281ec13b205540ee0b780a0a06b05bc0d850318c4216aa815c167036140a606d80ba9cbb08f472e500b89d60fca72ec59b0a6216c26ddc45d0985349e34d849897d70f845f54cd38372074a115cf73009208aa5f5c3db07ba0f7c6928db718da36cc5acc16f1ed908ae7b682751d4e0e1410a828c810f2fac6698b59004e08ac08680871a4e049c6dd8daf87ae0232669c0871a4e08ac5f58cd307ae049c6dd4cd3a05636bc1c7822b010e349c0938dbb021e334c805846317d601d41e6822b021a002c72e86b0a01708ac086808d17d536be6d78ff3806e09da72ed00b02110d4e1a9826a9b873d6c0bcc179014136fe01c83e7012d36f620f84b6954b3b4c1b48eee9547166c117472982123fcc082422b84563972294c0450e5108ae818822b1b5e01145f580871a4e2a8c55283d71b76404406c84e71e2a030423e8483087e001405780ab07761134317841b084a0e841ce87170a9a0e9c3928dbf0a521462637c027205108ae5f59031004e021c6939035045631bc8138dbd202236ec6e0c3d7205108ae1f3803917d639741e083d707b236ec6e08399083640dc6e18fa504551af634384ed090508ae0438d27202236f426284cb099a1af41158482a0730b64324503784ce396272ed03117d6009c04782371f76193472e8dc0a06b021c6938cd3206702b478a500da01a1ac2805c175201540c60438d2716b240be06b8fc39f8602ea816c49f093618f433886269f87000402a467b815a3f0a1b3c67b06ce1b120c2c463030a0d94084502b98de021c7ec8d26a05304fc046502782ee3b4a393c7270d1d40960bb8469014202941e6801304e2402c085502382aa026a78dcf1b00d51ca61ce8729073d089606884308427084c112502188aa407e1f483bca03b11540ac84b69eb702847ad8e72a03704ac03e5019807e3dd280bc17902f60b4a7adc3691eb54056014803f1cb5404e2078eeaa02313547dc500f800202ea806c175079a0424805c67d0609402622e8498a00f0aec0c04fc382b23f0a802c59f045d400e023804905a53d060ba8f40a00339b42654fff802a077a5f5c0871a4e2fac091807d17d539961c78e649ffb08ec0414ffb81ae03943f64ff982ae025a7fbc5990b613fd6133809a9fe70d9438e4ff181ca035c3f14fdf83fe39827ecc0dd1ec13c16269847a836f009c0464087810e3c140db8fb587b2095c0484f65815a045c05d4f538c723f7a6b6c0291f6906de7ec81b6904b107c73f48098aa2269a0dbcff31ada3d947f880e105562fac0db8f5317d601fc41281c910113fce7b28ff1036e021c01480e104a2085c03680151fd53fc67b281b700e2085c7a98bea9fdf05bc76b40a381463a9c76b41b7836e) (ReplayFast.packedGroup 6 0x126a66fc027011531ee231814109412fde0939010808301040358f7f00d9010602180411ca6083c03840f1815a0ef411a80f101752d960b384690272041242ac3f91a6621548b543f990aa2fdc1fc8b651af231ec01f8ed720760d5c0aa8dd51fda337a6bccd791b8a0fe45b28db9074a3bf46e788551fa22fda6dccd791b8a36e401c83e71e7a376c7bb85f11bc1396e0148e5a9e7b35e43018dc49e170bcc3314d799af2416463d4d799af234cc1fc8b65007e40ec8b64ddf87c241926bccd791bc236be1ef90a09af30fe45b29113214a31ea42ac3f916ca36bc6e290bb021a35e466f903307f22d946d78dc51af2337c05690bb021a180c0138d331e7a373c209844f20da02ec23e815501aa10ec26681b30dfa21526d7c3f916ca36bc1f083df18f6444c6f04daf87f22d9401383f321423cf42718dce9af336bc09b8d331af231ec6ef808707c204fc8058dce9bbf36bc09f8dcf1e16377c09b8d33021a0fe45b290ed0c0608dc6ed84e70a5e11f41dd85b09d53009c02283a51d513c2e1fc8fcf16c936be1fc8b65004e42ec0438f0b1b5e373a785cd7918f6453c8a88d329af30fe45b290271baa35e40db90bb07ae021c6e783dd08920fe45b281b707b23eb46ef4d7987f22d94013912d1a66409c6ea810d027e40446e743f987f23d8c63d43f9a2e22fdc8b28d3307f2377c1ec8d791b9e3c2c04390e11baa40ec0048fba9e173c2c08691569e1745c45fb91651a6635e46e78f9b02c6337c08d87ff88261ffa6bcd17117ee0fe46ef9165208634ca1fcd17117ee45946998d79010e3e9c63d83f91b9e446c8b643f9a2ca34cc7d38c7b07f235e4043915321c237540b7903b1e1606b28a9cd79010e4594699917117ee3e9c63d813719be113c836908d02aa3db46f04fa79af2416404343f99af2021c8b88bf722ca34cc26683f918f6454c08681451d66373a1fcc4cd1af2021c1fc872f1b723bb61ed83f287f3459469984cd1af2021c0b783f91ba935e68b88bf722ca34cc6bc8505082609dc06d87ef006206940cf8f9b18f535e68b88bf722ca34cc1e984031ec631ec13b802f006e40ec0508db91baa05540b183a319be376c22a8fa71b9e3bb479e81ff1af145d60178f54a2e345d48b885fd1b8945de0188f4ca2eb3d2c6ef5173890a0f328b8d16d04ee00c463d802f22ca40ec699516f89a20fca8b6c9bd1ba9427e1ee909e8887106c2215165a2ca45ae7558bf6a2d30f3477ac3911de945968b280d70312014407287eea2cb459466f9167821e40ca8b2c4131dce37148b18fd918f5458e09f846307a601d483d900d8016003c8064d79805635e233dc10f0cf545861db83f2a2bf035c0938fc29e7b34cc76781451e7a31ea8aec6370cbd211e2a88846a2b711241f183bca2b300dc7aa515781b63f0a8aac0b700b5453e0c48f3d9a66454c6e2907b2176002c0158b651af200c48a781b91b9e001c79e80ad1baa232466f515387c23ed47db8ddf1af2166c29b823d077a16d422383f30d0213342398dcf07ae127a79ec44907d600c42528f3d19be34cc1de8fd117ee04dc2cd8fb51bbd45461f0900a9e7b02546ea8f3d07d6025a8a7c9031ec62d928a6c449203d26e611b8fe4830718b40c189b89f373e6c83d4f5587c63d528a5c131025e2d6a8a4c6c90d8e0d841a4468f8cd21a3c1a84713822e046c60b468f8e261a3a2c7c58f0f9118b6316828e855b18fc15651478926144a8a2c6591849450e62482fb1861450611e8bd0a27f085c0ee513d8c66197a89dc36b0d910a9633482a4a2730d8c1854f3d98f605746ea422d846208b41dd8f3ca26f0b3413d51358c8a2422332c6390cc90e361af838c8ccb0ba4332513385d218e415641d183720742898c505093544be0dc81d68e9f1d443a78024a25b058c72f912b80260282040c12301011afe35f8171098d21462098850a253164c73c80689b7b11246de512780520a9c10d81d8a24305248904093827e024a892c45d22493c2e06a8f0aa24b13dc263494387d6250a890c02b2241448e0158259011d448612c8092a23f118c0c0511d89fe100a88dc16f1dd1446617382aaa22f167c2e95115808a01b2889c2751ddd44462cf8f7aa21f161c076510d878e0092885c2750dc54426018910781aa0152882c0ed1089440e73c8848a20300240454f2580123c9287fc4f310c143f635a89e4a1f70e9487cc045073d43de42490f588022182879c51b0ac143c606a84cd036543be0048e50a1db009c728481d84ce207275fc3811d7d43ae0a18253011531be1eb8c6e82c302c40b08104a1d3050c04550e7841a06ec0ec50b78b3e42da872ce7304c61752871c19b0e5d438626883f8a1bf0f7c82850dd85ce03a286dc3df07ed1cc61f3873081ef090417d80f721b3001483450d78a6e06e411e859b03ae41a42da829d05ee1a041a550d587b2097c04850d387a61932844c44f022a03d2398c0390e62025c20d9088a1a300c473350cf806e0e6a866c4f70805432e0ff805aa19314bc2d750c7814206cc023804906f54316068842ca187183c20b50c18af639c285fc1630e5d42f61e9901c9d5301ac1ce80cb1d51349e22e84f91a4d0d4e1a98232a1770f4c0db50b982ee042a85bc6b50ba142d609781231a5d42ce08e8dfca16313cc26c8d5aa15f0d7c0c082bf071942b61c783cc90e7))) (q (q (ReplayFast.packedGroup 6 0x3a7a941c2190052496a940c61d0d4d49fe1319038a4fb0354060527b8d0249e628283cf093d49de2cc85aea4eb04bc42a52738802181a938c6e110d149be08b8c38a4db3d8c5a3526b852a0a5c1a2526988922d72933c45d0e61499629b85b6a4c70a840434eb99d72394a930d0912379497e92f81b49cf709bc73d525f818e06c2846c599209f436c827908ca4bb3c5c043525b874e44527a3ce531e8d092e09a824a835f05540d7422d85f604741165259815a3c228e8c27b057a03a2798c6871e6140262318141093d2ad68db8ab487330f3c27b9008841b002c7f440a39fde38645668ac90386083405180d501be38946b683e91bd2107c73f8399087e110400084d9017602f409781829adb00fc8c480291fde0e3c8db91d11ad9474e34f91d2a4af13ec77040a3807e462405152558b3239aa38ec13b23ad0d6e224906e867306c41ad83390e3946d609d84632369494e1f1919c9bcf379c6a38f3b16ed16761c981bd0049114e2ce84530779116e05780ad08b549460a3849ca49f045c683523f87ba38fa72bc0291cad09660158258a25b48fc896524d81b6046c05d4aa39546000c13b524b89f6117436052498836419a923c5990ba549161509243823202fa920c4d1247548fe0048ef6a47b166c8cf523b889e046c23e47fd85f61ff291cceeb0995084e729821300d143a690180a084b3096487452378caa1944264523588923eb223fc68d024211fa919c16320e13ef620f87b4855f3ef4157863f093935b603b838f0dc61cbc0b68ea703de07d474083a0841b00fc8c480291ada01a41c791b70e5e08348e88ea6a31300a40709188a46328d45198ea6a45f26f460f522d848e035c914c2a1024a48a40eb4f018226035c1508f00a45716648a65229800a02e2913c59907ca0ef2912c44f1e39488e09388768f53107c21587a88e370d84364445b88b61c6a7e1c10d1f853b062a68ec0a44309041dc521f81b2227a90ec41b2409486e33e83088ab7012c2ad841b087d156e1ce83a10ab60ed290cc55f0741485e1ed90648a4b06f42925215824a40ba909d16719b5484627183faa41f16642d951eda3da1b8a906c2fb0459482e604920989b6481e20f920581b210fa808cbc9096f459c5db418b87ca481c70c84db083e48147088449202210fc0c584b6a40b31bc9025207a04e48168b38cf0a40705548365201a3da3bba8ffc44f211935b60358d6d075547f629b852f1a393c2622a8f08a3f7049c24151f98a6e3fda8fbc2950532077a8fac51d079947ce1ef83db1c0d445e2a89116a3e30a5414c86130c4615040ef51ef87563c6a8f6c2631f2947ae17b8234a3d308dc2d851e780063d528f2c0c705a53e562cd823d1f29478e227812101ed47868b38d06a3bf137c75b51dd89e22f32787c1151e1d44ae0bb912b0215476e227811508f9476606380b10d61024e1eb809284f309e40bd80a6894304fc23184a0a3af118c08351d587d2174a8e9c1410939474603b803f00523ae28e7ce0d1a8619ec67551cd807e012c1d851cb822e048c0988cb69fbb002c7ee51c980ee0e3c025872f0dc60f3473884bf0741471e72583a30ac505e60238178a38b36145fb8d86a38705dc053801302154706328865502de132a8dfc38f075e1d228dec38106993d6e0248f5aa37709c405251b980961cbc0b48f5aa36f194c32a804b074146d60b181069f1f058c231813b0d62041c00980b323620c1438e8f8ea36708ec11f8d76a36309c40b680a6a35f019403851ad889e112459651ab87be0f7471751a98dc609c41369083009601941d3839f073a01c432982210c4a394a8d3c3df07b62dba7b8c3db07ba2daa727c4d109d2357a294c53319a5087e32983a080cb1b8c138872f222600fc111821f0a5201941cf839d1d8603447274529843e088c371827104da1cbc1c79113007e01dc75c852922ae0e8432985451ee146961d5806ca00b06e48024fe187aa3f82833c3e520cd468e11d8d1ca343167c810519f87ba467622a83bca0bf076c82f82831ce5407e224859f203d45c610a9170a337113c2248cec9b8700fc6e1519985360a5c08451979a32047c658519589be13d47185193814205cc7ad519182ee02828c7c5510d6a107c4ec518d8276058c8c5d12b0d61462610d80689faf11b47eb518787820f242e5518587be41928c1c6590889460631f82aea2ff0ed41cf517d82de02928bdc00f004607628bcc6a5069145c615381daa2db183430d8546a2d7012c397915707413f267538fc8a2cb455c1d083b0a2af195406882d2a2930d1c07e834ca16f0b8c1c6508f87aa1a940a38e9c862715441894f5987d23d627b8c03f00ee083c032908e9de304a403e468f8da61a3a765c23f1de1092e12580828e431cbc765431d8e424522189c3e9216d0b6618e831283070b640c146bf8a021afa1f3c3e71ee118b616c862ca1cf00a48734f2f8a0e3cba83bc3d720ed454e1e980909d7b059c75e4f7982363de2890c3d7224142461739090a29f032c39a4e818caa3a02178c63505e121c635a884190de210436e8870a27f0abc0ed4fbb808a0e9472d4fa78b3e08ca7cdc3e11e913dfe34d83d5093d3dde231813b093d3cf60cf90709bc31a9463d4ddb843a01c26eac46b0859373e014913e9b8b05941bb81b09b730e9477e4d79899a0fca699c45d09f6) (ReplayFast.packedGroup 6 0x8ec54a4ae19d562b8230bc60b0c2e193c46c4ae180fe405488992af0476415469048d98a8e243a46ace25200a362a463c4d721b5230e3529008840f40547a5803f044601c495b8fef236246a4103826d0bee037c218927d1ca618943098abb15c210544614207a56e3fbc1118071007e06242b58f4b222601440538163033a067c0cb85f725564b3c08b88bd11b223542778207118d4b3e82a8d0ca56f40547a59113256e098c2fb92c59d564b0668f8d672572401295bc22300e23d2c01f9113014e031c2fb80e705d60a3411b8081256b352482a8d66a557389470c91a119e14a8617b8346a3b305048ec527d8c9e194c30586170b2949d612192c0a3a7090c95b519589d646528e8c4ed1c19460e6a18d45203e352a8aace1d17ee385288bc6a92213183c2d54a5984862962835c2610519408e7208e3b203e38ca7f4c23f167129ce11f8a729f5704bc08b8b249f4b18842a34f9b8d020e6272cc3870c4210520d7c1af00fd296611f92c491c749d46c548e189ca460a45fc65909e61112122c8bf11c215c447141ef82ce13fc0d841d5842e3c940ed8f75053a49f20d7c1af048a075403e8f4b216a3d2c08b810d046e3f440918d5319764aec014821703de352488a910883df0f847a58fd11aa6118c8358f9b07e6356c6b484cd20aa0e0c34f91d31ace0d3432289091f55075603e8245035e38047a58fd1025e41640ea80871b9636e42f88db51eae37720eace01035e0914086811720b23f4411b8f4b14b207547088fbb0be237cc7ab8e3683ab085c75d8263070239640ea8fbb0a0a17c470381b107da408a0eac2171d7600a45668cf11bd201e423181d5071e01140b091891eea07bc06a8fe894b338047e8856b1e9603b452c8d950a663af6209885294b304341c081af048a41647a592b71b7214140d881551b7e4b0250ace9f03b109167a592d1035e4a8403e82171e963804086812f022e31dc62083811d76098c1228c8d1f7617c46408cab07ca445a122c3fb099a135c0d88167193d06be03e81af14b228547a58f630489285603e8f4b021a3d8c9698a15142204bc08b8b6116620e0423181d502c2422475e8b790a0a17c40d88ebb17220554131929e9d7b3d2c1f0906b1f362e245c990551d7a2e4252ccf4b25a201f47a58fd1192e296452b81af1c020434097811718ee31041c0846302c207548448fa5191a14142f88ebb23a206d27d2cb1d046e3e949675089842a082c1694fa587de2c742b58277005e000401b8c81163a0ed406d839f017a146c14e86a3237907560b283010e3906be7008f4b03aa06bc96a90d1114f00c47998d1e848b048c5a141af9e9606bc7b18244835f01f41c08f4b256a43440d78d8b1fa23e946ca41d58ad62c74633864703fe399c03e800322aa075209ac157114e4222094d2ab025204d46a952ab9a5e04ac6e551099a7a0f9c9338d5a848b2d4c868824516c13e9628291091d7d38069558fa51c0217f42f385fb25be4b82878d06d015a48ec0aa90f101754b7e82c92dea5c332546458ca721be32a296fcfd11c1d49d612280869f4b3e9470092ab25be01fc2fd85fd046e4b8493a92d6a5c317ec2f385fd07aa1a940a383811d3a46f482c8e17063a1c4471088711c454b7e2fe90591d56351a96ec045074a0e727d2d2ab1f4a3aac6294fa5a55638047d285fd19153e969558fa5115a31d27d2d2ab1c020f5435281471d3a26f464e4e01a5563d2c6528e011fa238ca700cf4b20b2387c7b18b8f1e9638047558d609c033d2c2f885051b72390470083ed00723e946eb893d1e2d3e960a383811f4a06c2959c23f256502ce059841483e707bc0f982d2a5b7036c44f52ab8bee4aaa966c2bd25994b667c4849ea557180c95552d7847e021a964ceab115a34ba955d2ab00fe4b2482c8f4b0bd6389411d90371b164a0c6f4527580fa3e6c93a52c99e964b243018c8ca5933d2c964860107e213bc65652d59d562d0a968ceab18a94aae301807f25a24aaa969cfd1170506be0868031035d4b462f58f4b20b22b2c5638b791c4a0fb411d8056a5573d2c9558c8ca59f08dc06d8277000202f402d829d03f607240ed8c66a4ff055493f526789ee499a966c2bb04f5274e20f84d90d6a274a965c3df19414b261ef83db19561ccc64052c78d16120a496c4f712594b1611d8d74a32f08ec8cb4a9984762a62961c23b1b294b0611d8d80a57f08ec66552bda57a13a411d8d22a57b08ec68c52bb9e964ae611d8d1ea56f08ec6c552b584762d4a959c23b1a2506be7b083e11d36025c06a84cd035d4ac635283d50b954abe11d8d16a55b08ec6c252ab8bd6415465552a19e9608ec633426f84de4a82954c3ab254f406439786e3018e09c40739127054e0df48b8851f0a82183431d9149254b0c2c1a352a3852a0a640ec5115874a4452950c27305a547d61e7807708ba0e641c3839323e9140e2819008a53f0fb404d529d89da47ea94dcf951a414a66025820b0abe3d727eec24d02823f743585297837241a294ac14102094a4e1fd84ef195d20e635988390dae1b644305291851a0e2c303528f827206aa8d7c03f2362444c8db86e3235e0e7c1368ec31ca54a36344920ea51709348b84ebb87023aea944c4dd07e1277629b852f1b4d265e4ee89e90dc2265a943c3eb07794a16343920e8b2b15242ca4e9f8c86)) (q (ReplayFast.packedGroup 6 0x3b5c0b18fef1f9e020482a8c0923422eda50eca1d14360b4a63dcc7b17dd370e8108c229a4702b49224cd5815a04647844adb80524a8a122c5fd0489081e1038bba848b00fc050824502ee3f3c0409011007e028412281771f9e02048898adb15da2f4a56dc081048a00fc05081770bf63f3c88983df127a2b6c46cc4f507e109161228fcf0102444c46c85fd181d236677785fb048a098c7e780810bfa302446c8c1098f73d6442a42459f9e020488985fb11c60912576d167177d2b6e8b38bc095572f2c8b38bb8953313ac86d4a6b84c64012189c31317a523be4778bc8927b41545e948efa4162fe2189cc210626300a471c3df07ba3082189c4f1240d09161f882450553427c27a8c22848b2f549448bcc840f459c5e740a39786459c5d8408180fe08dc154808106ae3b5c0aa8eef04da3d2c0518207042e348c56d906d14d5081e051807f05520204777827104da3d2c1038a731532394a051c07f046e0aa4051808106ae3fbc76b81551dde09c41368f4b0a0a0a0c1228d2315c63fb4535424594b229cc54c8e531d7d06f64a988ef0ae225520a9c11719a904a626d8f9e81030aa40de80a30c063bbc1368ed71e9601ec8898081046e04a480c82171f76031c07382eb05ce0bcc2b381db0c0a3a2c0a9834d229205320a9c41300f642d449e8153048904a676b815525724b0c5fb906d257e422c1894081855206f405186031dde098c76b8f4b2226020c040812923964064126817301ce0bac173928b229218147454313847636720dec313046e028c30283cf0c063bbc1388ed72226238c80a90190052085c06380e705ce076c0ec85fd24e606f41c385410c7647d488f849891c70c4c05186051dde098c7a591130bfa4ae4471908b22ce4afa471c23b1b5236ac6ce88d98b3e3d62189c2a901460f3c3018ed71dde09c41318f4b2226020480c80c701ce0c4c126928b224e06f41c386a323ea31ec0c043139e9642d4041408181024b02154c5fd0145081e7a58a5925860e040988d1b21e24afa051c2a90626081c7a588e300fe028c1d5872f02aa05a40b18d6d257e41b496140a380fe08dc471831311b20e0415482071e96088c1d3828d014609b45768aab1a4700fc8d8901900524a8c7294aed957a485c56d4aaba586485c93a48e3862623641c082a9040e444c0a38aab046e49ac47183ab236e46e40708a7d0c0d238e46c83130702051c555823724d60aa401f91b11fde081c7a5911304460e9c146871504da028c471905520322bb472940a38146474a471ca991ca6238a555c31311b2051c1c082a9007e46c47f782071e96444c55583ab236e1cbc371918d02aa05a4131826d1ada24c446a8e53259e348c7f68e3e9a470f7c4714aab862623641c082a91fde081c7a59113074e2aac82a8e071c7e135c20f843f01aa020c68d8117259d2aae46c83130702081c1d382a91fde3d2c8898ac9159a37a470c92ab013e107c68d84cd01aa10fa471cd7903692366154803f062646c41038f4b11c64064014821701be35b41d58d23046e4a8c46c826d042608fc5554d2385523d2c8898d231e960aa418988e320aa028a471c2a91e96370c471925c95d72bac57682d29b870aa452c911305523d2c82a8d239e2e377268dc163251d2a4615081d6855300fc18991b11fde081c88980770bee0eac1c791b70e5e1b8c0b4816304da35b454a893123720e1403f85fb1a364b5c54882a91d7e06d4956810d1f5d346e18982070bee0eac8db9113007e3fbc3978169126246e41c2807f0bf601dc8d8838f0dc609b454a8d6d02c6346c1548ebf036a0434691823b1b2e43c46664d2387be3abc1f84d1ba0aa46ca154c255236e46e41c2838f00ee438c28586a5127e46f418582a90c3a186c7f049318c4a3b0c4984a9580c63ae253fc4890b9529f61c5850703690c4e53e8313040e3d2c54a823714fe0eac95392c894ff29fc1898eef04c6081c7a59113074e346c7128de90b3e459c09183e519e23c541de8005000208d42238f5505ee44ac70c4d1b840e0e9c53f83131e96444c8f990a095c31ad44324a95810229fe1898f4b22264ad253ec3131dde098c7a59113258929ce11d8a968b8329f453f82d28b7f347c8028d6686273aac103807f046e0c4c2fb85bf14e605e42fb901922260eac07385c122e129ce10b823700524a8c80c911314e6370c1d582e703b617062dc85c1239116fe189807f046e3bbc10b85f700524a8c80c827104da081c54a83ab236e1cbc06381810b7e0b4a54ac237042e17dc01492a3203209c4136803f222601dc53983ab071e1cbc063818105a60b9c0ed8e710b7217041d08dd507990c4e03f92af256608dc777827104da081c03d803f222617ec2fb8313014205dc54a92bd232e0534289841311bd2a5601f80a102ee444c03b86a508ba0f541d5838f079a168c2d2856306160e8425e842709321054309864522ae0df41a34313a55e4acc11b83130a222a5439783d51186060415f82c722d639c42b1852125612a5695e88508b7f45c415382eb0b7e4522548c23b1b0d0c4e8d1823b1a46348468a83131a35152e150912e840f081c570807f0a960a0c777454b846e46bc01f91b1202a444c03888d904da159c2a58a951ca608ec54848d9807e029c0ce828c8c2f042c08281390609152e30b8e530c26188c2a588d8952b) (ReplayFast.packedGroup 6 0xb540fe82ab01c621f2669c3ad0fd9333e17d808098f7113c08a8f3097631a1c93b4aab87ae01dc6e08463027e4032552c253027a454a246c48d007e2a747f98b36953b14dc546c23d0e6d12367a5848c95172a3420148ef8a6e48b243ac68d23f51236246803f01ca0e5406c916711de21d45458413113e2a3630183b09517181483b91631982333c120928c90eb03642d68395007e21d2477c03f11de3cec57b48ef81b200fc07285ad072a21d629b8603076203b4450448d872a00fc1d680e501b2459c44f92270826111c2469077010e049443a80c1027e0a84662448d872a2bf44778bb720ce24ac0bb841b091a131251ec63f0565274632c841f13a124d62cc83e50ba5235639592b08eff4a8c12891f089770f9435a84d9083e12ea3bdce7913bd16fe1c0825522f116764f28e79116d147e32c90fc8627464465a42458a6206f2109c77b039a1dfa0c5c61d0d51032e09280ca81e324d447681cd1299032e15080b8818f032c218408183723e9a032c23d19a500fe0329019007e3edc869859d032e3b4a01fc0652032031c0409113147a28ec01f8eef1f7609b41388c031ca62f4c8b38bbf21164824610403f80ca085c0149019018e020401f9113181e03c40c58bd301be35b48d2418b818e444c040803f213e30848c88aec81e3444c0638081147628f40329019007e0c4c8d8851f1ca5019603280c70102444c5f280f10b7e3632078d11300ca031c0408be5048a36a40c5859b004e2a6c54e803f1cd6369411180f100d2348406f8eef236209b4109418b804e08dc120808b011e35dc1eb813d1da6365c9018ccc81e3444c03280c701022f94013822324b6360c2789167240e33348138d9e818f00fc063818b01e23edc80c8197014103c61228065018e3fbc0c58903225a03c446a8a8b151a361480f8d86951b26f46cd8d910a5e4232545c24500ca031c7f7818b120644b407888d50b32009c01f91b1044646a40348eef04da2a2c4de8d7b24a63312545ca8b151a394a46acd8b1b3a332c9208d94831700fc06391b11fde02040c590192312037c7778ed706ae09b46ea451f842e405401f82078b023d720c5c0c71fde0194122808117c62f7c2cc835720422ec2063c18b1dde031c14090ec818f0204122818b0c06235480a82171f763b5c80c80c71dde09b488985671d2e2a9417582e700520554138826300ee31ec84582070a5e495411b81db03b2147c2a0838724ee183431d839906162aac1a3906d0d1a2eca63dc59903023a2c784852f24aa08dc0ed917b03b2147c2a0860507fa49dc306863b0b5645241e68c7b08c61a343448c1a9e132ffc9048c1c9d172f345e78825178d2a965e88c01184a15448b38bbd2116307c218897d89b6107c20089ce91ab062c777826300ca09140408be30b32235484580a291ab2f7c7ac860517cd062e032818b20aa167468b88d522ce331246ad02718de47122cec8d5048a00fc7db864d202a093c1eb897d0c9a406476980c7154a00fc01383bf049e3edc8898077030203ec012859d0a8a406480a8245007e0eac74b83a105ce088482f86110a812a568b38cc892fb4644954814e91ab088c7888027007e01a47698e9705ce093c2c381da84fb459c665418b80ca0914040818b04fa2f6c80a8029042e23546059255046e09041d592a7010d23565e4803f24b623bc8c884b684fb020488983df07e213c449e418b848a020401f8c0d17a20f7c8b38bbd23223fb2032c24522263a2c0c58fef120644b407880652402389471b8e3f24823432078c027007e43b485d8eef1dae09f40cb806880cb438c078803f031646c4745802700ee3bbc13688d5071e46dc03291af152a01a246ac027007e0a0c8d240f19d16062c896802721d600fc7f782452226088c8d480690e2a035477782630b3e06e480280f10472336a0c5ce8b031616fe87682811ddd062e900818b1d16009c122803f2226359c71281b90b7e390429988d5011e0f5c71b84eb17ee48ec71f91911a19235611b825303ae0a846ee45bf804e0914889822324b6381c2789167240e34348138e3e83173a2c0c590ed1dde08dc535418ba4023a2c013803f03163c2476b8f1b075601940348e9705ce098c0e18245222616fc6a488d522ce08dc11c8cf10116245e09e80868b7f3a2c013803f00d203540e1824501da444c1ef90db204e31bc20990230a660fc44be891723be07242df50db8372167c1ef80f1214232ea784c03f0dc647bc053418ba4023a2c111802724b6091482a8d49031637a2745d11301023a2c122920118550c4e5e9803f01b213c48b3843f177e106c8c88313074e42aa75cc6b521c93a2e7458fef048a0204777835704c6436c8d08f089d173ae47778263048a020489390db21163a2a893cf950b3e18147ac8c2c8aef15442998576a1c714dc7cfc23d1fed3ae601f8eb923223e7a75cc24501023ae48718c0b181a447e11e92549d7302048718bc9181223bc26d8eb8a1c7444c04088e31fd9436e7ca8c1ea02308f42d84fed937a47741f84f9f848a020477782631d173c247ca8e8a9e133e545de4eb9874e48748554e8ba2ce2f42122c5fd0489375691891a1143909161228ed702c60554777826d007e46c47f78fcf0102444c6ea8c0f147a28ec6108bbf015a41b44718e5308aa306407a9289021a29f46174dd5848a)))) (q (q (q (ReplayFast.packedGroup 6 0x3ac3fe8a3912062b6401f8ddf14ad1ff608e8a11053700fc0d7411d948628e47c48a43147203ac14b829b035e04744fe8a68823b290c51c80eb052e29bc54b8a71155204743fe4a71852e0a541c0824d068929be5218a39038629cc03f4a4381d60a6454b8a4314ae44b45348a7114de28c614b829504a628c2538c14314df28045544a4381d60f84018809700aa0fcc0aa80d5099a06cc0d6838b028a290a533c137036d298e13d828c94872bbc2748ad894630e041a24a01852e0a5450049fd82c6040a030ca1902ae27f202ec06100ba009250ec4eb1d62402a411c823105a0c6c41f42998c46184c14c8295049e00ac504854103c103ae77380ea942f01d450b4a09849e00ac5044249849229ca50dc24f02b1285e0138d9093fb055414b829b1432286c0ad810b08d228ca427c25102b1137e056909a81d7137c0758a4307c2213c7b189fc94130864951484f80ea009c6c88613057218941638eeb082a039c3f7884f086e0fca26fc0eb143e06bc82a85e71501056610b8ada81d703ac26f8a0902b2287a506c3b525b5282601f89fd1ee62a041ef906514f641dc1eb8a710c9a29bc06d8e7704ed05660ac807c89bf03ac02586b914e905660868131022e29ec48b8a6281d703ac0ac803f1412283479d89f51e96137c5084a0d852e0a6c5128ab71fa22acc22e90b914192826504803f1d5628c48af89f49413285c22e82c705720fbc16282c3052e282453382071e9628ec13a91c322ce2872533ceab1471282622e807714123aac6d78a3a942f3aac5194a0d807e3d2c50684df1e76044453344df87de179c26f4a0d95763cec5084a0987aa3992075c15901d5280615082fb104103ae01f829701d62b34506915f1b062b52075c03f05720b1c07591670c26189420a89fb0327035c3f7415987de0b0c16384a5032606047b6872f1402056453680af14cd280639784df007e0ae416380e301ae1f9226fc03f142e02bc5004193832643845044193807e0a5c14d8463122e042c086813f02aa137c03e819313e9282601f8a0909be12941f782b9058e035c071850d0fe1364614c829b071e3e826c1c13f122d2b36234912a9597050448bc4632331225e9348b5a911f14dc80844438a9a15c422183a08a7b10b430e9030896f14842b14207a0aa02bc48b803f040e2bf40918f44840f081c01f8f4b1816035c29780e5076a228496d90ab05ab19044844207840e3d2c8718bda840f00fc5658897015e12dc5fc82d5145628bc8b38bb7040e106c90284f30c023042103c04b049a42ac1d0857d040d12de1218897049a00fc06b84b701ca104c44844b780fe035c44b84b7015e2fe40258a2b145e093401f80e5111e081c2be88910a7a24241d04897807e225c565cf4b15f9225e0438241112e3d2c25b4897810e3b4405789170e5e05d40259191236e08642cc85cd1456302406b91930b62149c565860103b6304436482e70d6a225a565c2810dc5245e7a58bf883db07b4879854503b921f62fb8cb88113094c03b892b01124092383c3d70dff04fc6e0846300161bd6082810906ca3e4a317c13d21a9155e8b38b308a5b459c592448d8472204a132d167164502be296855704ca2b2c2ab85f7091a02ba29cc25321ad099601f8b4b140a0992057c5570a72362c56680ae8aaf14e401f825d1f6e19341e083d70aae18bc59e8fc11a8d18be3178b791f82387a317c62f16ee2dcc92a8241010e489c09e844f165118be7e08e0f1e1e2fdc6778e172492360a2abc5390c9a0f5c12e87070a4e155c6a18d49176218046a645578e0e149c29c864d07ae097401f855716f22dcc5d8860116f9155e10c85390c9a0f5c7db810d049e097401580d70aae38440608f0f17ee0a746788e1910fa07622abc0d7006e1c1c293856b0a7219341eb83c11f6e04340e183e5219e419c02c85570836180448b8d83029e0c3406082d704021bd437f828f0c5e49da6c1c13d02ee40048954917a2aa2ec47fb91cf0482245a383c5390c9a08641278f25014205541eb85cd0e0e350c8368cb502ee460a383c5390432093c30081db053a14e432683d704ba00fc3838b7916e62df46b6c68725391c1e29c80d71f6e04340604539a0aa00fc3838ff315f90abe17382ae840f086479282070a711c1e82a803f0e0e3aac59e4ccf82ee029a383c70720aa2b2e1ca803f1f82379a563c23f01051c1e82a803f0e0e17dc7a58b7890fb00548c847079e7641542fb8f4b1a9114e69458f411fb914b61f283f486270f544614265891a0994057c0af0e0e17342968d4907b2095c0dc808f1f8e00240568313230514b60578707006e14e41ec8257012221f409e852d006e3e7243ec10d010e035c15080c08a73384406b81271e1e2fdc6788e191256030409e9262815f0f5c83b8087015e352412b8239012204fc6678cb4815f41dc04383d70e0e00dc7df80af04ae024409f8f01006e14b67df85f719dd02be83b8087158e2b245658e1f01ae0a840dc82390196075c05685390a5a33c423180ae8e0f00fc5bc83d904ae167c048808f00121c1c5b9915b16ea4644050920316511c1e83b813f010e2ca417ec239199d09961328f3b17924abc03f42d5a2be301a132c03f1f522bf2108c46902ee0412057c2a10472020480282f705f20bf4132803f015202bc055810b0e4a05cc0ba87070422) (ReplayFast.packedGroup 6 0x1a1c321929d1a55190e3318c730c862fbc8698d710cea37447da813719ae3f3c0568b5d00623e4233ac64317de02c46e3866318e6434c6b885370b3608f42da8fe507f217bc6e946638c862fbc8698d710162371c896803f19ae2d7405681b91f8e36cc901872e86cb188486140b1816217c46e940b18162335c1b2903f17dd0d961b28d2b079e23440158d711f1608dc3318fe518e5198e2f88dd306ca34ac3218bef1f163b3c11b8009005639cc5358d708c873d2c2edc5fd1ba116562fe81ae86cb02c48b38cd68167176c86040b1816634ac0588c7322c62b6a058c0b31a5602c45ae8c6f15b502c60588db3007202cc7998d2a816302cc058813f1b0502c623180b306ca02c4084436588c602cc1e78079071e0f3433e830506ca02c60058dc11b05013602680b1073a03443584357835a1be40d840b381662d748c68f6318e502ce6dc83571b6631cc282846301650fe6343868d07f115fe33a830a84430e1c32086210821079614181e500520ff4006860307a208841e786f708260a044c98dcf03b2190c2a08621214e25ea0f2c6f701c20ff411083d107820a0c0f2857f0bfe17a446686630dd6392c2ca46eb8c42186c37548cd8c221834375d0a705ae130a2bfc1e51fde0ff41e883cf07a606bc196c41313310b5e2ee836b0d89079637b80df044210c414183cf082603841fe83d107a601444bc897b0c9e26642ff85e90afe16147a986eb0cc644ec46686130c5223a41b48197033a394c0f289a311ae261419682d6933303b41a7899c9327180c3028e7892f30f4414d42d7921626744cf89790ade073416b820492f7266c4cc84351341244e005801300d923364cd89130956242c4ce8979134a23344d149139376244c4e0897b137e12b4466c1cd0da23682006c015001a01b237bc3fd050601c2110c28321f60e941ff8045073a01c430185db03ea194c1e086f71d86188472990790441230e36786d513250d3e1a784a38a5e14cc5f14057919a34744618be1151e362402b8d9b17ee364c6938cc9027e42ec5a880d709463d8463244a391862f845478d89027e42ec5a884a322c641ec048825f001208dc6d18e7304c62a8a693cdd5119b230c5f088cd18ca349c6c98d7f9d9e3e2c6b9c009050239ca693c8c317c244b466480571b362a4e267923a919b2a4c6bf803911862f8402b8d9b094623346c98d271992299c13b8b509a4f057483648cd951e36244618be1152635fc01c88cd120605142828f4d16a12a4e5478d8915260e945a88d271ec63192693c8c317c21b8c8968cc90e5e05548368d9305023e2a549ca8f1b123bf44a1c4131085230e83e8a9318ca349c5a880571b36250c6648da5151e362428284a3115a35cc46190849a4f2a3c6c48da51b7235fc5498c6500ae0f9c6cd4a9380fa379c03e81311b2646346d345df8bbe07d425b4a8f80ae26f46cd48cb8d363f321adc13306b5025e32f86c480af025c6c980571a4e2d4204bc0971fa22f8202bc8cd151e2a4c465805718c9232e04b8be1119635fc8418da59d563472465c8cb1b4a419c79d841b1d6a3472693c097051e2f8204bc0971a4e39dc6648e850292364c22788cb1b4a23347ea4e85812e128c83a4e77827a24aa693c0971196128c6938cc9027a41d2693cc651b4a128c69381571b22347204bc0971b2639dc6328e850012009c8c8903b16a233247878d1c9d0b025c73b8c650946023c0448d931ae629cc6644e779196369446684a304ce167c04c800300622d44013808f046e08ba693c8cd1fe9025e6b98d27012e347473b8c6f027e3fc45a84e77999235cc69380971bab459c68e4097894613ec0a2911b120623446328b510016399466480ad012e055479581ac812f00c446680969a4f128c0868119024a02346648d1d00163992465c4a3119604346938d931baa2f840469077001635cc08c812519923474732c16720e137564658dd51bcf048c68e4dd59a4e364c465810d09f604bc6b983810362059c6d3c1171991349e4659087021a128c0488253026635ca465c8cb1a4e179c6d14d91828641d2693cd270bde369a2d9c68d0b65349e69386b91afd349e03e8be100ea128c1c78d271b2641dc82b8d730b2e1a242d9c2410b65349e4669050952b05dc26348d1828a0232466c8cd18ca0f846c483ed0be23692466c8d11b360fa46d2910b11992346466804b2106464454a8d1c919b35fc1f28da507b6232e2f88d888df30bac074465f87aa349a291c1f10a461592147c03f1c01081614786f904090c662bf865f1d32183c15e856285b30c6416c88d111960c4446648d186460c5c4684d839a562b6e7558bee86cb486c1b286b0907f2fb408d8bb281f71b3c41f40cd819a03ec7d840b3879e04ec93c849b0c7a36fc0aa80b320e12b6622e8e8495ab39cc1b480a09553103c06780b4950300ac8294a7b8c6e198a49ac551126929c608e85ad01d6187c3098297052a0e04538824d028e1a9c1a34a7580960e7a539c2fb1ef129be82a8aac94031b8c1d7411d823a29bc7c48a0094df03ac08e8a6f140201fc11f90550bce2ab2537c297052a0e0412a8344940329cc075905514de3ed40a181370bce2ab45368a01153529ce12e8a6f8bce415451d4a69a0b22862521c6a524a127f60a190d4922f04ec48b45a18b420f5482b47fd883e1d3208ec11d1422)) (q (ReplayFast.packedGroup 6 0x21a4144831b101e20ea2b9c297052a15cc2988833105221b418d8a8290570a545748aa700ae1a24408882b039a21aa407c6dd10a9202e2f8880d0bd6203c35c85e7137e188c2f582c5101a285c2b2861305722b142f78a1b0cc2150c543853110ce206c43482870ae2202a407c5e7137e285c01386230c3e184c55c8aaf0bde286c0758abf0a862a1448190eb0a622acc3538aa10d1621aa406c5f1101a01fc5348a2a901b17c440680eb04ea2d6437186b9137a2ada406c5e7137e3d2c515480b901e20342b6880a9ba739ac51b48a3914622d620088b49ba313741fd4dcb80fe28aa41ac82b061e20d24c7c98f0dba276a6e3c3a901d915267e285489b6b32c411e8cba9b67472c6d98bb9021e2f2a6d9c1271d1901b610b806c8e271c4c67d4da797462fec7ab8c1887970f2c886412ba2822f0a08fce89023e2eec0958cb8823f047c744406d80523c9403642cf859e3d6a08fc115023e2f3a1e3c3bf078e172a17fc35505fd369625683590549237647b857312b122f645e88dc90bb15ac2b2890e900f135c75b48038266021a400c3c1098d12ae40184ab100e12a440044ab895612b442e422d847e08b2027c04f243127ae1478c2891b71b6c42a485987ae193241fc639227e44ca0a9c9eb107e04c40a9483f93d620fa401c86510b212cc40148bd917a15c446d49ed8daa1b6c4f64da39e960e8a4f5c12f02323a3a4a8c1bb1b9d23b6476857312a127a64f589e90da2276a6cdc12d19af091c3468cd69b27012413680a6934f183418248e58d1a04cc47246738ce60e822f0c1ff00b1031e1ca8551083e159c06389a689970f242658ea30bc20dac27e86c48ceb0f4c0488e51001219d26c4c6871de5074e29981ff03a51c86343885486e713dc22e816f22fa449439083730731360e1f08dbf1ede12ac1f94d758b0e39626b8c6770d8534ae1ea845d0d364b62693c41f09b210f24d1c0771a560e8c1ec90630012003c7b98b630b3e35c40438d27077a111c4d18d75015e2d5c3718a75079a09b42fb84b69aeb35c40438d271a560e8c83180091ee62d8c2cf83bd208640ec44b49a39ae2021c6938d2b0746418c0048f7316c6167c1de83ad1346410c8418896934735c469583a307b2021c693906300123dcc5b1859f077a095c0488b391aea225c4d1814e9aeb2aac2964d719a5634be2fe83a29a57166c69590d31a5d34ae2cd80871a4e0ef46958d2f911e2d1a695cd271f6e19341eb8b5b07e2113c2758b25026e2ce2693c3df07b62d8c8858b568e5b046c87844318e5e028402384308e4f1c9c3964d1d8c42186c2374cdb87460bec65d4c77a3fa31dc6b04cd79f063eca664cf191ce531de29785331a3d31ce42a82fb1a1531960e680568d2b18143018e98826b0f8409a44c98d2a16ec350916885af13fc0b78179014a132416b8eea97e7113c4744bef847a3f925f0c63d12112f5e42a8b61815a046405d4b5d87a64472204c40b0812042216bc61d08ca0b5c26344c9898a132423382d693bb277472146e98dd20c62172c29505ca0b4a2bec57d1f9525ce198831f12e52d462528eae92eb0c44195832312e929661d18a59047a2f5a56dc53700ad230e36b88c291970f544654ac9831202ba551c4eb1c9d07d60fa91c6951f46dc8dc48d789f6235a518c14314610a6612e829894f30f3c8664a1d82e2492a500c0091b81033e0679012938303ac53c49bf823a2b224d2c3e921c9268e03c902492f70f2481649798cee0f3237bc13720f5014e80780528b0743ec013858322291bae056924c87471bdc043897b12f2268c3028855134a34bc2f88efd1bba0e8c375804b210602c42cf89bb87d23ae2375cdd70dee021c2f88ddd16c231dc0d78bf321a63e2c6ba910f05020a1c37581ff04ce23e24d2c97916c203744d28f6118ed269637b808713463aac5f991632425268e4bc8b610dee021c4bd8dcb134a2fcc8698d75134634bc06e84e7087e111420d8f6118ee012c37190ab1ee60e8413683a3238e37747388dd70dd61884307901f0cb21044058885509fa270a4d1c6f7010e434c6ba80db134631dc018860300b207fc6eb49a38096268a4d2c1af2036012c69789a39ee6420c6ee8999a03e02c24bcc6f712f2021a4c9c659136525ee37b808712f62d844bcc03f18ee06bc5f990d321da35d411b8fe512f1261606c844492f736d401b86f7010e180c6eb8fbf12f317c46ee48e989c611f237cce6d09911bde37b8bf300fa1bdc5f990b50dee2fcc0d786f91bba09d437186b91b691be637c8b610dee2fcc0d783df118e02c48418db51f823d246eb860110a91bde82a86f691af117482d48d181aa29f237bc3ef0df223446978ddd11ae1bdc6ba905918ee17ac47486eb220923a62f582751401235e4688d2f07e63a6c1ee8beb18ee420c05848d1a426234469784f111ae2344697810d027e28746e548d791a234bc74d909f18ee24ac05848d1a25a31dc1f08d790df22d848968c7700620f8409b8f4c919b059c09b846920020dd237cc03f0df206bc5f946f9807e31dc37c90a51a5d1be601f8c771206377c6e546f780563b346e58fb709d2043442a8137071643c466d46eb8a6614dc6eb4675a322053a331c4fd0161190e1398377051902c6058808720aa374c35c83f51b660f848858c728bb71a1c42540b18bb618140588dc710aa) (ReplayFast.packedGroup 6 0xa6407586010bd606f407882371e960b6413d8f8b048e2a2454d90df153d0b66510824714450a661c0854884f703ac5188a6e837b03c411b8295037a17ac30085f7141208644df81db0a4e09ec5388f4b147628fc511868924ed06f614c85e71d8606f214cc9bf05b216dc2f78a7101e20a642b9c5730482288a2dbc9bf0b6e0a6441545b7a0aa0b622b9c24301e10b664df80f1053209ee1218a2a837b03c411b81590b5a179c08e891f159e2b147e08aaf076a2b3c16282c314ea292c13d881c81e315cc41985b7007e03c408e82d9037a26fc04385f704aa3b0c56285bb075e39543bf45bb81e206f44df85b7007e15cc2fb8ec30ad3012c8bf41bd81e216dc2b986230c3e184c16182b9052a180c2fe86051d862b9457786c50cc216ec3bf86e305060a042a0856903b6209c2b681bc8b77180c15c86130c0a1984161861f0ae61b1416c80f10bfa0e8c5778ae51d8604742db803f123e20cc31185510ad20a24143824d0a862a5c48781ff0802241449486d7124915a64a3895d12b6100436a894e85b303c408e85b7007e247c41982d90efe15a430185fd1f822b922b4c2d90efe15cc16286230ad216ec078811d0b6e00fc41989bf0bee094456283af1ca916ee18680f1023a16dc01f891f106615cc31182c505720b642b4877f0b76180c2fe882915ca089c54b81ff0aa2202c4788927051220322ddc0f1023a16dc01f891f106626fc2fb8fc115890b6618680f10b6e01dc30f8613052e0a541c786e3050a0a0406482d9105226fc2fd85bb0b8a3be435548298c3e184c2fe86050d511dfe078811d155e17f455d45498c3e184c14b8295068e0d140a386a6848b13ec0b78ee081e3091407886030c0216dc41985490efe02bc41491f9150d20a67a585ad0c3e184c14b91f9153e288486f8a31225a2a243548a8314ca051434482fb0232234a3bfd1f91509152612285b701e218042d680770ae6188c30f8613052e0a541c786e304c60a1414085ab0a920d1c1a286a7092e3be22a4c5ad0c3e184c14b82950d5203247ca8a82848b16dc07882951412086412285490dc60a040ed80b30b0e29d22a4cf4b144909160788603141220cc2db8245043218042cc829507ca3d2c51585b10a4e076c51f828122fa4a2451940f18b6e03c414082871ce600243bf88ff106503c62d685b7007e20cc2b9861f0c260b1415c8297052a03c430388fd0a9203ac14c8a311f160e2c11386af051a03241319005150515262cc8f4b1ba5091610389c081e316dc01f83ef0a9216b431186130a820ae430986050cc216dc2b98ec3007e0b1414a905f044e209c0788ae9048a2a7a413c95511e624dc4ad880f8ade3192078c5b7007e0b1415c829520be089c161861f0ae6181436280f112b224ec47b88dd18c903c62db803f058a0ae414a905f044e184c30286610ae63b0c41985ad0d6a1b3c36a880f01e2243c20088ec81e30a5c14a8057146e2b740788083159a13fc27b811e901f0ae430986610c3e06f44ab894d15ba13dc35345b7906615cc311861f0c260b0c15c8829101e180c2fe86051d861b1433085b702b243b42a189e912be23e44a9895912aa173c36b892f050a25022dbc80f105215cc3018ec321f60ae430986050cc20b0c30f86c50bfa20cc14082890b6e295c5778ae515761544133896112e21b5c4b745b7901e180c43388f9104e1a042db4827901e180c43388290bfa184c311854311f220cc30285731d8643ec4af8869050e0a2415c86610586187c36282c5104e49cc42e8900904f265c413898e92bf49545744867850e203c414860310cd24061338a5490d30a1c1448281101e20a42b986031d860b0c30f86050d8a17f443386230c26150c43488f98a5e2b6a434c2b90c26198447c895f12d625b44b486d70ae22ba2407c82910d220cc525880f1456286c7f28a86901f21a452588291066203c7f38a86901f167c4278217137e3c7c407482990d224044148dca94b71b5c42649018bfa20a448089e9835e28e2480c603105224047a58a36905321a441985490bee180c5048a4b137e2a1c2cc8f968a9315cc76186230c260b1415c88fd0cc227a40e18549044e20a42fe8257158a14cc0de4829858a0ae44f481c3044e184c47e86610586187c2b986c51d8620cc3038a5b0a66243c0de925508020a24129891f15de1aa40ff882894b747e457249e991fa15cc4f489ed0c0e2404869805693db26fc8698a9693d317f412e8a86923f280c2fe8a109203495441948fd906618142fd8ac524aa26fa434c833023a23f414c88690c0223fe8fc925500ad21a60758299146204742cc88ff0a6e21a247fc5b1023923f608e8f4b14d121a654f928d150520ce2b98833159e0474415857310662b3c08e80eb14622ab414c8a9b10d2296c8968a6d11f706e417d906890d315cc4199059159d219e014877e906715cc30182b905860b1c16285fd15d63da4573482b9e9628ea414c905123e1b4c36e86df13c9079677783a903ca100a413c9ed13d120462a887ae901f00a48fb480d852e0a5447e831b1201202e14b829511fe0a5c14a8315064e23ea2b9c5e70ae617c44df45738bd617c42b980eb1ed22b122b9c5eb0572184c2f7866110162034311861f058a28c414c86a9044e150c415880f0a6215cc54f8a830d122042407c297052a209c418881b10d6))) (q (q (ReplayFast.packedGroup 6 0x20a4937812f010e0184389810d106633840258a8f0dc646c47b9826319e6167c34b8fdb19891a5e1c0824d054e1a5a419c243022e20a44198fc119e520ce4148243022e49bc09181d316b24564676482980c21c4c091811703a604bc0868829106620e41b985f11f82456468148398a0a014461a8381036a06c492f80e9030e423c0d748338b2a20ae28283730ad617c4302882b19a2339c6748ce31d7e0e0432c84d90d6a39e40d889e502da1b22415c5fd0a0a012c54786e323620e1414081b505ce368c34bc345237a1a5c1854829822e180c2fe8f4b1a0d209e2fa837319fd1c4e0988243022e33ac03d85fd0e25090e08b81310486209c2f3905519f9209e121813100f61c4e7a58712903b27944f386dd1329090e091811703a604bc121905519ba26f47a58d03211e3432398c095035d172630e860d0cfe3e32121c07f01b6048c08b81d31ec2179c4de82431a022d6462045bd8b7a17241e647218e421cc41df800f035e2e64129808e8e431cc462a83bf001e31240d78721011e2e62398c5fd071e1cc4625480d84ae1dfa405c5e718ad1dfe1df800f011d1cc635c8c4c882318f420847219e962e6411b824f0492311a387c1330d1a12041dd85ae8de311243438f04897f19c476c4201897e43120afc3551d2a057c378870e83cf079c1004675889211ea16cd16108f5022604480870e6235bc16c8d130cea2d1c2718f632476316c8968cc08ceb0224043803f18b60f8439890651add0b6604480870e6235bc16c8b47007e454462d42d98e62457c6b740898e6235bc16c8d130efe02245a38fcf074647ec302872081131cc416c880b198235bc68981271e3a11247ec80b118b6022433a480b9ade41fc68942d98e6235bc3bf83d305b22d1c533880a85b30b64697480ba47633023bfc4e50d210b663988d6f0dd633048968c5b0b360b642f88d7685b30fb41de914d1ef6111c0588cc10dee04dc0b382d88e631dfc3988d128eff1c1c8b38cc08e631cc462d890324d91cc639880870efe344c821912d22360e8c660923d01611dfe8b38aab19811cc68b18cc10e6202c46bf867b1a251cc68b18cc12236459c68946af88d20412036c21700da003450a80708d570fe44e646918c0a2152037c045074e01ba095d2bb025519866ef8d528c731cc42668eec8c4729148db8a7688cb11941e6461f89f234aa30ccad50301173e26c89d083a7173c65a81d3164200fc82c8c308c27031407345b38b3616ca0e9c1d31976184c6588db51cba47e465c85eb1979184e0e98cbb0c262ebc2cd85cf196a19341eb8cb70c32413c65e85ef0b5e1a1c65f46198c262ebc32683d7196e074c65d85cf196a14bc65c85eb230a32f20e9c613175e187c30c81b903a621f230cc613175e187c30c810d00a5187e12e8cb08c33184c7da8bae8c2701fc2e78cb50c26415465e46138486179c65d45cf8bfa32ec2e78619164200fc6188613196217c487689b91979186630c86031971186630c8cb31f8217c465e46198c2632c42fe8cbb0c06181465c8cbf0c322ebc7548b2103fe14c47b340658a6e07fc03246198c2632c42fe8f4f1975184e2fe8cbb21a6173e7a58bae80a7036c06081c900a5171623891cb00f917061da90aa891f123c8b9447985da19821a8c19108f21a441a8436986d24792174c2e9107d16ee31b8f0a867b0cf485b45b781fa0c0a2b9c63905d20ac2069c0d32129152629381d48a87009c20cc22324b5105e0a490d485b3002c08242c7899e11ea161c3e107be2eaa15cc48b082109260dc82488533091c8fc42978ad6380213dc1b9047a092629b8a90837b138c0998cd682fb135c2248159826611f2078c1631ed903ae2cd854d07be174a071c14321ad018607880eb0bfa06f403080e3047a28e2071c0f101d617f403081c3049101860de80eb0c060ae430986050cc20b0c30f85f10d8a17f40788237058a0b1c14b829500c22bbc54b8a3902b20b64508828b047e0e8c14c8347068a1704353849301c605f2030c0eb0c0a17f430f861304f61a9c13d81bd01d617f430180f1046e16dc0ac82d905060a2c075882915960f3c07882370bfa181414c8297052a0d14249848901d617f42f8861f0c4616ac030417d81ae20e43fb4061858e0ae407181bd0586187c07585f10c0a1b1407886130c32090c51d8a3f13ea287c20c80d7199228640be806104ce21e213dc1bd01d617f430180f1046e0a5c14a827b05b20a2c1a3857285b3188c30982950a82076a13dc1bd0b6e03c20dec0eb0c06184c30285f101e208dc31282c721da434c7288009037a23e413d805715362a7c4ff8fc1150a2ec493b8931082a3e6c544427b837a08f407841bd81d6180c2fe86130c46434c2a180f1046e0b1415c90ed044e181433082c30c3e17c43628ec3142227b45728aef03fe243c29989210802248c36a891a81d703c430f8613058a0b0c15c82c7037a03ac2d685f70bce17ec08e8ec3159e1b143308ad3158a2a1c11d82391456021c7e78a311406089c4e080e303fe035c4418887110a173c36b887b050a21fa075c1bd01e226fc13d854905b2184c3118543137e08dc30f862501d628c47c588f9082e1abc11e8a8315121a344e64549837a26fc07885490b6f090c510454981e208f44df427b937e06f4078827b05b308f4543427b8c0226fc078823701d6) (ReplayFast.packedGroup 6 0x6344068e27077e003c04782370c9a094c6c7824910a907ee40690d30c0607ea13fc645056507ee1df800f011e08dc129885503f603b43a988f9051d07ee721824900ad063600790630319063e00e838f1a820f146c186391abd06361df864d04fe00741df800f011e02341298855031a16dc15687450e8e0cf41c687431b820c6c3568758831b1cfc00e81fb077e003c047825310aa02341f783070e8e06340c7873b22321d0a183c3bf001e0a24047418f8e7e008c00780170042063c193874f228e1d62156c3bf001e02342db8745062a0c3c3ac87430d5a0ab409f8e9284ff0efc0078017014239cc047808d0c9a09fc19d82530e8e1d1442a8315061e1d6451e874283f700741c786b91a81007600e83bf001e005c1c7830703f63b3404790eb0c9a418c356823710aa159426483af050e4692264c0ed0f661eb434689dd051f14cc6d541fb89920c1c147801d001e005c1c786e5237e469401f89eb03f6085c82c8caf190a15dc63546e5802e3dcc34bc5e7035d13261c78c05060e30a400b84c9175a00fc7b98b090c773f0461744c98bca0a3a183c28f001e15ac2648e01060e418c2f28bac8acb38e41248d98860f15940078ecd21d62154356801d071e0c1c1df864d001e43ac0468ecd002e3d7c1118413055601a43df878903460c9c3cb45e5871e30141e28d830c72308a2b2c4c90ad60a3c70090591759132600e83bf0046003c00b838f207639cc7b9871504c617dc1408283011e13240ee85870e91132634b8f4b1f2a2f9a21cc11700f90a3e00e838f051e15ac1d58748851f0e3c00e8ded087230441c88017051e38041d6903b0f52387221cc01d03120efc007807b1d9a02348758e150aca33d45398854860f0eb43a441e18aa21d5200ec01d0e9501ae0a1907a803b01ac00e84130e2604340a38ac710a901ae0078ecd08250076389801d16120434209813b178202b4814401d803a14142098391071e007427f842b03c2003c035907b180a3ef4611406b87220e3c00e84ff0856003c00b81a50f6a01ac034875d0b2610e43de401d803a0efc20183a9070e1ee418387bc870f003c00b9128860f0e441c7843b086a1d7485387b4803b104c1df8403075207841c98391071e240c6028c29003a457418385e5185e15842a887c70fae10ec21a8761214e1f0a183cc2907260e441c78c2d070e14bc3e287d3087610d43af90a70f8100766148a4100c20f141df8393003a12642648c2d0a5e1eec31d854083c307840f2c4130e9507860f2800f0722005c2828efd03c21654050903b02d2065c0348593065107860f2801703c2065c050859483c307941c884150c8a19043068495028e215409d850500f6008c0078017060e01a414586e5046e07841e389388dcb0f141df8f0683cb079438986ec83cb1cf43728855004207945b2871307220e3c21581311c623ef46fb4713878a0e4420984150c7a49e2376c3c5077e44c2372c12f0e791a5e1fa8e26831718440c5463184ce4a7a2fac1390b9f059c1ba44e989d24b1a268c4491e09124e26882d888f31b9423c4485890a124c394438d9d260e322b2cd4d026e3042291c6411cb1147e3c386dd0f09086e10d802900e2003417381d886bf11a454a435d86be0d7405240c58dda1c6202ec2ef018a0174074433b867616da25dc45d093d057e4bc891081df03bc0af40a7a006029a102c631039a081225cc4010b0e0eaa230c25321d90a6e291856507260092121cf4b1c1108ee12d88d4810308ec0404117822e090c14d84610bee12e2230c243022e0a6c7d584610246074c08684b90d4a423c596838104aa0d3449f85fb0bce1c443638b3510e22cca25ccf4b16610a6e09781e50536021c2308123022e074c08683811e9633c4352908f0bee09542fd85e719de46f418e8cf51ea612e214dc123022e074c230812f053512e632c884110da1b4c41e429b853612e484785fb137a3b5468244b9937a3b54058861f10a911860988243022e2cac0f28ceb0246074c4de8cf71fde416461d41e58486045c09881e5165600fc2ca445f8aa2273a0f2cf4b0246045c0e981e508be36e42fe8ce524ce0f9c680445f88be048c08b81d30a0a090c0868fab165e2cc4352908f24f2494459684610bf2179459a915d0d862ccc26c851e88bf090c091811703a6117c1b9c3cf0a0a0d461d4840283cb090c091811703a60d44282837303ca117e2fa8b3086e717d46204351825e045c09181d3048604341a883951b7227ec597882b16150d4609781170246074c1218697021a0d445938c3719ca3b5c7f786a50bca055467185f924f2339c1f48ce9088e136425c43518246045c0e9824306a22cbc61f924f104e3b5c2f281550bf2342425d8d0a86a304bc08b812303a6090c34b83511882423c2f28c3d104a310a1a8c123022e074c121812f06e60d4468088251a1a17b468786591a4d0d462828373021a1a942f285f924f2494422f846122ba10ac36186b706a2340c2e78d108d6f159c74381f71ce50d462a886b7166a34141a88ed68d6f19644f789f10da2277a1a8c551083e27644ea89cf13ae1b4435b86570cb610ec1a888b1033a263234bcb25186a0e8c6dc85f51dde3b5c7f785e50bf2334466c8e87227608940588cdd231e2152121cf630486045c414869719de17dc7a58cf08d2f048c08b81d30486)) (q (ReplayFast.packedGroup 6 0x16c2109c45d208908260dc823d0b360d4c7ca42039fe6080a102d06d03a5080e1048d3b040a080c68a90d118963dcc0178e66841317ac1024207a0b2312a101c203178e3d2c69e85e7040b415469f4203a0aa3edc69f825d0c9a043469e83d70b36081469b820309c63ac2102c59b0bd639ac69d4203840a345411e82391a7a349483b90d5027a080c69b42059f6e09743268d3d07ae090469b8d25027a080e7bd81d283ef190479441f18da61b5c43641eb88364b720f2c00f06ce168436341a1801e07c40fb802481d7003c1b581f28147045c041402380961b8c13180eb0741007617182aa802f18ac16e87270c91003e3a5820503421d1c0f280a3001e12543a5400f83ca028c1e283bf0e7a126c31e8017003a1a7c34980230e860c94030800e8047028c0f286930d321a7c1c98391052a189c160918080430d0c2e340178ea206843a380a30db216243ad400f8046008400780170e9e028c1e2839307220e1c313875b1d8e07ac05841a181461b9c05180610e9618f41c3875b0342080c3a8420581460e4415c420381460e4415c874a8343007405186d50eae080c0d041eb840a129425481eb0e990816256873e84033bac06884c683d70e441c780d10865028e0f5875901460efc00780170c0217ec3028283050e46fc739808f042e15943a981af069d07ae0078017071e1d6405186010c0a08220f3c3c90e0107861c8846483bb00fc4d141cf865625ca0e6c6d11b4907260cc833c834f0f3c49641a18c6611e20c7c40d0401028e34080a2831b0a4c22d4153878625ea0a8c1271e2903be27c8ad88187062410340b787d2114a04fc917013d028e00e80c30146008c007801700421d5c36d874e814703bc14480ef016e054417582850e920e3c200832f002e008c1d5858103f20eb4183856b007e144c25c8061031e003c0ee875b0ca20d8485482d30bd638048ec86c50c1a0ac405141518e921004077800f002e0e3c14584c88147028c0e487750ede073c3b640c3839a03ba05bc0ef018605440d382b503523d4c05b876682a30e0406182ed031e0f141df8023001e0084121828905160f1c0ee877f05d2054c0cc818d1cda042c53d849902a106363c08791066229620a9c3c5077e127c0a98e6d0f021dac1998a5882a70f140108109031a29640a98762831b06343b183210ef90636199831f0ec903be0c68746818706343a3801d0eae1b6c0c78023001e005c010874f003a1b6c0f3810d03120f1401081a10352041439f875b0e76030c0f087448187030c1b082910cda0c841aa82ff01de1c3425282b70e3626c42ee875503d61d020f3c38d034e1cf20f0c3610f9d077e25e8180831f063c3ac833b0039063e0c781cd8cce0ad43d3418f8d66063400e85b708761e520c6c01d06de063435986d30b6e147c21d87b2831b0dbc00e81df0fc210ac3ed85410faa06342b5856d0426063a0c6c1df0fc20074215843506de1f6c16e85410faa06342008391071e08142ee8515051e1c7c37d83ab0f7e164432e81e10f1e07340f3420583be1f8400e842b086a0dbc3ed82dd0a821f540c6840107220e3c1b38793075a0eac3df80510b02164432e818f03c208143c745158b9a17742ec828f031e07ac28a4541803a0dbc215818d0856007421a838f097110ae0ef87bf056b0e4415a42f18b1a4572102c56f03d20c3c10241df8856007436f85770ac2163c17881df0f8a090e2a0824285e316343d541df8a4e1dcc011800f0e22084c0ef878b101e1f1a121c2f10b0a090a2a0c5c30a8115de2bb842a816f1e2405b875c8b6f15843d287a10da21e6a28fc51f0dba1b5c3f045898ca219bc0308ef48a830e4c31a85850a8115de21d87488acb1624076443b871e163420083aa885710ec00e42b58c6e1052109c393071e10aa104d1a5237d080e2c687488397082415a82028393084c0e481cb0f1915862b087e10db21f322b0c6df0da61f4221ac4350fb61b843e642b98c7a0ae228fc7df0da61f6a1b6c36d0b15132603483ac88771b743ab44358dba1b7c3e5442b8bb215821c3c6510cde3bd219dc6cf0ead0a3e28f878283c307843bc42438726008c00790610c6a151a0c7c18f0fb107863b886dd0eed063e3eb86dd0f3906363ca87b10dba1eca00ec28f0486063c00e833b0bee0a3c0c7818d071e07846168c290bfa0ebc1c3433b97263cec6b441e1867607841478243003a0e1c7218e010bce02bc7224387871e0a3c1218393070e179c2b087af0aa21ae471443878d72389a19dc1e1071e0a3c12183930be217f42b08e471022390a0f0c38f031e0a3c1d781e10bfa390a0f0c38f031e0ebc14782430be217f42ca86b703c2391a147cf4b031a090c0c78b09003a3cec5ea4243831a0e3c602828f04850ab680d8df6851f0e3c2f385fd1c1641546f6418f871e063c01f8c85003a350414790a51bd909267368ee0831f0074147818f1a9a3aac124418f803a00fc851818f0e410a3e14784010e910a3e1c683bf08060ea41c38391071e1d5c21d84350e76429c3a641fb83f62f02124c18d049206341478bad055a07940c6828f175a0cec1df8403075217c40c68c2907260e3c617856103c10e36011800f002e00843a7433b831a0ab427b83e718450ab60c685e518210a3e0c68391071e422c611842b0ff909265e0801d03f7459c5ea418d83f6) (q (ReplayFast.packedGroup 6 0xdd6120888a819b15a41da8545019a42aa19cc13b09f6059c1ba83391d391cae7a58afa8b471ae45b6454796b6452c46244d7847a090404444bd8b3e1d6a1e5caf10eb22c1a195c4d716fd0c7e2a38ecc83fb35f472e8df083ef229c633405b83fa016a066c3d5009601dc22e842708b60bfc2d185df0e56392475086a102ee12f419584d3063e03340fb814b079600b412a81da8eef0ed45478a7521560afc15e8fe28eeb051c1c084fb20691dce1ef923e8657117421384bd06561a8424c42099f8612ea0fec1fd04111dc60b3871c8edf43748de469d8d960c7434e83488edb135c2788d5a8ed7135c60f476789ae38b23b2c3630ca910ce5b28432825b04b409081d288d73a04216846b02091d8e57c8af323c62c123a8c75117211d868be827108651d7e2f38b6d1eda058c7b58b268ebb1ae457d471b87021c6a3adc2671eb11d6658280c315e90ad6598844f05691d5e8d682b48eab05dc3974753a5aa2c1215acb0507462cc408b859f047e0ad23a8d1e316651d3e5c490b316611d362d98b048e9704cc0938b388e93099c00080988cff341c17e80568cfb19f433f4345868a0b9c0da4655860a19f432a43cd8d0e0f32219c16f0142004c0bc8469159a185c736861d08651d1e7b6816316b2442c35c89bd05b6338a3a2c80b18a91d0e115827521251d0685f91390dc519fe33f82fe8e7f1a3429b8481077616d239bc8f90e6d1cf616183f4813b11540ae809c8e230f74388473b80e2244c79e47299cf23d4c3e48e6f21391c9e35c8bd88e430f841ee8ba48823104431e92808e3f1ae482c8b9e8e37059c38cc13903611c4e35c8c028d831154360471187c24b2a1f5c3eb246902f60eb800501790e261f58fac835b141c09d8163246606b40d883891cf901be10e806e881f3d8c57e42c788920b1a206c40d081e042236dc0d9168510c602b82a11b910896112843086030a846c2416582ca0c0436d470d81ca1fc2381c12510e5034e00f80d285b3138c34682d88d87416464946799ae21b0c33c82fe8e03144418946fb8096167c4d246f99c5e29cc68146dd8522021a36dc139020d195636a890700f20bfa2c6c4e71309149609b858c802f1b7400b40d38016034a166ce6f0db507de32a81f6858b0b1416641e58e060792167c53b0a49031e2e680c680db00a403642cd859a0b3a376c4e31d650b5e84182d68dcf19046ba46e59d5e142c46f46e1935a296c4c346df86d6029226ec2031a6910ce0b7923881a7103c069843289a744d424c42a985522f3426c8bd485d70bac26e84d323a2351236dc7110f92076a36bc83b24e2217a269c4e109a6350a26ec4f5154613746a742eb85d645546a646d385f62eda191cf2d010d0c3e191830e89670ed442141f19fae42b207dc84103e203ec41e436f90de2014259885a864f207446189e30da6264210fc655043d0c8e191831721310c8e41083231059073e4118835062a0c9c41040c986de03240e78977062e25fa1b7c36f12ea0322175d19505d50b8e1a5834905c63a0a36ac67f06091b3e166842d009d0c3e4098815061e205a04ec0f900020272360c1550f3d17060c080d10b811a666ef8af08c331864050469398161964608467182ae056c663466f82422fca294c1ff0a5119b62698fb88a5308e429442df87aa04ec16f44e9826613a2333c50d08263abc4cd46499ca601ca31cc6411f4a105231bcc8b0cb2324231ac1710d8118ce59e8fdf1a2d151e0048f7288df45b468e846f0c22151a313d16719f5184e84f8b888bcb08dc11541f3a0aa2e12053c1f3014d17761ea8de08bb30f9c60e42438a5e090a2ebc9bd1601169634583a288ff113c23f445b8b4a116a292c5a30a490a6e2cd85ae8343068414d45c9a0aa2f920f1c65b0cae078a2e3d055160d15de09d85768b87141c18943c5878a32622dec0ad248516de2f58b068b53002c39445a1937a2e922c8d0651831163e22b87088b1b3b3400583d720ee0b7e23182de8b1317241824585820a002c6e045779cca13ec0b38375019e1be22b6c1371f6d158675282028a97427c10145418bd6015a28fc27b19b9145648181451f6a2cc227cc33d1d3913ae5aa823903b9132683b9043074512fe79982028973459c10144ad83ba2c42254c4eb0405129664a803f1701126e67d8d951a460e8a24acb2d1f9e3402247ca730e5a0e2c1c0885488f304dc46443938726318a232cc6104f631c222dc46705fd114e5aa827b16c510ee13d8b4c886b31e413d8c688857365c13d8dcc879b1a3442a43c9a2ce30ea160c24105810f1e23385a905fd0f1601f8b84877f052429c4387a2ce0e1a1d9ca011ee50e4e13d80b08723039406e8cd2871f0f5c03a8320871b033c0854387807e30ca1b0c253027a337a1aac03f18cd0d4e47c80ed075e2112103c2910745080e10186b9167600fc10343438232074a007c00f0b79057e007815e80bb003c02e433d801e12fa19dc00f091d07ce00781f281a7003c069432f801e184a195c00f1fc10c9600786708643003c82b431f801e398a183c00f0bad0bfe00783cc804b003c01242eda0aa17ac5e942eb9546355a14ac295188d0ba64de8c5085bb26f45a042c18826206215cc15d1b7d0ade33f8308856b0bec790429584f63122149c25307650a4611c8fe4851f08e42a5428ba02e029a121c59b0482) (ReplayFast.packedGroup 6 0xf5c326812d20aa3b541ba412d825a41dc555910b07ae19341f7827905d20624176877305510bb68b3851e85d341dc0258ad50e5e2aac096818907de09e40c080d107be008c154c76d07e504b61eb864d20ee442c55586e304c60ba4176804b15aa1cbc1f782a90ad641dc555910b07ae193482a8375025a0e8c6d482a11a1a04640b6412d9ba204b21bace471b5a09ec42a42eda236415494d8d6685d341dc555804b15aa1cbc88583ef04f21804154c7770b8109e6371838f0c02071e2ef8568825700cc01a8061025609e475581c704f2179c47190a084f3071c13c83ef0bce1c541fa429584e2417213cc1c70bce17dc2fd877920aa35ac6e88d5c838f09e475582790d72179c0e38daf180503362f391b701990a2e82a8bf484f311741ea85e7038e080c75a824509f645f40bc8735093209c432f858a838f0fbc2f391b7210603362fb80cc82570184019812b038e09e4755922e84f3427c1f780c31e96062461083fb0bde0aa20e3c1c704f21ae44de8dfa84f3071c1018279137a3d2c60e8bfd146a3f04610859b1cba39ac2f28bde84f317ac7a5875883fb456460141c9a2b22ed20e3c1c7221626f482a8e3e838f3d2c0e3804b20aa3dcc2cd8bbf233e30820e3d0bf137a2f32095cee7006600d4030812b038e080c02581fd049a46440e481d3207e2f420fec1c70406012c35c80950c460fbc0fe8279052a2f448c8843884f3012c13a92990bd609e4750828b0ad205dc94582a706fa1c8c28d86a30c1a4a9214acf4b127907f60e492c917a107267a58bc504820ee41768bce838f11740b784fb238245f481d81791b2609c401782d3070a441c825412b806600d40e381c917a204ac03f41c78d722d643ba9083038e0e8c4568c008393080c1f78f4b038e2f0c2f585691d822f3a0e3cf4b0eb2420c49e4033806a07240e38f63006607f42f38711214107f682182e8806700d40e481c71ec607f41eb837503fa035c4de8a5114a6327c6319055006507f60fe8253049e26f4109c393193d07f67c582e8838f00d40e4806103fa3d8c0e3829504ae179c1eb8daf209a084a14ac5ad20aa1d120e3cf63006a07240e38253049e01840fe82951b5e037425f8435242a0e8a25fd215011110d64778a47149200ca14ac29518a9071e030803503923d8c82a81fd01ca3b9c0e34375950204348174213a2ce310a0e3c45d07ae01d41018c5718aa42b406d85a7038e00ac89080931892486c8a18374838f31546238537047a224c0e3889083fb0f5c8219077028a13ec0488fb71d3a149411b868103fa03bc21a920f0992310417e8c6681df0f5c0a28e9d11ae13ec22e80751d8e0cf410980ee886b10d465541fd87c245da0e4c1c903fa06bc1a9c5e70e220fd20fec1c91ec616820e4c035039206bc82c861f0bce415494941c983923d8c5d485e70e79072682a8f4b1ec62eac2f78ed5175905b606d80c0825b02c413d85411b3d00d601a86b9025a05b42f3910b1be607247b686b92216179c5ac8177040641fc672416d825a164401a86f902da0fbc286880710a107268708dfa82db0fbc0b687470ac21cbc0aa804b23220fbc0b687471d4a08120b6c6b902da41546fa416d8d7205b40e4825d1c6e36bc6a941c98d7205b40e48e371aaa365c2fb80d7219638d20e4c6b900961b8c131919102da0fbc1ef81c90bee15a42cf854d0ba507263138d5282db420c81d8df30012418a096c591006a0184096816d22160fbc2b0910b0bd607f4326824f07861d0a0b6c35322163db435c8def039205b42a543539eda442c35c8b5902f6080c75281c883fb16b41a941c99ee6011c00a800904ea442c7b68ab503fa3edc12790890bde07640e4828c83fb17ac0fe412d8df204b43bf918521c23a946ae412d8df2164401a84bf025a39dc2b0872f02aa457c102412d8efa038c096477d80b624aa096c77d025a147e28f8ccc825b1df43768115025a34c23bed1ff1532074a25fc0350df212fc82a8cfd22ce355225fc17723221cbc01784be8df3164401a912d0efa1dfc37c838121c241543968d028df3164401a877d0efe44b487080b120aa1be23bfd1ab07e91df61f78747a1061b061d6894289eb0ed4209899c806b484401a40e39f6e016e08686ec80ab23e407683b5108900d636085911ec6038c62783fb09ea17bc64d403380aa00d4019805a81c7179c64b80e304b217ac63892211929038e2f38c9718c2119412980e28d831b042c887470efa1dfa3c0d0e1201631423bfc71120c91df68c2877d1d4a315a3becedd195e123c1c5850118861d6e09b902a8e8f377c360d05520b232622c8c5910bce1b047a581af0eb61d1c3be85e7203643846ad477d8b22179c36081af0eb61d1c3be85910d821d6c2f381af0e8e09d475081770b891df680d82028eb73d2c2f381af0d72442c6f946c1a42216442f78ed5183516462c8875b1fa21b023bcc3ef0eed1b0636090551d563552360c6b920aa37d484190bf0e5e38bc3608cfc8eb716443ad877d230a1de23bec5910eb61ae43be8c032106238c832477d8b2246143adcc190eb636bc5e5475b8d722fec0c4859f0eb5164682a85911fa23d8c64c47799d4a2f4a3adcbcb210642fc60990211771164616190550b211d6635c90551805084e1eb80750642169c0a288d709f63a740a9833d084e084a2a2c1471a65)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x179c0e3809c82fb071c0be81f3835e171a0bed08f0bf605f20e3c3ef2106442c3bb85f722160e4c7a585c6810700cc04185e722160ad42f38352810700cc041409d835e41645784083a0aa2c1c7e88b84804707cc04e8023010600cc555839d038e09e409f83d7150210d413d90a5161d10d613d8b3684f3179c1eb813f150209e45a1439d83e602741eb8023027e2a040418033073a12b45b18b4706ea099c7ca83a2873b2aac1eb813f15020dd41ce827904f60fee82a8b54873b2d145868291166d0dd61eb813f08c6095c75686f484f32d4c36d818185420494060409d8d7200cc04e85e7071e02742f38023010600cc174827903020dd41c8d0a515e10dd634b827981ee3bc413a804b199e175a095cf4b0c25027635c8033013a2bec4568b56813b020c0198279013a36bc5b1409d8066020c04e85d71de209e204ec023010600cc04e82790eaa4294588409d8eaa09e485288ad15e1008e04e8033010607cc1ba80230256074c58585ef07c2236459a412ba2ce04aa187c2fb06073fe400182328257008c82c8b0c813b00cc04181f306ea008c04e812a838f2ce485284ac8257074c8528b0a813b459c1c8402387ae1ae40ee864d0046442c1ce402383ba1ae40e38023164e33545b5402387ae19340ee804b0e5e186418182bf01a20aac187812b09d6008c04e8b30861f095c2fd90af061d071e1eb864d03ba1ae40e3839d964e348c5a441c787ae19341f781c7072641542294393a0aa2e421c8d05516890e3e57d8f4b16d90dd601983751d560df68b38af286eb00cc041827883e7020c0198375167e1ae45b481f32216429458b43758066020c3a586ec85db060434b915115e106062f381808587407c580427995ea3fa403f41cba30a2d120c0c1af15e903de2f38af5012f3d2c5a14083806603dc04180970a4a06044de81ca83030f547c7818083972c047a58b888303118c09d88cb0bce05f60be8dd120aa2e520bed0591631025e04180f70066025c0be8b25016248f4264417d806603dc0418097028a3edc821817d19aa0df4598417d85862e22095c12b16622c8c8fc8b328257027422991f90b322d3c17d845502323c8204eccd51711025e0418033012e0ba42f38b63016246845924097810600cc4568af316020bec22a809715e2057404e8b070bce2c1412090d901f102761ee82670139025e5798b0105f6025c58282410b363b8c13186e320d2479c57d40979602179c4638b06810703dc22e84fb012e020c0b38e750ee1025e07b803300c2025c82184c907ae03bc256864d16c62fbc5a3409780660ba42f3905516c5020e07b803300c2020c2d680971f160f5c0a280ef0c9a08dc74e8681241e114a04bc0831e9600cc3ae8f4b0482420c04b859b1cd6060204bc5b721062bc42cd824115e60bec1338230810703dc019808320860f5c28a864d1a462d4a041c0f70066020c5988b05045a098c8be81ae810704ac2f380970bce020c11f85c68107179c0418af115e62c1c133920c812f0f5403b90831d6a09148be817906d6116c39a809682573eac08c8af281ef00cc13c812b01ee12b41d183e102fa225c7d6417d806603dc13c83a3025605f4592856d026e059c5a385cf0d5e0bdc005808b046e4a5a0bec033025603dc25683e116b609e43fd83a281ef04ac13c8033039603dc2b683750ada05f43468493058709ec5a7417d82fa2e2207bc2c316fe2cac5c1845505f609042cd80f7021a3edc11981b916990b0e1768a7305850df613d8b2285870d6c59641cb825609e401981cb0ada04dc0b385cf0d5e002c0468e6d1002140420986ad05860dd621d8b82858723942748b92839700cc13c83751706072c5c282410b3639ac2f58b8084331a2416141cb806609e4095837517062cac5058a070232090407b827b24aa3fdc22b8459169a2e0429a852b049e086437786010de61ab45c381cb0d1223d21bac2d905db19bc598412b84f200cc15a82e902560bb41ba81af16021c848b7437580660bb41748375160a0d6c5804375a17e00cc7a585a285db0bb41a9c1af0d310ba66d18af8825700cc13c82b502560ba43b18f4b0e9e2c72174c03304f20ad43b1803304f20ad40958f4b05d22e4488586b90ebd0ba60198f4b0ead0ad657f8f4b170504ae15a812a8587091c93242b596b21d8c3a88f4b056904ae0d78b0502562bca13cc03304f23ed409b82c305d202c45ad924116490ba67da813705d22dfc66a8b2a85d33ed409b810d05d10b0e13c8fb5026e043401982c316b62fcc59242c3a0c6002481d8fb5026e043412e85e700660b0c5c28b2b162e2d34133823924190b0e7da8137021a179c2fd88e9089e2cd486f8b3284f300cc13c835304f20b0c1ba8aff15f205f4580437582c6364c85f83ef0bce3f445ad8b8516d2151c11f8b4d0bee09445c083af0ace395213cc2c30bce09e4176d0830ec10ba68d688e8858710e457f8af90cde2bca13cc27915fe0b0c8324279a29601f20c0ce01160504b63768b848257138c23f4035874216041ce403387de018401a8033025604b413c818085530f5c231813f1b8216a424f4279806a00cc6bf812a83030e44101412da0ee0f5c03b83ef2216012c371872f15aa2aac136812d04ae410c04881c7030203442ac90ab0afa17dc2ef8a7f05fd071e371838f0bee071a096d0772216) (ReplayFast.packedGroup 6 0x192202dc0e100b6080a071c36103a5016e011803f00b626f432683d701c61b0a02dc9bd0046009c01f821301620a4c12986c300b6022a109c30d004600fc82c82128493091c099873e843709ec02b4203804600fc070872107e907a6020828b075504d628381b080db093c03640e181c2092409a80e300463edc086824f04364a0c1478203004600fc94184f10ad6070c20990a518fa0f6c9028f1501b20304211800500020e6c2228f490306085c14e81db0a4e00fc5268a4f0b360904475829f03d241a411782f91fee09aa147c64d049e3edc10b802700ea43ac2b6806d051e3dd403481a51d910a3e10b85871e49086e0118fb7021a0fbc17681bd075601147ba80d50436008c01f83091a520d8478681d28437008c17680510436429491084a4843748846a841bd849e085c0138075043601c4006832e826b008c124802706fa106407081bd04060ad425481351b3645440118027083200fc83f828f06c23bb4636428f8046009c20c803f1dda30da09ac02310ea02241b08135051d0ad6011803f0612008c01f830d05690b6606c9228856b429423241bd80460924013837d083206248758387037a2fac83241bd837a008c01390eb05b20222067c02702ce0ad40678e5e870f008c124802721d60df420c80e10d7236c413d8d7c826b04d435c8cc286fb038407688f91d790c261848361214a0f22184d0a518e101a61e08f5f00c201a406f81a50346065c1468801098a2aa40754303846e1cda176c0230c9a093c7db8217004e01841f790eb00da0eac022821f1eea3d7c0d281a3032e06ec7a3828d06d6200215ac02721d62332062c0c5084909260709211004600fc82c8ba283f31a1c8fd41539eae2fea070c15301c2008c0fc8075004e0f5c1498c6f0c9a0f1c190808f0612165c11b8249056a0f8417687330bde03b447c88311cd6236463942ed8642165c35c82ed22ce3342176c6b907c20c3c13d8cc2856b008c01f828f04f6459c61a428f870e008a124c3210b2e008c101873311f239ac02b828f1a5907e60708ee7004600fc82c8b9882fb04fc24f41538046054c0be81cb804e0a4a0dfc57b2515054e011845d02a605f403a802718de0f5c20c864d05fe03b490d90550a3e23e441882fb011239746ec417d804600fc39e415382a621643ac415381c2080c011803f02a6009c63783d7011e08dc82a86b90b36320c67383e106060bec6db415383961c9c12391f90e25038601184fb00c20bb4022821f04922874145817d07023afc0a380df01c2394c0d8820f04de157c02781f9084e13040df81530bc50a2e02280610052085c8c48e7b1e8d05f6124802305da1ccc27d890301da17bc1a7817d04c22534277837d10a9092601182ed008a087c03084fb120609241d38223250643e42ae864906ee05c40d88ee1028e0dac835424980460fbc1768045043e018427d82b5042e396c8c48f7504920e040a38ebb049a06c430383691e5e1b9c4a84249804613ec4818fef051609041c7816704921dc21c7c3b9184e2e9c5dd8267023248320ddc1bb1b9e3a7c87342b58046240c15a9055184d0df69108c2886a70b2c89b42ed8046240c7f7871e856b397415a42dd89f640f215ac0231206172213cc69f24c107ce32c858c83971ae45f4412d825a015a0bec24114b104b66e48d2319f104ae32c8c44813b17ec285408399ca0bf46c040558cae1a3a019c4e30ecd008e82c8023010641dc095803300aa04b40be8b17013a1e020bec3ef221617ac1d785ef0ccd04b6095808300aa008c019905517162d1483b8bf7078904ae011808320ee00cc01180830d7201540958b1316d239dc254923b164d04ae82a80330046020c35c812b00aa442c5868ea5162d04ae5b78b1f009639dc05090771666055483683c481ef04fc2318584819b036c7b240838d7200cc0668083071d033607b802302560c4c26685e7006603348d383f2825700cc06686b9164e12e401189fd00661ae40668b2715f60d4c088820281ef033401985e7234e09e2066c083004618bc06680330bce2ccc09580f7019a179c0198023211e26f45c5412b819a00cc2f38b85023604b207bd1671689033604180cd082e008a066c0551b5e00cc2f380cc8107015401980830bae03dc095809681ef0b742f3909f20aa2e2a066c1cb167d020e02a803300c2020c06680f7035e0ad207bc0cd02fa03dc1ce837d1e961d4a0bec1f307de02541e58f4b168636bc5c840cd87de03340be82b587222bd20bec5e70c3e41545a28edb1729020e019805502fa0ad4041839305da0e760258275199d0e4e15a8db30dd905f62f38083810605f459f812315fd05f60988ea515e9020e09683df0dda428459f4055804600cc02a835320ee020c129814301220f04875800b20ee0e045b2839307b641540be8d79070206d492f863501d20b9c1a2857f2379020e7b8808307ed0e4e5b4872d164d0d4e02a803306a6179c8d383f486a71ae41c7432b828e095435291bd1d7e424452142798d7241945b441c78bce0954531409d87c209e2041c4e3065501560118033010643ac12981430016096483b89fd070202745b283530bd60fbc02a81c686a7071c86b83fa838f26f45c4409d87de027482a81c702f909e61ee8b18838f17ac02a417d96661cb45c2409d96621cb45c1408380c200cc011808302fa)) (q (ReplayFast.packedGroup 6 0x35492a852f077a0be411b87392522098c2d785d5013607341ac84b1088a196415240f5803e2e846058bdb01ea434457e40f5803e2e8413c83ed1456173402281bb1812099c18480f5176e026c231816102aa232c838846b0e3a3044349800b0d961ad47af885714f60dba13cc01f081e007c5ed8c0b181a14c42e680ed24aa214c14f82ed046e181c043827914f90e462cc83bd24ee111c93d438fa1a60df41c38b3f189e35448688d18870f434c30285fd070e38cc5c080570b3223e42d8823700a604348a94387a1a6104c07690d3070e036c1c89255046e454c0a186ad071d0e466ca8e390a6619644558e7913950e3e06d85cd0a5e49544ce88ab139a49cc73c83331386236c4e54387a1a62d345c19255046e091c8a9814316b50df601390ed050e4452199c331066605b21b6c3a51f7617f4196436b803e301c7078c871a860dac12e8fcf1b0a43445b9436b803e383c708852f24aa49dc1b58b7309ea036c076856d04b233ac5b0808686d7007c11b82b519be021c09b83310b7a33aa0bec5fd0c0a434c83b80ed18ee05f46b08d2d1aca086402b417d81ca181486990770b9a05f41b580db24e622820bec60521a641dc03a83cf06d6036c455915d067a22e40be865917ae074a1b5cb4316720a6459b43559b72061e28281451f1601d41e79077208618142928289036a06c492f80e9030e13e446b42e9979e2f5432c8bd10a5e495411b85750af2153487d8af501ca036c0ff8441088a2f0c20d84cd059a192c29188b882bb14141e7815d160a0e8c06d8b61177a01e47bb833d208d05761f68505079e166492a852f077a49dc223868102ba49e47bb810d05d2036c7868bb285d30cc40b6415d96121a2417440f9803e0f5c3268d1720ee1b72075d043003e3e2c11b80eb191a495464540eb803e3b340159077010e03e400f80ea81f3007c7c582371d9a00ac92a82911b1503d622a815d003e02b407a80f902320bdc2df80868377007c517804507aa2e8422e84fb211e021c19c8bb702320a445ed8029042e09447ba85fb03461ca415786931d3a1da4007c00f03b5068e847821704a23dd40d181970376394c146836b24ad0c2600f810d027637f45db42f9803e3034605852f0b320fb45148a2d077a49dc33582f909f6141c6048c110d26114434285750a9e1c2217cc01f181a16641f68c0b077a111c92a823705da28bc2e682f9181246745db81611b8a083c94882630e0a3d6425784a71822234421f42f9803e0bb46068c0b0a5e49dc340849d0b320fb41de866b145228b413387050ba61acc2a78dbb24ae24240b386290b1e2eda176c01f008a043409d8147176e021c056829f1e563dd214fc01f181a302c5ed824724a9086e1b684c28397072c10d90430bfa137210dc01f039617f45fc41cb8396007c12e8fcf208617f46a3801f0c65084e7ab8bce8397007c0e585fd1815072e2fe81ca84073d5c4128ba48397007c7ab8ba082a72e8c0a98c14838341dc869811d1a4a31dc69e8d150b32091c2d8415982b241dc869811d1a5a015c6b0816b848e23fa0acd07721a604740ac8f5718a9056692a8fc1046e43b459b82471671047648183b11df903ae10d8e1e8067007c5d08c0b1eae2fe2011c4f7079e117489284c302d61cd4775854503160e6200fc0330bee056482a90590066179c00f92111931007e82c803320aa16b400f8ee70e89007e82c90550066179c07580230382007c4de8ca080470fbc011803307aa416482a85e714ba16b408e81cb0052085c12891a503da004479282cf0a7e3cfc2dc82fe8397415407581c1838200cc1ea85e70a0e1a6c1958f772366028a0e0d05520b200cc2f3929282b300fc01140eb804600fc82a90590066179c5d580231f9e00ca06fc6590d6a21ba00fc023008a3dd406f821f00463dd40198251042e00a42d6811d2312423c7f581bb003e006c729837702e20a340759256804b0704012405ba37a199407d4033804600fc0d7802302b200cc01f805b03960e8c1018ba90c9a13c41eb8213192d080e852803282b3008c01f81af0066016c0ac83a303973a94011803f00b642945d481cb192d0566019812500b6008c06c80c1054242941aa4033804600fc0d7805b0046080c014803302b20a4c1b082591f6e074c6a9810d17e5056602d8023007e0be2019c023040600fc02d83090c9a0f5c14f805b074615b4011864d07ae3edc086805b00a20bb4019837d14e60564224849486fb008c01f805b192e33ec6fe8e2c85db008c14782ec8613016c5e882030612016c60b84e3004600fc74d8ba88613016c1d1805b004600fc5d483e1137a307c1f884ef185a0e2c16e8bbd015a046405d80d5086e3dd47b780451801080e1848202853f198462a4203853e080a05fc2a1026602fc46780a905560acc08482bb134d0c26011803f00b60c2482c8c548613008c01f805b056a0be682c8ba8856b009c875429f80b60e8c271821387ea0edc0ac4203804600fc02d82031752325c4818c5484070f8402d83a30406354c60b8d9507e2016c266803309de38e41c5875b1a4633ea101c3e107e2008c02d820300b60e8c011821317a231bc135c2a10b7a074a109c4ef00b6008c481876b185a0e2c15082dd0b7a2ef2101cd1f12062f8a02dcf4b00b505f61eb846302f903861d3822302761cec87c8dc50aba) (ReplayFast.packedGroup 6 0x13dc25d40738072180c01c80730bfa039a039c0730071039e076834f01ce015c5f78c2481cf0f3c2e680e701d643ec1d2860508061ba44d9865917de30b2075cbef1801039e1f68bd917c643ec133854d248d01ce2fe839501ce2fbc03940e79eae3092039c0eb00ad00e601c811d00df3c0c2714039804600e403985f709e216640148223023a06241358391074e01bc0228267045e021c8b384c123b2039c0df839e84d703648b384c104ce063481c808702aa09340a0820d0d6100e6011811d05d200e41748bef09e102f612382d880e701cc0c484e3076a3fea039c073023a02f41ea80d922ce13042cf8267045e021c3529009099a17ec2b08444845f03640c6c1251e2a0304002822f062e08d205ec217053e0fb427885990a5e03648b383bd0b6213042238237041a099c120809b010e055494a407385d20a7c29980731f3e13c2039c2e9023a00e6148808704aa167c13381b90d4a08d48b382f7098217740a084090cba0d2a011c023006601cc30183fb0072150c1b981c505da063424989fd1f6a021c09b80bc838b036c0e2418d953a0bb201cc3fb02fa104c01c84931f9e09744fe8257075a0bb40438239128900e61c7803907da09ac1b980db244e45641cd8e610aaa06340e2c2590ada021c5b083e0831b13bc17685370c02116c8fc9277038a1a0c342818d000d09ae1c782b5010e0f9c22c828f019e007c2de83e0817b0bf41f040738066008c30184948067008c0198073017a09aa19ec4f7034e0cf425d40bd8c06150c1b583d720ee1934072808705de036c15084c50932091c05e44c5a0ee021c1eb864d05de0a8412b84c5111209fc4484579834e12ec31e8909043509ae039860304d502f629b80bc8aef091c15080bc84d7073413584dc898b0bbc20b8239010d102e043827b05dd09ae01c826b04ee0daa135c02710b20a4c1778c6f04d6021a039c603099100ce011803300e6061c205904307ae051454081bb1f1608dc8fc80e088173d8c82184a9028a0f5c7c58a81046e47e417c40738046180c039421b84361312180cf77208e1a8420a840b05bd007e00f83008647007c1914575803e466a2b4c01f0c6d158600f86928abb007c793454b803e200a2a3c01f25ad151600f8a028a83007c7124535803e3882295c01f1409021e00f80868a3f007c515451b803e28a228ac01f181d13e600f8a2c89e3007c60644ef803e2b0a275c01f1a9513a600f8ace89c7007c57e44c9803e2f22260c01f176d12fe00f8c108973007c56844b1803e387a254c01f16f1129e00f8d8a894b007c6f4449d803e386224dc01f1c4d126600f8d48892b007c6034493803e384223fc01f1c1d116e00f8e1488b3007c7064457803e3022229c01f1c39114600f8d448883007c5ba443b803e386a21bc01f16f510d600f8e12884f007c7144423803e33ba207c01f1a990fee00f8d4287ef007c61c43f5803e33c21f9c01f19e50fc600f8cc487df007c67643e1803e33aa1efc01f19e90f7600f8b2887b7007c67043cb803e2dda1e4c01f1c2d0f1e00f8d46878b007c71143b9803e37aa1dbc01f1bc90e7600f8b668727007c6bd4391803e2fe21c7c01f1bc50e1e00f8ab086e7007c5b9436f803e2df21b5c01f16790d5600f8d868613007c6c742f9803e2d2a177c01f1a2d0bb600f8d8485d3007c5ed42a5803e363214fc01f181509e600f8a2e8463007c64741cd803e31320e5c01f1911070600f8c8a8377007c62f417d803e321a0acc01f1495054e00f8b14823b007c5d040e1803e323205dc01f192101ce00f8ba10046103c019c373003e240c5178ba114560fb401983a701c201cc5db80d5015a17dc6068599233a30245b080bb09f6021c08690f9070206c42ae81710c9100ce00f890317f2088c0198bdb0bee30341f38c0909f604741c081471d7649fc0d8411d803e166448180870aee099c12086d3046100ce00f89030bee2fbc60640238066008c08e8bcb1aa2313c0a98b3f02b20e3c69b41599fbe434c68c41539aa23d5c7548d36823b008c019811d070e2e8c096cf6315fd04760118033023a0f4c85d8a670286054c869812c82a700cc08e80231f9e434c87682372176050c1e98a6724aa126a08ec023006604741d28942823b054c011c033004605640be811c82b304747548fcf02b207020aec6b31dc1047608e86050bfa0ba208ecbcf17323d5c5e340238066008c1aa811c81eb14bc1c840238066008c07a8ba71ec62c0a07ac0f515e2036c7e08b9f0bfa18145d48bad0a5e196413b802f0aea3ce422040f58c0a14142fe85cd01ea05741c081471d7e497c07482ef259a3aea07ac6050a0a17f425180ed02ba0e0475f80d51cf21b5c7b08b08804700cc6dc80f5173e2e9c1f2855103962ea42cc85d10d661814011820281eb00cc6dc81bb006636e40e580331b7203e401980f507da14141e785990a5e16c41de8237088e16bc34092790932043429181d481eb00cc6dc80f503772ffc1f39267183903d60198db9039600cc6dc84a301ea03e67ab8c0081eb0fb4075839111fe051c1238f5717d103ae7ab8bd880670dac00f80331792007c07c8c4c806703ac019801f1742103c00f80f51742073451585cd037600a460485fb18221a4c39482670d6a207c89d886e839b007c207801f181630342cc83ed1456173402282171eea))) (q (q (ReplayFast.packedGroup 6 0xa439440f987c636f2069c2bd0589006600c80d2818f15ac063401b8b2a06bc7b18373211e09a2007c041052e071c020800f0b2a11c42e682170826006c0228f7501aa38040d782510bf623842478f7d041a0f7c11f8b65010d006e10b80291c020eac8d281af1216010c2fd85670e52267c2b889a0801f018402081c70b2a00a41f6821701f2011410f8f7501aa38040d785fb0e52003c209845b04ce167c32c896512320a142e985d508861b644c5400f84a200a47af8f75042e117427d83d5211e068c7f58e9d055e006c00740f9842e00a470083ab035e3bec00682511fd6423c7ab838e81d303e4612406f87da3e62020c04101d2180c03740e9859200e407484ff0bfa0a440b384691ea2131c2148357021a04e4736810b015240a43a68af8852317f401c83ed061e00e42cc83ed077a113c5dd852f1762181414840e9807211c42e683b509c6099c20992db01d2258a164c0390592180c16e430fa2222ef216ed09704ee138a164c2c907223d5c14f40418072071c02092831f7601141f6829f042e3dd406a859f1ef6130416e84f10bf612fc2b084e508890b7692a85b3046e021c1068b64808301840e380410c0640dc1c8404180720104164c5fd09fe0fb42e682c90b3e3dec5dd860501950b261f68f57180216642978f7b0e1e2ed438d8be8808300a423885cd04f20eac1c8829f0082154416485670826267a135c4e5064d032e0b38469019503a6966835301d1071e0e3860304d5071e135859504d603ac0e38bc3179e3d5c5e3836d21a22bd2075c26b0b2a03aa148cf7b178107be5808fc117f903ae13585fd038e09ac01c829101d6180c1f68c250b3209241de8bf11ef611241c08bbb183a04e40f740cb9ea2032c26340eb80720a44075841305ba434458242dd8ad603b41f685990a6226743028401138623fc1de84e508ea014c58440eb8ad600e41488f5701d60e9419642918bfa0a445f1859907da15ac20980ed065a14bc20085af077a11cc4e142b18d0e19d2148c60300ad09ae13582ef1fce1322135c1c704d63ea47e882ec84d700e417483ed04ce167c148901f037208d47bd808708ae0bdc2fa84c0841f3d2c25441c788e200cc7f3826a82cb09542ee86a50282118c1c0816102ca46f41078645038e0af415842d9852234b213ec933010d09ae238803304fa0b64135830f04d60e0416e8355035e170c25e830885b309ac16c830f8a0a0cac0d742d987e206bc8478fd306a909f623880330b2a0bba135c59504d3021c2a38f1683ef04fc04382690e0506fe0118039011e06fc30181f684cb036433887e483ef099409f81f70526002c35881550c6107de0c480e5027e021c10481f704d30f5c159863f0c8a1282132cf63045f459c1ee4223912a223418a888a83ef036438141bf811e180c0138fcf052631bc0438223094e0bf41fa408f90b2023a0c0d16707ed05ae8b3902f07b904ae06c8180811f023c7e7812b0bfa062407281c102a606ec1da853325b618e4117412b9f9e08f483b812b1fb209f2095cfd904c9044e1da818901ca0f2c06c8533113e18e4450408f837e023c83b823d02562c6c63a8c3f01ba044a095c08f03ee03b4323822f20ee0624072823d02d603740ff8881114218142c988b90cb204ac42a811382263c320b5cb1d02d612b2117c1890382054c1da81ff01ba24343ee88a083ef023c58780dd20ee0224092823d1e1a30ca047c3d7004e06dc6e0808f046e043447f9033188106fe0df823d20ee0624072822f03ed08f683b8706845f03b4117823d1fb22e3a11ec59904d608dc11e80dd11f21fca11ec23d16bd08be1178fd90aad08be134822f04fb0a44296426b84d6037456d87f284d72d7c47c80d9048e224a134c5311036091c29680dd0fe507de83b818901ca0f5c37f80ed0312099406e87f311f207da11ec3ed061e2cba117c0dd03fe0a1c3f342099ec60be20f1d16707e906fe1eb8027011e08dc6e0829304ce06fc8f08f9500ad06fe92a83a3052209f20aed255016f0a4425340398072125430180391746008c05b8039182a01cc24a85cd1f76369a039c073007217f424a40b79fb22bfa039c03917ba2e8c5f78c168073008c01c80730bfa180c05b815d174a2ea42cc81bf15e203741e78ba71cd614bc8109277172e1a0419988bf173a140c5d6415d8c0613dc05b8ba9037e2bc406e83cf174e14bc93b8681041102de3018f6302ba06fc5818b0109b62c142cc89f713e60fb406c843f077a12bc20e8421016e17442ea84450a9e154c13481e282bb3c0c0df84f707da2c142cc8267013617540aa815c837f17f42e686031f76085c01481bf174e2ea45cf85510b320f9492a8237126a17440f68263051a181437e8bad09e6196435a89df09ee2e920dfc6030052181439481bf1f7608bc5ff8bfd180a136c32c90f6845f06fc7ab85d8837f3eec0df903717fd088e2cc821b81b20636133818c837f00a4302872909ee3eec7ab8c01180a14bc2798659138e148c4ed40738072008c03985fd0c0606fc5cd8ba9223e2e9a0dfc603037e3f645828203847a23fa0dfcfd915ed032e1b3838c80e700e401180730c062e6c2e681bf01962e7a0dfcba721f60e9430283190bfa128c5d680ed1325032e06c8ba7079e17347df82031cfe459c000845d09ee106c5cb80cb0c0a086c8048b9c81cf) (ReplayFast.packedGroup 6 0x25401180931f9e01ca049c24f00560dcc049822e80e72164249859910b203648b383e106c206340434043802e010c12884e3042e17dc00784c9012a00e409380d90052139c2e6829f240a030420d829d03b6439c0ec8f571f9600541d083908087010c2b584f1002e025401c800f0992070c038c12701b2139c8fd80c10d0e1a340c1858c80870fb404a8039001e13242788599053e14bc1de927708ee1d2478a40178086180c00b406b8cc6215200bc073008615ac007806b08e2104c03880b705f2039406c812710ee005c06fc22f0492031e09e8086816f139c2b580b7002e14dc8ed8bb110ea021c1b0860107bd02de7e784e7094e01bc1f891fb01170d84346808680e3003c045836a80d701cc04a8023037e0bb40388fcf0926459c14c806b07c101ce02182e9012a01cc0e3856b17de005e09380d909ce11f48fd80c1089a0a842c680170329010e02180b7018e037c2fe800f01ca11c420980ed01d6139c0ae81ed171e03640a841ed8a66270c200899c82bb03b406c8b5302a323e445540eb801e2d0c1018b3681bf003c75484611f9e43b411b80df01d623fc089c12b074503ae06f808901c7167c10d40df801e31dc06f82d900ad037e0078ff71eae34f2063c043016e003c04a8023037e104c06380e517022d3406c85330256459c4558b5b165618bc07640c788c23f3c87690bb046e043406c80c724aa10c406040c7840e365205bc0430bfa025403984710826071c27380ed069e270c200832c8087003c02182f902260daa038c095037e0dca021c0431f9e01c404580c706c2021c0ae82c5016d031e063907f07e9031e27391db04060fc2045cfcf001e0bbc24c824900de038c04340718086025401181bf05da459c1f0812b00d70d840434043812a071c03982e9053e3d5c1c88045072214cc273851b09f22fdc06c812708fa48140a880c107761134225841b000a02ac151842507421c5c2a685190e4900460078213178d003e0078fd10021006e37583ee801f3c0c00d85fd002211c400d800f0312025402180eb08ae138c26785f70bf615840d1850b0826271a021cfcf13fa022a008c01b0bfa004402180559ec60dca021c01b012a0624011807b01d6004400785f7076a38042e682510b5a062403e810d025e17ec04382cd07021a9418e8849106e212c426865b00a9004600d85fd03120254011807b01d6006c00782970bf6068c035801108fe2d44285845b08263e02008c06b03120254011807b01d6173414b801b04a2085c2fd81a3001e00440228f7501aa380413380430352067c146913b01be3d941ef820d20e1010e2fd85cd0086136435a865913ca44ec4b34043808a3dd406a8251042e17ec7b283df0626083416f401187aa213c1288217005217348d28e01075607b400880431e4a01c4167853f0b72031c17f83871e7d01ae00d8189012a008c03d80eb04a2085c2fd8297001e116422983c90cb23d5c1db80451eea03547b28445041a0fbc266831305bd006e00d820f21a602540c4820f00f6008c80f82c700d602540c4820f00f6008c00d83d3001e2e246ce86eb1a0204dc4dc8090858f083c00d90d30036083c04a818900f6008c238841307a6180c3028d91019f03b423880ce80d702540c4820f00f6008c00d83d3001e009c85d8a6700d6043416383a31f5e29cc68042c7a17604347d780b1052241bc22790d3198d083e39882c7041e003c80f8c1e858f062404a87310045083e10786030035083e04a81891e96008c2cc801b001e0fb41de8449183a14bc5d886051845059e0a1810584a6454a041c3a91bb5006e00d8083005602540c4807b0046003c2b68fb721d615d4086808720de3e8c24e4083812a062400d807b0046003c041901f0939020e04a818900f6008c00785990106021c0a18253229a435c1aa40838b321a3404182c706a9020e29b82470b69006e0c48095001e06bc00d4041841e138a00dc457004613c42248599250d003e04185fd0036020c4fe80950312006c03d80230106003c043808b0082059c23481048083021c2a5816d04ba0a84020408b810e09747da82f9026e0bf41ee40838036022c007808307a602540c4807b00460b246c883a305ba00c4375860321a6036c68385e119950b765398b308593006c04583d31b22006c0458095031201ec0118471082611c430190d30c0a03b4067c6ad019d022e04a8189003601ec011800f011612a41648087070243ac0058b650e5a0fd2164ca73051e0fd4054847881173d8c0454105826e0414054828f826640a2045c0950312006c03d8023001e022c04390eb00162d9403783dc811702540c4801b00f6008c007824900de0be42b683dc810713fc0b38469026e05841ab40418dd60fc200dc189012a003c0208fd10035003e04a8189001e020c869806984b2009c03a864d0ada01b4147824f1f6e085c1d58045043e01a2041c08b031202540078b5d0752240c209802700d61bdc27f90bd00f6008c2fe86051b8e1ab406783a301063d5c33f40cf91f21aaa045c08b03120254007802721d6021c7e7807b0046057420c80cf0a960b24148806f07e1057602b82490961022e0c48095001e009c87580871f9e02540c4807b00460b74045823702b90b7609b82c5059329cc1fa42c58ad623e438742bd8eaa10ca157c37f06890a46123873e8347)) (q (ReplayFast.packedGroup 6 0x240c0958440825b11541c4412b80420014481852507ba41dc04380df815a0464748404d8d0e218c89e886080530a4405840218be23d8c39880210bd60a7a010c4f109c600142978021151a0ba2010c52f0ad6147c13c8029042e166c0f4827306ee47a4146401181ca01ba002c0050006004427585fd000a000c00880df0006001400884eb0e622f4c0958d631ace01346aa90bb21da0ea42ff8d6b0042176a095c12b000a000c0088d67000a000c00884eb21a63974690412b800a000c008873117a500462f880108223166c34385ae802317ac0028011009a0f1c2f3849907f614bc54682ef02220ed4089c36b0826039496d4111878e06f41d580451eea035447085ef081d043e2f380e789323d2c264404d8006001407384eb009a17f46b3404d81ce0014001810f009a037c1eb807509d6117417f859721da29e411b83a91cd6358a087c0050006039c6ae8003000a039c275804d07ce34fc75480de81d30c1c03984c30316101c1cc40e79ec617c4026800506d6179c24c802710b20a4c20540df9ec62d12026c003000a01345e98003000a13ac04a8594813301e423182fe809b17c4008c005012a179c0d784c8800b056c00880050bfa03a2008c0111f9e0012008c04d002204340ad807d022500460ad804d0006004404c90bb01ca037c087815681bf000c0ad80050022013404c90bb01b2039404a8111025902660018098802300140ad804d0022039c06f811187a211742fc812a81cf01340ad809502fe000c08880e70ff1004600180110a29038e12b915281bf36cc3ff409b9b660542026c09b01ca0364021823d0099026e0028fcf009b056c0268eab01bd01360ad804d013617f4002409b8006145480d8434809b0134002815b0bfa0c3400182690a2901360ad80050006038c02684f706263aac5fa404d9d56056c0718003012a2fd404d81410099038e00180e282b7179c00240df8006037a0abc0d902ad043e093810f19f9055e209887682a305343ff412d82fe04443f2409b8006026c610412b89ee15e2089c00315d904460ab815b1a05039e091810f177d038e755851480d701ac2d240c189e6139c5c340bd89b6139c22c4093879e069c5f080e680e713dc22e842f224901361d292dd009a3a040c2846a800b0014039809300ea0f5c05e80e321a641dc11e860501820cf2071c0e301d7000c7b18436817b024c03980050006025407180e921a641dc11e80e502fe099405e8fd9172103a60018fd9086d038e1eb8859036e41dc63780c1821a000c06c8f0d018233741508ccc8133459c1f9409380e6001475580930131037e7ec8b068127000c615851509ee180c3028c27185e14bc27986590125026e1f38c028133000c61080031fb22c1c26d851507ce48140f58c0280e7001403985f10132039404d81e301be021c092816a81bf02640a491210a720822062cf63095102f629b8fd922ce02f459240ab84f60d5204dc09901b2026c1eb813f1502082429c81f681373f64254409990b241dc637808722ce022e09583f080e73aac2f880d90bde17ac25f88bf053d015612086890b690016755800300aa01cc0028e37086a306486984610855001602a80050115007e13d82ec800b001424990d308c2044c6ca40058be203648b383e106c2021c0928f150182001400f824f03aa149c2cd824120d20c6c2da408b8be21252039ceab00aa000c039809901161504869846121da180c6d483a3046e390415081b91d8a075a045c09b09ce000c83f91fb01160fca04dd0d321da180c1814099813217c409380d909ce41fc23e8f1523f603041fa83bb000a0d840438331063608ca04cc4e70be241fc2f5809910ea021c1b081f30bde0f7a04cc42306c202dc04340739d56000c0398c2b0006145427391fb0d0e181461740739d5617c427884e723f61a1c2f784be80ab01cc09680e500aa434c04c8b4d22ce2cac0958aa516b50266209819280e7000c7ec8073013210dc5c890d316aa039420980d90492459c0938b63166604f443b40999fb2039420985f109520364093887701be0be41278891048241fc043813d07b901ce7ec8b0500e60fac58040739fb22c1427184e701ca104c06c80731151024e4308e6f10bd01ae346868700d5004608883f2800700447558002801f13cc273845a8007024c2fe8011001e0fb42cf826700063f441fd400380fa026c04c810d022e055400191eb23ad024e398801080df036c02988908087104c3f740119ec6004200bc7ed08021fc2008c06f002e010c86980110bfa2c12008c095002e010c86980390022139c007806f01ca11c420980d91152049c7d78b0100e713f40fc8b0880df010c30185fd002e010c7dd90d301d2005c02190d300de004404a80390386049c04a80391f5e139c06c91fb240a11f478a80c10d0e112c055858d030618b47ab80c480df010c3018095002e010c86980390022139c7dd887501d1004600b804321a6003c57a8fbb0c060042021c017008601cc04980e308e2003c20980e501b20974093887709ce12a403783dd027a21d404340e3a0fe3edc0868fcf09ce093c071808706c20fd406c91fb1e2a03042cc82670d021a1c002829d07be08d41c192a0816f139c43a4093801e0dac0078fcf093216647db810d049e01bc0e98361010e07543468527048216d2039c043002e) (ReplayFast.packedGroup 6 0x384034815300df0ad41b08181039901a612986eb07ee04f486b81bb0ada457c0e64059882627f47e781cd01ca03640ae40358036003c043817d026600d4070868d052206ec53983f70ada120c27381cc806b3f3c02c81528037003c0be8fd10239003e01f800f086a0dcc00d8035071e02bc01b912d038a0f847ce82ec806b00fc1b98035217e1d541fd850d017a0374072815a806b0f8401a916707f500d600d83e10dc6098c01f83732106071422c82ed1f2a335424989fd010d006e21a803500360e3c057803f06e6037c8ac8458806b125400d90bf1d560fea00dc03f06e6125406683e0801f006c007803f0d81003e01f80350312039406c8413001e180403440358e5e055401f803501ca0dac06d82050eaa104c2868451099e22a201ac72f02aa012c037803f225a40ec20980cf022600fc3978155225a033c0b48061151e012c81d810d0a9604ac12986010a1600d4157842d0c3a1d02089c57520de021c09581430c021b92067d06d07e901be01f841300de0eb406780e5243e044a067c257128a418c004825d225a27f48d88087120e260411c82fb07e101be209803f00de062406c80e500d217cc007406f87b2095c048810d04ba00fc06790bf00de0daa067c72f02aa00fc067906d07b9033e39783d904ae0244086825d007e01bc0cb85f7141901be072806f05dd006e00d815702c2033c0b24161899213c4061851482af006c0b0815682cb406c04a4161803600fc07280cf09920364209815d8bee01a2067d01b019d056e20988a8819f012c067801b02623ebc8c8845082af025480d80eb8a2a02bc1c840a7807e029a067c01b0b8a132483f84c0814f10dc057839c812b13ac05784dc80ff114421d8ac9076d006e01f801b00fe029c85f8139125603ac06781311e8a0252053c03f014e04c40ab8f450951055e09886eb1e8a0fd2067cf87095101fe06790bf01be00fc03f80ea825b45641c8407f86462b1c043401b825a0e0400d81630272037c03f401b825a00fc053803f0036420c81d802f02ae10dc1ce85f71f7e0f2a0abd0830702055c39683f282af1bac1ed85f71f82108a00dc131007e006c7d7844080373ebc00d412d807e021c06790bf01be3b7c075c4e300aa0e4206fd17d207609c400982bc819f021c01f8edf014f138c37584c0813b08b41ee4095893a4564252407f813a06c2007c00f0a2622a2021c0e5008501a61da889e80b309dc000828e80ab456422b405380ee029a027c05300fd011602590830dc61cbc68e818f0ce5008609e90ba803f166c02a4005824a0d0a001c0030bfa0082001c0df0006007c0108fcf0a2a3f4400f8003004200147e78515086a011408b804f087610d484780871f9e2b1c28a404f803e000c1f980211f9e3f4c28a404580420f540028339003e000c0108463000a04ec46584271f9e145427484b9012a10ec1f384d90bee0ee429a80450cb2111406a8f7502ca09f4152403194e60e8a010c04f0042007c00280030062150471b83d321a6059c6d483a302660a840b68b9114ce348c6864031809e104c03480050042007c00180cf21a6059c07580310c0a1ab2018c031000a059c869801f0006036c02c812d0a6e07fc2bb86031bb104b60448d9714e6239409b8ccc81d72e145aa824916c5033e21a84370dd60fcc09b856d019e14e415240cf886a021c12482a480d3013c2098021000a0ad400f800300d2434c301842b0c0a033a034c435010e09241ad82a500d210ea06fc01f01d5013e01080051206007c0018095009e061c2a0404f804200140a283d700ea007c02784fb0976235c31e8415018b187405fc6210b560782027c005004214944818095030e037a010c731003e000c61580210d02000c00f85150c06309c297829a804304b405f8021003e000c0ad8157003e0014001804f1b720314703404f8006007c027415b9e9604b600f8003185602fc010801f0006180c3028c27185e19640968c190d0e13944e489e305e226ba096c01f000600143018c27079e3ddc5df812d184212ec0a3824317e9055e7e88e36818b007c0028003079e3ddc9338d0d057238fa027cf631721008600f80050006008427f8003003e001401085090a0a007c0018095035e013a05fc003003e0082027cc19185630843788c2e804315047a58514803f179c2f8801f018a001400f802102ae124c209804f00d2129c01390eb010e29cc1fa813708d202fa027c01f02ae124c0108005093a133c1f3923b094a013c1fa41578042007c00289030189007e2f8801e81df486c15b82fe80db4484077401f800a0084036815702b6018407785eb010e007c043868d11f2166c26b85b482b741dc15a85eb0255055e002802b049e096476682c1010d0546344868d08b5037e002814520ee3edc04380ab01be0482095c259025501b67b1806c825703b447c84f4824309ec1f8406d8bd6055c09581510042001415a812100da05741d54121800a008415a808702b615d4090415d808a087c12782170c860a2a090c68d11f212040908a8d07e1056e0108005056a021c22c80df07c1055e2f58005004204ac0ab83ab0ada03b42f7850b1d5e23e44d54157800a00840958151009f04dc5338a17004e01141e083c3043e3d7c0b0826f0bde142c6e282d30abe013c36785e30d8e10320a8c44107d60dca095c021000a)))) (q (q (q (ReplayFast.packedGroup 6 0x43541018201027a059683f8266824f046c12e81bd0542095c246411d8bce07c208dc5fd018504460588a9304dd0046209801080eb01d403b8038818f11c403d8164818717340938070811f0a840e840838056030c015807180f605fc01dc0c7039900ae01d802b00460034038824920fe08c4552826480e300ec015802300e22a941248d6d0d2101c601580231e1e00ac0118d6d0c0a0a8a01dc02b0046003401d807121a63c3c1284071a1a600ac0118aa501121a3408980708077434c116402b805600ec86981b6807700ac011803b04922a940f5402b8076008c1e986f7019a00ac0b38083045e0d6c0c740838492266201dc023004e020c8f1803a8107008c013844f023612043438605043500ee011800d02ce1bac118402783a6434c0b38251049209ba011c02320ee059c55281e922ce0a5a011d0d300f6008c0138183032a23bc11a402780f6020a006c03b046e16642d8805b007616b400683a9049e0ad2006c08f00b600ec11b83d3004e01d40888b5d080613f429b852700a2060c02d852f250a069c00681c48223023c088852700a2060c02d90bb021a0df4013859900ea14bc29b811d0dee06dc00681be823b04747d781e6823b0f947d78f7b047504462938051011e060c02d83d306fa009c03a81890a6e0444891800d09ce14bc43a81ec811f016c03d84710107008c301808e801b0ea410e80831cae003419782e71ffd04460d19209031d03e601c8165041900ee876805a80730474302811d0c06085c01c828b0076081c109852f022100f68ae913d073100ee2fe811c807304742f8847100720862000c41f07c6133c2248f55072e03e425a843d087e11ec000803b007a0d64334862b05c2456c202870b0a2e182213ec1b717ee063a0e8c23903a106e6037804104fa12a40dc808720ee3d2c271427d8372021c75584e3082e01020dcc1b900de010417c88591de2138a119d1b7070d06e60dc806f008106e603781b883ef01dc19041b984fa12a412381b90b3607dc2ae823283ef09f425481c3061a062406c80e503ee04947a284e284fb0c34160837509c60c3413e42c187ba179c17e8436818f031c755811c818f031c0be82c1024a41dc04342c180b640bc0a9412788e2000a063c2c108e2000c23880c7007e457c02040c78bce049c238805b01c2010406b841301ca3aac2738877023a420406342c18186459c15ec47104aa0fcc01f8041057a3cec1ed42bda216095215cc0870bce093c326910b0bd60f5c2f783af02a21ab44a4403587ae4132001c0030069006e001801a856f000c2b442b58006191a151c00318890a760018b1c8537000c58f42998006325a14bc00318750a4e0018c80851f000c62a428b80062e8a13bc003190509ce0018c7884df000c61a42678006310a132c0031615095600183f684a3000c6194243800630fa11dc003187908d60018c708463000c588422f8006316a116c003161d087e0018b0c8437000c62c421980062eaa10bc003174d084e0018bac841f000c620420d80063252104c0031935081e0018ba8840b000c65042038006315a100c003193107c6001823083db000c63a41eb800631220f4c003189d073600181cc83cf000c63f41cb8006072a0f1c003193907860018c9e83b7000c65141d7800632120eac0031955070600181c0838f000c65341c5800632a20dfc00318a506ee00181ba837b000c63441b78006311a0d3c00318d5068e0018c5c832b000c6304193800632b20c7c00318c505f6001817c831b000c5304159800605620a9c00302a50476001811c81c3000c07040bb800602ea0c5c00314bd061e8b384c080df00fc02dc00300de047403e800300de0474091805a8187000c23885cd006901be00180c303763f3c070806f010e091c124817d18de23ec1fb406f800601ba061c0031f6e21640be805b018604f483f83f68187000c42c817d1f9e0384043868d1f6e0434127859b048215242da405b8006073402d81bb0186047448182b50ada05f40438a7307ed030e13482970006030c0be80350bce3e1c07040c38006030c05d85fb035d030e001805b03761b340d181af000607340a3805b037609341c085e70d4a423c34e80fa80b7000c0e681870176030c07085e7030a062c1c082550bee1a940a3908f063a016a0c5c0030186038404380031f9e24cc08e40c3800602ec0618219010d061e00181cd030e240c08e85fb1e9603820c3c00302fa061407081870492021a0c3c003030a0384061c2b51e960472053c451018610ea020c003030a12a40a983730082061c1b5812720fe2fdc35e83dd08820dbc3aa85ef014d061e0018153225a0f748f180dfa476021c26680de830b000c2f380348307000c0c1803f02fa06142ca8ba2830b000c01f817d21a63f3c2308465192d060e0c18b830b320dcc7a58aff21a6223c5a641838bfa0dca0c0c4011351055e0ab82fe82ff0624011416d91821c720b5ce37170637cc7e08e3282cb023c011415d8c42183c29d823a82af079c0ab84c282b7187423381570402130a0abc4670cee0bfa095c5991eb1044e297927681bf050c1c092030361033e0b390d30c0a033c1d18cdd07f2113c08d8480819f29cc0998d0d05223332066c13720e611e205ec325222d01e603c81f080d317f43018e3280b3000c6524035806a006c007817d00b2) (ReplayFast.packedGroup 6 0x7600e800d011a17c40dc40c1800a00e402081ae803b00340468d6d0039028e020807700e6180c30286b7014649cc0608b6d1722211c5c740c18c0a180c00e80050182032c7c38b06819700147c38b031612154432c8687136a44f44db40c1800a1caa051c605008201dc039801d001a02340f3821301462db463d8b7081470034046860503ce084c020807700e6007400280a3160a31ec58440a3808201dc039801d001a023430281e70426045430186b7000a3d2c5c88b8f018215440a688e680e7181427b85f100e5010602081bf0bfa06e2040c659037e06e407284f301b2228a020c5fd0bce10dc2cf8081000a138c043823f001a0614020806f231a0f74097855d08aa3c82040c5fd01020104295854505f21a940a3825b02ba028c4658f2f1e7e19048c340a38082020417c825b028e1a942f3800d04320c742fb8381059a03ea040c5fd0196021c00284e3037206fc006818500821a940a385e7086e0f540e1808107ba045c051845520423c4c11b859705ee0b8c2e540818bce10dc0dc81bf000a138c020806f236a0bdc04040cb926600142fe84e2817f01dc17f409f8caa05d41b180a4800b0014065808b095100162fe90d3017e027c0658b8316a641dc302823d1afe07745c98b31000a06fc150823906e20bec19a409f88e201042fe80cd08e2010406580bf203e2e24006808d038a027a066c4710082032c2fe85f11721032e06580bf019a010400e80cf03ba2a940b38253037e3944109800921d1033e06680cb0b660072066c23d017e35fc0df9167042502f605e833a819702fc2d685f1008206e418f8096817f01bc2f88216813f41fc109406f80b6054a036c01100933f4401c403180fa00e2013c011005600c4107400d80de17c401385fd0092003406682170071003603784ff017e100c2f886050bfa01b42388049203a032c04f803908c2104c35680cf0056003477f83a2817f01bc2fe8049017d03367a5829c817f0f4c05f402780de17f403680490312027c01c83d3019a1bac013820e817f06bc01c406f809201bc01c809f9fa201b2037c04900de054c00880c301c207c404f82550bd615b40e080650375027e036806f00921bac0a9406d809202fc04f8039024601b204fc0bf08ba027c0248f4b02460384465908f0276021c76582548247181404f40bf809205f42fe80490532012404f80bf1e9600e205fc17d00220a642f6802b0401027e024809f02fa17f4024809f05323d2c024809f02fa00e40088299005617c4100409f8092117427d809f00ea00e4008905b07ae051424f863d1f1601b419e833f036205c40af8909098501b6024845d09f63e2c11b83d7028a127c340801102b201c4070859b03e201b47d981ba80e70f3c22e815702b602fc039409f809206bc2fe84fb00923d2c070908f07aa027c1808254813f423c765808680e73bac03982cb0d89014e0a382ae8093014c02482d680a7420c5ac800300a63ad40248b5902f23e140db405396b20914001404980c214040b78b590c0a000c77086bb1dd211740918049246e01dc841838b0eea027c81a8179218e3bac8a780871c9a4464310865f0b56098417f849701910126302812302de140491b8b592076004c00480150096012402380031dd6117431286bf06f6014c8be908920960b9c14081d8824714040b7904916b21814001408f80220e8c0998298809f062c5c6818d1b42048c6af808f1846076c027408f8246357c229818d1b42062c5c681d71c7a07fc0b3808e824706346d0818b171a075c71e81ff0246023e0478854824708746118123031a3ff46d0421d83162e342299077154a38c47878d0483b7076c0988117231a38c20ebc60308a5063622981db031a434c6118eab207e357c85f8d04831b062c5c68ff31bfd062e01f81da801b0e940eb800d0072062c0c685cd0002076c27f80cb05b60a8a006c00d1f9e064a10cc06f06dd085e10b802b0535085e008829c842706e421c8af30bfa434c2f88b311646438c59941df80961cbc8558ad501a2077a103c4f7007a277a0f6c4d9034f1ad40d341eb864a15bc2d5851d13b5079e566836706bd05ee0bd91ba837f0dac2fe8097812e2d0c0df8b45011a2cfc9158b40812f06fc5a2808d16863d2c57a85991682408411e81d2811b023404b8af4811b06fc5a2836b043e0f4c0f38091011a2a0411b8009166e29ac73941e7821a0dac10f81c503a6079c0aa81eb09be2ce20f5c14920da2cfa0f3c36b043e074605280a100120a0472841c587a605dc5668e770eca02920dfc5f106d5025e1b585fd012d06de362817b0dbd069e43284011099068e03f84d501290656008808303c10616037844082ff0f8c7d64127971238ec6fd8fc11c7d047660f8b0522b2300208dca35144e45644fc40d797e22be45fa8fc117d1022e12e80e30bce035c045811b09d6074c17e82ee8237410c0c2408ba2ce035c04580e3830a004406b830d1555035e06b85fd082e021a06bc5fd030900760c18b848023179c08d801104ba06f2008c11b01c600740a4825f023a04347e780110535007608d8fcf0536047410180d70386049c139801d223228f415582b30576183411c830504ae088a08ec1c301c6049c08d89fd026e09cc13f82ab0566099c15d860d05f60c2c41740e38236038c08e41278236049c13989fd082e)) (q (ReplayFast.packedGroup 6 0x24c48482850506052c1cc834105e90126010801102f205ec06983d321a61814019803d08ba13dc0fb907700e63b1c024800500c21b8c16982b3050a0bd2028c011007e014402b8f9500d101460288d951afa24d46cb40519f2a05aa021c01107a6010a024c01105060a1c8778e72808741ec6b9809080833d2c6b34033802200fc00080db001a010a018c00d013600ae00880330056003c0bb8f6c80571814008803102ee029413a85fd00560ffc0f3402b802200840bb84690026042c023804b017e19f40158eeb099500ee602863b185100ce0088acd125603fc0194039802205847a58eab093100ce0088211028205dc234810b013e39b4248880080634644008402b80420312014c72f02aa137a013cf4b0931008e129814f20f5008603b8011802201c40108033004608340288083002200340f4803b0bda025c1044023804200cc02880830bd200ea010c01100e201b40198413007600842f6801109fa008c006802700b2071c0158048804f010401d8027051e080c03e802b0071009e27380d91e2a48142c687b7133622a4054841b074a018c02f8067122a06842b889c4804300440068023004201047a1821b09ce120a010c0410076009c8b380290d0e0f341518021006100a602c80970325009e14786870435008e301803a8023004403a8039004600a47d7803b008217a40134029807606542f48204802300cc01180750072016c01d83d3002201bc00090d308c200a453381111f5e0784148818e8053004401d90d308c23ebc13e802903c101be01d805101b6009c7d781e311c217b4027405b807604cc02080270bda043401d8105011e02c43788854804701bc019803b0046165401c40418076043409890bb0071008e008803b0402008c14c4033806617f401d403380de016c23881af007200cc02089030405016e02d84710076027405b80811d5600e40088023032a19ec11e820e816f016c7558039047a02dc01d409d80b6027401d8eab007231bc05bc5e90bda02dc33d8243012e0a8a05bd1670475027604e80110175027602d803b016e3aac01c8583013a00ec637858308e2008c0ca82930252083a05bc0b701773aac01c40b7831200ec75480c7013b09dc9048204812f036445f405b80b600e403ac5950075016e006805b00760044147802b0be2080a02dc03b09ee0f3c75580750072004402d839500e20d4463790bb018e052404b916704cd025e27b845d079e17b4074407180e201be2f8803a80b73aac01c80110076003402d82931d5217c4038405b80763aac01c802b0be200ec038837d04ed00ee02d800d0075016e04e817d00de072c05b81f10076025c02d80c301761ad406d80c109b203340f2816c819b21943fb848b0b7606a407d40c3813a05f404b869b07aa00ec2838f77018302dc0f880c304aa40fc01c405b816e07c4061803900b638042b584b2812f02dc0f880c3012e00e205cc6cb095502de01d8697007202740be81cb0a4a41dc12a8cd5010d028e13d83bf010d027604e80bb00b617bc013409d813a073400681cb00b6009c2f386f101c10276276805b004e179c0fc80e0811b03b42dc846f05fd020e0c1820080e301c4041856b004e010404680390022008c0638298811b3d2c038800d1d5617f41474071804e01040388039011a025e7a580e0811b01040138071007205f4041800d039a15ac00080dd076a187c3f682b72205020e0138041010601c40464083804e01043018082811b380401c40839c0203e2013c0490082009c0088083000211c420980db011a0a3c0729222811b003480f8194804f010404b8137018602340134097808204340088083051e40bc000408d810600440a1813d041e020c0089167051d0106000804100720204100808d012e09cc0a1813d02ca080a04bc01103aa1bac1338137016e080a046c04100720204100801103aa07c48698105037a092413940818002010401c81f101b6434c83b823d037a09cc13382a1015a046405c4041835e17f40f8402f82c61c62002c60d221100060208005095200043018b8e80030104002829d095201dc0008b830c0a0f3c0178b6d0be22e4404084f708ba055c20d8e7e8103010400284a9005e17c45c88b6d104a2e22017c041000a0a7425486051726442c3718b9104c6167c0178f59171100be0208005053a12a40008b830c0a2e4c32c804b15aa1b8c88583cf0ad601dc006808d09ee11740fb803d09e60a0c142815f0bbe0c9c48e81eb040d00060208005053a00045c4800d011a00bc5b68755010100be002804100022e24006808d053a00bc13a80a502ee020683f8b30805f01040028395053a028c25440018082001414e8a13141e407c5c8910b00022db200ec9e1227a277a002cf4b018200740028b01005e2c1c8858f7322ea2bea017c02f000a2bfc00e82c2805f00bc040809704c600740028f4b160204ac5844097818200bc13a80051e962c1a017c0c1003a00143718e73005e3d2c5808f5515f50206060801d0c0a18042f78441079610dc04086e3104a0e72040c0c10c0a01040dc8097035a141c131826d04e20a0404082bf013a021c34f81470ede3afa04ec005013a138a040c0410372025c2a2852b1f9100767a5800d011a06e400e86050c0600f40028b0301022c22065c67d06150076006808d0372001400e86051611) (ReplayFast.packedGroup 6 0xfc00a800b0026006c04380e3006a1ab401383c508fe090494282b90a6901660a8824112ad009e0a880ed11f221aa00dc0110036009c7b9813d04a64402013c011004e005402c84c900ce0e4401f8f3b000101a6278806505d1019e008910b0037004400a801b20ee003a00dc01100ce05dc00a8059004e002c0b085110626006a033c0110e5e016401380130016005402f80e30c0d017e075801080b30044013802b8026005401f8001225a058c85f829f07223db47e08514804f004401580f100563aac00a85e7004d00ae009800b002a181c008801500be058c02c802b00161c0202fc01100b205048c5405980f6005400d401380220054009912d0bd6006c008918d002500e600882850dc5004e009800b002a00ac28880670bd617dc01c401980b20042009c0150bd6000a005c015001617bc001400b802201ac00a8463002600642fd805f00720f5c09f8dc101ee002c0ba8109090a162202fc5fb002a01ac00c9077007100660088015076601ac01f8001021e006402f8f3b0721017e008803f002a004c1d9806b021e000406e84cd0ab50066008801500d60ecc755810e80270044033806b0056005401f80130282039404385ef00321cbc07e805f002200fc0728069115a1322034c01100c2006406991b706f2004401f800101ba1fc43f587e909b60c5405387f50d36127200cc011007e000404a807f01ba136c3f840138bde00442318f7f002605cc033806b002a018401f8001003246dc069837900d2039c06e87e30fe206443f54069802201ac034401980220054035802b007e000404a807f01ba136c38640138022118c035802b002a1cbc3588107002600647b980b900fd01ae008801502c60e2c7b6800f027604d2033d077055101760088435015e0e3a02dc4a70a5212c202cc233015e12e2026c011007e00047a58c191f822fea017c1d10021007661081ef1839005e1698ae322b22af200ac6050be2005c301805900561b242fe805d00da005430586150d4e00bc00e8011044a180c01f8001009a019a00ec01101a6159c56f801d03e62b5a017c01102c60294142864f01f50056008805f01a6018402c82d3005601b4112805d002e180c36485fd007e000403584d9009a019c8968163070a0294140802f08020ffc00a8d1b0d5a027c07d866522ba0b340648a59128901463458687074500560088059007e00042fe802b0d92180c00b805d00da0894035804d00ce058c77b801309b20e1401783ff00b6111c05282810506098c00a800905ce06940ec81030daa46f4340847b00a100be0088163005e06cc3568e79064d019e26c850f00e21ad403780671a7619642ce4071a2b234fa033c0d509b201bc03382b11a6d013600884d9007e00040c480dd0a1e01c432c91590b3a1ad46fa804d1c0d01c6008803f000203740c484d900e22b84701407180221364112803f083e0394457406b8022180c069806d0ace017400b802b0bfa00fc000806b0a1e007406e84f300e207cc79d8df880e338ac6f78e2f0cb215443bd88b280d70044301806d0056005c2fe8163014a098c0358e2d1c5637bc49a8e2e80d700440b180a505023bdc00983850c0600ac02e801700b21b242fe807308020ffc02d80710356346c08086ad016201ac4c489490622260a038c01100b2058c77b801307fe016c2368401014a0a04141912d0c06034c0368567002e00ac2fe803f1cf20b9c0d28103024e1b548de8799121e01c2039c01102c600bc0d986ad1cf209aa00ec50f1a9e34e46ad8d5d1ab21a1c27286590aa20072036c011002e180c015805f0bfa034c01f806c80bb004400b86030056017c2fe80d3007e0174036d0bf0dc601cc216806c80e700448db80610c22187431085630b5629d41fe807880db0044287804b074242ac0fa83190c420d94072832880bb0044015804f002e180c069803f0ace0894036805d00ee0624287807307a63cda03bc011044a01dc602912d1a8101de008804f00ee44b44128c2880ef013c20f850f1aae3594267845e80bb004400b802b009e00fc000807722b20044010860301a6159c00b806100be17f402c8ac11bee38246a08e0505a6092c77b838510aa004c0048015005e04e468d805d0262100473c88bc80ef3cec156406d802200fc00091591c15005e00886030056017c2fe80d3007e00048c683cf013212dc00b807500da35ac79d8e0a80eb0044025853d074101ce6028c2917aa107c2a8897d101101b6008918d0c0600fc000806d1aca3f046a0406d802200ac027918d007e000406e84db00d901be35a841f0302274a020c0e51149005e0088603079e02648c6805900561b242fe8041216201bc00886592162180c06984b7007e00040398d6701ba3cec00b80751c0d01ce00886592162180c06984b7007e00040398d5b01ba3f0400b8dfb00eb39e487a8a7480e742c40d3406f9c82069c71d4041802201bc26c823d231a17f401f800103da010406e806c80df180c11e802b00de01c67a58c1c80df004411e918d00563d2c04b8bcc80db039400b4069807e0392033c6b513a622dc06e8d3c808301045e94063802200fc8ac800080bf004402381730141016e010810b0cfa185a02cc01104e205d40524049879e13dc01080110c0a0184024817902f6034c015800d08ba07dc039803d1d8e055c00286e305a6))) (q (q (ReplayFast.packedGroup 6 0x180c01180350d0e362400f4037800600142f8800d0c06141401180350d0e134400f40358006180c2f8804d182900ae0088003014a1b8c7398005001a00a42f886050d92180c03080d3007e067c0cb819d0086046c7e482f3239a213401186e109b21b4400f4029852a004200cc0110be20034005803f239a0ec47398045003201d405f40258042187430d80b50049007e61081131839006e0058bbf180611540bf40058042004401480030c0617c401b803500360f3c302801f0cf2001401f8001005607f400086b522b22f1c26c865901ba16742008040806f004401a801f000617c43028061000a034c005804b0e5e1b8c56a8619002a098c8ab85590a9a00dc617859923a900de01080110006006c1e780d30c0617c400f800b009618643978061002a2b548ab8559096e02fc85584010d2a46dc3718369007200d4302867909b20c9c243864a806b004400f80030c061814030800501a6002c01f8001146a2f34027803500961cbc3718ad5002a0da434a8f3522ae037427988b5215500d60088005003e000c2f88c210c06307401f81ee80630044005803f000207249299021180500ae60e8c2703da30a200fc0210022006c00183cf0be229e401f86030762002c0bd80cb0dc60a0401c860509ee11740ab841b000a00a40158bcf17a614bc089801f0d022f1426983468057000406e84f3087d00a60018605000a002c0fd401b800a00c400d40238022000c2f886030c0a00fc01d80008037000c2f886030c0a00140058023004e00a4031801a805300442f8806101a6002c025872f0dc62b5430c801522ae42ac2ac83fd0031009e00185f10c0a013c6108c130d0e044a011cc1d1852305408f8d8880372ed45fd8c030b320fa47bd400797be45645ec4005802200842d6800301a6002c01f83d321a6001c30286030be2010c0178057000a100c0ef86b7004600cc009814f011a00540048085044e39cc56a890f050a032c00d40238022180c2f8800b07a6100c0ef86b7005e434c069803f09ee005407682270d2a243a002c02121a600bc02185f10c0a0f4c2d6800b0046094c144808901de053c0028027039d008e0088021005e010c2f886030c0a018486983d3001639440048e7315aa0a1406580230112053c00280c9004f0aac13f8399002900160108011064a12243548005017d008e008800b07a639440048ad51ce6034c01f90770066006400a9164803715cc3d18346803300440fa85211a3a02fa009c00b00463942003c0070005003e0728048800f0044301803f0002434c0328adb1519000e0098003000e003c00c801b153a0044005803f00020bbc1f88f0f05d9006e0088019001641dc043801b05de0fc409284d7004e00a401a402780160fc417d85ef06121a241b883368037028c00cc01920ee009c043401980be124a007c0070006004c005800f00320fd4249805501bd006600880130006001c007800b007e000454e83f10dd60bb2007c00d20ee0162003c011002600fc000800702c2003422b812d0022004c278800323da0ba2003c011000600fc00085eb053e004c03440038026001c00785eb053e13c42cd8003010e0904735400f8022004c003803f000205840068457025a004400980070006021c00584c109e209042cd8ee50dc5000e0088013000e09e4030824d001e006c00c839100961b8c547928b01660e8453a82d50b0e181c7978002803708ac00840198022004c003851509e209e4007800d08ae00fc00080191d76098c7e0829f0c0204ac25f401980220184141821504163a9c052400f8022004c00381612216004c00383910022004c00384f10b36002c260803f0002494c22b80370035001e008800b007e000442c8fb7021a016c015800f071e017424983e1006e17ac7b6859b015a11fc0aa8e6b000e08a4079400f8022016c007802b001600641ed81d3015e0af200cc0110c9a0f0c00c802b10b2019c0358051012901ae2f782eb2475006600886530ca2006413a85e280cf00440bd817901a6093c030908905a60a9c7918f7320fe025202fc011001600fc00083f51e1e1262007c05b1f6e0434005805f001e0fd49128498801f00440438859007e003a02fc01110b2021c01f8493001f090415c800e80b73edc08688590016003412c808700b616cc22c925907c1016e006800b07ea496424e4055801a002c02a40598016021c02a808700b2335405540598016048202ac3f519aa1272015c011221600aa028c1a323b500d600882a5015e0e4a015c859001d009e008800b007e00041fa84991e02129a00dc011001a132401f8f330001005615f90068027004404580150722004c006803f00aa000200ac0110116004c00684570bce1454025859f0bf626ec25f4013811613240c3800b8022005401380350056004c2f3805f0e5e004400a80350056009c00985e700be145400d8087001612fc264837102ee115c27088c100721ad4288899480270054013803500260a7c00584bf0036021c278852f003d00d600a801b04d100ae0158010804f00d4127801501c6006c04380130016014411e86ad004d01460088035049e0054071801b010e004c01f805b000100d6008912d002a038c00d800b006a016424c849b0926014494e4059802a038c00d800b006a1ab4043801302a2019c2978059044209044a540678022) (ReplayFast.packedGroup 4 0x4400180050b5a180c00383d31afe010c017819b02d2006420140078006001430285f1001a002c2cd8007185e370c5e04007800e000c00285f10b36098c301800d0036001c1318003000a17c400f801d00461a1c344812b17ea051c60c4023803a043400f8005000617c42cd8e6b0046044c0a3866d1831007600f859b003a4322011c24102262fd200ec011000a000c00e872f02d20184547804b000e0a0414285f101a61a04343868900462fb45fa83e901e9008e008800b007e46f41a482a7227200b4012401f802200840028061003a2a3c0018029000e0a0430185f1001a002c00f80270d120f3c28280b10196014a00ec011000e000c00285f10b36098c3018605001a00fc000803b003600c45fe89351841006e6138f591839001e0088003000a00a430186050b5a17c4030800d01a600fc0008e730dc60024023802b007200dc1438e510236006c84482e50aca001c1a7801d048e035c020810d028e008c6c48034808306d41a684010a0a10444ce40398022000c05286e3000a00a4030800d01a600fc1c281991f92010c08d40378006180c14682370036434c39b401b802200ac00186e3000a180c30285f1007e000401b81b5021a00e475f80d70076000c00285f1001a180c344801f241e006a01cc0110006001437185f1001a)) (q (ReplayFast.packedGroup 3 0x3c302850e801f1a5432540078022000c00d800d0bfa434c002800b20ee35fc1d18007001e343433d8d66801f0044002801b000635fc86985fd001a41dc1d18007007e039400080db0c0a0f4c005800f1a1e35a47808daa801f008400880ef074619e485886b5116e226c05e8cdb11760dc418d889d11320d74734400d802217f401f800d0066180c007401b800a000c00d801d0c0a30b400f91450046003427b803d21fe2f42011c011000a006c0018605185a30ac01f8c1f023a1ad437d401f8c06000a00ec01b0022001401f800100162ef43758c16803717f400140078022002c01f80011a0236747808d5a800b) (q (ReplayFast.packedGroup 2 0x16008800300360f4c01f8a8b0006006c266800b000a17f4003800902ce003c00683a30026410466a8e2c802734047d78cfa801f0e8c099811919f500060088003001200a4030800d0bfa0014069803f00022a3c00b82d11f91002600880070006006c006800b007e039400984130012028430c801501a2) (ReplayFast.packedGroup 1 0x400584388003000c2f880030036001c0048001057e001400885fd07a6034c0058603008a006405f84b714e9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29704 : (runProg 6 (evenMask 217) (s29704,get4 s29704 0) p29704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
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
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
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
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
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
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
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
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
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
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h72 h74 h85 h88 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u56 := (R u120 Z2859 120)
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
  have good : Claims4 f s29704 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4776 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1011 u24 24),Z5994,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u120 Z2054 120),Z7006,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u120 (R u88 Z2903 88) 120),Z7791,(R u120 (R u88 Z2903 88) 120),(R u120 (R u88 Z2903 88) 120)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),Z4946,(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z6342,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),Z7142,(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,Z3158⟩,⟨⟨Z654,Z5352,Z654,Z654⟩,⟨Z1476,Z6726,Z1476,Z1476⟩,⟨Z2471,Z7389,Z2471,Z2471⟩,Z3568⟩,⟨⟨Z773,(R (R Z5663 u36 36) u42 42),Z773,Z773⟩,⟨(R u88 Z1646 88),Z6870,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u120 Z2679 120),Z7536,(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z4368⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4826 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1033 88),Z6046,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u44 Z2177 44),Z7029,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R u121 Z2942 121),Z7813,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z5015 u36 36),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u10 Z1324 10),Z6498,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2380,Z7165,Z2380,Z2380⟩,Z3201⟩,⟨⟨Z681,Z5405,Z681,Z681⟩,⟨Z1510,Z6764,Z1510,Z1510⟩,⟨(R u121 Z2525 121),Z7409,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3830⟩,⟨⟨Z813,(R (R Z5758 u36 36) u42 42),Z813,Z813⟩,⟨(R Z1817 u103 103),Z6893,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u101 Z2729 101),Z7560,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z4548⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4858 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1104 21),Z6100,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),Z7065,(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2980 121),Z7849,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),Z5089,(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1382 91),Z6600,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2427,Z7309,Z2427,Z2427⟩,Z3257⟩,⟨⟨Z707,Z5458,Z707,Z707⟩,⟨Z1545,Z6788,Z1545,Z1545⟩,⟨(R Z2588 u98 98),Z7460,(R Z2588 u98 98),(R Z2588 u98 98)⟩,(R (R Z3996 u8 8) u72 72)⟩,⟨⟨(R Z878 u85 85),(R Z5795 u42 42),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1891 101),Z6931,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2791 120),Z7709,(R u120 Z2791 120),(R u120 Z2791 120)⟩,Z4628⟩⟩,⟨⟨⟨Z181,(R (R Z4886 u8 8) u72 72),Z181,Z181⟩,⟨(R Z1146 u85 85),Z6167,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z2310 101),Z7089,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3100⟩,⟨⟨Z608,(R Z5160 u42 42),Z608,Z608⟩,⟨(R u27 Z1404 27),Z6678,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2445,Z7362,Z2445,Z2445⟩,Z3283⟩,⟨⟨Z751,Z5537,Z751,Z751⟩,⟨(R u91 Z1586 91),Z6836,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2641,Z7483,Z2641,Z2641⟩,Z4104⟩,⟨⟨Z934,Z5845,Z934,Z934⟩,⟨(R u37 Z1962 37),Z6955,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2847,Z7732,Z2847,Z2847⟩,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1015 u24 24),Z6006,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u121 Z2096 121),Z7011,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2929 57),Z7795,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z293,Z4953,Z293,Z293⟩,⟨(R u120 (R u88 Z1242 88) 120),Z6378,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z2365,Z7147,Z2365,Z2365⟩,Z3173⟩,⟨⟨Z669,Z5372,Z669,Z669⟩,⟨(R Z1498 u85 85),Z6730,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2481,Z7393,Z2481,Z2481⟩,Z3575⟩,⟨⟨Z777,(R Z5715 u36 36),Z777,Z777⟩,⟨Z1651,Z6875,Z1651,Z1651⟩,⟨(R u120 Z2686 120),Z7542,(R u120 Z2686 120),(R u120 Z2686 120)⟩,(R Z4436 u42 42)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4835 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1047 21),Z6069,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨Z2214,Z7033,Z2214,Z2214⟩,⟨Z2946,Z7817,Z2946,Z2946⟩⟩,⟨⟨Z406,(R Z5022 u42 42),Z406,Z406⟩,⟨Z1346,Z6522,Z1346,Z1346⟩,⟨Z2388,Z7169,Z2388,Z2388⟩,Z3206⟩,⟨⟨Z685,Z5411,Z685,Z685⟩,⟨Z1514,Z6771,Z1514,Z1514⟩,⟨(R u34 Z2544 34),Z7438,(R u34 Z2544 34),(R u34 Z2544 34)⟩,Z3840⟩,⟨⟨Z822,(R Z5767 u36 36),Z822,Z822⟩,⟨Z1863,Z6898,Z1863,Z1863⟩,⟨(R u101 Z2740 101),Z7564,(R u101 Z2740 101),(R u101 Z2740 101)⟩,(R Z4560 u36 36)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,Z6127,Z1114,Z1114⟩,⟨(R u37 Z2278 37),Z7071,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u91 Z546 91),(R Z5106 u42 42),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1387 91),Z6618,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2433 u103 103),Z7316,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3262⟩,⟨⟨Z717,(R Z5471 u36 36),Z717,Z717⟩,⟨Z1550,Z6797,Z1550,Z1550⟩,⟨(R Z2592 u98 98),Z7465,(R Z2592 u98 98),(R Z2592 u98 98)⟩,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩,⟨⟨Z894,(R Z5800 u42 42),Z894,Z894⟩,⟨(R u101 Z1901 101),Z6938,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2796,Z7719,Z2796,Z2796⟩,Z4662⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4891 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1168,Z6282,Z1168,Z1168⟩,⟨(R u101 Z2317 101),Z7093,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z5268 u36 36) u42 42),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1424 91),Z6698,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2449,Z7369,Z2449,Z2449⟩,(R u120 Z3307 120)⟩,⟨⟨Z755,Z5572,Z755,Z755⟩,⟨(R u91 Z1596 91),Z6850,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2646,Z7487,Z2646,Z2646⟩,Z4178⟩,⟨⟨(R u27 Z945 27),Z5860,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1972 37),Z6983,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2891 120),Z7773,(R u120 Z2891 120),(R u120 Z2891 120)⟩,(R (R Z4739 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4797 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1022 88),Z6018,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R Z2164 u98 98) u108 108),Z7015,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2933 121),Z7805,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4957 u42 42),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6386,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2370,Z7151,Z2370,Z2370⟩,Z3181⟩,⟨⟨Z673,(R Z5379 u36 36),Z673,Z673⟩,⟨Z1502,Z6737,Z1502,Z1502⟩,⟨(R Z2486 u108 108),Z7397,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3616⟩,⟨⟨Z793,Z5735,Z793,Z793⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6881,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 Z2692 120),Z7552,(R u120 Z2692 120),(R u120 Z2692 120)⟩,Z4468⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4843 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u149 149),Z6078,(R (R u21 (R Z1066 u5 5) 21) u149 149),(R (R u21 (R Z1066 u5 5) 21) u149 149)⟩,⟨(R Z2221 u108 108),Z7053,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2955 57),Z7836,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z443 65),Z5031,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1357 u74 74),Z6572,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2398,Z7293,Z2398,Z2398⟩,Z3210⟩,⟨⟨(R u10 Z689 10),Z5431,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1518,Z6776,Z1518,Z1518⟩,⟨Z2554,Z7442,Z2554,Z2554⟩,Z3874⟩,⟨⟨(R Z827 u72 72),(R Z5774 u36 36),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6918,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R (R (R Z2776 u38 38) u56 56) u182 182),Z7699,(R (R (R Z2776 u38 38) u56 56) u182 182),(R (R (R Z2776 u38 38) u56 56) u182 182)⟩,(R Z4580 u36 36)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4869 u8 8) u42 42) u72 72),Z141,Z141⟩,⟨(R u88 Z1134 88),Z6149,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u37 Z2287 37),Z7077,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z557 91),Z5127,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1392 91),Z6624,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2437,Z7344,Z2437,Z2437⟩,Z3267⟩,⟨⟨(R Z722 u74 74),Z5491,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1560 27),Z6802,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2600,Z7475,Z2600,Z2600⟩,(R (R Z4024 u8 8) u72 72)⟩,⟨⟨(R (R Z904 u2 2) u146 146),Z5820,(R (R Z904 u2 2) u146 146),(R (R Z904 u2 2) u146 146)⟩,⟨(R u101 Z1934 101),Z6943,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R Z2827 u56 56) u183 183),Z7724,(R (R Z2827 u56 56) u183 183),(R (R Z2827 u56 56) u183 183)⟩,Z4672⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4903 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u88 Z1182 88),Z6306,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2329,Z7122,Z2329,Z2329⟩,(R u121 Z3136 121)⟩,⟨⟨Z628,Z5322,Z628,Z628⟩,⟨(R u91 Z1429 91),Z6713,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2453 44),Z7374,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3465⟩,⟨⟨Z760,Z5580,Z760,Z760⟩,⟨Z1622,Z6855,Z1622,Z1622⟩,⟨Z2656,Z7517,Z2656,Z2656⟩,Z4272⟩,⟨⟨(R u91 Z977 91),Z5867,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u56 56) u168 168),Z6988,(R (R (R (R Z2032 u36 36) u38 38) u56 56) u168 168),(R (R (R (R Z2032 u36 36) u38 38) u56 56) u168 168)⟩,⟨(R u120 (R u88 Z2895 88) 120),Z7783,(R u120 (R u88 Z2895 88) 120),(R u120 (R u88 Z2895 88) 120)⟩,(R (R Z4744 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4804 u8 8) u42 42) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1028 88),Z6030,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z7025,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2938 121),Z7809,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),Z4990,(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6392,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2376,Z7161,Z2376,Z2376⟩,Z3196⟩,⟨⟨(R u10 Z677 10),(R Z5387 u42 42),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1506,Z6743,Z1506,Z1506⟩,⟨(R (R Z2511 u33 33) u177 177),Z7405,(R (R Z2511 u33 33) u177 177),(R (R Z2511 u33 33) u177 177)⟩,Z3724⟩,⟨⟨Z806,(R (R Z5753 u36 36) u42 42),Z806,Z806⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),Z6886,(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,⟨(R u37 Z2703 37),Z7556,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z4526⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4852 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1100 21),Z6090,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u44 Z2233 44),Z7060,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2976 121),Z7841,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R u10 (R Z480 u2 2) 10) u138 138),Z5044,(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R u10 (R Z480 u2 2) 10) u138 138)⟩,⟨(R u91 Z1378 91),Z6586,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2406 u175 175),Z7303,(R Z2406 u175 175),(R Z2406 u175 175)⟩,Z3234⟩,⟨⟨Z700,Z5441,Z700,Z700⟩,⟨Z1530,Z6782,Z1530,Z1530⟩,⟨(R u34 Z2561 34),Z7456,(R u34 Z2561 34),(R u34 Z2561 34)⟩,Z3883⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5789 u42 42),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 Z1880 37),Z6926,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2780 120),Z7704,(R u120 Z2780 120),(R u120 Z2780 120)⟩,(R Z4596 u42 42)⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),(R (R Z4876 u8 8) u72 72),(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨Z1138,Z6160,Z1138,Z1138⟩,⟨(R u37 Z2296 37),Z7081,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z5150 u36 36),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u27 Z1398 27),Z6662,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2441 44),Z7349,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3274⟩,⟨⟨Z728,Z5498,Z728,Z728⟩,⟨(R u27 Z1572 27),Z6831,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2616,Z7479,Z2616,Z2616⟩,(R (R Z4044 u8 8) u72 72)⟩,⟨⟨Z930,Z5831,Z930,Z930⟩,⟨(R u101 Z1941 101),Z6950,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 Z2837 120),Z7728,(R u120 Z2837 120),(R u120 Z2837 120)⟩,Z4704⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4923,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1194,Z6318,Z1194,Z1194⟩,⟨Z2345,Z7126,Z2345,Z2345⟩,(R u121 Z3143 121)⟩,⟨⟨(R (R Z644 u5 5) u141 141),Z5334,(R (R Z644 u5 5) u141 141),(R (R Z644 u5 5) u141 141)⟩,⟨(R u21 Z1449 21),Z6720,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2464,Z7384,Z2464,Z2464⟩,Z3512⟩,⟨⟨Z768,(R (R Z5608 u36 36) u42 42),Z768,Z768⟩,⟨(R u88 Z1641 88),Z6860,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R (R (R Z2673 u36 36) u56 56) u180 180),Z7521,(R (R (R Z2673 u36 36) u56 56) u180 180),(R (R (R Z2673 u36 36) u56 56) u180 180)⟩,Z4308⟩,⟨⟨Z985,Z5956,Z985,Z985⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168),Z7001,(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168),(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168)⟩,⟨(R u120 Z2899 120),Z7787,(R u120 Z2899 120),(R u120 Z2899 120)⟩,(R (R Z4751 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4777 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1012 u24 24),Z5998,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R (R Z2059 u72 72) u103 103),Z7007,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨(R u120 (R u88 Z2904 88) 120),Z7792,(R u120 (R u88 Z2904 88) 120),(R u120 (R u88 Z2904 88) 120)⟩⟩,⟨⟨(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134),Z4947,(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134),(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z6358,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),Z7143,(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,Z3160⟩,⟨⟨Z665,Z5361,Z665,Z665⟩,⟨(R Z1494 u85 85),Z6727,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2475,Z7390,Z2475,Z2475⟩,Z3570⟩,⟨⟨Z774,(R Z5670 u36 36),Z774,Z774⟩,⟨(R u88 Z1647 88),Z6871,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u120 Z2680 120),Z7537,(R u120 Z2680 120),(R u120 Z2680 120)⟩,Z4380⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4827 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 Z1034 88),Z6058,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u44 Z2179 44),Z7030,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2943 121),Z7814,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5018 u36 36),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u10 Z1327 10),Z6501,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2381,Z7166,Z2381,Z2381⟩,Z3203⟩,⟨⟨(R u10 Z682 10),Z5407,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1511,Z6765,Z1511,Z1511⟩,⟨(R u121 Z2529 121),Z7410,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3833⟩,⟨⟨Z815,(R (R Z5759 u36 36) u42 42),Z815,Z815⟩,⟨Z1850,Z6895,Z1850,Z1850⟩,⟨(R u101 Z2732 101),Z7561,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z4550⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1105 21),Z6110,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u172 172),Z7066,(R (R u44 (R Z2248 u36 36) 44) u172 172),(R (R u44 (R Z2248 u36 36) 44) u172 172)⟩,⟨(R u121 Z2981 121),Z7850,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u27 Z518 27),Z5090,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1383 91),Z6607,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2429 u103 103),Z7311,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3258⟩,⟨⟨Z711,Z5462,Z711,Z711⟩,⟨Z1546,Z6790,Z1546,Z1546⟩,⟨Z2589,Z7462,Z2589,Z2589⟩,(R (R Z4000 u8 8) u72 72)⟩,⟨⟨Z883,(R Z5796 u42 42),Z883,Z883⟩,⟨(R u101 Z1892 101),Z6932,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2792 120),Z7710,(R u120 Z2792 120),(R u120 Z2792 120)⟩,Z4632⟩⟩,⟨⟨⟨Z182,(R (R Z4887 u8 8) u72 72),Z182,Z182⟩,⟨Z1148,Z6234,Z1148,Z1148⟩,⟨(R u101 Z2311 101),Z7090,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3101 u108 108)⟩,⟨⟨(R Z612 u74 74),(R Z5162 u42 42),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1421 91),Z6680,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2446 44),Z7365,(R u44 Z2446 44),(R u44 Z2446 44)⟩,(R u120 Z3292 120)⟩,⟨⟨Z752,(R (R Z5542 u36 36) u42 42),Z752,Z752⟩,⟨(R u91 Z1590 91),Z6837,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2642,Z7484,Z2642,Z2642⟩,Z4132⟩,⟨⟨Z935,Z5850,Z935,Z935⟩,⟨(R u37 Z1969 37),Z6956,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2858 u103 103),Z7770,(R Z2858 u103 103),(R Z2858 u103 103)⟩,(R (R Z4733 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4793 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1016 88),Z6007,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u121 Z2100 121),Z7012,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2930 121),Z7796,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z294 u72 72),Z4954,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z6382,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z2367,Z7148,Z2367,Z2367⟩,Z3174⟩,⟨⟨Z670,(R (R Z5373 u36 36) u42 42),Z670,Z670⟩,⟨(R Z1499 u85 85),Z6732,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2482 u108 108),Z7394,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3579⟩,⟨⟨Z778,(R Z5722 u42 42),Z778,Z778⟩,⟨(R u88 Z1652 88),Z6876,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2688,Z7543,Z2688,Z2688⟩,Z4444⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4836 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1053 21),Z6070,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R Z2217 u108 108),Z7034,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2947 57),Z7833,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z5023 u42 42),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R Z1354 u74 74),Z6524,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2389,Z7170,Z2389,Z2389⟩,Z3207⟩,⟨⟨Z686,Z5415,Z686,Z686⟩,⟨Z1515,Z6773,Z1515,Z1515⟩,⟨(R u34 Z2547 34),Z7439,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3841⟩,⟨⟨(R Z824 u72 72),(R Z5768 u36 36),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R (R Z1865 u98 98) u108 108),Z6899,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R Z2748 u85 85),Z7565,(R Z2748 u85 85),(R Z2748 u85 85)⟩,(R Z4564 u36 36)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1115,Z6138,Z1115,Z1115⟩,⟨(R u37 Z2281 37),Z7073,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z548 91),Z5115,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1388 91),Z6619,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2434 u103 103),Z7317,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3263⟩,⟨⟨(R Z718 u74 74),(R Z5479 u42 42),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1551,Z6798,Z1551,Z1551⟩,⟨(R Z2593 u98 98),Z7466,(R Z2593 u98 98),(R Z2593 u98 98)⟩,(R (R (R Z4016 u8 8) u42 42) u72 72)⟩,⟨⟨Z896,(R Z5804 u42 42),Z896,Z896⟩,⟨(R u101 Z1903 101),Z6940,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2804,Z7720,Z2804,Z2804⟩,Z4664⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4892 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1173 u24 24),Z6284,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u101 Z2320 101),Z7094,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z3111 57)⟩,⟨⟨(R Z616 u108 108),(R Z5318 u42 42),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1426 91),Z6702,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2450,Z7371,Z2450,Z2450⟩,(R u120 Z3308 120)⟩,⟨⟨Z757,Z5574,Z757,Z757⟩,⟨(R u91 Z1597 91),Z6851,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2647,Z7488,Z2647,Z2647⟩,Z4188⟩,⟨⟨(R u27 Z954 27),Z5861,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1973 37),Z6984,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 (R u88 Z2892 88) 120),Z7774,(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩,(R (R Z4740 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4800 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1025,Z6019,Z1025,Z1025⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z7022,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2934 121),Z7806,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z298,Z4960,Z298,Z298⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6387,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2371,Z7158,Z2371,Z2371⟩,Z3187⟩,⟨⟨Z674,(R Z5382 u42 42),Z674,Z674⟩,⟨Z1503,Z6739,Z1503,Z1503⟩,⟨(R Z2487 u108 108),Z7400,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3619⟩,⟨⟨(R (R Z799 u8 8) u144 144),Z5736,(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6882,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2693,Z7553,Z2693,Z2693⟩,Z4508⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4846 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u149 149),Z6082,(R (R u21 (R Z1067 u5 5) 21) u149 149),(R (R u21 (R Z1067 u5 5) 21) u149 149)⟩,⟨Z2222,Z7054,Z2222,Z2222⟩,⟨(R u121 Z2973 121),Z7837,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z450 65),Z5037,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1358 u74 74),Z6578,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2401,Z7298,Z2401,Z2401⟩,Z3211⟩,⟨⟨(R u10 Z690 10),Z5432,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1520,Z6777,Z1520,Z1520⟩,⟨(R u34 Z2557 34),Z7443,(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3875⟩,⟨⟨(R Z828 u72 72),(R Z5776 u36 36),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1869 u108 108),Z6921,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R (R Z2777 u38 38) u56 56) u182 182),Z7700,(R (R (R Z2777 u38 38) u56 56) u182 182),(R (R (R Z2777 u38 38) u56 56) u182 182)⟩,(R Z4584 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z4870 u8 8) u42 42) u72 72),(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R u88 Z1135 88),Z6151,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u37 Z2290 37),Z7078,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z558 91),Z5136,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1393 91),Z6626,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2438,Z7345,Z2438,Z2438⟩,Z3268⟩,⟨⟨(R Z723 u74 74),Z5494,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1564 27),Z6803,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2601,Z7476,Z2601,Z2601⟩,(R (R Z4028 u8 8) u72 72)⟩,⟨⟨(R (R Z906 u2 2) u146 146),Z5822,(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨(R u101 Z1935 101),Z6944,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R (R Z2829 u56 56) u183 183),Z7725,(R (R Z2829 u56 56) u183 183),(R (R Z2829 u56 56) u183 183)⟩,Z4684⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4908,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u88 Z1183 88),Z6308,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2332,Z7123,Z2332,Z2332⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R Z639 u5 5) u141 141),Z5324,(R (R Z639 u5 5) u141 141),(R (R Z639 u5 5) u141 141)⟩,⟨(R u91 Z1430 91),Z6715,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2454 44),Z7375,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3508⟩,⟨⟨Z761,Z5587,Z761,Z761⟩,⟨Z1629,Z6857,Z1629,Z1629⟩,⟨Z2662,Z7518,Z2662,Z2662⟩,Z4288⟩,⟨⟨(R u91 Z979 91),Z5953,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),Z6989,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R u120 Z2896 120),Z7784,(R u120 Z2896 120),(R u120 Z2896 120)⟩,(R (R Z4745 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4807 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1029,Z6038,Z1029,Z1029⟩,⟨Z2170,Z7026,Z2170,Z2170⟩,⟨(R u121 Z2939 121),Z7810,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),Z5001,(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6394,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2377,Z7162,Z2377,Z2377⟩,Z3198⟩,⟨⟨(R u10 Z678 10),Z5397,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1507,Z6744,Z1507,Z1507⟩,⟨(R u121 Z2516 121),Z7406,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3739⟩,⟨⟨Z807,(R (R Z5754 u36 36) u42 42),Z807,Z807⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),Z6887,(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7557,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z4528⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4853 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1101 21),Z6094,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u44 Z2242 44),Z7062,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2977 121),Z7843,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),Z5056,(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1379 91),Z6590,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2407 u175 175),Z7304,(R Z2407 u175 175),(R Z2407 u175 175)⟩,Z3240⟩,⟨⟨Z701,Z5442,Z701,Z701⟩,⟨Z1534,Z6784,Z1534,Z1534⟩,⟨Z2574,Z7457,Z2574,Z2574⟩,(R (R Z3976 u8 8) u72 72)⟩,⟨⟨(R u65 Z859 65),(R Z5790 u42 42),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1885 37),Z6928,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2781 120),Z7706,(R u120 Z2781 120),(R u120 Z2781 120)⟩,(R Z4600 u42 42)⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R Z4880 u8 8) u72 72),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1139,Z6162,Z1139,Z1139⟩,⟨Z2299,Z7084,Z2299,Z2299⟩,(R u44 Z3072 44)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z5152 u36 36),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u27 Z1399 27),Z6664,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2442 44),Z7350,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3276⟩,⟨⟨Z733,Z5500,Z733,Z733⟩,⟨(R u91 Z1580 91),Z6833,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2626,Z7480,Z2626,Z2626⟩,(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z931,Z5840,Z931,Z931⟩,⟨(R u37 Z1959 37),Z6951,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2839 120),Z7729,(R u120 Z2839 120),(R u120 Z2839 120)⟩,Z4724⟩⟩,⟨⟨⟨Z247,Z4938,Z247,Z247⟩,⟨(R Z1200 u85 85),Z6326,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),Z7127,(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,(R u121 Z3144 121)⟩,⟨⟨Z645,Z5340,Z645,Z645⟩,⟨(R u21 Z1455 21),Z6722,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2465,Z7385,Z2465,Z2465⟩,Z3515⟩,⟨⟨Z770,(R Z5617 u42 42),Z770,Z770⟩,⟨Z1642,Z6861,Z1642,Z1642⟩,⟨(R u120 Z2674 120),Z7531,(R u120 Z2674 120),(R u120 Z2674 120)⟩,Z4320⟩,⟨⟨Z989,Z5966,Z989,Z989⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168),Z7003,(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168)⟩,⟨(R u120 (R u88 Z2900 88) 120),Z7788,(R u120 (R u88 Z2900 88) 120),(R u120 (R u88 Z2900 88) 120)⟩,(R (R Z4753 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4781 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1013,Z6000,Z1013,Z1013⟩,⟨(R (R (R Z2086 u33 33) u42 42) u169 169),Z7008,(R (R (R Z2086 u33 33) u42 42) u169 169),(R (R (R Z2086 u33 33) u42 42) u169 169)⟩,⟨(R u120 (R u88 Z2905 88) 120),Z7793,(R u120 (R u88 Z2905 88) 120),(R u120 (R u88 Z2905 88) 120)⟩⟩,⟨⟨Z290,Z4949,Z290,Z290⟩,⟨(R u120 (R u88 Z1236 88) 120),Z6366,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z2358,Z7144,Z2358,Z2358⟩,Z3169⟩,⟨⟨Z666,Z5366,Z666,Z666⟩,⟨(R Z1495 u85 85),Z6728,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2476,Z7391,Z2476,Z2476⟩,Z3572⟩,⟨⟨Z775,(R (R Z5708 u36 36) u42 42),Z775,Z775⟩,⟨(R u88 Z1649 88),Z6872,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u120 Z2684 120),Z7540,(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z4412⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1035,Z6066,Z1035,Z1035⟩,⟨Z2196,Z7031,Z2196,Z2196⟩,⟨(R u121 Z2944 121),Z7815,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z5020 u36 36),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1329,Z6503,Z1329,Z1329⟩,⟨Z2382,Z7167,Z2382,Z2382⟩,Z3204⟩,⟨⟨(R u10 Z683 10),Z5409,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1512,Z6768,Z1512,Z1512⟩,⟨Z2537,Z7435,Z2537,Z2537⟩,Z3835⟩,⟨⟨Z816,(R (R Z5760 u36 36) u42 42),Z816,Z816⟩,⟨Z1851,Z6896,Z1851,Z1851⟩,⟨(R u101 Z2734 101),Z7562,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z4552⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1112,Z6112,Z1112,Z1112⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),Z7067,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2982 121),Z7851,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z541 91),Z5091,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1384 91),Z6614,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2430 u103 103),Z7312,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3259⟩,⟨⟨Z712,(R (R Z5464 u36 36) u42 42),Z712,Z712⟩,⟨Z1547,Z6791,Z1547,Z1547⟩,⟨(R Z2590 u98 98),Z7463,(R Z2590 u98 98),(R Z2590 u98 98)⟩,(R (R Z4004 u8 8) u72 72)⟩,⟨⟨Z884,(R Z5797 u42 42),Z884,Z884⟩,⟨(R u101 Z1898 101),Z6935,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2793 120),Z7711,(R u120 Z2793 120),(R u120 Z2793 120)⟩,Z4652⟩⟩,⟨⟨⟨Z183,(R (R Z4888 u8 8) u72 72),Z183,Z183⟩,⟨(R u21 Z1161 21),Z6238,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z2313 101),Z7091,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3102 u108 108)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z5163 u42 42),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1422 91),Z6690,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2447 44),Z7367,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3303⟩,⟨⟨Z753,(R Z5556 u42 42),Z753,Z753⟩,⟨(R u91 Z1591 91),Z6838,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2644,Z7485,Z2644,Z2644⟩,Z4144⟩,⟨⟨Z936,Z5851,Z936,Z936⟩,⟨(R u37 Z1970 37),Z6957,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2888 120),Z7771,(R u120 Z2888 120),(R u120 Z2888 120)⟩,(R (R Z4734 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4794 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1018,Z6010,Z1018,Z1018⟩,⟨(R u121 Z2102 121),Z7013,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2931 121),Z7803,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z295 u72 72),Z4955,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z6384,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z2368,Z7149,Z2368,Z2368⟩,Z3178⟩,⟨⟨Z671,(R Z5376 u36 36),Z671,Z671⟩,⟨Z1500,Z6733,Z1500,Z1500⟩,⟨(R Z2483 u108 108),Z7395,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3593⟩,⟨⟨Z783,Z5727,Z783,Z783⟩,⟨Z1655,Z6877,Z1655,Z1655⟩,⟨(R u120 Z2690 120),Z7544,(R u120 Z2690 120),(R u120 Z2690 120)⟩,Z4448⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R Z4838 u8 8) u72 72),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u149 149),Z6071,(R (R u21 (R Z1063 u5 5) 21) u149 149),(R (R u21 (R Z1063 u5 5) 21) u149 149)⟩,⟨(R Z2219 u108 108),Z7035,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2950 57),Z7834,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z5026 u42 42),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1355,Z6526,Z1355,Z1355⟩,⟨Z2392,Z7171,Z2392,Z2392⟩,Z3208⟩,⟨⟨Z687,Z5417,Z687,Z687⟩,⟨Z1516,Z6774,Z1516,Z1516⟩,⟨(R u34 Z2551 34),Z7440,(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3859⟩,⟨⟨(R Z825 u72 72),(R Z5771 u36 36),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R (R Z1866 u98 98) u108 108),Z6900,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2753,Z7566,Z2753,Z2753⟩,(R Z4568 u36 36)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1132 88),Z6145,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u37 Z2284 37),Z7074,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u91 Z550 91),Z5116,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1390 91),Z6620,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2435,Z7318,Z2435,Z2435⟩,Z3264⟩,⟨⟨(R Z719 u74 74),Z5488,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1552,Z6800,Z1552,Z1552⟩,⟨Z2594,Z7467,Z2594,Z2594⟩,(R (R Z4020 u8 8) u72 72)⟩,⟨⟨Z898,(R Z5805 u42 42),Z898,Z898⟩,⟨(R (R u101 Z1904 101) u103 103),Z6941,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2806,Z7721,Z2806,Z2806⟩,Z4668⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4901 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u88 Z1180 88),Z6286,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u101 Z2322 101),Z7119,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5320,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1427 91),Z6704,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2451,Z7372,Z2451,Z2451⟩,Z3339⟩,⟨⟨Z758,Z5576,Z758,Z758⟩,⟨(R u91 Z1598 91),Z6853,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2649,Z7514,Z2649,Z2649⟩,Z4256⟩,⟨⟨(R u91 Z971 91),Z5862,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1974 37),Z6986,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2893 120),Z7775,(R u120 Z2893 120),(R u120 Z2893 120)⟩,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4801 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1026 88),Z6020,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z7023,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2935 121),Z7807,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z300,Z4964,Z300,Z300⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6388,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2374,Z7159,Z2374,Z2374⟩,Z3192⟩,⟨⟨Z675,(R Z5383 u42 42),Z675,Z675⟩,⟨Z1504,Z6740,Z1504,Z1504⟩,⟨(R u57 Z2490 57),Z7402,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3620⟩,⟨⟨(R (R Z803 u8 8) u144 144),Z5737,(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨Z1765,Z6883,Z1765,Z1765⟩,⟨Z2697,Z7554,Z2697,Z2697⟩,(R Z4516 u36 36)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4847 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u149 149),Z6084,(R (R u21 (R Z1068 u5 5) 21) u149 149),(R (R u21 (R Z1068 u5 5) 21) u149 149)⟩,⟨(R u44 Z2229 44),Z7057,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2974 121),Z7838,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z455 u74 74),Z5039,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1364 27),Z6580,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2403 u175 175),Z7299,(R Z2403 u175 175),(R Z2403 u175 175)⟩,Z3219⟩,⟨⟨Z691,Z5436,Z691,Z691⟩,⟨(R Z1521 u158 158),Z6778,(R Z1521 u158 158),(R Z1521 u158 158)⟩,⟨(R u34 Z2558 34),Z7453,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3879⟩,⟨⟨(R Z829 u72 72),(R Z5780 u36 36),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R Z1870 u98 98) u108 108),Z6923,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R (R Z2778 u38 38) u182 182),Z7702,(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩,(R Z4592 u42 42)⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R Z4873 u8 8) u42 42) u72 72),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u88 Z1136 88),Z6154,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u37 Z2291 37),Z7079,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z565,(R Z5138 u36 36),Z565,Z565⟩,⟨Z1394,Z6654,Z1394,Z1394⟩,⟨Z2439,Z7347,Z2439,Z2439⟩,Z3270⟩,⟨⟨Z724,Z5496,Z724,Z724⟩,⟨(R u27 Z1565 27),Z6804,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2606,Z7477,Z2606,Z2606⟩,(R (R Z4032 u8 8) u72 72)⟩,⟨⟨(R (R Z907 u2 2) u146 146),Z5829,(R (R Z907 u2 2) u146 146),(R (R Z907 u2 2) u146 146)⟩,⟨(R u101 Z1939 101),Z6945,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2830 u56 56) u183 183),Z7726,(R (R Z2830 u56 56) u183 183),(R (R Z2830 u56 56) u183 183)⟩,Z4688⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4911 u36 36),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u88 Z1184 88),Z6314,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2333,Z7124,Z2333,Z2333⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z640 u5 5) u141 141),Z5325,(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨Z1446,Z6716,Z1446,Z1446⟩,⟨Z2455,Z7376,Z2455,Z2455⟩,Z3509⟩,⟨⟨Z764,Z5596,Z764,Z764⟩,⟨(R Z1631 u24 24),Z6858,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R (R Z2668 u36 36) u56 56) u180 180),Z7519,(R (R (R Z2668 u36 36) u56 56) u180 180),(R (R (R Z2668 u36 36) u56 56) u180 180)⟩,Z4292⟩,⟨⟨(R u91 Z980 91),Z5954,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168),Z6990,(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168)⟩,⟨(R u120 Z2897 120),Z7785,(R u120 Z2897 120),(R u120 Z2897 120)⟩,(R (R Z4749 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1031,Z6040,Z1031,Z1031⟩,⟨(R u44 Z2171 44),Z7027,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z2940 121),Z7811,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z326 u5 5) u135 135),Z5011,(R (R Z326 u5 5) u135 135),(R (R Z326 u5 5) u135 135)⟩,⟨Z1307,Z6396,Z1307,Z1307⟩,⟨Z2378,Z7163,Z2378,Z2378⟩,Z3199⟩,⟨⟨Z679,Z5400,Z679,Z679⟩,⟨Z1508,Z6745,Z1508,Z1508⟩,⟨(R u121 Z2519 121),Z7407,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3763⟩,⟨⟨Z809,(R (R Z5755 u36 36) u42 42),Z809,Z809⟩,⟨(R Z1813 u103 103),Z6890,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u37 Z2714 37),Z7558,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z4536⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4856 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1102 21),Z6096,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),Z7063,(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2978 121),Z7845,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R Z5078 u36 36),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1380 91),Z6592,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2415,Z7305,Z2415,Z2415⟩,Z3245⟩,⟨⟨Z705,Z5443,Z705,Z705⟩,⟨Z1538,Z6785,Z1538,Z1538⟩,⟨Z2582,Z7458,Z2582,Z2582⟩,(R (R Z3980 u8 8) u72 72)⟩,⟨⟨(R u65 Z866 65),(R Z5793 u42 42),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165),Z6929,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165)⟩,⟨Z2784,Z7707,Z2784,Z2784⟩,(R Z4612 u42 42)⟩⟩,⟨⟨⟨Z175,(R (R Z4882 u8 8) u72 72),Z175,Z175⟩,⟨Z1140,Z6164,Z1140,Z1140⟩,⟨(R u101 Z2304 101),Z7086,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3074⟩,⟨⟨(R u44 Z583 44),(R Z5154 u36 36),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1401 27),Z6674,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2443,Z7351,Z2443,Z2443⟩,Z3277⟩,⟨⟨Z739,Z5502,Z739,Z739⟩,⟨(R u91 Z1584 91),Z6834,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2630,Z7481,Z2630,Z2630⟩,(R Z4088 u42 42)⟩,⟨⟨Z932,Z5841,Z932,Z932⟩,⟨(R u37 Z1960 37),Z6953,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 Z2841 120),Z7730,(R u120 Z2841 120),(R u120 Z2841 120)⟩,Z4726⟩⟩,⟨⟨⟨(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134),Z4939,(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134)⟩,⟨(R u88 Z1228 88),Z6338,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),Z7139,(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,(R u121 Z3149 121)⟩,⟨⟨Z647,Z5341,Z647,Z647⟩,⟨(R u21 Z1456 21),Z6723,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2469,Z7386,Z2469,Z2469⟩,Z3539⟩,⟨⟨Z771,(R Z5619 u42 42),Z771,Z771⟩,⟨(R u88 Z1643 88),Z6862,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2676,Z7533,Z2676,Z2676⟩,Z4324⟩,⟨⟨Z1003,Z5970,Z1003,Z1003⟩,⟨(R u120 Z2049 120),Z7004,(R u120 Z2049 120),(R u120 Z2049 120)⟩,⟨(R u120 (R u88 Z2901 88) 120),Z7789,(R u120 (R u88 Z2901 88) 120),(R u120 (R u88 Z2901 88) 120)⟩,(R (R Z4756 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129),(R (R Z4783 u8 8) u72 72),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129)⟩,⟨(R Z1014 u24 24),Z6005,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u121 Z2093 121),Z7010,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2906 120),Z7794,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z292,Z4951,Z292,Z292⟩,⟨(R u120 (R u88 Z1240 88) 120),Z6370,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z2361,Z7146,Z2361,Z2361⟩,Z3172⟩,⟨⟨Z668,Z5370,Z668,Z668⟩,⟨Z1496,Z6729,Z1496,Z1496⟩,⟨Z2477,Z7392,Z2477,Z2477⟩,Z3574⟩,⟨⟨Z776,(R Z5710 u36 36),Z776,Z776⟩,⟨(R u88 Z1650 88),Z6873,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u120 Z2685 120),Z7541,(R u120 Z2685 120),(R u120 Z2685 120)⟩,Z4416⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4832 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1039,Z6068,Z1039,Z1039⟩,⟨Z2207,Z7032,Z2207,Z2207⟩,⟨(R u121 Z2945 121),Z7816,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z352 u103 103),(R Z5021 u42 42),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1344,Z6518,Z1344,Z1344⟩,⟨Z2385,Z7168,Z2385,Z2385⟩,Z3205⟩,⟨⟨(R u10 Z684 10),Z5410,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1513,Z6770,Z1513,Z1513⟩,⟨Z2541,Z7436,Z2541,Z2541⟩,Z3837⟩,⟨⟨Z819,(R Z5763 u36 36),Z819,Z819⟩,⟨Z1854,Z6897,Z1854,Z1854⟩,⟨(R u101 Z2738 101),Z7563,(R u101 Z2738 101),(R u101 Z2738 101)⟩,(R (R Z4556 u36 36) u42 42)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1113,Z6125,Z1113,Z1113⟩,⟨Z2276,Z7068,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7852,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z5105 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1385 91),Z6617,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2432 u103 103),Z7315,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3260⟩,⟨⟨Z713,(R Z5468 u36 36),Z713,Z713⟩,⟨Z1548,Z6795,Z1548,Z1548⟩,⟨(R Z2591 u98 98),Z7464,(R Z2591 u98 98),(R Z2591 u98 98)⟩,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z888,(R Z5799 u42 42),Z888,Z888⟩,⟨(R u101 Z1899 101),Z6937,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2794 120),Z7718,(R u120 Z2794 120),(R u120 Z2794 120)⟩,Z4656⟩⟩,⟨⟨⟨Z187,(R (R Z4889 u8 8) u72 72),Z187,Z187⟩,⟨(R u21 Z1164 21),Z6258,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z2316 101),Z7092,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3103 u108 108)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5173,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1423 91),Z6694,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2448 44),Z7368,(R u44 Z2448 44),(R u44 Z2448 44)⟩,(R u120 Z3305 120)⟩,⟨⟨Z754,Z5569,Z754,Z754⟩,⟨(R u91 Z1592 91),Z6848,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2645,Z7486,Z2645,Z2645⟩,(R Z4156 u42 42)⟩,⟨⟨(R u27 Z941 27),Z5852,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1971 37),Z6958,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 (R u88 Z2889 88) 120),Z7772,(R u120 (R u88 Z2889 88) 120),(R u120 (R u88 Z2889 88) 120)⟩,(R (R Z4735 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4796 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1021 88),Z6017,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u121 Z2106 121),Z7014,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2932 121),Z7804,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4956 u36 36),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6385,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2369,Z7150,Z2369,Z2369⟩,Z3180⟩,⟨⟨(R u10 Z672 10),(R Z5377 u36 36),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1501,Z6734,Z1501,Z1501⟩,⟨(R Z2484 u108 108),Z7396,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3595⟩,⟨⟨Z787,Z5732,Z787,Z787⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6878,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 Z2691 120),Z7545,(R u120 Z2691 120),(R u120 Z2691 120)⟩,Z4464⟩⟩,⟨⟨⟨Z88,(R (R (R Z4840 u8 8) u42 42) u72 72),Z88,Z88⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u149 149),Z6072,(R (R u21 (R Z1065 u5 5) 21) u149 149),(R (R u21 (R Z1065 u5 5) 21) u149 149)⟩,⟨(R Z2220 u108 108),Z7036,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2953 57),Z7835,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z5029,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1356 u74 74),Z6570,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2394,Z7172,Z2394,Z2394⟩,Z3209⟩,⟨⟨(R u10 Z688 10),Z5425,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1517,Z6775,Z1517,Z1517⟩,⟨(R u34 Z2553 34),Z7441,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3861⟩,⟨⟨Z826,(R Z5772 u36 36),Z826,Z826⟩,⟨(R Z1867 u98 98),Z6917,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R (R Z2774 u38 38) u56 56) u182 182),Z7697,(R (R (R Z2774 u38 38) u56 56) u182 182),(R (R (R Z2774 u38 38) u56 56) u182 182)⟩,(R Z4572 u36 36)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4868 u8 8) u42 42) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1133 88),Z6147,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u37 Z2285 37),Z7076,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z554 91),(R Z5118 u42 42),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1391 91),Z6622,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2436 44),Z7319,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3265⟩,⟨⟨(R Z720 u74 74),Z5489,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u27 Z1558 27),Z6801,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2595,Z7474,Z2595,Z2595⟩,(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z901,Z5818,Z901,Z901⟩,⟨(R u101 Z1933 101),Z6942,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2824,Z7722,Z2824,Z2824⟩,Z4670⟩⟩,⟨⟨⟨Z191,(R (R Z4902 u8 8) u72 72),Z191,Z191⟩,⟨(R u88 Z1181 88),Z6294,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2325,Z7120,Z2325,Z2325⟩,(R u121 Z3132 121)⟩,⟨⟨Z621,Z5321,Z621,Z621⟩,⟨(R u91 Z1428 91),Z6706,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2452 44),Z7373,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3341⟩,⟨⟨Z759,Z5578,Z759,Z759⟩,⟨Z1606,Z6854,Z1606,Z1606⟩,⟨Z2651,Z7516,Z2651,Z2651⟩,Z4264⟩,⟨⟨(R u91 Z973 91),Z5866,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2011,Z6987,Z2011,Z2011⟩,⟨(R u120 (R u88 Z2894 88) 120),Z7782,(R u120 (R u88 Z2894 88) 120),(R u120 (R u88 Z2894 88) 120)⟩,(R (R (R Z4742 u8 8) u42 42) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4802 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1027 88),Z6022,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R (R Z2168 u74 74) u98 98),Z7024,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2936 121),Z7808,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),Z4965,(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6390,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2375,Z7160,Z2375,Z2375⟩,Z3194⟩,⟨⟨(R u10 Z676 10),(R Z5384 u42 42),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1505,Z6742,Z1505,Z1505⟩,⟨(R u57 Z2499 57),Z7403,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3718⟩,⟨⟨Z804,Z5741,Z804,Z804⟩,⟨(R (R (R Z1786 u33 33) u36 36) u163 163),Z6885,(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R (R Z1786 u33 33) u36 36) u163 163)⟩,⟨Z2700,Z7555,Z2700,Z2700⟩,(R Z4520 u42 42)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1095,Z6086,Z1095,Z1095⟩,⟨(R u44 Z2230 44),Z7059,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2975 121),Z7840,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u10 Z471 10),Z5041,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u27 Z1377 27),Z6582,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2404 u175 175),Z7301,(R Z2404 u175 175),(R Z2404 u175 175)⟩,Z3225⟩,⟨⟨Z699,Z5440,Z699,Z699⟩,⟨(R Z1524 u158 158),Z6779,(R Z1524 u158 158),(R Z1524 u158 158)⟩,⟨(R u34 Z2560 34),Z7455,(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3881⟩,⟨⟨Z830,(R Z5781 u36 36),Z830,Z830⟩,⟨(R u37 Z1879 37),Z6924,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R (R Z2779 u38 38) u56 56) u182 182),Z7703,(R (R (R Z2779 u38 38) u56 56) u182 182),(R (R (R Z2779 u38 38) u56 56) u182 182)⟩,(R Z4594 u42 42)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R Z4875 u8 8) u42 42) u72 72),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u88 Z1137 88),Z6158,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u37 Z2294 37),Z7080,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u44 Z3066 44)⟩,⟨⟨(R u10 Z576 10),(R (R Z5148 u36 36) u42 42),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u27 Z1396 27),Z6656,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2440 44),Z7348,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3271⟩,⟨⟨Z726,Z5497,Z726,Z726⟩,⟨(R u27 Z1570 27),Z6830,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2613,Z7478,Z2613,Z2613⟩,(R (R Z4040 u8 8) u72 72)⟩,⟨⟨(R (R Z908 u2 2) u146 146),Z5830,(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨(R u101 Z1940 101),Z6948,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2834 120),Z7727,(R u120 Z2834 120),(R u120 Z2834 120)⟩,Z4700⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4912 u42 42),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1193,Z6316,Z1193,Z1193⟩,⟨Z2339,Z7125,Z2339,Z2339⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R Z643 u5 5) u141 141),Z5326,(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨Z1447,Z6717,Z1447,Z1447⟩,⟨Z2463,Z7383,Z2463,Z2463⟩,Z3510⟩,⟨⟨Z765,Z5606,Z765,Z765⟩,⟨(R u88 Z1640 88),Z6859,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R (R (R Z2670 u36 36) u56 56) u180 180),Z7520,(R (R (R Z2670 u36 36) u56 56) u180 180),(R (R (R Z2670 u36 36) u56 56) u180 180)⟩,Z4304⟩,⟨⟨(R u91 Z982 91),Z5955,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),Z6991,(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168)⟩,⟨(R u120 (R u88 Z2898 88) 120),Z7786,(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩,(R (R Z4750 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4823 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1032 88),Z6042,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u44 Z2175 44),Z7028,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2941 121),Z7812,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z5012 u36 36) u42 42),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u10 Z1319 10),Z6398,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨Z2379,Z7164,Z2379,Z2379⟩,Z3200⟩,⟨⟨Z680,Z5401,Z680,Z680⟩,⟨Z1509,Z6746,Z1509,Z1509⟩,⟨(R u121 Z2523 121),Z7408,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3792⟩,⟨⟨Z810,(R (R Z5756 u36 36) u42 42),Z810,Z810⟩,⟨(R Z1814 u103 103),Z6892,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7559,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z4542⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4857 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1103 21),Z6098,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),Z7064,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2979 121),Z7846,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R Z5079 u42 42),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1381 91),Z6598,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2421,Z7306,Z2421,Z2421⟩,Z3247⟩,⟨⟨Z706,Z5452,Z706,Z706⟩,⟨Z1541,Z6787,Z1541,Z1541⟩,⟨Z2585,Z7459,Z2585,Z2585⟩,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨(R u65 Z872 65),(R Z5794 u42 42),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 Z1890 101),Z6930,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2790 120),Z7708,(R u120 Z2790 120),(R u120 Z2790 120)⟩,(R Z4616 u42 42)⟩⟩,⟨⟨⟨Z176,(R (R Z4883 u8 8) u72 72),Z176,Z176⟩,⟨Z1141,Z6165,Z1141,Z1141⟩,⟨(R u101 Z2307 101),Z7087,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3099 u108 108)⟩,⟨⟨Z596,(R Z5158 u42 42),Z596,Z596⟩,⟨(R u27 Z1402 27),Z6676,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2444,Z7352,Z2444,Z2444⟩,Z3280⟩,⟨⟨Z747,Z5536,Z747,Z747⟩,⟨(R u91 Z1585 91),Z6835,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2639,Z7482,Z2639,Z2639⟩,Z4100⟩,⟨⟨Z933,Z5844,Z933,Z933⟩,⟨(R u37 Z1961 37),Z6954,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2845,Z7731,Z2845,Z2845⟩,Z4728⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134),Z4941,(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134)⟩,⟨(R u88 Z1229 88),Z6340,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R (R Z2353 u38 38) u174 174),Z7140,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,(R u121 Z3150 121)⟩,⟨⟨Z650,Z5350,Z650,Z650⟩,⟨Z1470,Z6725,Z1470,Z1470⟩,⟨Z2470,Z7388,Z2470,Z2470⟩,Z3564⟩,⟨⟨Z772,Z5661,Z772,Z772⟩,⟨Z1644,Z6869,Z1644,Z1644⟩,⟨(R u120 Z2678 120),Z7535,(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z4348⟩,⟨⟨Z1005,Z5974,Z1005,Z1005⟩,⟨(R u120 Z2051 120),Z7005,(R u120 Z2051 120),(R u120 Z2051 120)⟩,⟨(R u120 Z2902 120),Z7790,(R u120 Z2902 120),(R u120 Z2902 120)⟩,(R (R (R Z4759 u8 8) u42 42) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29704 ok29704)
