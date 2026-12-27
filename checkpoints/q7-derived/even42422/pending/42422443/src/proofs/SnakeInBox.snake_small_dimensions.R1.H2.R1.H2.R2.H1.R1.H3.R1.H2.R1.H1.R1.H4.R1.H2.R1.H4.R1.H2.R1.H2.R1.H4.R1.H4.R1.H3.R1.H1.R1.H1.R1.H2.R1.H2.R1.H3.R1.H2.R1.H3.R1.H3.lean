import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s23614 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878307492533633076) (lf 57349) (lf 57349)) (node (lf 892977) (lf 1112496869227397128) (lf 892977) (lf 892977)) (node (lf 2007253) (lf 8781650055176219508748) (lf 2007253) (lf 2007253)) (lf 70927023808625)) (node (node (lf 756688309946753158) (lf 125353654517856) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 103916265447589) (lf 882803944261713956) (lf 103916265447589) (lf 103916265447589)) (node (lf 6913040483) (lf 1071934785230585870) (lf 6913040483) (lf 6913040483)) (lf 3522857)) (node (node (lf 14429659287) (lf 5829873772398985314328) (lf 14429659287) (lf 14429659287)) (node (lf 35738221977629) (lf 7231790284410349322248) (lf 35738221977629) (lf 35738221977629)) (node (lf 138554371817700) (lf 8707709964190497603610) (lf 138554371817700) (lf 138554371817700)) (lf 3187075)) (node (node (lf 8191210140077751713934) (lf 1144001175227007006) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026937276495052932) (lf 6936615359831718608908) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712114405) (lf 8707863092075386617892) (lf 16712114405) (lf 16712114405)) (lf 837755301926486044))) (node (node (node (lf 1335443) (lf 107214866546746) (lf 1335443) (lf 1335443)) (node (lf 7315365901) (lf 806241099718197260) (lf 7315365901) (lf 7315365901)) (node (lf 16711868569) (lf 6051225688587089690638) (lf 16711868569) (lf 16711868569)) (lf 116061638510497148122693696)) (node (node (lf 9961593105864873598982) (lf 1144039659006836836) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 2023609) (lf 96765613596720) (lf 2023609) (lf 2023609)) (node (lf 16443613413) (lf 7231862348601457147924) (lf 16443613413) (lf 16443613413)) (lf 3293509)) (node (node (lf 12416393353) (lf 7895918118056491204636) (lf 12416393353) (lf 12416393353)) (node (lf 1135012671898730652) (lf 738665108095631368) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 140203773452463) (lf 1062939679260966944) (lf 140203773452463) (lf 140203773452463)) (lf 107214061830190)) (node (node (lf 319523) (lf 1144009971320225838) (lf 319523) (lf 319523)) (node (lf 1794255) (lf 693631310576697356) (lf 1794255) (lf 1794255)) (node (lf 2023639) (lf 882802292578353200) (lf 2023639) (lf 2023639)) (lf 963877533244899358))) (node (node (node (lf 13221568645) (lf 1026926277485690944) (lf 13221568645) (lf 13221568645)) (node (lf 3288719401) (lf 1112497969141694478) (lf 3288719401) (lf 3288719401)) (node (lf 1794203) (lf 6936714440123032567822) (lf 1794203) (lf 1794203)) (lf 3293449)) (node (node (lf 1812111379) (lf 783709907710230552) (lf 1812111379) (lf 1812111379)) (node (lf 4362543145) (lf 1062958375723958342) (lf 4362543145) (lf 4362543145)) (node (lf 16175128805) (lf 8781496937186935144468) (lf 16175128805) (lf 16175128805)) (lf 3473751)) (node (node (lf 15944730714125) (lf 837755299040804892) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325167) (lf 738665114269679624) (lf 17114325167) (lf 17114325167)) (node (lf 1974509) (lf 999906875724562464) (lf 1974509) (lf 1974509)) (lf 126453502009446)) (node (node (lf 1026913085091496068) (lf 1144016568389795898) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1695943) (lf 1071933684510359564) (lf 1695943) (lf 1695943)) (node (lf 16846250171) (lf 8707755018878469062716) (lf 16846250171) (lf 16846250171)) (lf 1080971124227833896))) (node (node (node (lf 13355835527) (lf 138551552344136) (lf 13355835527) (lf 13355835527)) (node (lf 1080969475564880016) (lf 806241100657721370) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 53332690001951) (lf 8707709957593427836942) (lf 53332690001951) (lf 53332690001951)) (lf 3227925)) (node (node (lf 83418980732527781374738436) (lf 1144001176435408926) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 855787295844221082) (lf 8190984947447971807240) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16040960235) (lf 891797393312579610) (lf 16040960235) (lf 16040960235)) (lf 3457383)) (node (node (lf 12684861581) (lf 1116978477548699676) (lf 12684861581) (lf 12684861581)) (node (lf 106115490054320) (lf 8781532959386884407304) (lf 106115490054320) (lf 106115490054320)) (node (lf 1859795) (lf 8781442902787499622436) (lf 1859795) (lf 1859795)) (lf 878307490654584856)) (node (node (lf 10920724715757726105608) (lf 1144039658134208584) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5839167571) (lf 792710508821479436) (lf 5839167571) (lf 5839167571)) (node (lf 1139548161054703804) (lf 1071964472044535876) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 95666840535086)))) (node (node (node (node (lf 1106053) (lf 107214464090164) (lf 1106053) (lf 1106053)) (node (lf 499725) (lf 1071955126732570632) (lf 499725) (lf 499725)) (node (lf 14295802005) (lf 1071933685718958092) (lf 14295802005) (lf 14295802005)) (lf 70927023743041)) (node (node (lf 1269899) (lf 131950724382816) (lf 1269899) (lf 1269899)) (node (lf 134702322458773) (lf 1112518861339328548) (lf 134702322458773) (lf 134702322458773)) (node (lf 8634112179769926238370) (lf 6936669407425293664276) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473717)) (node (node (lf 1253401) (lf 7084261376612771282968) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 8781316786604770230280) (lf 4094074909) (lf 4094074909)) (node (lf 62129856897071) (lf 8707745992987516633114) (lf 62129856897071) (lf 62129856897071)) (lf 3359103)) (node (node (lf 35736342749209) (lf 9150449844055423057960) (lf 35736342749209) (lf 35736342749209)) (node (lf 98530627489893313900199942) (lf 8707502790911056789516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16980549845) (lf 1062939680603734052) (lf 16980549845) (lf 16980549845)) (lf 85771235885084))) (node (node (node (lf 872488965) (lf 1026927929907249210) (lf 872488965) (lf 872488965)) (node (lf 61026184060943) (lf 891811141905858572) (lf 61026184060943) (lf 61026184060943)) (node (lf 136353804877976) (lf 7305604285601620901902) (lf 136353804877976) (lf 136353804877976)) (lf 3227907)) (node (node (lf 7600842271574514024582) (lf 1117024658312331376) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1564839) (lf 999902483382517820) (lf 1564839) (lf 1564839)) (node (lf 15369543845) (lf 738671711339446292) (lf 15369543845) (lf 15369543845)) (lf 3227975)) (node (node (lf 10404224882845128286226) (lf 9371657643955939688476) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362592315) (lf 891787497707929608) (lf 4362592315) (lf 4362592315)) (node (lf 9372022478413690945710) (lf 882802288551657504) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 105562781081664)) (node (node (lf 1351717) (lf 9150422829054728552500) (lf 1351717) (lf 1351717)) (node (lf 1925315) (lf 7305604284502109274124) (lf 1925315) (lf 1925315)) (node (lf 1693419988264583224) (lf 891809491833110576) (lf 1693419988264583224) (lf 1693419988264583224)) (lf 1134993976845107230))) (node (node (node (lf 11074183301) (lf 1080971125838446656) (lf 11074183301) (lf 11074183301)) (node (lf 7583834161) (lf 1112519959374577678) (lf 7583834161) (lf 7583834161)) (node (lf 16846119067) (lf 8707601871202370748430) (lf 16846119067) (lf 16846119067)) (lf 3244301)) (node (node (lf 10403094675) (lf 810733704497758236) (lf 10403094675) (lf 10403094675)) (node (lf 8120639529) (lf 1062971569863491678) (lf 8120639529) (lf 8120639529)) (node (lf 16711999657) (lf 882786899415564308) (lf 16711999657) (lf 16711999657)) (lf 3211615)) (node (node (lf 33537319477269) (lf 864776895194464284) (lf 33537319477269) (lf 33537319477269)) (node (lf 70922862567473) (lf 8191147077034557440008) (lf 70922862567473) (lf 70922862567473)) (node (lf 1007733) (lf 1062958370958917664) (lf 1007733) (lf 1007733)) (lf 136349106659448)) (node (node (lf 1368103) (lf 1026926274868412480) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 7231862344203410636812) (lf 14966972615) (lf 14966972615)) (node (lf 70926889558125) (lf 999902479959965756) (lf 70926889558125) (lf 70926889558125)) (lf 1135014319756378152))) (node (node (node (lf 40134926082057) (lf 116561319559252) (lf 40134926082057) (lf 40134926082057)) (node (lf 417827) (lf 96760446189600) (lf 417827) (lf 417827)) (node (lf 69825364418591) (lf 8707745986390446866446) (lf 69825364418591) (lf 69825364418591)) (lf 3490073)) (node (node (lf 6641530511650192507012) (lf 102264245846074) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1126004372998078618) (lf 5682236760618164142088) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16846282987) (lf 8707601877799440515098) (lf 16846282987) (lf 16846282987)) (lf 3309933)) (node (node (lf 52229017165851) (lf 9298275991627431346204) (lf 52229017165851) (lf 52229017165851)) (node (lf 1630403) (lf 8781541966586139164680) (lf 1630403) (lf 1630403)) (node (lf 2007157) (lf 8707709969688055742500) (lf 2007157) (lf 2007157)) (lf 1026927927625547800)) (node (node (lf 12416524453) (lf 1117024657037197408) (lf 12416524453) (lf 12416524453)) (node (lf 8043744303020015894674) (lf 8707709956493916209164) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70927023595583) (lf 1062958372301406278) (lf 70927023595583) (lf 70927023595583)) (lf 1035923581135798318)))) (node (node (node (node (lf 1597573) (lf 1116991672963498036) (lf 1597573) (lf 1597573)) (node (lf 3288637453) (lf 806225706555179020) (lf 3288637453) (lf 3288637453)) (node (lf 14967038163) (lf 6493920524759159963662) (lf 14967038163) (lf 14967038163)) (lf 70926889590849)) (node (node (lf 702640716170477700) (lf 138547794247776) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9002839869819446395028) (lf 1112492473865175088) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 59930162274341) (lf 738671705165398036) (lf 59930162274341) (lf 59930162274341)) (lf 3522871)) (node (node (lf 31338296188937) (lf 864774697781821464) (lf 31338296188937) (lf 31338296188937)) (node (lf 103916399665309) (lf 6493947543058389352456) (lf 103916399665309) (lf 103916399665309)) (node (lf 110621361578709332567638062) (lf 8781650062872800903194) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 107212585435160)) (node (node (lf 53328528777241) (lf 1144006672785342504) (lf 53328528777241) (lf 53328528777241)) (node (lf 963883583311200390) (lf 6051198665889813790732) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443416757) (lf 8191201142220318539824) (lf 16443416757) (lf 16443416757)) (lf 1116978478823964700))) (node (node (node (lf 1409392645) (lf 1144016569262653498) (lf 1409392645) (lf 1409392645)) (node (lf 131404458745999) (lf 1071955127001006092) (lf 131404458745999) (lf 131404458745999)) (node (lf 8255168603) (lf 792711602964267022) (lf 8255168603) (lf 8255168603)) (lf 3482023)) (node (node (lf 9731956873) (lf 1144046256076603504) (lf 9731956873) (lf 9731956873)) (node (lf 2023591) (lf 1062952874139287612) (lf 2023591) (lf 2023591)) (node (lf 9003074083391570215076) (lf 8191147083631627206676) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260747)) (node (node (lf 8043492070650799079562) (lf 783712103512260636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575611) (lf 74775380885512) (lf 12953575611) (lf 12953575611)) (node (lf 70926084202545) (lf 1071953475719790624) (lf 70926084202545) (lf 70926084202545)) (lf 116557897359444)) (node (node (lf 55528894308389) (lf 8412580087702768582708) (lf 55528894308389) (lf 55528894308389)) (node (lf 1053962173398139018) (lf 693631317019148300) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 8255266875) (lf 8781713125362212110384) (lf 8255266875) (lf 8255266875)) (lf 810740301231980584))) (node (node (node (lf 1006706695) (lf 1135014321366990912) (lf 1006706695) (lf 1006706695)) (node (lf 106114751783057) (lf 792714901700608020) (lf 106114751783057) (lf 106114751783057)) (node (lf 14631469212) (lf 7305703364793423233038) (lf 14631469212) (lf 14631469212)) (lf 3162383)) (node (node (lf 7748434236364146507923) (lf 1134992877669023772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622745) (lf 5460866824533992112136) (lf 12416622745) (lf 12416622745)) (node (lf 16712081577) (lf 999880489727410196) (lf 16712081577) (lf 16712081577)) (lf 3342687)) (node (node (lf 103914386186389) (lf 9150449837458353291292) (lf 103914386186389) (lf 103914386186389)) (node (lf 96718788228421268288241712) (lf 7231970428395444469768) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 811091) (lf 122054381387808) (lf 811091) (lf 811091)) (lf 139647641542782)) (node (node (lf 11745435815) (lf 1144019866924875840) (lf 11745435815) (lf 11745435815)) (node (lf 14966972559) (lf 8781388846397831544844) (lf 14966972559) (lf 14966972559)) (node (lf 14020102025498824900668) (lf 8191246189211708604484) (lf 14020102025498824900668) (lf 14020102025498824900668)) (lf 837765197531136046))) (node (node (node (lf 9740205152083657170950) (lf 1135023667417153620) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1466531) (lf 107764152565792) (lf 1466531) (lf 1466531)) (node (lf 105785658223678075989245982) (lf 8707754993589701623822) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3326235)) (node (node (lf 7822230220957683957892) (lf 105562780729408) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738222026781) (lf 6936615357632695353352) (lf 35738222026781) (lf 35738222026781)) (node (lf 7584194661) (lf 7231916395095520575514) (lf 7584194661) (lf 7584194661)) (lf 3482023)) (node (node (lf 122606218076303) (lf 8855220868584682405918) (lf 122606218076303) (lf 122606218076303)) (node (lf 55531042054213) (lf 999873892657643528) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121131061) (lf 8191237164420267802660) (lf 8121131061) (lf 8121131061)) (lf 1134990678310223896)) (node (node (lf 385059) (lf 806221308240166920) (lf 385059) (lf 385059)) (node (lf 1531270608053633044) (lf 8707745985290935238668) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1148555360443678910) (lf 1071986462277091436) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 1116988374428614702)))) (node (node (node (node (lf 1597575) (lf 1144013270727770164) (lf 1597575) (lf 1597575)) (node (lf 7315267597) (lf 98415686189068) (lf 7315267597) (lf 7315267597)) (node (lf 14430036119) (lf 8191020979543525720078) (lf 14430036119) (lf 14430036119)) (lf 70926621089889)) (node (node (lf 1171471) (lf 1080989267981631588) (lf 1171471) (lf 1171471)) (node (lf 1515699) (lf 999897535378866224) (lf 1515699) (lf 1515699)) (node (lf 15369789637) (lf 999880487445200916) (lf 15369789637) (lf 15369789637)) (lf 3547567)) (node (node (lf 10268893333) (lf 6641539521041959993372) (lf 10268893333) (lf 10268893333)) (node (lf 139101174472885) (lf 8191047997842755108872) (lf 139101174472885) (lf 139101174472885)) (node (lf 140203907735783) (lf 846766893925957664) (lf 140203907735783) (lf 140203907735783)) (lf 107212988088350)) (node (node (lf 10625756967207516225564) (lf 1080959575597318190) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 745551) (lf 7305577262904345001996) (lf 745551) (lf 745551)) (node (lf 974935) (lf 7305793455477668479024) (lf 974935) (lf 974935)) (lf 756691608145297438))) (node (node (node (lf 4630814725) (lf 954870336271843392) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176731410574) (lf 1112485874513608718) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12765696389844703002650) (lf 1062927584633028622) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3178761)) (node (node (lf 11879456909) (lf 1144050654123114616) (lf 11879456909) (lf 11879456909)) (node (lf 4362543157) (lf 1062957276212330564) (lf 4362543157) (lf 4362543157)) (node (lf 13208400238163494748198) (lf 7231970434992514236436) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3473749)) (node (node (lf 1286173) (lf 9371729701549977747484) (lf 1286173) (lf 1286173)) (node (lf 12819325103) (lf 7305649318299359805448) (lf 12819325103) (lf 12819325103)) (node (lf 132507192107185) (lf 999902477677985824) (lf 132507192107185) (lf 132507192107185)) (lf 9664815200)) (node (node (lf 125906229469349) (lf 1135006070466150452) (lf 125906229469349) (lf 125906229469349)) (node (lf 5302181903) (lf 882782497342226444) (lf 5302181903) (lf 5302181903)) (node (lf 16980598971) (lf 8707746011679214305340) (lf 16980598971) (lf 16980598971)) (lf 954870334661230632))) (node (node (node (lf 10134560903) (lf 13087014984) (lf 10134560903) (lf 10134560903)) (node (lf 132504104607913) (lf 1062930883906732052) (lf 132504104607913) (lf 132504104607913)) (node (lf 1826911) (lf 792711608333107214) (lf 1826911) (lf 1826911)) (lf 3293455)) (node (node (lf 29139004497941) (lf 963857191340261406) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711688377) (lf 6493884492663606050824) (lf 16711688377) (lf 16711688377)) (node (lf 136355549839528) (lf 738675003700281370) (lf 136355549839528) (lf 136355549839528)) (lf 3457381)) (node (node (lf 12684861595) (lf 9298113862040845713436) (lf 12684861595) (lf 12684861595)) (node (lf 869299194305118384) (lf 846751505326768136) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2007251) (lf 7231916400593078714404) (lf 2007251) (lf 2007251)) (lf 878294296514854936)) (node (node (lf 1384489) (lf 9372062987713613070400) (lf 1384489) (lf 1384489)) (node (lf 1687696) (lf 7305703363693911605260) (lf 1687696) (lf 1687696)) (node (lf 16980549869) (lf 8781650085962545086532) (lf 16980549869) (lf 16980549869)) (lf 107214061240366))) (node (node (node (lf 92919001391241) (lf 1080981567642140758) (lf 92919001391241) (lf 92919001391241)) (node (lf 93089501971846011145191444) (lf 129750358917152) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1144036915530088606) (lf 8781650056275731136526) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3375401)) (node (node (lf 5838725143) (lf 117657408634966) (lf 5838725143) (lf 5838725143)) (node (lf 68723570860085) (lf 666607513789169672) (lf 68723570860085) (lf 68723570860085)) (node (lf 139104396091627) (lf 8781442897289941483546) (lf 139104396091627) (lf 139104396091627)) (lf 3408249)) (node (node (lf 999886538786652302) (lf 864777996316704798) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11953940565910645915652) (lf 5682236762817187397644) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564565) (lf 8191246171619522560036) (lf 7852564565) (lf 7852564565)) (lf 878288799225069596)) (node (node (lf 1342130966965370914) (lf 98415417753608) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14295916741) (lf 8707754992490189996044) (lf 14295916741) (lf 14295916741)) (lf 70927023841401) (lf 1144009972192886830))))) (node (node (node (node (node (lf 155655) (lf 107214463893556) (lf 155655) (lf 155655)) (node (lf 499749) (lf 891787497708085256) (lf 499749) (lf 499749)) (node (lf 1745045) (lf 999876091680899084) (lf 1745045) (lf 1745045)) (lf 70927023808609)) (node (node (lf 756688309946753156) (lf 125357412614240) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 101716973625493) (lf 1112496871106445348) (lf 101716973625493) (lf 101716973625493)) (node (lf 7181475939) (lf 693635708623208468) (lf 7181475939) (lf 7181475939)) (lf 3195179)) (node (node (lf 14429642899) (lf 6641530511643681980440) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311925) (lf 7305577260705321746440) (lf 68723839311925) (lf 68723839311925)) (node (lf 138554573168868) (lf 8781496940485470027802) (lf 138554573168868) (lf 138554573168868)) (lf 3219847)) (node (node (lf 18144022470681) (lf 1080950779504492574) (lf 18144022470681) (lf 18144022470681)) (node (lf 1026937276495052932) (lf 7231763265011608305676) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712114389) (lf 8781650068370359042084) (lf 16712114389) (lf 16712114389)) (lf 878304192388087836))) (node (node (node (lf 1597587) (lf 954870335869190202) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 792710508217499660) (lf 1433647) (lf 1433647)) (node (lf 16711852185) (lf 6493947546356924235790) (lf 16711852185) (lf 16711852185)) (lf 116061638510494949099438144)) (node (node (lf 6420178585566483398790) (lf 1144039662764933220) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1564851) (lf 98418102894640) (lf 1564851) (lf 1564851)) (node (lf 15906676933) (lf 8191093040436098662420) (lf 15906676933) (lf 15906676933)) (lf 3342661)) (node (node (lf 828746454143238280) (lf 711654509474201628) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1135011022429913244) (lf 792708304429383688) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 140203773255855) (lf 1071946878649925664) (lf 140203773255855) (lf 140203773255855)) (lf 107214464483380)) (node (node (lf 811043) (lf 9372026949020989390894) (lf 811043) (lf 811043)) (node (lf 1925327) (lf 6051225687487578062860) (lf 1925327) (lf 1925327)) (node (lf 2039929) (lf 8191246178216592326704) (lf 2039929) (lf 2039929)) (lf 86870747512862))) (node (node (node (lf 10000375941) (lf 1026927930309902400) (lf 10000375941) (lf 10000375941)) (node (lf 35737416622121) (lf 999897533097164814) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967070931) (lf 7231862345302922264590) (lf 14967070931) (lf 14967070931)) (lf 3326217)) (node (node (lf 5570207763) (lf 711654512695427100) (lf 5570207763) (lf 5570207763)) (node (lf 4362543129) (lf 1071965574978715718) (lf 4362543129) (lf 4362543129)) (node (lf 15504023721) (lf 846758102396534804) (lf 15504023721) (lf 15504023721)) (lf 3539287)) (node (node (lf 33537051025429) (lf 9150422815860589019164) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325151) (lf 6936768480020026228744) (lf 17114325151) (lf 17114325151)) (node (lf 16175177905) (lf 1062957271447273504) (lf 16175177905) (lf 16175177905)) (lf 126456924602470)) (node (node (lf 8412526037914533249156) (lf 1135009369001033786) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1827023) (lf 76974404141068) (lf 1827023) (lf 1827023)) (node (lf 16846119099) (lf 891816088902877244) (lf 16846119099) (lf 16846119099)) (lf 1116985075893731368))) (node (node (node (lf 13355901063) (lf 139647305891912) (lf 13355901063) (lf 13355901063)) (node (lf 1080969475564830864) (lf 882803943590625306) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 69825498701855) (lf 8781496933888400261134) (lf 69825498701855) (lf 69825498701855)) (lf 3375385)) (node (node (lf 99516339658901) (lf 95667176079406) (lf 99516339658901) (lf 99516339658901)) (node (lf 1126004373065261234) (lf 8707493781512778776584) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15906726115) (lf 1062934181702795290) (lf 15906726115) (lf 15906726115)) (lf 3539303)) (node (node (lf 846763051944411276) (lf 1144000075715575836) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 565315) (lf 882780302345797640) (lf 565315) (lf 565315)) (node (lf 1859763) (lf 792723702961012772) (lf 1859763) (lf 1859763)) (lf 107212584845336)) (node (node (lf 10920724719606218145800) (lf 1144040757645852744) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14430150867) (lf 7231970430594467725324) (lf 14430150867) (lf 14430150867)) (node (lf 2089087) (lf 8707863110767084290118) (lf 2089087) (lf 2089087)) (lf 107214061436974)))) (node (node (node (node (lf 1138821) (lf 1026927929504596020) (lf 1138821) (lf 1138821)) (node (lf 892989) (lf 135798813884424) (lf 892989) (lf 892989)) (node (lf 16443416725) (lf 5682263785514463297550) (lf 16443416725) (lf 16443416725)) (lf 70927023611969)) (node (node (lf 1155085) (lf 131954482479200) (lf 1155085) (lf 1155085)) (node (lf 6936804533563976614036) (lf 98417297588260) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1876069) (lf 7231817312605183361044) (lf 1876069) (lf 1876069)) (lf 3506485)) (node (node (lf 18143619768329) (lf 711652310450946072) (lf 18143619768329) (lf 18143619768329)) (node (lf 8389107765) (lf 666607520231620616) (lf 8389107765) (lf 8389107765)) (node (lf 69826572574767) (lf 882790197950447642) (lf 69826572574767) (lf 69826572574767)) (lf 3383707)) (node (node (lf 53328528793625) (lf 9371810772940340330536) (lf 53328528793625) (lf 53328528793625)) (node (lf 98531217785703672605851654) (lf 8781289767206029213708) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980549813) (lf 1071946879858491428) (lf 16980549813) (lf 16980549813)) (lf 107212853477404))) (node (node (node (lf 1409359877) (lf 1080966174479351866) (lf 1409359877) (lf 1409359877)) (node (lf 7449468943) (lf 999897532962947084) (lf 7449468943) (lf 7449468943)) (node (lf 16644751512) (lf 8707556835206096961550) (lf 16644751512) (lf 16644751512)) (lf 3326211)) (node (node (lf 97316511015053) (lf 1117024662070427760) (lf 97316511015053) (lf 97316511015053)) (node (lf 1564823) (lf 1112511166368432188) (lf 1564823) (lf 1564823)) (node (lf 134706081079493) (lf 6936768486617095995412) (lf 134706081079493) (lf 134706081079493)) (lf 3162443)) (node (node (lf 10404368998033204142098) (lf 6420223628153316507676) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362592303) (lf 999873890375434248) (lf 4362592303) (lf 4362592303)) (node (lf 1974385) (lf 891809487940616224) (lf 1974385) (lf 1974385)) (lf 107215269789760)) (node (node (lf 2751766563) (lf 864790089333997620) (lf 2751766563) (lf 2751766563)) (node (lf 1925339) (lf 8191048000041778364428) (lf 1925339) (lf 1925339)) (node (lf 2040053) (lf 8707863098672456384560) (lf 2040053) (lf 2040053)) (lf 1144001176099864606))) (node (node (node (lf 13221666949) (lf 1116998270033264704) (lf 13221666949) (lf 13221666949)) (node (lf 11216124835161333678120) (lf 98415821193230) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16980336797) (lf 8781388847497343172622) (lf 16980336797) (lf 16980336797)) (lf 3260685)) (node (node (lf 14161191059) (lf 954848892573876252) (lf 14161191059) (lf 14161191059)) (node (lf 8120639513) (lf 1071978769118249054) (lf 8120639513) (lf 8120639513)) (node (lf 16712081637) (lf 8707754996888236507156) (lf 16712081637) (lf 16712081637)) (lf 3277151)) (node (node (lf 33537319477261) (lf 7822284264148849655836) (lf 33537319477261) (lf 33537319477261)) (node (lf 70922862567457) (lf 8707655911099364409352) (lf 70922862567457) (lf 70922862567457)) (node (lf 958563) (lf 108860241657888) (lf 958563) (lf 958563)) (lf 136352529252472)) (node (node (lf 3154452519) (lf 1080969471202164800) (lf 3154452519) (lf 3154452519)) (node (lf 16040714439) (lf 7305649320498383061004) (lf 16040714439) (lf 16040714439)) (node (lf 70926889492541) (lf 8781713131959281877052) (lf 70926889492541) (lf 70926889492541)) (lf 1144006673658003496))) (node (node (node (lf 9740061028098481635332) (lf 1026937276360065108) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 417811) (lf 98418102239264) (lf 417811) (lf 417811)) (node (lf 105784551419033653416149022) (lf 8781532962685419290638) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162395)) (node (node (lf 7822122132367603810436) (lf 1116994971833925690) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548349) (lf 639585916024897544) (lf 1548349) (lf 1548349)) (node (lf 1126030764565946594) (lf 8781388854094412939290) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3211631)) (node (node (lf 52229017165839) (lf 9372062967922403770396) (lf 52229017165839) (lf 52229017165839)) (node (lf 1728707) (lf 891787501600555016) (lf 1728707) (lf 1728707)) (node (lf 8389599349) (lf 8781496945983028166692) (lf 8389599349) (lf 8389599349)) (lf 1080947482781679640)) (node (node (lf 11342749833) (lf 1144046255204073568) (lf 11342749833) (lf 11342749833)) (node (lf 1744981) (lf 8781496932788888633356) (lf 1744981) (lf 1744981)) (node (lf 115457138711704186634616894) (lf 1071965571556163654) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 1035935128356700206)))) (node (node (node (node (lf 1138823) (lf 1116999922052169780) (lf 1138823) (lf 1138823)) (node (lf 7315267621) (lf 1112470481216372748) (lf 7315267621) (lf 7315267621)) (node (lf 14430134471) (lf 6936642382528994508814) (lf 14430134471) (lf 14430134471)) (lf 70926889525345)) (node (node (lf 79174300680324) (lf 138551552344160) (lf 79174300680324) (lf 79174300680324)) (node (lf 9002857884217955877012) (lf 882803945067020336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 13134604257418382426148) (lf 792714901499150356) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3350935)) (node (node (lf 84626873552489231146975240) (lf 1143997876692123672) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 139100906021045) (lf 6936669400828223897608) (lf 139100906021045) (lf 139100906021045)) (node (lf 110621361578709332299202606) (lf 8781713113267584204826) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 85771571781660)) (node (node (lf 53330676293657) (lf 864786792409727022) (lf 53330676293657) (lf 53330676293657)) (node (lf 1035941177349128326) (lf 6493920523659648335884) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 991351) (lf 8707709976285125509168) (lf 991351) (lf 991351)) (lf 1116999920441557020))) (node (node (node (lf 4630618117) (lf 1144021520219095098) (lf 4630618117) (lf 4630618117)) (node (lf 855780697969049742) (lf 98415686975500) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6376087579) (lf 846754799298019342) (lf 6376087579) (lf 6376087579)) (lf 3514795)) (node (node (lf 11879456911) (lf 1144046259834699888) (lf 11879456911) (lf 11879456911)) (node (lf 2023575) (lf 1112518862949941308) (lf 2023575) (lf 2023575)) (node (lf 1892455) (lf 8707655917696434176020) (lf 1892455) (lf 1892455)) (lf 3342667)) (node (node (lf 8043618172539944263818) (lf 8486285986010308657180) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575599) (lf 6493992579054663139336) (lf 12953575599) (lf 12953575599)) (node (lf 70926084186161) (lf 96765613572128) (lf 70926084186161) (lf 70926084186161)) (lf 116561319952468)) (node (node (lf 6778429477) (lf 9150449850652492824628) (lf 6778429477) (lf 6778429477)) (node (lf 1695823) (lf 738667307118886924) (lf 1695823) (lf 1695823)) (node (lf 17114833147) (lf 1062946277673500720) (lf 17114833147) (lf 17114833147)) (lf 878300894658461736))) (node (node (node (lf 4764803079) (lf 1144019867797536832) (lf 4764803079) (lf 4764803079)) (node (lf 132504104607919) (lf 806241100255068180) (lf 132504104607919) (lf 132504104607919)) (node (lf 16913219740) (lf 8191147080333092323342) (lf 16913219740) (lf 16913219740)) (lf 3211535)) (node (node (lf 1220629) (lf 783713206245113886) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 5682227753418909384712) (lf 16711622837) (lf 16711622837)) (node (lf 131956832239784) (lf 8781713109969049321492) (lf 131956832239784) (lf 131956832239784)) (lf 3514795)) (node (node (lf 10537361557) (lf 85768350007324) (lf 10537361557) (lf 10537361557)) (node (lf 96718788228421268288241696) (lf 7305757404690416893960) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 111830139851395718072385586) (lf 1071986461069115424) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 139651064135806)) (node (node (lf 15503515811) (lf 9150666030031676768320) (lf 15503515811) (lf 15503515811)) (node (lf 16040714383) (lf 738667313292935180) (lf 16040714383) (lf 16040714383)) (node (lf 16980599021) (lf 8781541999571487998020) (lf 16980599021) (lf 16980599021)) (lf 864786795295408174))) (node (node (node (lf 9740205152083657170948) (lf 1144030866671910996) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1466515) (lf 108863664209952) (lf 1466515) (lf 1466515)) (node (lf 140202699579551) (lf 8781541969884674048014) (lf 140202699579551) (lf 140202699579551)) (lf 3178785)) (node (node (lf 7822230220957885309060) (lf 9664462920) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 68723839311931) (lf 8190993954647226564616) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389533805) (lf 7305703371390492999706) (lf 8389533805) (lf 8389533805)) (lf 3359091)) (node (node (lf 122606218043535) (lf 9371729702649489375262) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953868501719538221060) (lf 1062924287440945160) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8389566565) (lf 8707745998485074772004) (lf 8389566565) (lf 8389566565)) (lf 1135014318682636312)) (node (node (lf 483375) (lf 806222407751811080) (lf 483375) (lf 483375)) (node (lf 1531287650685304852) (lf 8781532961585907662860) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 1148555360443547838) (lf 1116999921649516590)))) (node (node (node (node (lf 1204363) (lf 1144021519816441908) (lf 1204363) (lf 1204363)) (node (lf 4093943821) (lf 135799081533452) (lf 4093943821) (lf 4093943821)) (node (lf 9076798001593970114710) (lf 8707529813608332689422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926621089857)) (node (node (lf 1216014782356905990) (lf 1117018061242564708) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1564857) (lf 1062947930162167856) (lf 1564857) (lf 1564857)) (node (lf 15369789605) (lf 1062930883167911956) (lf 15369789605) (lf 15369789605)) (lf 3178821)) (node (node (lf 10268893321) (lf 6862900449926877265948) (lf 10268893321) (lf 10268893321)) (node (lf 139101174472861) (lf 8707556831907562078216) (lf 139101174472861) (lf 139101174472861)) (node (lf 140203907735759) (lf 882795691481792544) (lf 140203907735759) (lf 140203907735759)) (lf 92368641548328)) (node (node (lf 10625756967207516225560) (lf 1144009971320029230) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 876635) (lf 8707529812508821061644) (lf 876635) (lf 876635)) (node (lf 2040055) (lf 8191237171017337569328) (lf 2040055) (lf 2040055)) (lf 783713205909569566))) (node (node (node (lf 9463472261) (lf 963877535526600768) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959783715618958) (lf 882803942785318926) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1827035) (lf 1071934784021987342) (lf 1827035) (lf 1827035)) (lf 3211529)) (node (node (lf 11879456905) (lf 1144050657881211000) (lf 11879456905) (lf 11879456905)) (node (lf 3825639465) (lf 107764153057348) (lf 3825639465) (lf 3825639465)) (node (lf 15504007367) (lf 7305757411287486660628) (lf 15504007367) (lf 15504007367)) (lf 3490133)) (node (node (lf 18143888236565) (lf 7084360458003596869660) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325087) (lf 8191093033839028895752) (lf 12819325087) (lf 12819325087)) (node (lf 1974511) (lf 1062952873400696864) (lf 1974511) (lf 1974511)) (lf 13087408224)) (node (node (lf 125906229436549) (lf 1144013269855109172) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449862223) (lf 891789696731185164) (lf 7449862223) (lf 7449862223)) (node (lf 17114816747) (lf 8781532987974186729532) (lf 17114816747) (lf 17114816747)) (lf 92368305651752))) (node (node (node (lf 11208302727) (lf 131950724382792) (lf 11208302727) (lf 11208302727)) (node (lf 132504104607889) (lf 1071955127537877012) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332690034775) (lf 7231970431693979353102) (lf 53332690034775) (lf 53332690034775)) (lf 3326223)) (node (node (lf 46732801155093) (lf 86871083057182) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416524441) (lf 6936606350433440595976) (lf 12416524441) (lf 12416524441)) (node (lf 1925227) (lf 792718200034033690) (lf 1925227) (lf 1925227)) (lf 3539301)) (node (node (lf 103914386137229) (lf 963856088607408156) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115624304824) (lf 7305793433487435923464) (lf 106115624304824) (lf 106115624304824)) (node (lf 2056419) (lf 7305703376888051138596) (lf 2056419) (lf 2056419)) (lf 783709907374686232)) (node (node (lf 26940786647049) (lf 1144030862041055304) (lf 26940786647049) (lf 26940786647049)) (node (lf 16107815056) (lf 8191147079233580695564) (lf 16107815056) (lf 16107815056)) (node (lf 139104664527037) (lf 999906878006476868) (lf 139104664527037) (lf 139104664527037)) (lf 954858787842981934))) (node (node (node (lf 684626317392527492) (lf 1135024766928781398) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 93091568025198314593337380) (lf 135805524607008) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1144036915530023070) (lf 999877191192526862) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3408169)) (node (node (lf 10268893331) (lf 1144031962760986710) (lf 10268893331) (lf 10268893331)) (node (lf 4094124061) (lf 6051198663690790535176) (lf 4094124061) (lf 4094124061)) (node (lf 139104396091621) (lf 792718205402873882) (lf 139104396091621) (lf 139104396091621)) (lf 3424633)) (node (node (lf 999903581552459926) (lf 8855301933377975222302) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125358554259650) (lf 639588115048153100) (lf 125358554259650) (lf 125358554259650)) (node (lf 7852564533) (lf 8707755005684329529380) (lf 7852564533) (lf 7852564533)) (lf 756690508633669660)) (node (node (lf 401445) (lf 135798813097992) (lf 401445) (lf 401445)) (node (lf 14295916693) (lf 8781541968785162420236) (lf 14295916693) (lf 14295916693)) (lf 70927023841393) (lf 837768496066019380))))) (node (node (node (node (node (lf 548883) (lf 954870335466537012) (lf 548883) (lf 548883)) (node (lf 303117) (lf 999897532694511624) (lf 303117) (lf 303117)) (node (lf 16443416773) (lf 8781713105571002810380) (lf 16443416773) (lf 16443416773)) (lf 70927023808577)) (node (node (lf 1155211) (lf 126453166162016) (lf 1155211) (lf 1155211)) (node (lf 103915996881045) (lf 891811143516471332) (lf 103915996881045) (lf 103915996881045)) (node (lf 15504023779) (lf 6051225691885624573972) (lf 15504023779) (lf 15504023779)) (lf 3309873)) (node (node (lf 14429708439) (lf 7084252369413516525592) (lf 14429708439) (lf 14429708439)) (node (lf 4362575901) (lf 8191020976244990836744) (lf 4362575901) (lf 4362575901)) (node (lf 1957999) (lf 846761400931418138) (lf 1957999) (lf 1957999)) (lf 3416479)) (node (node (lf 35736342749213) (lf 1144001175227203614) (lf 35736342749213) (lf 35736342749213)) (node (lf 1630279) (lf 7305550241306580729868) (lf 1630279) (lf 1630279)) (node (lf 16712114357) (lf 999889285820432420) (lf 16712114357) (lf 16712114357)) (lf 864776899690758172))) (node (node (node (lf 1597603) (lf 102263910301754) (lf 1597603) (lf 1597603)) (node (lf 3288719375) (lf 1112485874379390988) (lf 3288719375) (lf 3288719375)) (node (lf 16644751572) (lf 6936669404126758780942) (lf 16644751572) (lf 16644751572)) (lf 3162371)) (node (node (lf 7600770206283894702214) (lf 1135033563021803622) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1466535) (lf 96765614153776) (lf 1466535) (lf 1466535)) (node (lf 15906676901) (lf 8707601874500905631764) (lf 15906676901) (lf 15906676901)) (lf 3162439)) (node (node (lf 1269787) (lf 8855148809891132719132) (lf 1269787) (lf 1269787)) (node (lf 1135012671898681500) (lf 846751500763136008) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 8855513644349823500462) (lf 90168543707168) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 102264246198330)) (node (node (lf 11208532131) (lf 7084387492795500675124) (lf 11208532131) (lf 11208532131)) (node (lf 1695883) (lf 6493947545257412608012) (lf 1695883) (lf 1695883)) (node (lf 13872528070710259515448) (lf 8707755012281399296048) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 107212987695134))) (node (node (node (lf 11074117765) (lf 1035935129564659776) (lf 11074117765) (lf 11074117765)) (node (lf 4362477609) (lf 1062947927880466446) (lf 4362477609) (lf 4362477609)) (node (lf 16846151899) (lf 7305649321597894688782) (lf 16846151899) (lf 16846151899)) (lf 3178765)) (node (node (lf 5570256915) (lf 756690508969213980) (lf 5570256915) (lf 5570256915)) (node (lf 8120705081) (lf 108863664685126) (lf 8120705081) (lf 8120705081)) (node (lf 16712081639) (lf 8191237155624174780436) (lf 16712081639) (lf 16712081639)) (lf 3490139)) (node (node (lf 33537051025421) (lf 9297996768450533867548) (lf 33537051025421) (lf 33537051025421)) (node (lf 1581121) (lf 7231916385199915925512) (lf 1581121) (lf 1581121)) (node (lf 16175177905) (lf 1071964470836232224) (lf 16175177905) (lf 16175177905)) (lf 131951060148336)) (node (node (lf 1026919682161262724) (lf 105559559307328) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1958095) (lf 6493992581253686394892) (lf 1958095) (lf 1958095)) (node (lf 9372081034554964132026) (lf 8707863105269526151228) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 1116999921246863400))) (node (node (node (lf 7305658333200028598407) (lf 139651063988296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 434227) (lf 1112496870435356698) (lf 434227) (lf 434227)) (node (lf 69825364451415) (lf 846754803861651470) (lf 69825364451415) (lf 69825364451415)) (lf 3408153)) (node (node (lf 117110136316053) (lf 864790094165835828) (lf 117110136316053) (lf 117110136316053)) (node (lf 9224227824150620029082) (lf 8781280757807751200776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16846266603) (lf 6493992588950267789338) (lf 16846266603) (lf 16846266603)) (lf 3178861)) (node (node (lf 1302559) (lf 8855464061865049227292) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 8191246156226359771144) (lf 581699) (lf 581699)) (node (lf 1728691) (lf 7231970443788607258660) (lf 1728691) (lf 1728691)) (lf 83572212629528)) (node (node (lf 97318121808009) (lf 1144046255204073544) (lf 97318121808009) (lf 97318121808009)) (node (lf 14295916691) (lf 7305757406889440149516) (lf 14295916691) (lf 14295916691)) (node (lf 70927023825007) (lf 8781650087062056714310) (lf 70927023825007) (lf 70927023825007)) (lf 1026916381881040942)))) (node (node (node (node (lf 1204357) (lf 1080962875944468532) (lf 1204357) (lf 1204357)) (node (lf 892941) (lf 806222408020246540) (lf 892941) (lf 892941)) (node (lf 1761367) (lf 666610812324053006) (lf 1761367) (lf 1761367)) (lf 70926889590897)) (node (node (lf 147336437276676) (lf 136348770959456) (lf 147336437276676) (lf 147336437276676)) (node (lf 9002857885867424759972) (lf 135800692932644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 59930162520133) (lf 8191048004439824875540) (lf 59930162520133) (lf 59930162520133)) (lf 3522869)) (node (node (lf 18143619751945) (lf 783709904489005080) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115557187765) (lf 693629111553441800) (lf 106115557187765) (lf 106115557187765)) (node (lf 110621361578709332567834702) (lf 8707755000186771390490) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3309953)) (node (node (lf 53330676293663) (lf 92365419773992) (lf 53330676293663) (lf 53330676293663)) (node (lf 98531217821732469624815622) (lf 639588121490604044) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547861) (lf 7231970450385677025328) (lf 16443547861) (lf 16443547861)) (lf 1080949681804935196))) (node (node (node (lf 2483101701) (lf 1116994971498381370) (lf 2483101701) (lf 2483101701)) (node (lf 61026049777679) (lf 1062947927746248716) (lf 61026049777679) (lf 61026049777679)) (node (lf 16644735128) (lf 8781343811501069385742) (lf 16644735128) (lf 16644735128)) (lf 3416479)) (node (node (lf 9731956877) (lf 1135039056821846128) (lf 9731956877) (lf 9731956877)) (node (lf 2023615) (lf 1062952873400696883) (lf 2023615) (lf 2023615)) (node (lf 134706081079461) (lf 7231916391796985692180) (lf 134706081079461) (lf 134706081079461)) (lf 3195211)) (node (node (lf 10404369013426501156891) (lf 6862945485923151052828) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4228341791) (lf 1062924286098145288) (lf 4228341791) (lf 4228341791)) (node (lf 70926084202605) (lf 999895880608120864) (lf 70926084202605) (lf 70926084202605)) (lf 9664815176)) (node (node (lf 3557105701) (lf 7822284277342989189172) (lf 3557105701) (lf 3557105701)) (node (lf 1794187) (lf 8707556834106585333772) (lf 1794187) (lf 1794187)) (node (lf 2039993) (lf 8781650074967428808752) (lf 2039993) (lf 2039993)) (lf 1144021518340046878))) (node (node (node (lf 13221798021) (lf 1116999922857476160) (lf 13221798021) (lf 13221798021)) (node (lf 106114751783081) (lf 1112473780288176148) (lf 106114751783081) (lf 106114751783081)) (node (lf 16980287645) (lf 6936768483318561112078) (lf 16980287645) (lf 16980287645)) (lf 3293453)) (node (node (lf 10403111059) (lf 85771571429404) (lf 10403111059) (lf 10403111059)) (node (lf 12953526453) (lf 135804585246814) (lf 12953526453) (lf 12953526453)) (node (lf 16175112361) (lf 8707863083279293595668) (lf 16175112361) (lf 16175112361)) (lf 3293535)) (node (node (lf 33537050976269) (lf 864776896805077020) (lf 33537050976269) (lf 33537050976269)) (node (lf 70922862469153) (lf 8781442887394336833544) (lf 70922862469153) (lf 70922862469153)) (node (lf 958547) (lf 1062971565098647584) (lf 958547) (lf 958547)) (lf 138548129915004)) (node (node (lf 6912548903) (lf 1116998268757999680) (lf 6912548903) (lf 6912548903)) (node (lf 13893165199) (lf 8191093036038052151308) (lf 13893165199) (lf 13893165199)) (node (lf 14020102025499227553852) (lf 1062952874743267388) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 1144021519011135528))) (node (node (node (lf 9740205143286557491204) (lf 1080980471888609364) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1482931) (lf 96765009592352) (lf 1482931) (lf 1482931)) (node (lf 105785658228184424664121374) (lf 882783600880680974) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3195163)) (node (node (lf 7822230220957885309074) (lf 1135009370343440442) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35738222026805) (lf 6051171642093026263048) (lf 35738222026805) (lf 35738222026805)) (node (lf 1941613) (lf 738675009874329626) (lf 1941613) (lf 1941613)) (lf 3285391)) (node (node (lf 52228882915343) (lf 783713203023888414) (lf 52228882915343) (lf 52228882915343)) (node (lf 1859779) (lf 8707863076682223829000) (lf 1859779) (lf 1859779)) (node (lf 8121131109) (lf 846766898489557028) (lf 8121131109) (lf 8121131109)) (lf 1080971123154092056)) (node (node (lf 11879653513) (lf 1144050653250650208) (lf 11879653513) (lf 11879653513)) (node (lf 46734814781461) (lf 846753704350023692) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203773386943) (lf 8781713150650979549278) (lf 140203773386943) (lf 140203773386943)) (lf 1080959577409585198)))) (node (node (node (node (lf 1204359) (lf 1135006071473012788) (lf 1204359) (lf 1204359)) (node (lf 4094042125) (lf 806229005090111500) (lf 4094042125) (lf 4094042125)) (node (lf 14967038151) (lf 7231790287708884205582) (lf 14967038151) (lf 14967038151)) (lf 70926889525313)) (node (node (lf 85771571798154) (lf 139647305891936) (lf 85771571798154) (lf 85771571798154)) (node (lf 319511) (lf 891811144321777712) (lf 319511) (lf 319511)) (node (lf 13134604253569890156580) (lf 846758097832902676) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3375425)) (node (node (lf 10330428900450345598996) (lf 1143997876692320280) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 139100906021021) (lf 7231817306008113594376) (lf 139100906021021) (lf 139100906021021)) (node (lf 132507192090855) (lf 1062934183045595162) (lf 132507192090855) (lf 132507192090855)) (lf 107212853870620)) (node (node (lf 10625612834976808796184) (lf 95663954657326) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1035945575395639430) (lf 6936642381429482881036) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1040503) (lf 8781496952580097933360) (lf 1040503) (lf 1040503)) (lf 1144000076588236828))) (node (node (node (lf 2483200005) (lf 107215269199936) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176731410598) (lf 135799082319884) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6107586587) (lf 882783596853854222) (lf 6107586587) (lf 6107586587)) (lf 3547567)) (node (node (lf 97316510998665) (lf 1135043454868357240) (lf 97316510998665) (lf 97316510998665)) (node (lf 9076653869361316282518) (lf 103366106546236) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 61029808365639) (lf 8781442893991406600212) (lf 61029808365639) (lf 61029808365639)) (lf 3375445)) (node (node (lf 8043618171440365453450) (lf 9150368772665060474908) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575583) (lf 6936714436824497684488) (lf 12953575583) (lf 12953575583)) (node (lf 16175194349) (lf 882808885621522464) (lf 16175194349) (lf 16175194349)) (lf 117657408987222)) (node (node (lf 99517145063587) (lf 9371810779537410097204) (lf 99517145063587) (lf 99517145063587)) (node (lf 6375989319) (lf 792710503452639244) (lf 6375989319) (lf 6375989319)) (node (lf 16980599019) (lf 1071953476928258096) (lf 16980599019) (lf 16980599019)) (lf 864783496760524840))) (node (node (node (lf 4764852231) (lf 1144021520621748288) (lf 4764852231) (lf 4764852231)) (node (lf 132503030849681) (lf 882803943187972116) (lf 132503030849681) (lf 132503030849681)) (node (lf 138553096568988) (lf 8707655914397899292686) (lf 138553096568988) (lf 138553096568988)) (lf 3244303)) (node (node (lf 15944596496403) (lf 864777999537930270) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953526441) (lf 630578716770140168) (lf 12953526441) (lf 12953526441)) (node (lf 136354878750888) (lf 1062930884510711828) (lf 136354878750888) (lf 136354878750888)) (lf 3375461)) (node (node (lf 103914386186381) (lf 1144000075715379228) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691421873) (lf 8191201120230085984264) (lf 106115691421873) (lf 106115691421873)) (node (lf 2056437) (lf 129750962896928) (lf 2056437) (lf 2056437)) (lf 711652313336627224)) (node (node (lf 15503581351) (lf 9372026958916594040896) (lf 15503581351) (lf 15503581351)) (node (lf 16174932113) (lf 6936768482219049484300) (lf 16174932113) (lf 16174932113)) (node (lf 139105067180221) (lf 891820486949388356) (lf 139105067180221) (lf 139105067180221)) (lf 878307492130979886))) (node (node (node (lf 84122371432583) (lf 117657073090646) (lf 84122371432583) (lf 84122371432583)) (node (lf 1482805) (lf 129749620252704) (lf 1482805) (lf 1482805)) (node (lf 1144036915530088654) (lf 891790800135438350) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3211553)) (node (node (lf 2080579607) (lf 131951059927112) (lf 2080579607) (lf 2080579607)) (node (lf 4094124085) (lf 8707502788712033533960) (lf 4094124085) (lf 4094124085)) (node (lf 8389501029) (lf 8191147086930162090010) (lf 8389501029) (lf 8389501029)) (lf 3506547)) (node (node (lf 122608365592719) (lf 7084360459103108497438) (lf 122608365592719) (lf 122608365592719)) (node (lf 11953940559313576148996) (lf 1071931486695702536) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8389566549) (lf 8781532974780047196196) (lf 8389566549) (lf 8389566549)) (lf 1143997877564981272)) (node (node (lf 483363) (lf 806225706286743560) (lf 483363) (lf 483363)) (node (lf 1531287650685190164) (lf 882782501369053196) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 1148553160883421374) (lf 1135002772938129454)))) (node (node (node (node (lf 1335435) (lf 864793392365174842) (lf 1335435) (lf 1335435)) (node (lf 7315365925) (lf 806234502648332300) (lf 7315365925) (lf 7315365925)) (node (lf 16711868629) (lf 8781316789903305113614) (lf 16711868629) (lf 16711868629)) (lf 70926620958785)) (node (node (lf 1216014783430647814) (lf 1117018065000661092) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1515687) (lf 1112518862144634928) (lf 1515687) (lf 1515687)) (node (lf 130307497681093) (lf 6493992585651732906004) (lf 130307497681093) (lf 130307497681093)) (lf 3195205)) (node (node (lf 101715094446217) (lf 7084261378811794538524) (lf 101715094446217) (lf 101715094446217)) (node (lf 139100905971869) (lf 8781343808202534502408) (lf 139100905971869) (lf 139100905971869)) (node (lf 140203907735727) (lf 891802890870751264) (lf 140203907735727) (lf 140203907735727)) (lf 107213659177000)) (node (node (lf 10625756967207516209176) (lf 963865984212058158) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1486246157188972610) (lf 8781316788803793485836) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 2089207) (lf 8707746005082144538672) (lf 2089207) (lf 2089207)) (lf 783713201077731358))) (node (node (node (lf 10000343173) (lf 105562445185088) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664227982) (lf 1112496869630050318) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794259) (lf 78073915768846) (lf 1794259) (lf 1794259)) (lf 3227913)) (node (node (lf 792713258540826760) (lf 1144052853146370172) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3825639449) (lf 135802840416324) (lf 3825639449) (lf 3825639449)) (node (lf 16040911047) (lf 8191201126827155750932) (lf 16040911047) (lf 16040911047)) (lf 3359063)) (node (node (lf 18143888236557) (lf 8855247889082935050268) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325179) (lf 8707601867903835865096) (lf 17114325179) (lf 17114325179)) (node (lf 16175194289) (lf 1071960072789655584) (lf 16175194289) (lf 16175194289)) (lf 125353990381668)) (node (node (lf 810740302977712260) (lf 9372026952319524274228) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 6375989263) (lf 999876089398689804) (lf 6375989263) (lf 6375989263)) (node (lf 17114816731) (lf 882808889648119868) (lf 17114816731) (lf 17114816731)) (lf 107213658783784))) (node (node (node (lf 13355786375) (lf 131954482479176) (lf 13355786375) (lf 13355786375)) (node (lf 1080969475564880040) (lf 1112519959777230868) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 69825498701915) (lf 7305757407988951777294) (lf 69825498701915) (lf 69825498701915)) (lf 3178773)) (node (node (lf 46732801187861) (lf 1116979578671136798) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 7231754255613330292744) (lf 1531963) (lf 1531963)) (node (lf 7449976939) (lf 846761396367786010) (lf 7449976939) (lf 7449976939)) (lf 3359079)) (node (node (lf 10537312397) (lf 9371909845535072895004) (lf 10537312397) (lf 10537312397)) (node (lf 106115624304816) (lf 8191237149027105013768) (lf 106115624304816) (lf 106115624304816)) (node (lf 2056403) (lf 8191147092427720228900) (lf 2056403) (lf 2056403)) (lf 878297595049787416)) (node (node (lf 89462576903014139050622984) (lf 1144031961552699464) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 16107815056) (lf 8707655913298387664908) (lf 16107815056) (lf 16107815056)) (node (lf 16980549821) (lf 8781713136357328388164) (lf 16980549821) (lf 16980549821)) (lf 954870335063883822))) (node (node (node (lf 756683911430455428) (lf 1144031962425442390) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 93091568025198314593337364) (lf 130853897093152) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1144036915261587614) (lf 8781713106670514438158) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3424553)) (node (node (lf 10671562903) (lf 138548129792096) (lf 10671562903) (lf 10671562903)) (node (lf 8389107771) (lf 6493920521460625080328) (lf 8389107771) (lf 8389107771)) (node (lf 131957302051044) (lf 7231970438291049119770) (lf 131957302051044) (lf 131957302051044)) (lf 3449251)) (node (node (lf 999903581552459918) (lf 9371810767442782191646) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 116561454579844) (lf 6051171644292049518604) (lf 116561454579844) (lf 116561454579844)) (node (lf 7852433461) (lf 8781541981979301953572) (lf 7852433461) (lf 7852433461)) (lf 783712106397941788)) (node (node (lf 499761) (lf 1112479277041090568) (lf 499761) (lf 499761)) (node (lf 14295916693) (lf 891789700623810572) (lf 14295916693) (lf 14295916693)) (lf 70927023841377) (lf 878304193998700596))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 98965375418420) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 892965) (lf 1062947927477813256) (lf 892965) (lf 892965)) (node (lf 16443416725) (lf 1062926486464200716) (lf 16443416725) (lf 16443416725)) (lf 70927023743073)) (node (node (lf 1171595) (lf 126456924258400) (lf 1171595) (lf 1171595)) (node (lf 134702859460773) (lf 1062947929356861476) (lf 134702859460773) (lf 134702859460773)) (node (lf 15772475619) (lf 6493947549655459119124) (lf 15772475619) (lf 15772475619)) (lf 3391797)) (node (node (lf 7895918115861830975622) (lf 702645111196188696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389140541) (lf 8707529810309797806088) (lf 8389140541) (lf 8389140541)) (node (lf 69826572574823) (lf 8191237158922709663770) (lf 69826572574823) (lf 69826572574823)) (lf 3539325)) (node (node (lf 53328528793629) (lf 864783493874843688) (lf 53328528793629) (lf 53328528793629)) (node (lf 56630687899719) (lf 8190993956846249820172) (lf 56630687899719) (lf 56630687899719)) (node (lf 16980549861) (lf 8781713118765142343716) (lf 16980549861) (lf 16980549861)) (lf 878307490923020316))) (node (node (node (lf 7158066364012550996100) (lf 107214866743354) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449485359) (lf 882803942651101196) (lf 7449485359) (lf 7449485359)) (node (lf 14363033752) (lf 7231817309306648477710) (lf 14363033752) (lf 14363033752)) (lf 3195139)) (node (node (lf 7600842263877932630150) (lf 1144040758518464614) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466519) (lf 135801498239024) (lf 1466519) (lf 1466519)) (node (lf 16443547845) (lf 8781388850795878055956) (lf 16443547845) (lf 16443547845)) (lf 3211591)) (node (node (lf 32437673631771) (lf 9297870667660967264284) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 882780298318970888) (lf 1564735) (lf 1564735)) (node (lf 9372026984762365821102) (lf 846773490995822624) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 107214867136570)) (node (node (lf 15235063971) (lf 837768493180338228) (lf 15235063971) (lf 15235063971)) (node (lf 1794243) (lf 7231817308207136849932) (lf 1794243) (lf 1794243)) (node (lf 13872528070710259515448) (lf 8781541988576371720240) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1116979578335592478))) (node (node (node (lf 13221601413) (lf 1080969473014235200) (lf 13221601413) (lf 13221601413)) (node (lf 7583703081) (lf 1071955127135223822) (lf 7583703081) (lf 7583703081)) (node (lf 14967070875) (lf 8191093037137563779086) (lf 14967070875) (lf 14967070875)) (lf 3195149)) (node (node (lf 10134659219) (lf 783712106733486108) (lf 10134659219) (lf 10134659219)) (node (lf 3825541145) (lf 135802974634054) (lf 3825541145) (lf 3825541145)) (node (lf 16175128745) (lf 8707745989688981749780) (lf 16175128745) (lf 16175128745)) (lf 3162463)) (node (node (lf 18143888187405) (lf 9371783744745506291740) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738221944865) (lf 7305703361494888349704) (lf 35738221944865) (lf 35738221944865)) (node (lf 1974449) (lf 107760730013728) (lf 1974449) (lf 1974449)) (lf 131954482741360)) (node (node (lf 1026919682362613892) (lf 954868680561950784) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1695887) (lf 6936714439023520940044) (lf 1695887) (lf 1695887)) (node (lf 2072701) (lf 8781650081564498575420) (lf 2072701) (lf 2072701)) (lf 1134999474403246120))) (node (node (node (lf 1122313) (lf 116557561462868) (lf 1122313) (lf 1122313)) (node (lf 483379) (lf 1112511164086730778) (lf 483379) (lf 483379)) (node (lf 69825364451359) (lf 8191237152325639897102) (lf 69825364451359) (lf 69825364451359)) (lf 3473689)) (node (node (lf 117110136348821) (lf 98965710962740) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126003273486450842) (lf 630578723212591112) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16040943843) (lf 6936714446720102334490) (lf 16040943843) (lf 16040943843)) (lf 3195245)) (node (node (lf 18144022454287) (lf 9150611967044938924060) (lf 18144022454287) (lf 18144022454287)) (node (lf 1614019) (lf 8707754990291166740488) (lf 1614019) (lf 1614019)) (node (lf 9224480056518695862450) (lf 8191201135623248773156) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 107212585041944)) (node (node (lf 11879653541) (lf 1144052852273938504) (lf 11879653541) (lf 11879653541)) (node (lf 14430134419) (lf 8191201122429109239820) (lf 14430134419) (lf 14430134419)) (node (lf 70927023726687) (lf 999907977518104646) (lf 70927023726687) (lf 70927023726687)) (lf 1026927929101942830)))) (node (node (node (node (lf 1335429) (lf 1080971125033140276) (lf 1335429) (lf 1335429)) (node (lf 4094042149) (lf 1112467182681440268) (lf 4094042149) (lf 4094042149)) (node (lf 12618104422856248672278) (lf 6051198666989325418510) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 70926889590881)) (node (node (lf 86321394720901) (lf 136352529055840) (lf 86321394720901) (lf 86321394720901)) (node (lf 9002857885867424759956) (lf 846775148047990832) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64328745918533) (lf 8707556838504631844884) (lf 64328745918533) (lf 64328745918533)) (lf 3359031)) (node (node (lf 31337759285257) (lf 9150368770466037219352) (lf 31337759285257) (lf 31337759285257)) (node (lf 139101174472891) (lf 6051225685288554807304) (lf 139101174472891) (lf 139101174472891)) (node (lf 110620845065368920025317422) (lf 8707863086577828479002) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 83572548526104)) (node (node (lf 35736342732825) (lf 1144006672785145896) (lf 35736342732825) (lf 35736342732825)) (node (lf 1035945575865442498) (lf 666609712812425228) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16443547829) (lf 7305757426680649449520) (lf 16443547829) (lf 16443547829)) (lf 1080971123422527516))) (node (node (node (lf 4630585349) (lf 1135014320964337722) (lf 4630585349) (lf 4630585349)) (node (lf 131403384938639) (lf 1112518859728715788) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794139) (lf 738668406630514702) (lf 1794139) (lf 1794139)) (lf 3449251)) (node (node (lf 97316511015049) (lf 1135039060579942512) (lf 97316511015049) (lf 97316511015049)) (node (lf 1368215) (lf 1062952878165819452) (lf 1368215) (lf 1368215)) (node (lf 130307497435301) (lf 7305703368091958116372) (lf 130307497435301) (lf 130307497435301)) (lf 3244363)) (node (node (lf 6862900449933387776138) (lf 756690505747988508) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228243487) (lf 1071931485487104008) (lf 4228243487) (lf 4228243487)) (node (lf 62129856946225) (lf 1062946276330831904) (lf 62129856946225) (lf 62129856946225)) (lf 13087408200)) (node (node (lf 6778331173) (lf 864790090944610356) (lf 6778331173) (lf 6778331173)) (node (lf 1925259) (lf 8781343810401557757964) (lf 1925259) (lf 1925259)) (node (lf 8523849851) (lf 999895882890199088) (lf 8523849851) (lf 8523849851)) (lf 783718703467708456))) (node (node (node (lf 1105927) (lf 1135012668542779456) (lf 1105927) (lf 1105927)) (node (lf 132503030849705) (lf 135799618404372) (lf 132503030849705) (lf 132503030849705)) (node (lf 16913219796) (lf 7231916388498450808846) (lf 16913219796) (lf 16913219796)) (lf 3326221)) (node (node (lf 14161240211) (lf 1116978479159509020) (lf 14161240211) (lf 14161240211)) (node (lf 12416622761) (lf 5239505895649074839560) (lf 12416622761) (lf 12416622761)) (node (lf 16711983273) (lf 8781650059574266019860) (lf 16711983273) (lf 16711983273)) (lf 3318163)) (node (node (lf 86322065875085) (lf 8412580074508629049372) (lf 86322065875085) (lf 86322065875085)) (node (lf 96716463925156082222497824) (lf 792708309798223880) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1007715) (lf 1071978764487606304) (lf 1007715) (lf 1007715)) (lf 138551552508028)) (node (node (lf 6912598055) (lf 1135012667535917120) (lf 6912598055) (lf 6912598055)) (node (lf 16040845519) (lf 8707601870102859120652) (lf 16040845519) (lf 16040845519)) (node (lf 14020088513050675347516) (lf 1071960073998024764) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 810743599766863918))) (node (node (node (lf 9740205152082650513412) (lf 1117009268907638868) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1532083) (lf 135801497583648) (lf 1532083) (lf 1532083)) (node (lf 105785658228184424395685918) (lf 8191246159524894654478) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3277083)) (node (node (lf 7822230218758660702340) (lf 105562780532800) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362575931) (lf 6493893499862860808200) (lf 4362575931) (lf 4362575931)) (node (lf 68727060930661) (lf 6936768489915630878746) (lf 68727060930661) (lf 68727060930661)) (lf 3309935)) (node (node (lf 105014032031887) (lf 8486285987109820284958) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 8781650052977196253192) (lf 1613893) (lf 1613893)) (node (lf 8121131093) (lf 7305793448880598712356) (lf 8121131093) (lf 8121131093)) (lf 1116976279800709144)) (node (node (lf 6789194545579406164104) (lf 9372063014101892137072) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1531287650685304900) (lf 8191237151226128269324) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1148555360443678942) (lf 1062971566440939614) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 1080971124630487086)))) (node (node (node (node (lf 1335431) (lf 1135014320561684532) (lf 1335431) (lf 1335431)) (node (lf 7315365937) (lf 1112473779751305228) (lf 7315365937) (lf 7315365937)) (node (lf 14967038103) (lf 7305577264003856629774) (lf 14967038103) (lf 14967038103)) (lf 70926889394241)) (node (node (lf 85771370446980) (lf 139651063988320) (lf 85771370446980) (lf 85771370446980)) (node (lf 93696104730989123072213014) (lf 1112497971423395888) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15906676963) (lf 882786895388737556) (lf 15906676963) (lf 15906676963)) (lf 3440961)) (node (node (lf 10330428900450345598984) (lf 6420178592157042720796) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106115557138589) (lf 7305604282303086018568) (lf 106115557138589) (lf 106115557138589)) (node (lf 140203907735787) (lf 792723697592205344) (lf 140203907735787) (lf 140203907735787)) (lf 86871083409438)) (node (node (lf 10625756950164884652056) (lf 1035923578652524590) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 40136939708425) (lf 7231790286609372577804) (lf 40136939708425) (lf 40136939708425)) (node (lf 974951) (lf 846773495559323696) (lf 974951) (lf 974951)) (lf 1144021518205829148))) (node (node (node (lf 4630683653) (lf 954868683447631936) (lf 4630683653) (lf 4630683653)) (node (lf 1071953480082833550) (lf 806241099852414990) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8255135771) (lf 891790796242812942) (lf 8255135771) (lf 8255135771)) (lf 3383707)) (node (node (lf 9731940489) (lf 1135043458626453624) (lf 9731940489) (lf 9731940489)) (node (lf 1515577) (lf 135802303545404) (lf 1515577) (lf 1515577)) (node (lf 13208400242012121219110) (lf 792714906867990548) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391829)) (node (node (lf 8043618172539877081226) (lf 9297942725255005323292) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114341567) (lf 7231862342004387381256) (lf 17114341567) (lf 17114341567)) (node (lf 16175194349) (lf 891816085010481184) (lf 16175194349) (lf 16175194349)) (lf 117660831580246)) (node (node (lf 125906229436579) (lf 1144013269854912564) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449731143) (lf 846753699786391564) (lf 7449731143) (lf 7449731143)) (node (lf 16980599003) (lf 8191237177614407335996) (lf 16980599003) (lf 16980599003)) (lf 878307491728326696))) (node (node (node (lf 9597689991) (lf 9328918600) (lf 9597689991) (lf 9597689991)) (node (lf 106114751733905) (lf 1062930883168067604) (lf 106114751733905) (lf 106114751733905)) (node (lf 16913170588) (lf 8781442890692871716878) (lf 16913170588) (lf 16913170588)) (lf 3260687)) (node (node (lf 46730922074131) (lf 86871082860574) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953526425) (lf 6051162634893771505672) (lf 12953526425) (lf 12953526425)) (node (lf 136355549855912) (lf 1071938083765469204) (lf 136355549855912) (lf 136355549855912)) (lf 3391845)) (node (node (lf 10537361549) (lf 954848889352650780) (lf 10537361549) (lf 10537361549)) (node (lf 869299194305118384) (lf 8707709954294892953608) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2007267) (lf 6936768495413189017636) (lf 2007267) (lf 2007267)) (lf 756688309610414104)) (node (node (lf 15503515783) (lf 9298276011418640646208) (lf 15503515783) (lf 15503515783)) (node (lf 1966286) (lf 7231916387398939181068) (lf 1966286) (lf 1966286)) (node (lf 16980598973) (lf 8707863109667572662340) (lf 16980598973) (lf 16980598973)) (lf 95666840338478))) (node (node (node (lf 92919001325703) (lf 117660831187030) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538661720085) (lf 129754385448992) (lf 33538661720085) (lf 33538661720085)) (node (lf 1004422578034032798) (lf 8707863079980758712334) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3277089)) (node (node (lf 5838675991) (lf 139647641436232) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504349) (lf 8781289765007005958152) (lf 33539064504349) (lf 33539064504349)) (node (lf 13429788193594314408036) (lf 8707655920994969059354) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3252619)) (node (node (lf 855771350710796430) (lf 864777994706092062) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681115941660810297348) (lf 5460875833932270125068) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389566517) (lf 882795695508586532) (lf 8389566517) (lf 8389566517)) (lf 711654512359882780)) (node (node (lf 3959808035) (lf 1112470480947937288) (lf 3959808035) (lf 3959808035)) (node (lf 1745107) (lf 8191246158425383026700) (lf 1745107) (lf 1745107)) (lf 9408965512754617893054) (lf 1135014320159031342)))) (node (node (node (node (lf 1597579) (lf 878307492936286266) (lf 1597579) (lf 1597579)) (node (lf 7315169293) (lf 792710503654096908) (lf 7315169293) (lf 7315169293)) (node (lf 14430150809) (lf 693632410088325134) (lf 14430150809) (lf 14430150809)) (lf 70926084087873)) (node (node (lf 1216014783430770703) (lf 1135032463510175844) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1515671) (lf 1071955129416925232) (lf 1515671) (lf 1515671)) (node (lf 130307497681061) (lf 6936714443421567451156) (lf 130307497681061) (lf 130307497681061)) (lf 3227973)) (node (node (lf 10268876937) (lf 711654507863588892) (lf 10268876937) (lf 10268876937)) (node (lf 1135012671898730676) (lf 693629117995892744) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 140203773485231) (lf 999889283538255904) (lf 140203773485231) (lf 140203773485231)) (lf 95667176431662)) (node (node (lf 303139) (lf 1080959575597514798) (lf 303139) (lf 303139)) (node (lf 1695939) (lf 666609719254876172) (lf 1695939) (lf 1695939)) (node (lf 2023655) (lf 8781532981377116962864) (lf 2023655) (lf 2023655)) (lf 864777999202385950))) (node (node (node (lf 11074084997) (lf 107215269396544) (lf 11074084997) (lf 11074084997)) (node (lf 1450033) (lf 891811142040076302) (lf 1450033) (lf 1450033)) (node (lf 2056411) (lf 6493992582353198022670) (lf 2056411) (lf 2056411)) (lf 3260681)) (node (node (lf 1204243) (lf 1144052856904466556) (lf 1204243) (lf 1204243)) (node (lf 8120639541) (lf 999907980940656710) (lf 8120639541) (lf 8120639541)) (node (lf 9076870067985174806694) (lf 8707709960891962720276) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408215)) (node (node (lf 33537319477275) (lf 9150395794262824747036) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819226783) (lf 8781388844198808289288) (lf 12819226783) (lf 12819226783)) (node (lf 16175194289) (lf 103362683437088) (lf 16175194289) (lf 16175194289)) (lf 125357412974692)) (node (node (lf 1026919682362613922) (lf 864793389479493690) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 7449731087) (lf 1062926485121400844) (lf 7449731087) (lf 7449731087)) (node (lf 17114816699) (lf 8191246184813662093372) (lf 17114816699) (lf 17114816699)) (lf 1026927928699289640))) (node (node (node (lf 10134610055) (lf 136352529055816) (lf 10134610055) (lf 10134610055)) (node (lf 1080961229026295952) (lf 135800021057562) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 69825498701911) (lf 8191201123528620867598) (lf 69825498701911) (lf 69825498701911)) (lf 3195157)) (node (node (lf 83417800140907063963435012) (lf 1134993977180651550) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094124059) (lf 7305541231908302716936) (lf 4094124059) (lf 4094124059)) (node (lf 909419) (lf 882790193923620890) (lf 909419) (lf 909419)) (lf 3408231)) (node (node (lf 12684861589) (lf 1026906483659112476) (lf 12684861589) (lf 12684861589)) (node (lf 106115624272048) (lf 8707745983091911983112) (lf 106115624272048) (lf 106115624272048)) (node (lf 2056371) (lf 8707655926492527198244) (lf 2056371) (lf 2056371)) (lf 864774700667502616)) (node (node (lf 10920724719606218145828) (lf 139646433230920) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1966224) (lf 8781442889593360089100) (lf 1966224) (lf 1966224)) (node (lf 16980484285) (lf 1062957272789778500) (lf 16980484285) (lf 16980484285)) (lf 963865987097739310))) (node (node (node (lf 756688309476966532) (lf 1144031966183538774) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 93091568007182266614972436) (lf 806241101328810020) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 70925010329633) (lf 1062927585975828494) (lf 70925010329633) (lf 70925010329633)) (lf 3457321)) (node (node (lf 10268893319) (lf 139647641436256) (lf 10268893319) (lf 10268893319)) (node (lf 4362575925) (lf 6936642379230459625480) (lf 4362575925) (lf 4362575925)) (node (lf 138554573168874) (lf 8191201130125690634266) (lf 138554573168874) (lf 138554573168874)) (lf 3473785)) (node (node (lf 999903581552427150) (lf 86867861635102) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 125357547602052) (lf 6493893502061884063756) (lf 125357547602052) (lf 125357547602052)) (node (lf 16980582645) (lf 891802894763343908) (lf 16980582645) (lf 16980582645)) (lf 878300893853155356)) (node (node (lf 401421) (lf 806241099449761800) (lf 401421) (lf 401421)) (node (lf 1745093) (lf 8707863078881247084556) (lf 1745093) (lf 1745093)) (lf 70927023841345) (lf 864790093830291508))))))
set_option maxRecDepth 524288 in
private def p23614 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d1241bcc89003a002c3dd8765107a225430d85b3030222242f087a309f606240e08881035e1d123fdc2390b460d3c21483ad089e11440448085003a002c0b18e5705d60c6c0de8c890ff618743ff88370f6a1d7c42981ad01b606046488e7183161e7a736c58b0a790a4e13682929bf70bd4735434f84720fdc2018401069d3226301860510791fee3fd87ba9907147411b42e1811209bc17047cf8b6617823d8c089010a327c6738141178d1dee33f86f10dfd14f613682cd051d0d3e1a7853c8c5f04f4644453d81120eb4042816308a62624043801d001614f41368293051e070414d829f059a05dc31786190c06187442988470b6619f627d85e08c5f02243b28789104a20f43d18305031e049c66e453d81120eb4042816308a6262400e800b037a14f43dd88070eca1e240d687571bf514f600e800b037a02244c4808502c61864301861d0a7a1dec33e87ff0ebe1e140c880d90c5d1dee2d988190eae39aa33ec35d0112262404281630bc219f40d687450eae327c673813b0a8a1e323abc30905ea1e023a2c0851a3208245d9467d901a206429c859d066e17c2317c089010a2e3c6418145192914f6044808502c61d5c3bd87b103220c2406c8c94869f021400e800b0f8e11342eb85df069e1d5c3dd877b0c3a06443da83190f6206f406c8c91040a2e3a1a7c2c905d61f3c1368319062639b43b28825107a1e2430d8605031e0ca41228889112a0d3c2ce86970ace18bc33e8e7105221d1414d853d0be139c6164801d001606a40e08485110a07340ef4e6d84da007400586190c061874429881d108e16742b38e6d1cdf0a4424d81c09cdb167414d85f10a3a20560f987d28f9f0bac3fd861d1cd61ffc18787ce8ff739ac40347cf8c32180c73587fb101a20642ce83370be214740f987ce8f8f0bac1d684531cca1f1c18b88148f8f1eec30787c6902b39ac403860f102939ae164859304ca15c40d68e698b5209ec733ce530df1399673288910c2220f2732c60f0c3a213a731c34302ed398600d800b1cbf100c0784e5d866a05da0bcc179055605f2721c59d1c8518ce1f086330d760fca72dc6470e0619d20c0c3430301396619b835e9caf0eb4044808502c60c7422742e186620b820c0c089010e04140c04e55859a1644136831908060a3a360c6c10dc31bc437046f38c6e1bcc2a94e538e0a1a1a728c5bf0be51a3e31b868f052d393e38586dc9c9b0a5c70986629c870cdc2d98e430be5392e30f860710a539263f081f31049391e3fc81f3106139161d684508ccf19fc378866690eb07cc3f0485790ea22141c388569c870eb41d28089010e007c00e8013001611dc07d81769c83163c1484dfb81b2327a6b7c42108ed22b6425861f111908e611c852b0e69216e45687f08fd306f42584239874a08e43f2c54707ad19a63198668830311cc0c047df84de37ea3edc3ff06f91f5e137859d0b7e159a3b8c2a30acd0c460d78840851b09b4146429184da0a4211cc2390e6a1dc418847c3883e11423b8c3a507b20214043806701791cc63b287710c2e1d7a188c53b0a82216c18884cb0016007c1bf8013074a0e4c00e81c10f861f5c3d787e90fca06bc398807f0842108c3ef87db070e0dc46b747c3801600740e0874503f61f0a71fc31708a51f0e0438225044e312a3a2c0850e890c462a080850f861fc412083110e8b1d146fcc205040e2f72188c7f10112007400581bd04da0c440f9882d05c226246fc8331116a22e42ff884a86231fc471f8791062222b271fc26d0fe204e471f8e4110960c344564e41916a02241a285ff064222e46fdc5bf1bf538fe3f88313115b07cc416485b8a82131426087f111361f0c00e800b038206bc1208745810a1d066af820d178908e611c853b0e6b0e941eb472d8dba1c2c33c42558c16211a11cc087046e1cb411c859f03aa08f4199874104aa13143a4472d810e08dc42d82550e5908e6043823704721cd4454859b0e8a09443a0c8470e82222235ec70b0d791d0630b860b115a22c41a0873d8b6617c239ac25509961d2211cc23f09a6135412a82530e82002c00e81c1002601f411c871a8e63021456b820d167908e60e685970016007c1bf873d0e520b040d781df0cf208e424086370e6a1b741c384b88473107421087310e1e0dc40348b36846f08dc154823893171104098428b84da0a2a4c4c26f0b720b9a1b0c26f05c10d761b0829b06b9261e4c589870c06262271ec9d113d6186c4f64e3b866e17ca71cc0850086024271bc4150721024e042804501251a7e37b869e9c6b010c0ae80909c67011c1bf439386d20e4a718c085008e024a717c8b9111a182c42540fb81fa03ec23b83ad004d029e04380a69c5b02140494e2b859a0d6a714c36309220dd2713c363092200e41ba4e258a8a0f72711c3c5078e08f2341c7030d053886114809c9c0338043414e1f878e0f6a70ec3c50a760f6a70dc54109f9386601c81db072e014c0374e1783da01f270ac2d706bd1a9638086a49c271c2c3474e1183ca01f2707c055013938360f5807c9c170f141ed4e098c8a381e38086509c0b1c043354e038cda380638186529bff0e8c1ec4dfd87c2103a6fdc33d05d137e619e85bf05c90f4e1e980a88a43167429081d5097d37de20d8101085937d624084929be70ae413281b305fe09ea25bc481096d) (q (ReplayFast.packedGroup 6 0x1d541a98e73010e0d3c3ab874d060e13443a443078c220c1a3aac3530e1f022400f801d0016004c1d280870eaa05e4239834302ee03ec39c81930e1d1d5638b818d0e710d4e26883528df7036c13e435386a622d437d861711191bee37d8087069e1fc437ec087187a089469946fb810a021c05e8079111a064c3b74353810e0d3c1a28e73010a02f403c8e65085606041a985a70eca1a5e0c687548b4f06240c987a286a71d5c0438c3d1a660c1c11287f4860f0b142c9856b0b4e1bec37e8697060e0d4a3abc32906561f423a2c77d03e61e0236ec2ab02451a3664b8b97027a322a343c4970acd19fe733827c8037006c39a462d84ca15c43164637882a11da318c3f70acd122619a835e8037006c2ee84888c5b164c15f8e688913007c1d7801d05c21334263848909a218c415082d50c5a152a318c2e109a218c4156859d0a9609641af463185c2134400d86370a960c6c12c84cd003e131c1d7801d09120d7c151867f075a18c233fc5d70acd18de00f83af003a0b8426684c7091218b629d85b30be218b43b8463187ee1142316c5b3075a0e9473e87fb0be10d3e1a0851d03a208f200dc2e10e6a1344170801b04da0b3c2c5828f0c6e093e201842c80370b841d2801b09a20f5a00dc2e10036093c16a8631069e2234303867f11710d3e318801b003a002c1a781c50c5918c600d801d001618b434681c4849f093c44488a90c3a211a127c8ad049e186441e462d803602244c482e10c5a1a341a7888d0c0e1a1c45c434f85c20ebc1d2834f049e18642ce85b30c6220f2346c2e1075e0e9444488a90c3a0d3c423859d0b6618c616a83370be20d6412684c30a4918b6318862d0c321874346884705aa0d6419b834e8c5b0ebc27e882d1022226c31688a88d1b18c412786191056211c12681f30fd918c61d784fd104a201c44488810c5b06cc17a84f11ad1093e30d861d1111006e044898905c218b4318801b049e216c40a861d1c910c462c3867c80370c441d684510c5a0b8431883110036021c04280bd0e921ce430e872880370224042801b0016058c08f80ee8c630b5419b825906b118b6170854b04b20d722a5c7c71c5d0c462268310869f0d3c30c860311610956725825511610c462c4808913120b841d7801d00160c442a585b30bc23984318882d10221e4417b868709f618b444d4687915222b416a867f866e0d6412b87488c63134426784fc8a970b841d683a50036002c2a58e2f08461074074847509a21324343867f107a1824444454b85c20eb41d2801f0026152c3188423083a0e4423a84d109921a1c33f8825100e1e243b2885705ee036465d4687874a004c00f8391106220643ca887d10c61dd445382f701b20e1c65d467f8c0e1dac43c880d0f1a20ac06c845f05ee32f2318c2d5075a0e94044888d105a20443c888b905ee181c454825906b20cd43d3847b08c6049c67f454b85c2006c00580e90846223445c835d0c0e096445443119cc20b842c4863105aa02244c483110b66152c41288950c02222412c8359066621d22a5c2d50c32180c45882590a960d62188c5890c62178434387450622201c3018818862302244c4801d001619fc30c8603116220c427d82f7038a0c44450467f8112262400e800b104a225417b86010cfd1a1e17082d5075e0e942ce83370be20d6412685390a4a130c27e46319cc218c4403861d0ffd18c63e385b30bc202244c4801d001618c44128789107a0bb430d867f911213ec0e28311110118c60448989003a002c30c861d108e1e143ab84fb108218b60e2831183661ec2170c0890472164c188875105c2187431887b5059219fc4c4881d0c6e1ffc2b885a90df218b4343868d0f0a0bdc735468d8ae218740448989103a099c3da82c9010a058c069868c8c6f0eb4136858b05a218dc147467f8ea208e431887c70b661674170861d0f6a0c441d6801d001639ec3ff826d0b160b4418e845107ee100c73785668c6308e4170875106220eb436e86310c061f2c33f8e7b10311b7616b83370dba1f0e18d835a8dbb0eb43e1467f8112262430182d706b60cdc2a5c3331c8d0b8611c854b05c20c443a8854b075a18c673c8e5501c61142170c7bb100e39ec1708dfb1049152e11c87bb05921d4418885930f8e20f42ce85b30c36222464482450a9616a437f86310cfe077c36e8837100d1b760d483ad05a2390c31bc0e301ca11422a5c2c90b26152c2b4856d0ade15c44408867100e107c13682d101ca390c0d483f703be159c33c84850c6e221442b86dd0971384e0ef82971c2619e2721c58b0521322604381c9039a072c4428e770fc11f1e6448e568f871f0c7214751847239943a8833706220b5c3e3835a9ce70cf4739468d835a09fa31ac6350d1909f6132827c9cfb16742d985ee8d6f1c1435b4e7b85d639aa73cc26d06320b342c5828e902b205440e4e778a320d0411e4e758de219fa739c08904de16fc1744e5790a6187444a483785fe39aa3fdc343082211da3a8c751112a17e444847518c1e180c45e47458f12180c3ca434f9112180444a43118472168c1d6801b00160d3c228844f08521fec0af80ef0b160c441ae82cd06b60cdc3a288950c02222412d87388e8b186430188b104b61d42188c01d0016322441b86190c3a211c3da875f10a616cc0c085e10f3e13ec0c581c10622) (ReplayFast.packedGroup 6 0x189e38086268c4b1c0431246af8e021b1a2a9c6f50aa510e63628438873b1ac41ce46ad8d5e0e72355c6ad0739189e355839c800f189c003462b8c56001a314c629000d189631280068fb7022404381788fa70ee470747d180820e0a39ec59d0e791f2e2ce8e3a8f8f02244c54133811204ca097c089025d04d60448134826f022409b438f86d20e3a051c08701450f4e04383d28153021c05445ef8b3a17ba174c26f05d10b9e13782e68bef16742fb45f18b3a17c2098c08902610fa61b583e8812b021404a4097810a025a2fac59d0be9034613980d0851f09b414744bf8b3e12fa3ddc57b1be50e561b4839487230da41c8437b86ce0dea1c0c3670701029604380a481230214048441b8b42106a34ac3670d291d5e1e387568f6b021471a47b186ce38ca376c3eb08a11b2e37686ca8f5f17ac31d47ab83ce0702348c43f0d2118de1e486368f530e8422846ef8d9e1bba3d3c499094e159a1c1c36707fe0e0a3d1c5e70a211e7e02481c08f3301541b2863b0ca61a9c036806f013602741c480f7065e072c3ca405980b2016c15a47958dce01b41638e128e5b1cb40ef479187d60df2321c6930c850df62068109084d020e0f680818102002404141c786ce0ffc026837c837f014c373400f838e003c0df4691887a159a14bc2970d321a42336c7030cd91e3626c84d7090a12fa3c4c57f0bc11e161b380410fb51e061b3837c8efb18ec323c7030c8d1dd61b583b086ff0d9c026837e8ee311041d8471781121c5a3b7c83f10aa180c426476b887611421abc2d706ae048a172c26f05c91d96201844e8ebf19dc0ca466b853a08d232fc66b01c21c0432e414f8086053c06480f080e7005c0e040718e06197a000c073000201c21abc2ab06ad1d6e32586770339198637b866085c709bc1714757810e015c05880a48eab04341cc8751832a19ac38086728e9b0b7c48d44e989d2139c2b345ed8bda11ea3a4c5b905c51cd61d8873186da159a1ccc3990e111ca605680928c9f1a4c327472587fe114233bc6ed0ced1c7e2c485e08e370224064898a8e2f032422381308e27352410b8d368e1f16842ce84748dd3050438446e7805201ba1a9c13d0ca203041a9466f8dda19ba359c2330a511a5e1398271004d1a163678684860f00cc1834695809610241be46518062051c046463d839a12da23ec6cf0dd111e623e83a108f1146e1d183ab08ed145e28d8517076117ce2ce833d1ca1169e2ce85f284ab09b407182d1051d091632887010c7108e6359839c83031bdc31e40138472004c0c086950e2d08e600982450472061c39c424580260604122874d06360d7211cc713002709540438239010a02f40c0800b00261d2472c82d705aa01fa11cc2450112021c0bc8238830309140c08255109e224445e860b00390e9638186e684ab006c00e418183021cd211cc71f0f510606042800b0026021c11c85a70e52060405e875500fd08e600e824504aa08e400d884e8473007404280870e1e187405e80790471095600e824500362242122c5c7074a1cd412a883d048a0e9412a883d112a17fc00e42558d2e09521d2c255074a1a5e16b8724874b095400e86170bfa1a5c2e383ad074a1e7c38d8d6f0e3d1a5e044808701fa1a540bb834310a5095639a852b0ea21cc412a801c8b4f1a5c41e85a70ec91a5e3ab86970ebd1d5e0c98e708e631cd43a887290016004c0428087017a01fc3aa81810b8e007412287311ce220f23aac4d108551ca638787288ea3171c3aa87570e92396400e82d50ea11d5e044808702f21c7c38b4749875a02241d2808708f61d2423a4755810a002c0098087017a01fc16a87259cb21c923a4c4171cb91c961d683a5003a1a5423d871f0f4617f43d546958112021c34a471f8112021c38f8cf502ce314a38fc089010e05a40b58c228e373994425470b886605b4095454b85560d7a12ac54b05c2134412a88888e130304095469d8ca617ae381869c82fb14ec1eb401d803a021c62c808919f60e94699816707ae17ac0be879b0dfb08ac6da45eb810e1bf411b401d810e022400e85eb0e521a5619a835f053e05da2f5c01d010e34cc0448179075a0e943878475020a05dc19d833f0e4a07cc38f45af8c8a02321a9c12b06a338143224307860e0232193c40308a10c1e1b980fb8c9e1a4c351401d811233ec0428be1003a04f4699401d81f600746da817d8dfa1cd200ec085010e02f46998c5917c200740058505045608dc3f0877d040a08246b18d9706360c743e981bd032601e43ad40fb810e3164552808919f60eb404283a501f634cc0bc80bd08b211d40828177064e0cec19a833f02fa36d411587f90fa21fd43f087d30b5e17ac16f81930e121d6c38580790d2a1ebc160835082fb0ebc1d2853b0a4d03ee0428be10112021c1a181811ce60ebc00f801d0016004c1d2817d02ee02f414f80fb06be083410282091b66358c6cb8501063e06e403f42458bc6021c295830705c2091462c83530e3636d41df84df0456144437786cf0cb2027a1a9c089060e0b841228cfb010e31640b383528e370c1c17082450dfb02145f08537041a36ca1a7ce090135091618382e1011202140058013010e1bf412282430e3602f403f87bb023606347318798848b0d3c12246fd869e1bf4122c2450f5d0d4e18382e11a650d3e0438c82860f))) (q (ReplayFast.packedGroup 6 0xe4c26383d69dc716242bf85591dc53bae0a58d549dd3232406f815701823452023cedb07023624023821b180d3b9e1bd8dde9dcb16242bf855900f23b8e21283d907860f043674ee182be03b276fc3430be93b760b080969db701341c04ed980a23a540374ed181ca3b4276bc2191d993b5634d83728def381470383bd0ded3b4e028805515bd03ee01980fa9da316441484ecf8442087c6ab4ecd9d9a364c10d8d5e9d9b08541088d68814301541dc80a09d9708641098217178d39962b88e649d9318d43834ec780aa01445a34ec580a201ba761c04901d13b0644a8ebf9c061c2a2d4c3691cd216a403080bc869f01441a74ebd82ca11da37ac6f502553aee05680909c5f04ec71740b5807602d275cc3c707b13ade2f3846c9d6b058404a4eb380aa0e22758c02900a21d5404d86e700da0cbc07a824103961b5a757c05307113ab6019808c9c67043409d80c101c219747038e051c651af600484aa8ccb01fc21083908cc7132c0e0440f81ee0af408a86630cca1af4729840f0a9a09f22dbc447026516d62da85b707613aae1b383b09d5315c41c642e586620b92753c5b30b4d3a9605c80949d470f041bd8781098200241c94e858a820f5a73ac16d08663a1404d4e298c92191c34f8e291cea0dd21e7c43b079e0ec2750c08d1c12398233dc3a30a37146c23a83430be1068e27084fe8343068c0d0867a9ceb014c31d86a700da01bc13c82c70d1d38ee73a86889bef37dc3f8ce3b0fe119ee0ef867b09253a2e21d8e8a9d3f0eac27e46c58882114233dc6c50cf53a761068bec9d3700ac4504e9987ee10044484e97888204d274ac8150c71223628184fd0b6a2232749c4a300953a460f382629d1f18a432445618ac213aa408c0c110213a361028c9e895f014c21bc029086d10162578381080a13f2745c3d108ed20f6060883c9d130ef40b5809e9d0f111c0bf4e858cb608e234ec02f07720e5c3f0869d06e91c5e0b887169d07010c04b491782d2245a740c11f00f5121624285669cff01541dc809a9cf7010c0ae80969cef10ec739c15d064d39c6157817e9cdf08a404f48a9826a22a40984e6980ba392a733c05d0db138861df8e209ccb0afc2c94e6184561f4a72ec03b1caf055c048416f82de1f1a003c19f000d395622984510b1216d42b34e5180c2392e1b485a89c930fac1b94e4781821cb2721c5bf067a17c271dc33b026912ae0ab8096816b02d4716449d893a12ac2b34e37813e38d628786ef0cb138ce02883989c5f00ac02888a10c7618e43368e070731384e0b387e090230d9402a8167000e2042090c0471161046e090811b05691cd632386508ba7174c44887349c1f0b441474dfd86e2210a118c021037908be117823105690ff61fe88909bf7054c064813482df05bc6fbc3b1026a17041714df38876113a1fcc63b0c8e1fb21c1c781070612641fc4d6f836e009a3bec16908660d4a396c1690d7f10cc0954437828e1df44504435886a10dc1f986bb8d76154a35cc6c70d711a3e0e6872d0c7916b61f0840f07e61adc35f411d8b0a16b41464059823a016233cc68f0cf2078a644c527098214a2641c16b032d30f648d898b832e262633b865692370ef448d439982ce0e6404d491b82d6026a075c0c9007a100c08f80ea917b10441f448b980aa0ee40b3813d116b026c704808c91630ffc3c048ad8bb2102c22a48a986761a4a453c05100d903ee07d808c9143043403646d987961b6225ec4bd09a5226e0228096912b0ef40b6809e836b06d401340fb81f60dd2448c4e5111b138c2b348898b1e0a4a111c279044612cc29248858d22159c27283b09103122c1ba487d8d561b22431c7f5048a01aa42dc3bd10b51e7e01081c086ff12bc1bf44ad87fe0dea079c79f051d03b6079800d01d9127e256849f10c521e62ec87758ba61a443ba856690eb01240e0802101d5219e250849710c71a4422984510ba618c23bec77d0119216e0b6809a90af1914703879490a738243e947b189461ec2427c33d0b7e17da343c4a10d0d212e1a085f0908f138429a84fc8f2b0efc3ca4841874613f229cc4e10a7213f23fac3bf0fe90e76337839c8f5f1ebc1b9483d886608e4338812a880b139427183f987f210142b3483187120dcc352869a905b12940e0482b8a86209625284fc903b1a9431c4819808a024240ace0701352046329809a895312a43d8480d897a0e3a403c05d004d1ffe20a838e8ff7194c04e47f98d4a0e223fac0511c411fc606481308fdb00a4046404b809610241c047e180a2026a3cac051045602723aac05101391c363228e070e191d26262842a8e1b089404f470583d601fa381c5bf067a0b8a380c2290fa51bde0b6870b0deb000c04d46f189ba08a428846d9897a0e4a36bc0290f291b4e09d87548d9f16846fb45ed879e17b231ec5970c791a660fd8df88b530f2471b44b78b2e12da25cc59709710dce1b1837286ef0d8c1bb437986c60de21bac36306e9103e2cc840e8b4b16646fe45938b2616921c6c5930b510e2e1b2838c84f30d941c5426584ca09e213dc26504f509fe132827e87130d941c4469384de1d22340c6990d0118ae349862a8ce31a4c338465b8d26196a355c7030d55001e381800688731b4c21c46bb8da61aea363c6f10db11b1638286d68d631b3c38646298dee18a2354c6f70d51) (q (ReplayFast.packedGroup 6 0x246a68ac00900e5272632c86ef0a21271e1e0805d072526f61028d72936b00ec71649b38cb2195c37786cb08da11bc1cd840d0a1a12cc1c749b183fe2fc24d6c28503790cb6133832d052d26a60e684b9890212e24a9c16b1db10df61dc8952850f19240c086450d4a014c1db806d06fa0e22111c0551c0e1a94111809c834f070400781a7050e159a4d2c0b901250fd61e083f492eb00cc1b949538d4a381c02a8eb30136103475e46ed875613e422a46cf87820f622d2c05304f1156609c86ec8a9b129428143f5816e0f621a8c35101190fc61fa854d07e1040607c85a48097055c36240438afe17742c385890bb2162c021804b0ab20dec4a980d3120610b421281010d9e364c1ae894b001e357c13b89b113591b3e2c4857f0bba161c2ec858b0ab2010c025837b12a6240c21684250202034c0fe835d1a76252c367800f08fe3b5c6e28be9127a02dc6e0839716ad252e03c82db0245240e4a583491205252e4a58d9292cf0f041e1841a92cb05c409b49538ab217642ee894f9b7207f46ce463f82e23a2a2acc5590afe162431f46cf93920dc44e3463f8a8e1b3c1eb451787821f921c0ce5b0ca107960a681471a75053e21d83c908e9012e021858b0bb216242c385dd0afe053c0f2895300960e0464d8b9b08fe055c6668c8f127a02e405b80ad199632cc5838c1b072e00bc0b383b91db207640ed800f19490e06025894f089604e40ae8bbf069611fc5ff801b127a25941e18bf915c60e5c0178053085a0f5c2128109081a01b431c863f0d4a19dc1c4819507720edc0b28b89180a11ec28e851700320f4a025c3811736012c5f84965823e10b24a9c14f0afe17742c385890bb2010c4a981e48d9f0f041e186cf0849254e104894e92a3014c1cb806c929f04e469d8cbf08fe012c0ae8dc51b722fa475686450d4a10b41e1811f16ae0f5c212853b081a10546e58dc100a60e5c49fc3b7071107960a780430b1617642c485870bba15fc0f2842c8613079c007430583be0b963bd838c83cb04e408482e503ca055c0a98c9b17360d2c0ce86750c8e3ab46638edb043632920f2c10905ca04e40f283050612057464d8c8f199a0d2c0ce86730dee02b460d430983ca0c1408482e502720c2449f834b1a9a338c5df8ead129e191249fc139127e3ab4322864b0cee06746a68ce3129f1bdc0598c38927f04e45df8bff175a067433986f701662e22184c35d12960c220f2c10905ca0e040b1804b17e2079410a8d9c83cb04e41728d430696067433a8647011a086c0148d7316be07940074381811e05741c08cc6927b1054212430582120b9418283c30fca0d74184c9c713920dc44e2430586960d2469782fb87861f92172c1391a7632fc025815d02a636e45f48d011d5a192c33b819d032e240c0b380b318c1053e021858b0bb216242c385dd1dce114421d84411a2a012c0a782e51a763714680847f12a604f47418be885cb162c2aa893d127e0c2418289af05ca0bec4d3493f8b1615fc2aa893f0612253c18289b2929f0b9417d89a8927f162c30e86030c320c2449f835d05ae096c19b89bc927f26d475385f3068626944ba8127030e338a49ec58b0afe254c4a7893f0c3a186449d8ef71279253e2c3857f129e0bfc2bf85550ad225944a882e505ea250a4b2c2bf04fe394c77a494f8366259c30e8619129e259477bc25b06b9252e1a5894a92bf0f841f949538b12161c4af895706e2254a77ac6f91d51053e6dc8d431bae34240a7834b08fe05a44a689231de30cd416b4ee99c7609fa773c0ed08a2345664d8cbf069610ec2208ccd191e11fc09f8169129a248c19a817b053e0d6a4a5c3491a5d240e69d834d1b25239e0868277120523960a48cc6829f052c09f8bf1029e3422464c13d1d59203603083cd07210f2e1e5880c902b25244a58371129d0b5e16b835a808f00ec04840439dca042402385dd0bb237342c585890b0e20545b980431aaa3be460387b51de2024c66a86dd1b1200ac13b88c911ca3ba44738157031a197468a8e0501823bda05fc3c307b1010e6e68efd1aaa2dcc0848dcd008602fc66a46dd85ae1b741ad40bf8056373477880ad017231fc6d9835d068e02fc0ab808f001e34541c08d891c5e38cc6ef827713630dc44d840bf88a210ec2208def02f234540b4891c80873bc4021815d029e11440788d15087602fc6f7872d02d238143398195068e3bfa40acee50bb2205408f8cd4902b17642c485871dce17742c385d90b16011c7728ef50212373477e8037007602446aa807d0272055c00b804f00ae017468a81c318fe37a406081671b120ee413b80df102a197277acef5016e301a77acef51b993c060b381289dff02e46d94efd9dea301a077c04901de00840e14efb821a0652772c5891dc93be602385dd0bb237342c585871de93bde16f81289deb086c0078d889ddb1034775c3b91d65011e2c480471dcb15fc2164ee3842a36ca023c5dd0bb237342c585890b0e3b947718eeb008e377a775cdcd1dda3bd47758c069deb3bc46aa4ef382da1f82778c149027e33540a78d149ddb2dcc01781091dda18ec323808d180e18fc33b86391c0e3bc46e680ad017235541ae8c7f1b660d1c0ca894902ce055c68a4ef1872e37a405680b9078231fc6d983d70fea3bbe29d8df09ddb00bc0ec800100d60e5c0278de90782) (ReplayFast.packedGroup 6 0x1bfa25bcdf5096e393c36a446b886621f42354705807e1c122c9c77b0b253ce6136827103851a6634c8bce9e6f03f415a4f3582be1142770c2851dc11c2609d87089e670d3423f81989e6310ec0b084509e5f13741ce465f821a391c09d80c10cbd11ae0b4843308d50e76219839d1c8d3b0e06481511d853cb622081329e5737ec22885dd0d2137ee229845708021a426b7c4411bf51e7e1a581988ddb06ec6b7462f801a1e7a1e9c14b028e18ba0b9c17107a6005409b4107875613fa063c5030dda140202fc05f02e6105c0638119020d3ace2ef8eb29d5f0edc7574f278866189a06fc10d1d36000c06f454d8a861532790c43302d204b2786c26d04de0c8a785c27304de04d2768c5df1d9f056422084529d673be41d584529d530eac2804e9d8a863722748c011004a06f2140c281001d3a3e1fb84549d030b3477f47a387761e8a73ac3bd1ce920461dc881092a70ef44a946f18a5e1bc2724c3b91d6538ce2b6838c9c5700ac7194e1784323b3a708c2bf1e1922f615f8ea88887110c45e434187a205d41a080a88a7b0c5c29e4df786323c2a6e7c2d11da137361d184fe9b93177c28140f381e6003a5f6c05d17d9199626984d90cca12fa075c15301d5370e07e817e9b7b0f041ed4d9788fe179c2374d6d8a5e143a041c11f010534fe05d8e1697db00fc5f6426984d609a40198e8f1d5926b602489ac8ab325d42ac8eac9a0b0d8c1834cc3821a037a38dc1530e352fb605d8e1096b30f0c1eb48b1807a02c402b8e8080e722c40398b59156f02ec78e48b19b2e22c40ff8bec956b0f041c848b180e626d45ac48a1816e011a446ce490f5100860788021038901ce0398d3e8d8b014448d407380e62fb44588dc3114236f40398bed005e2adc55a81ff040a365c6b6882b03ce129436283a3075e0ea41d5800f0a06194c2c58647111a02343288139027a330c68280cb1bed31961e383d68d8b12946e186c503ce003c3ca8c6501663a4412f83331c55370e2a08dcd00e63a72362cdcf0a761b12398c36b0e611b166e7865d878a0f5a039c0731cf6330a0b7c3c502f901ce4508dbd02de0e5c6e183c100e60f620b7c65d02de3ae46328e2f1e4105be0b7865d0d8a3ae463246c59c5e1b14682465d914201cc6de416f821a22846de802f07d605bc68280c11c6604ec63280e1015a19747028e47017e37220b7c8a11b7a3c9c0b78c6500a23cac1e083c31b8637241cb891b048a3a6a795c15708820fac04288a11b7a00bc200845306e622846de839707ae370c2a083691e5316d42f04f278d46190c34d8e07114236f40b78c6500a23a6c48d83971b92370c792c6bd1c9505be0ab8441010a0f1c75d800d002205ba723c13b1c8d22864508f251102365a111c2230c713c963868dcd038e084c6b64e3187820f5a458c20d1b9922865f6870d1b9a071c10f8d6c910302e4718470d894612b21ccc4a306f501ce69f8073015a3192039c10d005e01441cc8dc9123619540c0806b114207641cb80b91b86365c1e0870d110222c42068d6d072201140394399873202e46cb439980a2043401788811ada0f0c0228097073201ac45081d9072e370c3ff80731c950e6609c80510c7618e43368e0707323c860ab8d049103014401781db00d618e470387f51236373c6e48f2111011c36028870d07821f946cb470d9236195435486590dde0ef438681211b7a3acc6e183c107ae14ac1e08363077a3a1429d8dcd1b9e1374114850f1cea12cc68286bd07253ace1cb8eb291633c941c9800900c231941de83d71d0a14ec6e68dcf09ba22c435e8dbd1a0a0d8c73a47ff8ffe3c9626083d69e47151c05e4f21872e370c1e5c41507953c7e1de809a9103076c017805100de18ec31c85eb1c0e389c3fa8dcd1b9e138429a888109f93c762a383de8e1b2fb4386891b0ca6191c78e8139028e04f46618d0508061b1278ecbed1d5a36f40e382111ad91c36027805100aa2d646e183c107ae1c346618403023e00f421684d100fd1c360b583bd0e1a194261ec16b1879148e05b80be8a3f147c29183b09e3715ec17a8f14820311840804f198b2203947074f17839e142425b4f15836609ea789c403051d3c4621180e883c701a40f14f0f8396077a786c57104f53c2e166828d8b160a32784cc07040e2f4a783c3410be90ce619c8526869f0d3c3f649c9877e2722782c45509160fac1bc43f9805201441fc806e9e070b3c2c781b905213bfe19a835a9dfb0b4c14742238772088a29ec59101ce14f23bbc13d02ce1dda77cc5df09fd1ab634f86ac8e731cec39c80269deb055c0bc49b5816e26d2701c403084d253e0b6870b1c060282125cef517e2092c5af803b1dba151c4a74ef58a8e3b9e0ff8d9c9db7058444d4ed78bba159a369c43b078611ea342c061004d092e2a38d9d13621b4c684824b1ae60114255424b9dce151c6ce81db1a863b6c634852b0fea08a432c86851dea092a369c5471b3a3b6c6348ed71b7239ec6638d430286059c1a3810d0da53bce1de8ef29daf058476b46d38da606544c487e09daf025c0228ed69deb0d346ef4edb815a3b6a773c53b1bb93b6e0498ed6855f0abc0f74ed79dae35ca145c2d105153b5e2a381fb1b390f261e487fe9393272404e4ebd8752009a753c11f01013a5674a806c9d072fc41048db893670efc0b585e71366)))) (q (q (ReplayFast.packedGroup 6 0x56e0ad8e3893db059c73f49d984f638ec0f049cd9ef627644e6860913d92766303861f13b13dee30d86190c0227427bbc049050a071207fc0fd01fe02927b8c0a7067e0292081c3e70206034270fc0ad1c3d3c7e0288f1e9edf0cdc19885c4879b01841e683929eaf19b40954f55894a3aca786c26d1daf079c76b4eb384e209b47594ed7894a003a759c0931136023c0e24eb184e209b402481c28d0b021c138827306d21a1274fc1ff040a29fa746c201145928565068167142924460ff8a2c920b089c1128a46830f0d1c3954183830e062c0c1894c830f24440c389049d0f09bc1398f54910b057c4424a1582ca09bc1398a0d142a05ac09b84471455372615182a704de09cc0bf8f54900f09c41398369100d323e0ab84411e152ad60b088858bbe3c32396c1e7094a15342e9c31d001d1586250888485530a74154835a800b04f47028f47000a1cb2247c55d0ac1068620981a0891b021c1e8843b0e1e10ec20180cb1be617642e9443586ea0dcc247848d0869146e1018b248343033c0d044118746104428d4aad83ce12942a1854d1d3a003c26c85d91df929ee1048cb888db05a4723843308d9110e006844294f3128c74e4a77872e12ba53ac54707b526ee16481de8527162c14946d184ee26ea338c6710da12966103820d1791295e1028d1a942f137c7a342b5942e285415a446d8cda1b24236499587760e72446c39b08d91b5e2d084288c5f04f40a38c8e8c5729dc53d82b48baf057c75940af815e3c7229cc5d71dad12f67b884bd15f10fe61048b2480430a14024802087d33d5c680814b19c509760288e9a847b3a1c09a41e583ca326c0a58cbe83e30cbc322869b0ab106861fb83e8821f0efc74a402186ea0dcc24583eb0041035e02e8ab480b3043c2a18f7900b103562f389de80b30fe40d0810f00b2035406b848b094a03ec0a38f8681af150c6e485030a7218bc2ec823c81ab150c106803306c608fc02880d704ba122c1ba869b0d46381c32188a701aa18ac0f88f6f0ea90fe602c810f0dae122c07d8139111a1b5c25283f8911b150c75946d78a86372428185390bb208f41fcc2091d19068602c81a1021d09762a18aac8343068412e86d709160fe407d46d78a86140c29c85d9047a08247bf462f84123e0225ecf71029a2c9206bc03306c6035a11ec1e7001e39e411e828e87f3051c0a68c3284bb150c2ef8dc90a9a122c07d81471ef508f612e829d04790c1e1048c94845b003c3178e9f1d6106860d08209182506862ef854d040a303a087cab700b2083408781a1160e2cb432886451c0e151c7188b5916ce3ddc5b641a180b2043c2a38051041a00cc1b1823f045a10dc53a8a7907ae035c1d9803302720684446422d8a8e083411f8c9b060e296452b803301f60fe4046848b035e0764323822d0dae334c1dc84bd19950c1e028820d006604f46478441035601b40c8818f11e605bc4e2825119a608ac4ca41ab9ebe18ea087c20d18362bd461c843700a6145c63840d781f60c1c0468649030219142bc805107f2229c06b81af021d0686028803306c61a8c2f586430dae229c76281ab01aa18aa087c10f03413e462a28f7981760f7a197c3c3065d1e563ca8de4847b0a6c11e4ab187863a12312c3ab08a9016610480590a8a189407d848b155b3de41eb4625827215147c440599f16083411f8ab318c22abc2a3862516ae02ec0f680588c4b2ab455880331f1e03ec04683f90916191c0ec81af1ad21b5c1168d15077218927c7c1391f113e361de8e949f17151c0af8f898806098e3d483d680b3097c131833300b13e1e1028b209f0b08146904f83830e064474a4f81840a2cd27bfc20518813df62ef85009ef708146174f798a86210275bc3bf086605b475b40c78bbe031a7bbc16b1cfd016601e807d00b20202360c6c10201149e19b852686770cec0bf4f758b3e166c26b4f7384da09c40de40838176020a7b8c14702962bfa7b7c3b307ad3db62a38e1e9ed7151c7b4c0b31c3d3d2e1368f4a8d77043400086bb01bd3d9e206893e9ecb03f40914305839a0b2418245dd8bae1774348856707ee104c3d483e9002a0e42116c22d01193d8e26e852d09ed3a560288e949ec3087c1108c409d630c4c09a46d78c76194c758432f88760df2116c3bf00a219143248e070302026c04e806d01ea0cbc11686d69ebf191c2f585589ebb113c318c4010c613d6e09e81691e653b0e1428ec282e7111c0b94f5982be115a38bc1530e2d3d5e0a2813d1a751aee0ec86ba8d270cc4187869281af035c0364f27876a3c9a1a8c13d06a23d4a233c47f069a06720cbc50d08ba119c0cb419b88fe0d340cd4f55888204da7a9c13d0e593d461068da49e9f161c2584f4d843e2ce279dc11f1dc1093e08f824e8187030c0608f3a8d1f06bc3474f4b859a0ad2706c03f1c193d2609e814119353d1e1dd8f269e8b081c6ae4f438b8e0fac22b4f418b3610aa3a8c1690ea2391a79fc4dd076e189a79ec4dd076e1aaa1fdc3370be9032e1fd80ca9dc3100c7704f3b8872154a43ec87d1665393e73d8cb692bf10442b342e78b820b9a43ecedb04162d0a3bdc169086611b216fc13f05be3c82065c0cb08851b8619686c28c4b18946e546d99cf6329235dc275001d189636c8dc08c430d342f3862087c30f8435d895e81af035c31246d58dc2) (q (ReplayFast.packedGroup 6 0xdc3ff8cfb01820d423ffcbe10882065c6998147006e3dec62c808d0c8a381c2e68da902de39846da45d1880237ca2e6c037028e023432686ef088200741b483c11cd2271c71883b11b5e12cc28a852b09b60ef46da822b0a1d065e5f08d33028e00dc1b1801d169e0e5c0868da9011a1b3c1b483c102de38c432686450c9602f42d483b11b6a14ac3778677079a36bc26d84b30776065c313411b9cd236a445c8f7b18b10206040807d00b6046a167ce691b510a36167828c8a9317342a485d08ff30b4c78947f1866a05fa3ccc5710cfe39923a0cdf90e811d7e34a81228de300247658e1717a9197e08688a68be301042b0c05d00fd0f6e104875e86830d94793433d8056197a0f2c3bf0de1032606487f0834f0ee43cc417d805e38a20bacf39034d010e1d58e548013010c0048d9301660f1c1ed80090a8e364a004c0430ac23ae40588b5717d207941e38d3b02fa372c11f808700e60d7448187ff007a394421d8dc1076e014c004847b08ea05c420681371b721fe475641378d2a058c3924009808639446e0843b078e021c00485b30b761d947558cbf14ee36e2004c0431ca237040298dcb076e10ec5598aaf0be205d41a0833d1d160054004840d026e0e0c6808db911921fe61cb87f90c891ffe22c847f0bce20fc4e885ef087e16ec1d845618cfa010a0bec043078e05f21f4c99f1e0e27aa1e5c4b30a7614920f2c1e51f020fa2021c04317d215841e582fb00790f2e0218be918c22adc5ab83cb1b8234ec5ab802900a2246c32986471f2a36e434a81e501190f2e02883c11a7638c4295853f1b9601cc023c47f1365010e63080431b820f2c01e87ff16ae02dc023813906761ed468083d9197e03041e2894f0456372a3ffc3cb007a01541dc81211b7200bc1cb8d3b02d6246c74a8655021204343548cbf1dd61d262068e02879702fc05c8d9307962f9c6dc43cb817e02dc5ab8397017e02dc5ab80b91b2634ec02a816f1b961c0432a81811d3639dc65f404398c20fd45ab81211b7223546c98043007a392c20a83c91c62002400b891f0796372c3ff81090e911ffe3fa8655030238c420a802f00a20f043ff84c50856131c78c806b0386076c6b4491f8792131449e404398c2317c1fa8b5700a20f041ec8d3b123619540c086530cda05ac22c81211b7200bc0428ab3155e1af468081791c8e32fc0ae8457008601b448f819112fd010e0218f9c98bf0f0469d83f516ae04846dc802f15662abc1f586bd0806340432f8cbe97cf07ec0e38d6896ab396c7564aab8456253a554c0ad0f6923562a3881581720f7a3bbc3651e7d1d7e106856183fe364a24bc4970ac1088e1cb822286a70d3403940e180663a8201ecd3901c239ec01e40cf8afe3e7201ec0e10ebe2f9c1a98c5f019e33fc0b3813d01c200cc75688b90c8a36fc703877716aa00f402e8e671a7e371c6c88779877e39ba3bbc0cf19fe2f9c1a98c5f027a3ab43228e0702ce1f841df8aa88ebf1a546db43539d7202cc6c883c71d0a08646e240e1819e33fc0708c5f02ce05e465e813b0ebe2f9c0b187770ef200c40678cff02ce0d4c45c842f1b7e114c1e08e311f2e0ec23afc0cf19fe059c0908db70ebe0f046df881516aa02dc1ef854700e60d746c8834d11a920561cb8e2e8ebf033c67f816702760f6405b80b916aa3644028810d02de371c0398e21069a1ba63af865681c303845f3867d815a3ae2070c0cf197a022c0b18651019e33fc09d80c10c92198433e8db701c20fac37480af01662d543678a771b7d038601883c701c204341ec80b116a91ba66c8867d1b6e191470280cf19fe04ec228842f0dd205943ab8b5514ee36fc71883cd098201cc1ae834d102919f61e383ff038e0f5c1ec837b08ae13ec0598e16867702dc72e40cf819e36dc1ff81c70242359c5f38399043e37120d0c44107fe113c1bd858706ce02241eb85b50cf9033e0678dbf1a720cec0258f7f17ce32f453b8b5503420cec7bf8cbd019e36fc69c804b17ce29dc5aa83c7078a317c6e38dff0ca10cee0678dbf1a720fac2018cbd06760f1c1e28c5f1b8e2aac5f3814714ee3ab45aa8dff8c8a381c3808ab71b212aae01b80cf1b7e34e40ab88a116aa0e5c08687af114d0cee2018cbd019e36fc69c844101120cec1d88011155612ac5f34aab94ee2d540d0c3d9017636440d08aa982de371a19dc40107ee2aac554889109d2371c1d48403197a033c6df8d39088202241eb8dff0a8e36440d08be702ae3ca422941a194ee19445aa86450162381c3808c5e819f11040448aab15520da41e083b1019e055c5f38e3103423e5c227840111220cea7cbc4f90677371410c85471b21033e5558aa9019b110406780cd0269033e1e0808906d211041d88015019e3e5a066c3c1019a02241b4844107623e7c19d8393090e11441f18e5486770054030833a9f3f03344068391002a0cee19d87c6819b018c0668391020a1f1a7cec369078216d474285e09dc70884771484b8a3a212a766c00d002a01f270bce171d993e6e125821f043235627ccc24b17ae084c5e446bd86d202140ab844103420ec435e8f979caa121c1c94f958caa1aa40c086530bd60e5c72489750f22229a39ac7350ca53e4e23f85e711b63b7c47f4f8788823d7a7c0c4031eff11040a984509ef702c475c4e39821a30f2700ce0103f1) (ReplayFast.packedGroup 6 0xb261be82c911c2117c46c42c988c2118c47d428b83e624d2144c14b028a337a0d2c1a50381097e0e589bb059215bc17242558b3e13520eac5471e3209542c581d50516038c22b41d584aa163c2c2828903aa252c26c41d583ce135c0ea825e86fb23fc47c846911b5095678c825504c505de19a817686df167419b8f4a83bb0b242c981dc83ab0ccc2cf81d51e9505de11e817686a3082c5f142cf9282250c3018946847b08f409742af855e0b3c4ad846912c50b3e231846112b90abe491892108be24a211ac509096d037e1c9841a80f30b6c4a58079055d00060008d26819b0df431c406189a20f7a000c2351b1a000475c80df168601841a88bd480c300041ec83c51b2a03346c780df1686018400484dd017e00f41da83650f6a3974655839d19dd037e11a8d8d019a363c1cb80de846b0ffc0008121038e0dec5ea8d5707be0f641d0844f09f604de10f8008819b00043674061800209d2001c51d046900060008bd5016e02b46938b430242363406f83970006363a000c0010f0a0dba000c08b017a0f1c0008d8d01162a4454783ff038e06841bd8137087e10f424e86f080032d0c04583631a4e02f400083971b1e38c40b7852b0a8201cc6ca800909ba0184728803c80c336541e684b3078e01841c8840d1a4e2a44547847f0bce0eec286846b0dd633bc32380cd059d0dbe6c680b11a4e0d4662680330006363c45c805519de03ac65586510c8a381c48d803d156208340044047872e0cba001ca91151e1b3c00183510b51000e62683c1007a011c5a183f50f0a2f546c683cb0012053c03980031b29011e718852b189a0f04028853b00e6011c6ca435187821022001c3c107ae14ac1df836900ba271c73483f5072212cc01e8bd51a4e10340b585e7002611fc023846f00061b24366866d0dde3d4c2868cef09b61dc2143c16b1f1909d62a083de8357382448d40df80022f54017836f035600f406f8d8f02de365413a867d189909d61da86c502d6195474a86a90212043475787491955037e0008bd506de06ac01e802f01be31341de816b1d2a043473d8caa81bf02b4367400181be00046c740cd8e2e033206fc4af195600bc201816f1efe36546778287119100060008cab011600bc03386cf1c62100c2d480bd1efe00f41e68cef11920d443248003030201b408484c5085900060178147021a194407d864909160604330800101be076413a81b1001e355a0d5cd8d0356363c1e18a91151e3944204c6bd00c506ae1cb81ab1b1a10240d58d8d011610ec1e181a1026d06ae029843b005e105465584e917aa3d7c0d586a702122d64701840d1d5e14ec6ca44e9882a39dc655441580a629dc74d8bd50c720cbc62680ad017d07c621d81f0881304845ea43cb86c60f2a1f9c44100bd0f2e693803d078201741c8840d138e12cc5488a8f1cce365403983bb0a5a13742f3847f08d6143467786eb019a191c167c65119550a0e05983c71c4908be0b58778832f08ac4e441538b7617ba063c15f018d053e29b83d6815702ac7b64063887610547258637029e018c731411b9a1e05ac615410f81721ed2077c9b905da273a065c5550ab612c202fc36900bd0316115897312de141c4b8405f87820ec200ec10f023636840778da9018a36bc00e8cb701961c5c67d8be11a66017c46440ef818a36bc72880cb818a36bc06580cf817a02fa065c0c51b5e0b3c0678be080bf007465b80c51b5e017c06586490d3e060432286a507862f8408d8da100662a8c5538ab1116236cc5a78053072e1b9c036821f06ea0dcc0ec81091ac6122c1f580ef084e0a1c1418289081a36d411784e907960e2a08dc01d196e03146d7840908763cd45f0811b1dc601ca08dc01d1d2632da062cd33018a36a408d86bb1b6904ae09e81528237007465b812b0235054e37b8645119104ae5538aa3003a32dc22c80c51b52033467d86951b420d8c4648a170c8903360a980cc823739ec5f040c5818a2f84087c01d1c9d031600e8cb70d2a36840198aa51542100c7bf8cfb0866033c5a783971a6604f4464816906a2341407d8645018a15e41f98e0506821ad409684830b621bca067c01d196e100c7bf8cfb0d2a36840198f7b18b222e4699401d803a36841ff837b02422f840e38d630946065a00ecaa3003a2a9c1b1812b169e173462c811b17c2043c1cb8da9078238c42a0853b0d7a36cc6da8cfb1a6613741df8e2b073a0fac6d78df31e62033c49e410f82562d3c2e68c59021e19bc67d410f82562d3c087810d1a65043e32f812b169e173462c80371d2a043c1dc8db51b521aee29d8e308cbf046c5f085cd18b204ac5a7803715462a9c699865f02d618e46d783c3065e1af46d4466f9c5e34ca08dc08b023506ae0d5806c8b9b19f408d4197843e36ca095c12b1b5e148c08d412b825604e4450811a825704ac67d833b023504ae06084330b9a065c09545cd823619bc32b80b71a660fd40b48da91ef631641ec80a1078a1bf20cbc70b02ca1d5c62c411b97c234cc0a38037032e2d3c086811b011a03ec21b86490916000c0c08661198600040d886bb1ac5065e6998be1032e36bc0a38037011a19147038e051c8e33ec7bd8c590b9a246c02a8da8832f2f8408d8e691b5210ec7bd81f118b1046e4818daf0876065c4818daf1a662f8401b87ff023633ea481cd3317c2))) (q (ReplayFast.packedGroup 6 0x5fc0328ac1148a18ac564839702d6016446b80b91459019615183c3078a0f0409382a5053209b476b8e230376019450680b9012a09843e18dcc80cb157c15185f7054a158c25f82a702fe049c0328397046628c45658a7d017205ac46b42338456266c4cc8507132d01962af82a30bee0a942b184bf024e2afc5398065158506ee02c8397040a2a12062c17d0466012409382a3054e281c5588f69140a27cc4fc817f02d60f5c09385630abe0a9415183c1078a388c25f8a090bee03120bec04902fa02e40dd417d82fa01241068a19046627c41368a2904e2283450a825f0d3a122c18442719ed6012212fc9f1143a28645148a0d0922285434e423989ba0efc11c423d80a239d2119c233009107763c281dc8467049c7bc41f782d6230a0eec1dd05320a9c3af41dd824e159415383d707fe259c21341d584de09cc2238964839304f40b388c2837f048409382a505460a641538f69141a2d6434a8a2b142206ec05d89f1143205fc3628a151d0e194c15a866d08661c220ddc12707bd04be2f3846c80ef04e43924049825e29fc09385630abe0a9415182a7009227fc01f8a6b0026201c0bb83c3078e0f1454c817f146e2a7c2fb823b097e01960b580c4809329ac0978a7f00922a6c7aa8a2103762a4c137806514a635bc530813d119219240c0817d152a0e5c0df80fb03b201da0bec1271c6101960978a7f00922a6c7aa8a2103762a4c09381c8809306ec549812f14fe049c0328a2102fa01245298a6b039329dc7188a9482fb06ec0328a211526049c13781c9152a014c1cb8a6b086e294c5ac8d6f153229841da88c9086619143bb817c8393019c0328685024e02f46de4065824e38c40978a7f00ce01140e482a504e20a9c1398e1d015a01941d7812f14fe06ec5498a95072e0f14022802f024e0a94151827104da28dc11983b90a4a12cc2d286a70bd60dd424581c4839304bc53f8045010a019c0dd8a93054a0a8c15381c9152a0e5c0ea823b010201943ec869683ab04bc3948a7e83932a7c26e812f14fe011404281bb152613b41b185630abe0da43428697146e020402783bf09d6017c21786ab0ff506ee09781c714fd04be0d4812f1d3e080c5108ab5000106de1e2817787ae049e2a381270a822a6c0bb8a7f041a28840228eb3099a3dca0bbc1270a8e1504097c2071535049e2a08201024e07ec54341278a8204bc0458126825f09c41368177099a04bc0e2417784e209b40de812f808a3a32093c219122103961068a2681bf13041e640d182d202be2f3847f1309028e30189c88103241454f822b146d01de2458eb080eb11cc1a181050b4e157420d405d855a0d7a00ac01503aa0c5c18c82d108ae0394091405b840208345eb4015802a02ec00a807505a20754312828500ee0c5c186831906be016c22b83e505ca034202dc1bb036e072200ac05d03aa1894142850900ee0c5c186831904da206402d82ad066a0cdc1aa8081002a04bc22b849f083e15d423c82c917fe08045ed4081837601f202dc2d10146075418b862510320174142807703761424186826d00b608f400a8e0c80b701f4040805b0b9a164a02ec2d103aa189414280770376142426c8317061a0c6413680af083e037c051807d1d9a05dc02d805d025e0dbc23c82af03ba0d54093808083bb20641af833303ba007467a8da317b632c46298d2d059e105401881f71021077620488c681bf0b440ea8625015e01dc0dd81b70a12136418b831900ea037c0e4c3ad08a5037e1868551050a06a4033831707ca0344172835f047e0c5c1868319051613a406f89370ad6072206fc28b09d218bc0f9856b128902be16881d50c4a0a140d4850909b201dc2c78317061a0c6413680af0aa201d421285a103ba0cd419b874504be040c1f385b7026611244b3848501bd097e0dd81b70b1e09b437683af075a17120eec55100ce0c5c1af823f03ba25844ab892f04be24c20eec317061a0a2c18b8319061a0f2c31781c8815f189403b81bb0a12136413680af066610942d08080815f075431281a90a12019c26c8317063211aa051c0af01460d7a0e4c317063224dc49581c903b918be0f989450c5e24b2235c8c7118a234423588cf119a0904317c1cb03bb183c0ee462580ee0b4408f8e408b8b171439845cd8b9a04f40a08a4e8b9b29340a38a5e8aeb08342ba4593856a286c09d8a128aeb3d243178ce28ab7189477c41c986320c5c49b81c9039a0dbc49989390b3e17e47a5835500390f2e1e5856b12b11546199825106bd1476199825306bd142603b811f1e05140604b80bc89d325040f9893089b3075418b83190846115a26bc2191bdd12de100874081470cd419980a287df1bfc37c86c70d6e12542a883ee875f0ebc75e43ad875a0e9c013428b8516250a12ac03b1db906d60ff874080ef075418b831905a2115c072812303aa0c5c18c84571b9e00fc07283f7084609541d683a7088210fc0688077036909560ea83170632114a0dac25502e901de01f80770369049e2cd85a10592299c56684b709ae136409388cd0c1e234226cc8ed0c1e23a226bc8db0c1e237a25bc8cf11d6049c46e449d87521402235c8cb0ade233a051c0570145105649c89350c0624c2204c24111890f2e2b7857512d10e4e27a824a872300240fe8bdc83ab07541ae437d8882113a172c3351e59) (q (ReplayFast.packedGroup 6 0x5541d48011012e056c18a827d8a8213fa0adc155002238b405c801d015a207c0fd81f30faa08dc29b832d08923d54545415582b60554111c2010039056e0aa815b1b120da403589b502f62dcc008801d044631fc0568e2c8447076c1f38eef0445056e4da836900d605ec0ad89a51db60d7441a4223805e0da46f483a9073e088c1538df082b7056c4d2801d04fa35541a382d684fb056c13e82d79db601ca13ec9a5042e00720adc155003a056c0398347042e35520adc15502b600720c3cd7f072e2d020bdcde9072e2dca0adc1fb06da2a2c546816107ed05561cf80b914e904a66fe883881ff004400c8d3e80d726d41b38d47002201ac63680ad1d7603fc0aa8073025200741ae818682530d9c0358c6d015a0e7c53a40ff86ce01ac63680ad16c6351c09480ff199104a61b38d47021e056c00e835d030e01ca07fc019073e3dc4052810d0e2203fc05f817a80d70da41b38dd516c6351c21b8cc9005604340358d0b027627b40b380c11c56194c32b835507d601c433686771bb63cc46618129032a0bb4039406b86ce351c21b8cc9021a00ac0ab836706d237541dc8053074e00440118091026202e40b2801d0fc219540c0806b03b2076c6bb827d05ad10de1d38e72884b0bbc17a880086170bd4185882e8843085c039432d87520e7c2cf82ad0562167435942db802238b216bc2011bbd0b4612387b6853f0ea4412429589421dd213fc20f00e509f60128011105909962528436846b07fc00e41ed843601ca0f0c29f0a9507466cf822518d5073e2cd8424837701cc10a801c835706ac328418b85b6074208cc5b30f11045616a82591cb1044e03281dd14e104061008bb481c70b4469740dd8fee18443f94079857a15ec0d8827f03761a2c14a86690225005600a891305b2037403c84d1099e13244f289e113c603f44cd8f1701c61b7c4f38e5306320c3c4db89c1057a3c6a07ec333049a0d7a071c57309e2073c11a81b301c501e647b80151226263c16382d900f203742a8899b01fa279c07c80e381c626da07cc577035a03e413d40fd858e0c6c18c8955136e03640d6826501f338ec2b140e383e60c344e040dd8aca0d6a03cc07905d6005448982d91dfe26040c589de80f30bac00a891305b20d7477f835b047e260419980f5133601e44db825f023a034c0d481e7131e0b1c0e581150cce077a03cc2d905d60d6c19882f51381005603c89b701c6005421181191cf2115a03cc0f901ba263c15d807905b2108c1ad842113b60bac4ee857d04fa18cc34540f981ba263c15d89df06660cd4198899b130227040e58423084203e44ed89dd0202166437040dd89a227944ef82d90846133c264842113b627844f189dd01ba15ac1af40dd86660cd44cd89810d823c5a03cc42301a6277c4ed80dd12aa01e418d84211de20b5c36e835d13ba2604199833103da166407c8101133627044c786c303960aec196407981a60b644f380790576263c47b82570a96252a03cc0d301fa27840f088f70352124c03c85748927095c2ba41e1899627944ef861313b615f418584f303c103f607e89da83c31524764827a81fb15f407e898f0616134426489e513c613bc0d9827b03c237d207ec57d01a606c407e80670b0a07344f1830b098a09ec4f286890c6a13bc36387070926153c2e740fd8afa0b64210812313ba03f44ef86dd13020bac080827b0c6a1b0a2c2c1b10616276207cc0f501f2244c21089dc8aeb06b44c7456b84ae23da2b2c3330662266c0f989c08ac70904787455b8876114a289c0690a11141e34681410a0e2ee2284c57b03622762283c13b174d0cae19581cb058219e2274c42d084e16ac4af44b78fea08a41df8e34836b12dc0da8698808301043c0447b8836259c23d44d98b423d02138c3a107b1018e728806283a3074413842c98bbe0b2222ac43f0b6a115224ec28b0296127458942c99df20b242ad449d893a177c0ff8b11040a1534587449d841a2c6a0a0c14702820a2a1fbcdfb1e560fdc29c44858bba37ea23cc5a10b3e0e3a239c7a7095905fe14f829b02fd11ae0ab80ad02f111261d4840909fd10de204849c857f0afc3cc44158752150c27f44098baa176c39843e783b600b415343e58b6a1c7a1e5c47f1d6d02d67928062815734641d78ce7021e327c05580b516690ebe0ab84410172395c00688a908a502ae0558c41027603041aa803d075b02e405f436f87860ec21aacebf1de50c5e168830983fa0022172cef302da10cc0608f570ca50b460ff8bbf03f63b6c69042738a82128413984fe859f0b3c4b5860b12c10b3e302861d12c50b261d588ad07f90a2e1458cdb03fe2e840fd8cd9008a07f476e8cdc856b0ef411485e70a250abe2a08e308447088c76242a780a23b141228e2085170a2c6718547041a20545d0428b85163e44586428b854e33641458cdf11020aba153c2a7074620aa145c2a7078233841cb83c7183e0a2c5d080b9012a05841018cdc855f08145d042a78a8a0f5a145c09900b2084466d42738baa159a138c33f1e6d03ce169858501e60472136c44508e9045e07b811684c30c5c740411380d2044a12fc5851df908ce2c282d30521038e07183170b0a383a0f0c6c70d1106ee2bd81b11dd207820bec39700b103161cb85a480cb01247b580c502fa012415282a305320a9c0bb83c30782) (ReplayFast.packedGroup 6 0x77a11ac4f1115d06e6072801f0a96224a07fc0e5003e037414a8367049613d406540dd8c2e185444540cb81ca094c14a801f0372032c07f854901b903fe07f8235099a227c308889c83730db41b381b91e9e097e441861d113906e61b6836b0b361524441861f0c16226427988a28197039400f80cb01bb227c30b8882819703941608253052a007c1b380cb0a9203fc12581b9116e0c5440985cb109603e406e41b9803e03943088837102d03961298295003e0db41b381b901ca12c42a485870b1e213442880ff1002092c26685cb1cd61eda072c1b90a4e094c00f836d06d6210c072812704be2144226883f107215e418287b709a2213430188550b3a14e418f8801117a06cc1f7430584a6210c12f8851052a0d9c072824b024e06e4293836d06d60c1420a8539035a2a0a182c2530a4e097c428844d107215e441f81b9063e20040d88393060a21321c9c3670372094c12f8851107e0c7c40081b11aca0a542bf85e10b72109440f431f84a60a5400f858b023a178442685b30c06215212fc29506ce0e4c072c1b90a4e094c14a801f06ce2124072885101fe13bc6b9825f035e1eda12fc2530a9e007a072c36d06ce0dac41f86070c322154426859d023214e40b080e5157106e62938025002206e412f83f1063e0c740e243f18a4e06e412f82eb04a6210c14a836704961054400857b07e207044264415863a13d4428425f84a606e4421829506ce097c4288393063d0fc642181a9004a004440081c31c22131c34488450d8e120424a431f84a6105212fc1b90a4e094c14a801f089a20fc41c825f1092181c30c885502322132182c3ef1179097e12988430af206a414a801f04be2134301885507de16cc45e85e10b16200212fc8430af206a4012801109a213140e1884504be120406984950d720fc20dcc253052a007c0dc83050b0e178441f85b310aa181c301884909962132182c253082a094c428801f09960a9a0dcc52702c205641298295003e0d9c2498851063e06e43db805b047e10540d483670496070426085c9109a0c14422431f90a2007c0128011063e06f4267884d0bf21f7c42a449382c20d9c18e849300b5153e26883dc8383009400884cb09a20702168c2d1003d15261b683670a91152e30f84d1115d15262c084b08a530db41b384b1099e3a42293c2530f0e007c29387930c3a1e2a293c2530f0e132414a801f06da0dac2cd878b0c3e182c3c7879709e7049c29c811889930e9c229405b80b626c46ce44a194b21282249c1e71d210b6e1d4839f0666149a129c15b0022094c16d825b1dba0d721a8c7bd0fc6202407c8892851b0db41b5853884a70a5424983670496096c12982590e420d4452c8e91061a0a32249c367092512be7cd8f9886a33a0c1068350894326f45f8449380b6092a21bc4370926225c2fc88928927180c30788be886f22dc45d85fd111d06b60d681af10151056428801f07bb2124309883e82ab0554430435586aa22fc305889286ab185c2ff889686872154301883e865b0b2c7194315917617fc45b42ff86861cf216bc27d05a322dc30e889284fb09f400f42bf90a20a9e426860f107d07460e8822b044e313a14fc425103e0bfc3fe4295873e3a12146c1f30e4d09f63088617111d09ce2ce85b30e6109961d4839f022a0b5428e8528846b1f243db86110f8905ee0bd88b311561814424422387520e9c16c8f6f06b503fe07f88af1156184442441ed83da223c449860d111507b60f688af0c3222da0f6c6130c1e22aa0c3c8090c16206a0bdc17b0c12186c45d417b90aa1804426415580d21dca07fc0ff10a2183442640ff8c36185445b406b8c36223a00fc3a906da0d9c00f839f044603fc55d8abd1bbe01ac2a1815480d70d9c03580ff17ea088c6ef8abd15760ea40dd840904f903fe111826501fe00941b4818703da2dcc6aa817b095e335411a801d037608441758d891eee26b414284cf10060afc42f4235846a061c07f822303da0da40bd839f00b202cc1ee42358a8e088c0f6818704ca0da407f817b1aaa2dcc2578cd5004a00740dd82111b123ddc26689ac83db061c0f68543046907b60c381ed003a0ea427e84a509fe08445458a8d081206ea0f6c18704ca07b41cb8f6900b107b611f8065075213f425284ff030e03fc5058b41081207b20c3c22300d6061a111c20d044601ac1b3802500222fd4139848b09221eac5e9427386ce01ac5fa826501fe2b9c1cb802f06ea1a8c321826501fe01ac573805306ce2fd41cb802f178613b40128f09041601cc74d806f173e07644d6426586d201ac5fe8265041a37a2132c265003a0da4139426586d22b1c0358bfd158a08fc0dd8211043235fc1328de884e70e7c562836d07522b1c00f8879082903fe07f823501fe0a340358011146a28cc1d4836d004a0dac00e81fb17a608040f581c104e6301a146c01d00d601cc10b818782b6150460340fd85aa03f20adc39f07ad055627e829509fd01ae1d4801102aa01ac0ad82db01720d7404b831b04f901ae0aa89b500d600441b48e2d01720074146829f03f6061a14fc01d0a82092442e428d82aa150414f415b82aa0ea4008836b02b601cc2a0829f051a09bc7168e1b09fe02e42dc801d0d0e083c546428d903e05542a08849053e056c03983a9002238b427f842501720a34168801c82b7))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce207cc7f301f2204a0aac06900d5045e0d687bf03661eca034c73f0e5e0dc4399401581ce0b6403f801f004a004400c8023002a05dc72c806904ae061a034c0e702aa160c21182d9003e01fc00a81771cb2166c19b835b00d608fc032844905d60db41b4811700d214a426985210372184c3b687c10fde0af407c41b98ece0af41a84117874e38fa07fc0ff10d101a64048613101d0056073807f00d2005416c8e5904b61cba034c0e705b201a40dc84cb024e166c073807f00d60ea41d381b11036160c08b85c48373039c1d383371cb20d6c12d8e3f0e4501a607382d90a3a132c03f806b00d20fac1b881b10fce0cdc08a835b03821efa034c0e705b21474265807f00d601a421181b10fba0cdc08a835b03821ee2034c0e705b21474093859b00fe06e4268873100d2088c3ae875903830bac15d80f88373132c093859b00d60db42aa8583036213a43e54069857a039c16c851d0996049c2cd807f09a21cc4262822305d606e403480f90fcd06e63e68e5904b61c72034c2bd00d214240e581cd0fd5039e03f807500d6007c1b6836b10aa039c40081c1107e184c42484cb098a06e442188450ec20af40f183711072160c3eb84d1103e1edc17c81cd0a25078e03a8834838301d4153801e81e305b414540e780ea007c1538075003e13241ee806b0996039c07888428373132c421806b084603c6078883880f301a403c41878e8e184c39c41779166184c44b4155874e113a08bc2cd06620c341ad40f787520e9c15683310b8901fe03f801f0bc610da07ac25b06bd01fe00f807f01ea17ec2fe888a81eb22bc303889280ff132c07a889f0bc601ac1d3801100320e7c1b4886106e221c426284d10846107444988a50f9201fc0aa887b08ea117c1c38b6481eb132c00f85fd1106007c2fe85e30b2a0e9c0088019073e0da407a885910d2108c20e876709a221dc23a84c50f7a01fc07b888700d20b1c1c381cd1352280c5b286e30bd20a5a07ac01f0bfa01ac1b8885881e30dc441a4075803e0d1403a85e301e10376430887106e2227a03ac01f05ae007c03a84cb01b901d600f80dd00ea224c03a88bf098a229444f806b06da0dac26887c910c20dc443884230b061dcc3eb8193105e07342cb832904ce108c3b982c300d2107443d80f71c9a045a073c58301cd01d600f836d06d2185c0c381b900ea1e2c1aa80dd0a42212c26588870aaa16fc44184d1104e1ef417982c1039a21640bb84230ece01a4284880901cf0b4c07381c1052101d60dc807501e906c643288a306e221ca03ac01f0c2e0da41aa80dd0fc601d443b84d1003e03743de82c10396090c26284cb110e220c42c8177070e108c25c87670dc61a040f140f58372007c30b80dd0fc61e9426887bd0486007c06e835506da0dac262888710b2165c0bb84230b061d9c3eb80f500d2209c133832a82ef01ac00f80dd10d2132c07fc3711105032e44c837110d901ae035813901961322078c35510aa21442fe883e819703c40bb80cb0b3601ac09c8253052a007c1d3836d06ce00441b580230afe06c439885390b7204d404b80fe846b215440f88010ec220ec17b819101b2117c2074233823a215430388488363049c08e823281ff03fc0a08be302862e9a07fccb9191605145cb40f181fe032c03581390022008c07840ff81fe06c2078cf1101e105de0d880cb073e15fc0bb8272836301ac0c3c1390991037606e88af0c3e224a072c1870edd032e129801f01960afc00f82d70197039406580ff81fe01ac09c8011012e008c0358139074e0a540d8813506ce141a07fc295036201ac0118139074e04d41b3801101fe04e4008809706ce08d41448bb9027e2e9a11ac36719fa2f8c09e8d34819701ac09c80110046397c06541df8b3a16cc09387308197077c00f829504a601ac11980cb068508ce09c83a706ce049c55c8f0b14aa298c424813b0a66044a065c5b30b3a04e41d380ca83bf007c1b6861d0c36077c0c3888b0b3a16cc093863083bf01ac09c83a708a103960358253003e039442641b18b1616e418985e081ff0a1404b84a081cb04e41d38187111e16742d981b1024e032e398858908a101ae00f836d004a00441b580e500d603fc06582d7030e16742d981df111e06c40938539062207120efc01f0a4e039403580ff05ae061c2d9859d089a06a41b6836b058a187430d888b10d2049c2b785390622097c1f7838c81970a5407f8527019603920dcc27d05a104760dc861f0c12225a07fc06b073e07041eb406b8a4e01ac07f811d02be08ca07fc06b01ca149c14a80cb803e0b5c00f831d0b161f3c0c3406b81fe01ac00f82d701c901ae07f80e5003e032c0d8806b111506c630f861d1155032e00f80e501fe061c2ce80cb06da0dac09385390362187440981b306ce35941a58d1a8363007c0c38809111e049c2ce85b30e6215a415c838d0df2394c3dd4187830e225c302888e830f187430588ba81ff039414a801f01fe061c0d8811902b613443de860b0f9906e6459860b111506c62cd836d06d60e7c0bb8538830f03fc065848b01ca0a5400f8367030e06b454041878afe166c1b6836706d614e439881190b72061c0d88d6505da209c305883281ff032c0728295003e0d9c07f8817057215ec0dc87c9036235cc11a84c5114a073424084950db618d4340827b0692) (q (ReplayFast.packedGroup 6 0x34ba06dc1ff04f503660ff8b2281973afc42d40a982860b92048c201062d01fe10d800080f307fc6954075841a3522035c2051a3901a60c1818d03120614483404181ae271c3e880410986107c2f8402788b205ac7c940258006074c0eb80268047277c1fd89c4803f02f43674019810e08da00ac20b000100462d081ce800701ac00880750006004400f88b702b6004400c858300d20b6407a8014803f006420085a300220e9c229853d102e008c1b6836b003e10dc3eb81148047168c00881b28033056c00880030032132c06e4011803200541b6836b0b3600440f9815a80230e7c008815507ad004600f811d0022166c0654011852a007c074811901b600541d3811d09a2132c03c80d9002202b40128451084610741d38023026a0e7c23a8179038200f405482350f0d0096226807e8023009400881c31c2e024206cc02501e5024601280110386045c14f8bc680f30a5408c801f0122047426584d10f7a03fc441842303c611343b388090f16039406c807881d30e7c3f240db84de16e406d40e58f161d9c0c7883e81b7166c2bf87308197049c14640a981521dfc17887fc81530c04176878280ff01fc00f8091002a06c407f86070c16032c094831b1ded01a615180f680bb2e6c1008b928033017406d801506da0d9c0088019073e007c03f858700d205ec07480e504ae03f416a835f06ba0ab419a831b081202a428081eb0961039606d801f00d205ec074805d003e00540bd807f07520e7c1b48f7501ca0d741288c89055205da072c58706da0d9c0128011063210243f4406980ba036c03f8587099a01a4093801f0a8e03940f682a1055a0d6418c8e9080bb0e7c06d83d7024e00540e280bb003e07b407282a100b907161cf83d701b600540128011024e007c03f80e504b607b42cf82a1055a0ac426a835903de0c640e241ed81b6007c072807f06da0dac0f641f3824e096c0f6c53906b907060e0889704ce1eb20e0c1c10f4a117c3d041c188c611a443b40db81b6056a074c065047e03a20d9c1ed003d036e00a812703e6096c00180db048e22dc0e081b3102d070600a825b066e38540018127048e1dcc1b6836b0ae222f437c8e53022a1f5c2c688710e060bac111411580060c2c08a8e6b0f91036e0f98003002a096c19b8e1501b61dcc45b889f05960cb42b686f91ca6070440b8f1505d60d720e0c01504b606ce1668e5881b700540f9825b066e3854093809104e607042b4858b04d61a4c12f81b306e2099412c88bd0596036c17a867e8367201443581b305ea18b212fc82306e220a20f9c12703e6091c03a41f384be0244093884306e207cc41c425f824e024400f82d704e607042c3825f06e221a430e886e848f161c13941f3838201d20aac12704d102460aa812703e6091c048826984d201d2048c1f3106a2164048885e848f20d442c88650c16007a0aac1f3106a21640aa885c83e7216413681f3048e0cdc70a828910ba09f414c835e8513049c7728272848f07cc136885910ca091c093801f0c06217c2cd84d109960a2418c835c8513009400881c306ba0c6c20480970369091e4328859048e21720f9c26d002a09443ec869303e509f6139801f0afe186442f426d800621820f9c1f3104109ae437885f06e22272132c76306e21da212cc5870b16202a126c4911a2d08ce2cd86d682ab187c00f40918c3a007a00ac015003d01a61b6836709f612c200ac069002a1cac048873a802b00542bf81550e750476119811d107d077e10b831682ab01a439580150c3e182c3a381df0ea5024630e874a80d300540aa8069002202441ae830f0e4e093412c835f066607cc390425986320a8416a84091d2206d2126c06901d30a64151835e80d308fc00a806b00ca01a42c482730ea61cec1cf826504b208fc0358065002a01a42c48273003e00440aa836d004a0dac01186030e96166c2658423083a198c2b3826d1bee045c0748711049a1c8c38a80d919450996135801f04ca1cea135c23f00d6019400a80690b1209cc3a942698afe09ca132c6070e8d091e303801e80d301a439941c18b1209ca0aac01500d21134399406982aa00541b6802500220dac00c8023003e01a42ce85b303821ce41328747048e18642b3857f0e95099628280150b6616741b6836b024e14642b387430b0e15fc2c5873f0e961c8c31e86d51179091e035824700c901a61f587530e7601ac00f86030c0e1d2c3a384cb00d10936134826a82ab0fac00a871d049a07043a981550e8e007c03586010e96133c0344155899a0552126c71d049a131c132424d8e3a0fac16d824d05aa0d7a126c3a9073e096412685250986055213dc209000109a622c845f04d21cda135c4630e3109a61b58369020a106a03ac0750006214203fc00300fe22fa133c46110fd06b621e81ac84a70eac33d404d9e1a013207bc33701ed090e017895084470af437d41e38b221fe20e6c43b1e69072e0198374829f0f140a741c1866e1cf2001c5c70005069e01481a6818709ac06141b9887a3a3a0d6c55d0821061e1b18268809b013420241779eea1e32015c02b198503e609d875081cf0d9479e40158e9e000e073801f002a07b4001825b02ed000e073801f002a07b421b81151cb20b341ae82eb056e0a7419b8003030e03e43e241878c1e0d420bbc02500220064011874b0c1e) (ReplayFast.packedGroup 6 0x4cc6d3843d1b4504ce0d881ff0ca21914703816f00aa06ac0998e611b5904ce0ff81b10ca21914703803102de22e473f8165078610ec3698e6119f23a146d88e4304420dc409941b183620b5c02a8a7703560bec0698aad156e0ba216bc6510c8a381c0b782fb05ae2adc5b2843d16d10b5e362879483632adc32886451c0e022c04c82d70a8a06c41cf83d707463be41ad86c506c235e21adc35f16c906c616b854516b201540d58a7700622cec1ad8ed103610b5e32886451c0e151c5ac843f081e19443228e071e9a1b1416b443f80aa29dc0d58b3b043e2db221ec22b1d1110de05d80be884b14b43d142478456091a20ac22b077e1cd43aa4317828e00c418b42db9d0a1504252884080172d6409383c307fe1e046f9800b01ee0b6a0f8c221007907be1cb81f0829b09dc1cb89b6828305040a681ee87b31e1405e83d88373177c0dc441199ee34bc0958daa85e33ab417382f0880f155c2038232881f2d9c3628de286bf0d7c5b5440b88060732202c397077200bc3f0869d1db2195424581d90d52101426940cd819a0972204cd2f1c5e33da202c4b30189069e7af81a6833704340b586c51312066a120c397077200bc028804b07d60dcc34d86a31c0e190c04e82411d8910067188b9887fb38c45fb43f38a7e19721f8c53b16b10fbe12583d687cb030409d8f008197030409d80ca87c305ac799411d829204721eecb4d04262cfa1e7c4db070d0ec61b18e74875302fc5ac853f01790e9e044844101e5068e27083c5010a03cc29b844b0345064e0348901032624721cfc0bf16b20e562a280bc8727344c6ee812b1bd9064e0848193071907de0b3816b1a2107260e4849d03ee2c621c6c90b12f2063c491438781120fca1c1c9c70a2a38c21bbc98b1cfd0dd66888de516de00a445c437182b200021b7c3611b050db609e8147190d0dae1068cb286d308346ce4367841a34ba1b0c21b00790d7e1538b5286b72d9445c8b1886b3009c6ea42359efa08d406342ad83fe2d220a8c4dd1ad9045e1e1811681930544064425184a20ab207fcab501fd0d5623f8354851b323c14640278a0a009a1aac5310c410d4e73e85ef0b7a113a1a8c5e713210d260b2871b01e10d1664e821919490d0e27d83de867302e475a433582ae0cd416e84ab001a3a5a19bc02d00a2076c4314335877e137c115819f1c02027a199c16b02ce33d2192c055064a1f4a198c16b02ce2eaa08bc76b022e156a196c1df1a690c6605c8318865702ec2a38dbc85ff0bfc23b4329845201543808325939219542f186a91dda11d2191c4531cfa277a190cb251db62c8218fc32f1da90bfe17f8474863315141ef42b5911a0ad218bc16711690c5669882131a450c2e220830a856b143415a846e8627052412b8bd2861f2f940a48b98861b084c10b8d6a8617055c229430589ee3d0c1bc43039ba60154635430193063b7c4f542f9891e03ca17bc1ff15c50b26464816705910bce0fd8d8a85e32c945898adb15e204ac01e42eb841a2cb2162c2c516562c640b38af285d308345b642e7828a1272172c14904ad0b8e1028b38859b137c16642db87fe0e0c221847285b304f43f642d7843e35e216ac20717990b4e0788f1e85a3081464e42cd84561e8a162c0f1058909a617185c104d108b6396854d0a8612940f3822c8597050c0b680c11d6e19c435f42c99c121de2163ce691b490b16575816915d10b0e1098d24857f00fc15f42c184322f4a064c71b0192370c76142bf83d6158215dc363057608ba15ec10d01f10aee32d8238857307fc6cd4183877e384a083c5df1df2041c0c142b79eb6396c46442b5881a12cc1ca42b182d61b144c48256855b1544199866a837300cc75681390a06041c78240ff810a3be42ef8161074606e407f85028553082469a42a784ce052c5aa429f842a00f214ec20900790a660a287ec852f27ac1fd89ca84db39f44f54231939a09b4118861d0c1627ba118c26d139a275430189d2826304c40998313046109a61348361011203ca137c2e704dd0a264428288852b100c7ac4233846613a2148c59907c10a361e086bc8513057c16440b59ca202d213ec531056909ee13d8c671a82059c683427b81e230d40b48c268037006c07b4231801a08c2139c8e911e20bcc47e426f8e060ce41b040ef84de03bc4e1426f84de0c0c17c89be84df269c17989ae84db273471e89e90c0a272a135c32306420b34720424580a20ef47628245013909a62e182e284cf05ac0a5825684cb19d4339866d1c0e1bd212fc1ff1ab5096e10281fb17b10966245837684af11fc3cf40f182d603c2123c8530ca1009601284be846b102c1fe42238bbe057c1428323064a0cc417441f38bde054c21f80f283df3b4400041ed903a3aba0f1c8e500110056100801483af1e146564035840e21f2003c653006a001a065c0550195074e1ae818911dd073e76d8308838b2e9438d8b928387083c01e41c18cda391a0d9c34701f106c6101803c831b0d744e28189826a00741a58000830b09dc4d541839d32113a0bdc5d90ba105de2ef81610ab5056e101800882ab04341434135868e0d4a094c203000104760a1828a8007000c22a411780060f9208ac00306dd03fe001849681fb000c28f40f7800616d207ac003079d03ce00183b081d3138429a8ef881cb07fc69440dd862e))) (q (ReplayFast.packedGroup 6 0xde41f58262822701e402780510006049477984330ca6196c32385eb02260d8c4648ead047239d40a284db0012151427e848b03960e5c28b8d368227013c092811300f2000c34a82a91de6195c36586530cda0f2c16f8072824b013c001807910ae0a6401e411380f204940278003077e003404c8179022600f464c814502ce0d3a089c1250116058c0068ef30cae1b2c0898c95079601ca089cef30ca619b4219816d028a04b417e82f505de249c48c8e6d123901e6027800310ae04bc03c823f009e000c0068151022632645278ef30866196c1028c91038e325c1b18ead047204e464d849f1d39054616c804e825f3e2c03cc00d0116026405e812b00f206c40e38205068904ae0af8271064d01e604c808b017a000c0068079198a325c0138cc880f3003446481ff1925013e02782ad009e01e45b2820d16da03962a28e30809f039409780790006013c04c808b041a2cb403c80e1165103961068079001a2c1c0728b02809f04ac0b58033077e3e0458b849d1c623ab445a852b0c9a19140278b1f0dde1abc2f3847f056904be1068079001a022c04c812f160e0384581412f80f21a545af8b5b01cb022c04c80e080f3003403c80e5025e2d7c34a8b06825f0394097869516ba000c26e805506ca3e0473a8b14825f03940068b01001a087c0e38afa81cb083403c800d16da2c1c596812b1f022c6a03cc12f00f2194c32380e5011602640a880bd1d5a04e404c84031f02115c0bc82e70bbe07245924151825e01e4329864701ca02642a2808b1f02175c1784079825e194c33680e500f228045ae8b2702a215147c08289162a0b7c5a84151811602640a0c0bd04e904be730800281cb01e402a800d160a2c04072891b15f1039600681ff15fa15144fb89f50ca6191c7568107097901e602a800d0d2a0dfc5828afb00f2084457e4079801a1a544fb89f50a8a2be448d8657020e19dc585826715fd000e0b7807901ca000c10682091bba36ec00cc5df0529000e0b780e51f02000c0ff8dad1a9e145c1ba4003803205bc03c80e5077a3e042018349069e04e472287a908ae000c097812b028a34f410685df1aa504be1458205041a082467583930446340a072c00d03fe32d452e8a5b041a08246698075198101e60b78695001a071c1ff8ca7043e0e64669401982de0034584869516c22dbc597812b1f022c72006c08b0132003400c80d8808336ac3fa8dec803305bc00689c70966035c2068079065604bc07283bf0082194432686450dde381c3578141003208a416481511c6214ac2a0850f079e343a00cc00d01ae103403c832b01ca19443228e070d5e050409780191aba38c410f85411b5505061df816b045e365c00e4041801a0cac0208019011638c42a084ae81cb04bc006832b00f2051c00c8141070203920a0c00d065601040a082111b3d0506097800d06560f0403c8147138e19443258677028236b4009801d1c6205ac09581f308fe0a9c2628cf9033200040ac82ce8283003471885410282087c6f6414180f219443258677028e0f841098df0825f39a400640e59b0635841f08d8a803300341578e6700320afc08489c70976071c0728bed01ae39a420f8079001a0f040978393070e0df4099c0f709d504be03c81470ca2192c33b8219003a36b423f8c82803301e4072800d17da022400980191cd21f6c0fb82250f35039600682af001a39a403c800d17da19443228e07045608340ff8e891b55038636783951c6101fe23f812e80f301e4006851700fd036628b801e80f30abc00640758a8a041a035c1fb1a610036035800d0352071c0ff8078801b0264045807500ce01ac05e820d001a0f7c2a08d2f04223482035c20d01b20034035820d01b201d4006809902fa03843868f8481c3003452b40d980ea00340698099038e2ab46a4817d1a8501e603a8067001a022c04c8a6d14d234ac05e8d29072e09c40d34075801a01d4175800d00ea03642a289fb13f2041c1fc407580ea00340b78ab700f21e1403f80e503fe0504070407f83fe0d9a03cc1ff1a6101d600680791ef2151403a407980f2003603f8133001a01540e3878505c5003603f8247026600340e38785035600f410d8b3a801b04cc00682e9888207c60ac8724801b00341df831700fe091c09981ab0f0a2c6203fc247001a0efc03f813300a20c5c1ff81c70e1a151c1eb87a903e2056410681ab1a1d07c617481ab03e10ba6004821b0356360216bc43716b215145b3424785f601fa006c133001a002e1e1843b0e1e002a006c2470266051c0b7800d1bca2da41de816b069d00360b7814700620ee402a88b907fe071c3c0800d035622d468881650f8e05641b742478f0a04ce03f813305ae091c0b7805505f606ac6ec4247848e0b5e0b7807f0266374c16b841516b50b5e0b78dd3017610dc1ac8dd080ff05bc03f41b187b20ffc3c283a106f602f41a1844e80ff07fc03f417b87c2262448d407f8266051c00e817b00fe367c6d38dad0f0a015423f8e39169901fe099808b013201fc6cc8da30f0a02f4013407f8062022c04c8055117206ac6cd8cf507b20ffc0e387a91aba056403f417b802610ec1e180f30e1e0124099808b01320f640d6817b06d104ce0b781ff00ca06c4009813305ae0f0c21d80f3152e06b47a8817b82f6224216bc6510c8a381c0d881ff02de) (q (ReplayFast.packedGroup 6 0x97420480eb1aa5045666983291965037602a8017134a03740b784a90082375c6a68655072e060474d8e7b199903760e38115049600bc1cb83b9002e269476d80dd06ba05ac0c6818903a625dc7c1846b129104d629881b8822b071c00b89a51db600240b781150cae19dc03c8d9d1a8605ac1a38133198e078c77d413382ba3e2203cc6550d5201541dc839704f23924259840d00f1045636287d31a5e08a46a94079805e194c32a85eb0302229c03781090269005e00182db038e2fc400b8bdd0a2e2fe42a38f79177e2d645718bff005e0e5c362812f050e19545cd81090d5201e4701401785b6000c603800305b608fc0e38bf10132005c5718115019e2ffa08ac00302de30143fa86570d96195435481810cb21bbc32985eb005e14c411485e704fa1e8c259839b09b604545fc8397048639243c88372822b000c0b78c05077e0f041c78387081a2eb40b68470802f000c16d816f180a14c41148bbf002e2fe47348bff03723a2200bc00305b62efc1a6816f035607ac170803f180a14c411483bf145a28bc1c280550e02196432b86ef0cee06e45ff83c30876045426d81ad0a2201842f1841708f605940ba8139033206542fe860302121c1400b8d15037a198c24d82610266275a0bac3c30ab6010c08b80f7093605d20dcc6570d96196437783bf0bce11fc0b5888d0f4506ae001816f180a14c41148b5917fe179c1f4847f177d069e0968225132502ae00180ab034e2ac45e741a781560f0c55885231cee10ec0058b3d194a35cc69080b51af605461cb80cc818b114c1358ea88157000c0558bcf179a2ecc06285451ef238c456b8bcb0d8a19540c086a90e1a2f2409782431c92043c5c840c580062ecc0b5816f17a22f1411786530cae19b433b80c51722391c5d18ed106262f1a062c00302de2f445d98bc5045e195c3658f8117460f2c5e940ab8156031469080ab018a05bc6c38d811abe08bc329866d02a22cf405b833b009e33a47238ca482a302ac0628d8102de361c6af822f0ca619b436c81211ae62a24723812f19d20a346bd40c58f6205bc0628d831aea09d405b8d23167e05441578d7c82a31b1432a86a9030204bc1218e49194e043e0848748818b043c68b810f136a0efc1148d1b1a3e2c8401787f50ca619542a082af0bd606043548d1d048603147248397021212cc2068245026b109c0ec83eb04b2134a087c9b5021e2cec6b88d5d0fea195415781810d5235e41cb82431c920974084840d1c06328a087c16f021e05441858f811da239f464e8ca9026a0d740d2c5e708fe27420a8c1a502a239ec64241a59cf632720a8c22f0cae1b2c1e58e7b1951043e0878d59166e066c6bb410f821e05441578d5b033635fa0a8cb3313fa2ce4117828d0ca60704587410f82d604bc73f8b330ca6196433686b11c8e2c3c18585c706aa2d02055c10f017205bc18c8d87194a360409083390d9e35cc0558d7b1a4204bc59e833b19d2362423f82ca825f00dc1cb8154825b0cfc738823a82570ac400e412584a611d422285bb01e5044e161801c81d71fd400684b70caa178c25986a908ea0f242068e490e25036e1968d28819315542034079881a3922030c52b078611d42f1819680531374212401f8456137c71a8e60801b014411489c8800700340148ab10005003610681ff0052000c006800b00c23e0400f8b4b165a2d7c58d80331172018c16b401f813200a400181ff041a022c03c81ef05f6007c6d240798052000c106800b07860fba030c2fb196500a655b802900f200340ff82d0805301e4030802901922ac42a080db02de07fc07586451c0e39fc7308dad02d634c2075cf8f1d59036e045825b04bd0326157806080f301840b784a503d6150401f8d15034a386c42084e30cc90186106806101d607fc6978029006633dc20888b9058d018600681ff06d500a63c2820d1dce15040148b590571013e7538061049d00a60ff802908b2013c34a8d9d001a01e40b583bd019210cc09e826500320004133801c809f000c10c804e80f3324c34a8d28809f00a434a82210002087c79d8d58805300340eb4003841a000c01481ff00f2013c7c08cf6809f0264027802901b605f403c81130a2e3432089cf810005036e0018695005201e47c08d08800707fc001800d0116026406d8cb1192602f409240db840a00a4027800d0132083465281c7198e05f428b8cca80531c3401440c999e23e0465640298192036c0148f8102250496013801c822700a40ff804f00060efc00680991962324c362816b0ca60d3c76886470bd604aa06dc0c90052013c00183bf001a026406d81130d8a05ac329834f0c8e17ac0928f810257052c045844101c215641cb8cba824b032476880288227032401481131f020034102822d1921044e006830701923e0401440db81920a74014800d040a3e041168ca2805301e40278003077e044c06d8545053a00a414580f105a60d3c329813907a617ac19383ab0249036e06d811383fe01e4089800d190e022c04c80bd0255044e03c800d0a8a044c53382891919044e2a2804f05a6194c32385eb037103260ff8079001a03246788a6519161514144820919f903260ff800d01160264089812d019208b465640c981920e84138839507ad04b67c0800d040a3282089c00d1f0229ea03cc0790226036a092c4fd0916) (ReplayFast.packedGroup 6 0x35c20989c7078238c40938479070e121c0218159002901a6001800702de005c020c20117bd005e008816f00062adc00b8c0915ca05bc00185170a8e0f5c5e08bfb074205ac23f810d025e0ddc03b8bf2802f2adc003800309ba005c020852d0bce145c7698196808f0d8c1de883106e6116c356404180062f0a00bc011156e000c00b8ae70d8a194c3368e471762110400380030a2e151c09a81c70e4a2f4c0ac821d00e5005e0b58459000e05bc29685e708fe151c1804011800600440208ad1000e000c0b78b9d002e1b1432c86ef173e14b416640418022000c0208ab717250106001816f00222e745c780a1173d0046008800702de010476d8255008e329c57d84dd0a5e00342f38ca8808f084c00340418022001c19c8edb040e3272008c00300222e5401688d5000100460038003002201045c88047042e2e4a023c003038e2e5c00b816b1e3a02ec5688547080a1002020c0110082011c46a8c9c808f001c4d28121195a0d8c0b78cb509ba01144da84ab15fa08f46434041842e001a016c201000d005e0018b8e80230874003c01700220104016804707460f5477c8069000e01e4050827e80f3005c016804707aa00441d18ef900d20f0c0e14007802e06a4016804707aa004400383a31df237341d08e730526048402080b906ba06241e183c102de02dc03c8dd91bca00f45b78ccf072e061203cc007008e0e847398121005a0f040b780b7008201e466b8b751bc204bc6f54079808205ac016804707aa004400383a31df2373405c835d031201a40b783c31cfa026423f81a7013901a6016804707aa004400383a31df202e400083c1016e3b1c6e683c307420ecc0b78041013239cc00e818906ba39f411880a902ae01a40b2812d0136195c33b807908fe0b944c989cb13a2142c65a40798082001c01680b9008e0f5400883a31df20e841ae801d02de0f0c6e68e7d04620624054815700d20ecc1e080b71d8e059404d81211b362d2403c8da2815305bc02383c3000e004401683d51b9a39f402080b907463be41ae8189003a02640bc8333013b25f44bc860712f501a6228842300d2064c4848191071901ae1d584e309ca13e47ae40479d0a0042020c0470456137c00b819f03520efc0208011000e02ac0358051005a02e404e86530d06080c0fc800105ba39ec0b085df018901ae59183390a35011e003801702de00b405c806a8083001c05b802d84ea0046055802d000e05b403183f502de00446d88b4b1a5e33dc0548daa805b0044003802d015636945a580b70a4639743da8dab1a5e33dc0658cb2805b004400b802d03f63692016c0410022011c6d58007024236741cb816f1b6200b42208cf71a5e02a636286570d960f2c00e402d802e00b400880071ce632cc0aa8d2e808f004400381211b3a0e5c1e18e77087632cc0668d2e8083001c090801700820f0c023833707ce0e5c1258133198e04346a14047802e076c0168007024205bc6ee8ded072e254c6a94041802e076c1dc802d000e04840b7801107ae092c70c83970c720f9c76c8e07008e354c0b5804080232354003c003000e00442a385171ef22efc1eb8b5917f22b8c76983a117fe246c03c8bf10d2a1c945cd8139021a30f423f8c068023000c00380ab17b9001e0b780070a8a000c04c8f7900223e0476880a9173a0e7c001816f17822fac0a480ea815300447688f81000e15147188f7900062ac40548bfd17762fdc56f8be5061e0ac2054c0070a8a2ac43868f79000602a4570803917dd02a63868003000e15147bc8e311da602a45e18ae7026a246a054c0070a8a3de40088f8102560f5c1d18099156237243868ed1000638c4769816f002e06a42f384ff1cfa0a4c06e80a90272219c70d412b85660a8409184d881bb2b5456d8ad108fe1b42054c00301522ee45db814d171d02a6001891b056201e45f140118006001c00885451ef205bc04c839f07ae05e41d983a107463be40c0840302c603742298e7d025605d40018bbd171e0a2c0548bb68303001c2a283d707463be41d083b301323de41cf817900060044718816f0f52113c09c8e7d01d604ac0ba8bbd17762ee403c82d282eb38c400183310fc204d40578bef00f20ff209ac00317ea01e45fe412b813205e40018ad515c22b9c19880ae81d7000c5728c0117822fac1588c08802315140df869507fe0f5c00887a9020e058a06ec00317d62b945ce8baf0152300201cc0791cc1001e5588003000e02ac5da40078072001c0b7800301562f6c0b5835d0312007423f85e712f23b7c4e840a1845e08a409a4039800605bc5ef800717d6083c00b400782de005c0018099000e2f040d880191da22fcc5ce8baf00720abc5fd819f1021001e001809901ba2ed40d88007055e2eea003c0031da20a2c00c8b8f01822ee41b18229002e01545588bbd01e2001c05040dd800602ac00c8ed117262e941578bd901ba2ac45ed40dd818204ec55540ab83f6005e05582db01d6037400b89a502ea2d2c6d28edb016a05b469780091b5633dc09f812a82eb0c2476d801682db0a3408ac3c108f103ae06e8017134a02dc450813906761ed41fa8d0d1b4a332c0608523044a3b046f140dd802e26d400b89a501ba073c5a540dd81ba2d6429581c70a76092c00b89a5072e0f0c0428e771db610ec197811701e618e40ab84db022a)))) (q (q (ReplayFast.packedGroup 6 0x31da013c00316b20f7c05b8219170d005e009852f0a62005c00fc00318fd005e001852b07be02dc1eb8531171a37342ef81ba80273dec0098003017e02dc5bf83c31d0a083462a4013803a000c62983bb0a0a179c618847f002605e4611816900fe2614608840306a5004e0018c311f020cec6088b7f028e003473e85f5109e17bc1fd8ecf05361554000828f01dd00364b1815906ba06244e8400783d20a02001c02d001a001c00180130052005c04b80451e89005e00680130052000c69689b51692007c658801702ae058467a80270079007e73d80028027000c1d68049003e004c5ac401f8056007c1f58035005e0e5c18f40358006001c29180348057012421d83c30006001c0b78523002e048400f80551cee021426e8099195a34a45a2810d16b214ac009801d004a107c20e823703a2243c051890c804f050c060810d0306009c32980710cda00ac17683e4803f007c014c8d50005009e0b386e90305009609280f2803f2d640248007000602d46958523168e39dc657808509da004c1f58e2b19e6055c10381171db6356a009c3c3000602fc003816f016a10ec73b808509da37cc3b58f3100960bfc07b808f0bc2040c20b83110aae16ac119802512961352001c00d0006009c5ed801317b216a436740138006009c0068bdb00162f5c1e1843b000e005c26e8b590a56004c56c839704560c92009c003001a009c5ed8007002e01545ac843b09ba00e400984d10996018420e82071be61dac2e98bc48027000c013800d17b6001c00b805500162f5c5da801d16b214ac0098b9306c6287c51184dd077e08ac1038e61003e27245e286530caa12cc25a85e503d60e9433685eb0d56135424580288073009c00a80068027000c013800d17b60f0c21d800709da02642058765176a004c07b80cf0f12093a014c007006e00347b183790b920fb406185530c5210e40fa83e4804f003400182fb004e145c5fb4027801a000c17d8007004e2fbc0e382d4804f0bec00b800d0006151c7bc803915c1005e0b78003002e2f7c001816f001a0bec6004017801a05bc46a8dad024239dc21d83c30a46367c65a8b4d016a34c40a88da68023171c7b1801c801b00b40068011004e00a400b80030d2a3e045d38bb90d8a195c36583cb17e900a60b780030d2a2fca013c0270022005c006816f000600a41a485470a2e10145fd4029800e0d8c00b805109ba39d40138011002e00340018f810692151c28b84051751009e008801700a20034003816f00062f7c34a8f8109ba2f5c1d88ba4802f00440068695005a0ef4003816f00063e0400b8add15ca2b4c1b184dd08662b5435586c907962b9a00bc00d1f02000c34a80d308b2001c0b78099009e05e405d81c517ae2f7c21983630472196c1158894802339ec006c01711aa00440138037000e0d8c00b83bd0082137402f800d003a14b402380f1051600a441e8f47000204e4372869b1db6093418240478082003400e85e700be001c26e8011004e00dc00b845902de055c19d844102da012c5918ec71a560fac1cb80470645003602f8007008213740138363002e0ef4276852f045201a42f387a3001a1bac355821303be10cc145833b064101a602f8007008213740138363002e00441de806900e601e4078802880f3017c0138017067605b459882411a9501a60038edb0225017e003804109ba009c1b18017010a00441de816f013205ac1ce805f0a5e08a4050822f01360aec32c82131db610bc3778ced03ca05b411b807880bf005c03488a1003a11fc02085e702d611640b7809900be0c2c73e80af12c605fc2448f6513a2063c48a405f802e01a4450801d000e009c1de8011008213741b1839d02d6021422c816f013205e458880af025e17bc0a985bd00be33ca034c041002e05841ae809c8083009c00b80690082007423f89b502de005c0088b4d00a204340978c3d1b4e04ec0b68cf880830104003816f061a01a402080170022001c0b7816111420f740cd82f280d30104003816f062901060b78041005a34c2020c0171db60d740088459013205ac0c4802d003a000423f814912f23bd44a64027804e01a400b800709da048402080891db60d7406d809d88b2001c0b781890136007400085e70b9611fc4e88e7d139d026e00380a1084102266bb8d1b01423562013c069002e05bc4d280b9024235dc68d80271ae901a600b88d5008201a4003407786720eba034c213002e048400883bd003a34a403f816b066a33c2020c01702de026402088a107ea04e40348d451b3e0c0c0bd8de080d3048400b4041802e0044090816f1a8a367c5b0819b1bc100a6145811d1079005e00b800702de000c0208069002e001c00184dd045600a42978077177601544e485e7178501de0038011002e01a4014852f00ee11040448003045602640b7823708b213b40b58e890142196437781e500f20aec04d80bd11a606d40bf8f65038e23040868adc8137000c3c28bf480f31164003816f09da119422e899d12da267c471810507aa0be420d4029800608ac0038bb51d1219643778029003901de115809902de08dc22c817901e225b404c845902f203c43ce83bd000e000c04f86590cb61bbc11c843308ba07945d24069802e0ef400380990d9e38c429580bd138e12cc03484dd00ee03c41158e3680ef001c04c86cf017a) (q (ReplayFast.packedGroup 6 0x1e604b8d8500f23dac00e867d0422300a04bc0b31bce031460180b916e2025c66881c71bb629dc6a840c5818a387c03c40c580f2031433e8c02818b151c00e854109ad02e67bd8078812f02e46018097041a37ba05ccaa900f102ce03c86cf016602b400e8c0309ae025e03c83c71d09020604080110359020602f81b880cb31941ef805f0179012602f80f6806b0564134402d824e2d640db802d03ba01240328f6b032d00b60938c65006a08fc15182a5047600b40dd855f0bee049c2f385310102268a049c05f002201fa031c10d012d017e02f84e1078a0e9c558809300be14dc4da806301a602e406580c511363a9444480d1023a05540238133024a04340d940d182f2034c068814904ee246406d88e70589036e1ab8189127503460bc8001025e05fc01e810d027605a407c82491249032e0d1805e818b211c02f40b98126017c0d1889b0142080c027409381d2017e02f80cb0302024c44d80c48127032c031805f012602e4055818101820d1c4da81ad021a2ac406180f902ae05aa065c05f015626d40d6806302c205dc06185df1da2115c0b583eb0679024e02f80931d6a0602049c05f01260316101805480c72ac40318537018a03440c940c580c614dc06280d1031d03160318537078a138422c80cb03460e9c77c819102f20614137813f018903460d18f888197057429b8f88818b05a43a6406380be39ec066405f8632141411b82db1cf60314031805f022e177c0b0855b1da2011c027817902aa04ec48b405f83f6017a062c05f05b607f40fd812480c7089c02fc05f05b604ca02fc5410252066407f404587460f5a008c8d509ba1414042812100be00440ab815d008a026c0b38113031a0d8c0868995011e0f0c21d8063004a03140394045802205840228217014101160228363002205740b0815700be1374042821702fe061408680cb132a00f2065c505078610ec0318025015203162068097872e07b412140458022058409081fd0145004600888d5012e0114100813280bf004446a89b5023a066c76d8217025d004646a8011024207ec04d4039815e027a008c8d50022084c089401189220d8c26e803907660e841e183c11ce6017c1098073011e06341cb839d1c4e08740b386a100023b3c23e801080bf26d402f4039936a00e402fc213033500e6109803900e6014c1cb8e270d46190c73d8e9b031900e600e8505010a02d40b6817903e6023c06881668047008c17d8ab10389008e01181c701b6017c07b802f0072145c2a381bd02a20f5c0298397074203143b2844f037e0fac3d78e9a818b008c01c854707ae0e8c41580cb037a03140b7810301e203ae296847f0bce09b201cc05f01ee06f405e803880bf03140b7810300be076455b81bd01de009c078834d05c211fc2f380eb13a207cc1ea88f081d7040c06280f10bce06f423f802306ba07843f883fb130a05a40ba84411d9e0564098405f82de017c07b8103004e2adc2a081c481b3114418d844e80bf008c0e380db005e019c0de816f0072040c05e81e70a2e0bec2a38151018a0f5c0298397074601bc4c6882b0c7618e406586a501ce116c49f40398046071c06d86cf017e054406280f1072e11fc479402380be070c0de803901960bec2a3816f0206031401180db01e211fc2f3852d07fe0d4c4f5403980461c3406d4023804605bc081402383920bec0e48023156e03da011c0230196137406281bd01b2054402f8053072e389c34d86a30682190c0ba8e9b1f0206fa011c0c50a0a06f40e480d902a200e40758545020e3de40a980f7072e03c42f3847f0696008a0e4c0d902a207142a081c902de009c08141c981de03dc05e83971c1623d4081853101e1071607782010195036606c805f156e070e0fd80ee8007000c7b041c1800628f20dfc00316ed06f60018b7a8377000c52141b980062bd20d6c00315ed06ae0018c708353000c63441a7800631520cfc0031871066e0018aee8333000c51c4197800628ea0cac0031835064e0018c188323000c605418f800630320c6c003182106160018c128307000c63941818006318a0bfc003184905ee0018c2682eb000c5bc416b800630b20b3c003184505960018c2882ab000c610415380062e020a8c003170905360018c168287000c51f413580062902099c003187d04be0018af0825b000c62141258006310208ec00315d9045e0018c0e8227000c6184105800630d2081c003171503de0018ace81e3000c5c640ef80062dfa075c003141d03760018c2a81b7000c5c140d780063052066c0031839032e0018b88818b000c5c340c3800631e2060c00318ad02ee0018c808157000c61d40a980063172051c00318b502860018c32813f000c636409d800631aa04dc003189d02660018c6e811f000c62940898006319a03fc00318ed01e60018c7a80e7000c6284071800630da034c00318e901860018c7c80bf000c5be40558006312a028c0031891013e0018c2e8097000c62240478006311a020c003149100e60018a0c806b000c525402d8006291a015c5e7077611fc236402787be02ec013802b07be02ec014402b80062d6400b80130a0a00b40158b8d069a179c23f8296805b000c5bd802b816e0f7a014c1ff0025009e00183df016e2d640098b87004e00a410c8c768053177c14f402780062d641eb80271b9a) (ReplayFast.packedGroup 6 0x15e02b800280ab009c64e4051814a000a027c02717b501360138bde8097009c5c94049804e2f62023c0271769010e056800280830f440014039878e000a015c027003a009c01580390242071c0b78d61043e2f7a01cc027095a128c0b78db08057000c01384ad094600d41e38695007232cc0058dab0056020467b4039804e00d409081c7041a2f1434a8b93043a00040058bdb00560ba45d24035804e000c01a8037015a2ed425681c709462ecc1098bbe806f3ae40014035804e1c340e381ff1a2e087c6974031800600441e3843b004900a61dd85e708fe1dea002c13d0009009e7b58002802b0f6c00a83908047038c1068100803f0044001844703aa05c41e886d301ea18fc2f680fd09ce05cc01a8042802f005c00dc67d0005005e04883671769004e72880028023021c001c003041a0042001c003080600b400983c3156201542058df3003e047c00d80c90bc1004e0b780110116000c34a801300fe0224061854104ea0abc01380bd00920262009c0031f0205e40b7801108061a5400b808300260d4c01480230062009c0578541003d00c605d809d056e05aa014c01702de000c7c0802302d2046c026816a8047000c0418031033d005e008808b00063e0434a8045002e09ec014819f01c2150401180708053000c34a8f81002e09ec0228011011605a408d80e10a820594011c17d00c9005e0b78041008a000c7c08179080600440458695002e03842a0835300ca02a40be80390209005e00880031f021a540cf81a901ba232409e864b0cee005c0af800904ae007a00bc0110116000c4618f231f1100460018f810806008c02f87b51cee02dc0bc801100fe067c06e816902de01041a980af003d004600180230f6a02dc008816f0081000e0b780170006071c09083ff009e008c1cc821f033d000e02c804b002e00a401681c702420ffc095802306f60e6425384990d22000c08b821f0329000e1ff83990242008c0e380370006086c09b40038006014201bc72507fe0e640e3815900c200dc028804702aa0d941db8f2e80c30484102802280b31e1400b404b802e1e14020403787fe071c0258ea31c61005e01b80170a8a018407280a900b20e5c7bc804480b3017c02c8022802f00dc1f98061006e005c0348023134a0ce4055801102b60142034c51700e22adc024c17d0091018600b8104806f005c01b8113012e008c0cf81df0426028476d804e806f005c018c05f012e008a00bc0170062018401b80750329018601b8195029e0334026c541004d00de0b7818d019a00440424031956e011401880170a2e05341cb805911aa008a00bc017156e005c1f98041005200c403580170a2e011446a802302fa026401b804502fa1df40b24037806200a403b802302fa06ac2a3804d00d203ac767401780d600c40148017006e1b3c05e816d02de0104008809301ba00ac00f403782de01140148041006e008c53b81ab043201ca01bc011012606ac0d38053072e3a6c31d86410cda1ac472380dd0616171c1aa801e802f01ac0188029006e02340b78017004622840b0806100220c22030c0610416060200bc08d043202340a38ead0c9619dc32686b102de01fc03080170136007a046c16f002500de01b802907ea008c0a3808d0c8a381404f808f0026391c1c1838702cd027e1fa80b880d700c40a7806b00ea027c009c0130181027e03a814f00be008c2a083d7004e37342ef82150301026e23f834d0bce067431181090b4610ac21683e308360aac0f085f513a101d602f814080d7017c01185451c623de40548a77008900c601881a900be00a406b806b0046011408681470382065c04485411d0a01941d180751056028c04f80b508fe0d2c3ad406b8352017c01181470382065c044814f013a009c2a2806b013e11fc01585e702f6003476883a70be639f41fd80a307aa09ca018c0d7005202240b7809d00221374011814700620314022810d011a0014325817b0cee026c04f822101d602fa04dc5470136119c04f40c58022008c55b8219013502fe76780a2812f07fc08940298052008c291805582de0152014c16f017e011421b8ab10052025c0604029817e011421b8028817f019c02a808b0751001600285ae817307fc01140a9828604d402f80230a8a01d405483d7074620ac10d804a816b3ab410d812c810b0864011405580160f0c020804500aa0bec558819f035202fc21d80bd010a02d473b802503560654031c40d00c501561e187e500820044067404d844202a2020c04100462354060804d00aa3b6c0c0805f042e0182026c05f00c2235410980c0808302e40608045008203140308545019602740268055043629e40c040cb8172030402280c500c2022c0be80e10305031606080cb018a0272065c1c7040e0152062c17d0a2e060a05cc08b047e02e406780c28173025c10a8181047e022c05580bb017206c404e40b9856e3b440b5409784320182040c44103e20682022c0810172025c56c8201008902e61068045812e01145a5808105ed025e2a38f69009302040118097008b02e4022828305b60472022c0b9050601142a08048808b1504022404980923be40974049818a086c02440c5850602e62a080648167021c1e380f28103020405680b2810305bc04040b39d7238740404097841a06e2021c43b07861c3c3b583e30085))) (q (q (ReplayFast.packedGroup 5 0xed42d283890c4e12042188290803300d41cb801b008600343238019009623247c38074803317ac3238035072e006c0178f81003223247568975039604e40a583eb09160004063802100e6087c038401980363e04021800d00d6006402780a3014a17ac01a8397005e00b4056809f086a00f200ccf81008601ac3368433007a006416f8000807b027c073803182de013200dc00d00c2021c00d8f810515006e00d816f00ed006e01a839700a6006c04884330086011c054802d0062191c2f580e71d5a072c04b8145091608d40004031806a0e5c029801b01220ed4017863b0d4e01b408783888037010c023803508763d7c0b786a700ee24fc2068030801b003400d8037008601e401e809080f3014c01a839714ee3a6c02786390d4a00d453b8053072e05bc0188f67009900f65588016803700dc006806500860124558820d0131003600d80370086012403081470ca219147028e470142018422c803902de007403480b708fe179c006401b803a006c01a839708b200e40b78e85016e00f453b847f01aa013201ec047041a025a01ac00b0056026c01b8043041a023a015c0391d09009e0af84bb07ed002e0138205006a00ac03c834d01021e14022802703b600e434a802d024212b425184a7093205bc1ff83d700160d4c09584cb099a2ffc10e8691130e036401e40798102002c03c40818056009c09084ad094602041098c06810300ac3c28045004e048425684a3006a00e405d8081016502ee01a847f08b200ac3c28045004e076c01c8695024212b40b783ff07ae0d4c5ce84cd06a102ce1a682bd04262eb2013c695005604840e380350f0a011401c80bb004e0d340598b91057a02045d14027804e00ac09081c7058102ee09081c70166002c5e640b380560864013c4ad0946071c013800b1b01009e01a802b095a128c01c81c71b120d3434a8ca50f0a011415e808119d1005601380148047009c0114017804e005a001c0b30005009606f800280230044012400d804e003205cc02706d902de00881f2816b2034001405b804e016a02ec02700b902c601381b48003009c000401d804e0072057c3cd000502b62468002814f029c00140ab804e36c2054c02714dd02960138a228147009c50f40a1804e33ca04fc02717b902760138cb28137009c6ce4099804e369204bc0271a5d024e0138daa8123009c696408f804e2f5a046c0271449022e0138a9c8113009c6d64087804e324a042c0271961020e0138a5080ff009c65a4077804e34c203ac027190d01ce0138cf680e3009c672406b804e2e92034c0271b4d01960138da280c3009c695405f804e32ba02cc0b10005) (ReplayFast.packedGroup 4 0x112014c03f0089009e02b80448047009c057401180820042010c0230029007e01c83d68037015c03d401980ae01f200bc0431c59003e01c8e85002d003608a802d0909000e3678001806e010c00d80030092003402f8039006a3e0405088c90c8a1abc0008e8501310006006805f1f020284201816f003a01a4014822100ca073400040038036010c0068035005e00e4016839700a6006431d86a700da01bc08481110216076400780030806007c027843b039a02b46f98021081a3abc018402188ea0464214401f80a600d41cb803c800707640078f81006a0e5c0ec800f0806014c1b1801f0006114426d81391a0a061c75680fb0af2191401085ad1d5e1a3c1c5401f887607640078035072e011c245801f1a0a06bc09c813d10ea01c2023c043006a03ec09c814b01da115c00082850bbe02c200fc03500a60e5c00f803d876a1d241c4401f8af200d41cb85ad1d5e05bc044400f80a600d41cb80430096020c00f80750172232468280fb0c8a0fac24585791c0a003c21d8085076a0d047908389090616c4148400f8086012c228844f02c60c742ef800f013a087c02a401f806a007c351864f1d5a052c0008ed1041a027200fc039074e136c220803501060e5c1b18975039615642bc8645004202142d6801f1d5e01fa010c57900a6)) (q (ReplayFast.packedGroup 3 0x2bc00c84bb0d7602ac26f8005001a0564039401983fe024a008c039004e00bc01f802900360142003c0150162008401a80110402007c0b78019005a00e40468001009a007400980b5004a008c02780b70832001c01d803c802305bc01b80210072027c0088bff180a301c05b8227069a11fc2f381a504a2268201ac021003200540588109021a3b8402e4019805e00da008c0210162006421d800b00b600541f88c050026102c5fc805d00c6004200cc029005e00d400c403f8072009c01780a6807b179c23f8914803700640c5801a8077019c091401b8036011200cc019008900d60f58044806300ec022402f80b2) (ReplayFast.packedGroup 1 0xac0008043002e00c400182010002010c00b8031000602540fe81610011000600381ff01620054005805b000e00cc106802d01160044000800f0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23614 : (runProg 6 (evenMask 217) (s23614,get4 s23614 0) p23614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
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
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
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
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h38 h46 h52 h80 h85 h104 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u110 (R u104 (R u101 Z1933 101) 104) 110)
  have u44 := (R u108 Z2223 108)
  have u112 := (R u110 (R u108 (R u104 Z2472 104) 108) 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s23614 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4428,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 (R u21 Z1099 21) 22),Z5992,(R u22 (R u21 Z1099 21) 22),(R u22 (R u21 Z1099 21) 22)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z7029,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,Z3269⟩,⟨⟨(R Z192 u100 100),(R Z4650 u112 112),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1344,Z6362,Z1344,Z1344⟩,⟨(R u57 Z2490 57),(R Z7172 u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3515⟩,⟨⟨(R u91 Z548 91),Z4904,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1512,Z6754,Z1512,Z1512⟩,⟨(R (R Z2804 u86 86) u102 102),Z7350,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3866⟩,⟨⟨Z776,(R Z5276 u100 100),Z776,Z776⟩,⟨(R Z1762 u100 100),Z6890,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2974 121),Z7558,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4476 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1115 22),Z6054,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u108 Z2259 108),Z7054,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3288⟩,⟨⟨(R Z326 u5 5),Z4690,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1382 91),(R Z6489 u128 128),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u116 Z2578 116),Z7205,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3639⟩,⟨⟨(R u108 Z611 108),Z5065,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1550 u86 86),(R Z6779 u80 80),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2850,(R Z7408 u80 80),Z2850,Z2850⟩,(R Z3996 u8 8)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z5571 u112 112),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 Z1895 101),(R Z6917 u80 80),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7651 u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4530,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1202 22),Z6136,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z7084,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,Z3357⟩,⟨⟨(R u1 Z411 1),(R Z4737 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1399 27),Z6590,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u116 Z2674 116),Z7246,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3721⟩,⟨⟨Z676,(R Z5131 u112 112),Z676,Z676⟩,⟨(R u91 Z1597 91),(R Z6805 u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 (R u104 Z2897 104) 116),(R Z7448 u80 80),(R u116 (R u104 Z2897 104) 116),(R u116 (R u104 Z2897 104) 116)⟩,(R Z4030 u8 8)⟩,⟨⟨(R Z932 u86 86),(R Z5671 u100 100),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z6944 u80 80),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u121 Z3149 121),Z7702,(R u121 Z3149 121),(R u121 Z3149 121)⟩,Z4300⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4584 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1251 u86 86),Z6246,(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨Z2389,Z7125,Z2389,Z2389⟩,Z3415⟩,⟨⟨Z481,(R Z4783 u8 8),Z481,Z481⟩,⟨(R Z1494 u85 85),Z6726,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2729 101),(R Z7298 u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3789⟩,⟨⟨(R u110 Z717 110),(R Z5175 u112 112),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6846,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u121 Z2942 121),Z7510,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4080⟩,⟨⟨(R Z1013 u52 52),(R Z5778 u100 100),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u57 Z2067 57),(R Z6981 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z3206 u128 128),(R Z7768 u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩,(R Z4394 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4444 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 (R u21 Z1103 21) 22),Z6022,(R u22 (R u21 Z1103 21) 22),(R u22 (R u21 Z1103 21) 22)⟩,⟨(R u110 Z2161 110),(R Z7036 u128 128),(R u110 Z2161 110),(R u110 Z2161 110)⟩,Z3273⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4658 u112 112),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1353,Z6392,Z1353,Z1353⟩,⟨Z2537,Z7177,Z2537,Z2537⟩,Z3568⟩,⟨⟨Z565,Z4926,Z565,Z565⟩,⟨(R u22 Z1517 22),Z6762,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2813,Z7359,Z2813,Z2813⟩,Z3880⟩,⟨⟨Z783,Z5370,Z783,Z783⟩,⟨Z1787,Z6898,Z1787,Z1787⟩,⟨(R u121 Z2978 121),(R Z7565 u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R Z4162 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4492,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1158,Z6066,Z1158,Z1158⟩,⟨(R (R u108 Z2272 108) u112 112),Z7059,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,Z3321⟩,⟨⟨Z352,Z4710,Z352,Z352⟩,⟨(R u91 Z1387 91),Z6514,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u116 Z2583 116),(R Z7214 u128 128),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3645⟩,⟨⟨(R Z639 u5 5),Z5072,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1554 27),(R Z6784 u80 80),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2858,(R Z7424 u80 80),Z2858,Z2858⟩,(R Z4006 u8 8)⟩,⟨⟨Z883,Z5595,Z883,Z883⟩,⟨(R u101 Z1899 101),Z6923,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7659 u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4540,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1216 22),Z6164,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u101 Z2322 101),Z7092,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3375⟩,⟨⟨(R u65 Z437 65),(R Z4755 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1403 27),Z6678,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u116 Z2682 116),(R Z7256 u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3752⟩,⟨⟨Z683,(R Z5138 u100 100),Z683,Z683⟩,⟨Z1621,Z6824,Z1621,Z1621⟩,⟨(R u57 Z2915 57),(R Z7458 u80 80),(R u57 Z2915 57),(R u57 Z2915 57)⟩,(R Z4038 u8 8)⟩,⟨⟨Z936,(R Z5732 u112 112),Z936,Z936⟩,⟨(R u101 Z1995 101),Z6949,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z3169,(R Z7726 u128 128),Z3169,Z3169⟩,Z4308⟩⟩,⟨⟨⟨Z161,(R Z4596 u112 112),Z161,Z161⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6301 u80 80),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2401,Z7134,Z2401,Z2401⟩,Z3437⟩,⟨⟨Z506,(R (R Z4842 u8 8) u112 112),Z506,Z506⟩,⟨(R Z1499 u85 85),Z6732,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2740 101),Z7317,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3816⟩,⟨⟨Z728,Z5190,Z728,Z728⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6854,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2946,Z7519,Z2946,Z2946⟩,Z4100⟩,⟨⟨(R u116 Z1030 116),(R Z5847 u112 112),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2112,Z6989,Z2112,Z2112⟩,⟨Z3221,(R Z7795 u128 128),Z3221,Z3221⟩,Z4402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4458,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1107 22),Z6034,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u108 Z2197 108),Z7041,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3277⟩,⟨⟨(R Z295 u102 102),(R Z4666 u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1357,Z6452,Z1357,Z1357⟩,⟨Z2560,(R Z7188 u80 80),Z2560,Z2560⟩,Z3579⟩,⟨⟨Z582,(R Z5005 u112 112),Z582,Z582⟩,⟨Z1532,Z6767,Z1532,Z1532⟩,⟨Z2830,Z7390,Z2830,Z2830⟩,(R Z3976 u8 8)⟩,⟨⟨Z790,(R Z5402 u112 112),Z790,Z790⟩,⟨(R Z1813 u100 100),Z6903,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2982 121),Z7638,(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4178⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4510,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1194,Z6094,Z1194,Z1194⟩,⟨(R u37 Z2290 37),(R Z7070 u80 80),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3335⟩,⟨⟨(R u104 Z386 104),Z4718,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u91 Z1391 91),Z6523,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2592,Z7233,Z2592,Z2592⟩,Z3666⟩,⟨⟨Z666,(R Z5108 u112 112),Z666,Z666⟩,⟨(R u91 Z1580 91),(R (R Z6792 u80 80) u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2868,(R Z7432 u80 80),Z2868,Z2868⟩,(R Z4014 u8 8)⟩,⟨⟨Z898,Z5602,Z898,Z898⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z6931 u128 128),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u57 Z3123 57),Z7685,(R u57 Z3123 57),(R u57 Z3123 57)⟩,Z4262⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4548,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1235,Z6185,Z1235,Z1235⟩,⟨(R (R u110 (R Z2377 u102 102) 110) u112 112),Z7109,(R (R u110 (R Z2377 u102 102) 110) u112 112),(R (R u110 (R Z2377 u102 102) 110) u112 112)⟩,Z3382⟩,⟨⟨Z455,(R Z4766 u8 8),Z455,Z455⟩,⟨(R u91 Z1423 91),Z6714,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u116 Z2691 116),(R Z7286 u128 128),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3757⟩,⟨⟨Z703,Z5145,Z703,Z703⟩,⟨Z1628,Z6829,Z1628,Z1628⟩,⟨(R u57 Z2926 57),(R (R Z7482 u80 80) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4046 u8 8)⟩,⟨⟨(R u91 Z967 91),(R Z5737 u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1999 101),Z6957,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z3184 u46 46),Z7736,(R Z3184 u46 46),(R Z3184 u46 46)⟩,Z4374⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4616,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6310 u80 80),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2408,Z7142,Z2408,Z2408⟩,Z3449⟩,⟨⟨Z510,(R (R Z4852 u8 8) u112 112),Z510,Z510⟩,⟨Z1503,Z6737,Z1503,Z1503⟩,⟨(R u22 Z2766 22),Z7333,(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3830⟩,⟨⟨Z765,Z5231,Z765,Z765⟩,⟨Z1726,(R Z6877 u128 128),Z1726,Z1726⟩,⟨(R u57 Z2950 57),Z7526,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4114⟩,⟨⟨(R u22 (R u21 Z1043 21) 22),Z5954,(R u22 (R u21 Z1043 21) 22),(R u22 (R u21 Z1043 21) 22)⟩,⟨(R (R Z2139 u44 44) u46 46),Z6998,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R Z3259 u128 128),(R Z7852 u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩,Z4410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4466,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1111 22),(R Z6042 u80 80),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u108 Z2205 108),Z7048,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3281⟩,⟨⟨Z300,Z4680,Z300,Z300⟩,⟨(R u91 Z1378 91),Z6474,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u116 Z2570 116),(R Z7197 u80 80),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3620⟩,⟨⟨(R u108 Z595 108),Z5060,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1539,Z6774,Z1539,Z1539⟩,⟨Z2837,(R Z7400 u80 80),Z2837,Z2837⟩,(R Z3984 u8 8)⟩,⟨⟨(R Z801 u8 8),(R Z5547 u100 100),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u37 Z1879 37),Z6908,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7643,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z4190⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4520,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1198 u85 85),Z6124,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2299 u46 46),(R Z7079 u80 80),(R Z2299 u46 46),(R Z2299 u46 46)⟩,Z3351⟩,⟨⟨(R u104 Z395 104),Z4726,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u27 Z1395 27),Z6558,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2618 u52 52),Z7238,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3712⟩,⟨⟨Z671,Z5114,Z671,Z671⟩,⟨(R u91 Z1590 91),Z6797,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2889,(R Z7439 u80 80),Z2889,Z2889⟩,(R (R Z4022 u8 8) u112 112)⟩,⟨⟨Z924,(R Z5636 u112 112),Z924,Z924⟩,⟨(R u37 Z1971 37),(R Z6936 u80 80),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z3138 121),Z7694,(R u121 Z3138 121),(R u121 Z3138 121)⟩,Z4280⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4564 u100 100) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1245,Z6223,Z1245,Z1245⟩,⟨Z2382,(R Z7117 u128 128),Z2382,Z2382⟩,Z3388⟩,⟨⟨Z471,(R Z4776 u8 8),Z471,Z471⟩,⟨(R u91 Z1427 91),Z6719,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u116 (R Z2699 u100 100) 116),(R Z7293 u80 80),(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,Z3780⟩,⟨⟨(R u110 Z707 110),Z5163,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R Z1654 u128 128),(R Z6838 u128 128),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2933 121),Z7502,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4060⟩,⟨⟨Z989,Z5751,Z989,Z989⟩,⟨(R (R u104 (R (R Z2059 u100 100) u102 102) 104) u112 112),Z6973,(R (R u104 (R (R Z2059 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2059 u100 100) u102 102) 104) u112 112)⟩,⟨(R u110 Z3201 110),Z7761,(R u110 Z3201 110),(R u110 Z3201 110)⟩,(R Z4384 u100 100)⟩⟩,⟨⟨⟨Z184,Z4634,Z184,Z184⟩,⟨Z1328,(R Z6339 u80 80),Z1328,Z1328⟩,⟨(R Z2431 u112 112),Z7165,(R Z2431 u112 112),(R Z2431 u112 112)⟩,Z3508⟩,⟨⟨(R u27 Z531 27),(R (R Z4876 u8 8) u112 112),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1507,(R Z6749 u80 80),Z1507,Z1507⟩,⟨Z2781,Z7341,Z2781,Z2781⟩,Z3859⟩,⟨⟨(R Z772 u80 80),(R Z5261 u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1737 u38 38),Z6885,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2954 57),Z7534,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4124⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z5970 u80 80),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u108 Z2145 108),Z7006,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3265,Z4418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4432 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 (R u21 Z1100 21) 22),Z5993,(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,⟨(R u110 (R u108 Z2156 108) 110),(R Z7030 u128 128),(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,Z3270⟩,⟨⟨(R Z193 u100 100),(R Z4652 u112 112),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1347,Z6364,Z1347,Z1347⟩,⟨(R u57 Z2493 57),(R Z7173 u80 80),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3519⟩,⟨⟨(R u91 Z554 91),Z4908,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1513,Z6755,Z1513,Z1513⟩,⟨(R (R Z2805 u86 86) u102 102),Z7351,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3868⟩,⟨⟨Z778,(R Z5294 u112 112),Z778,Z778⟩,⟨(R Z1763 u102 102),Z6891,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2975 121),Z7559,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4144⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4480,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1148,Z6055,Z1148,Z1148⟩,⟨(R u108 Z2265 108),Z7056,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3289⟩,⟨⟨Z347,Z4692,Z347,Z347⟩,⟨(R u91 Z1383 91),(R Z6490 u128 128),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u116 Z2579 116),Z7210,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3641⟩,⟨⟨(R Z612 u80 80),(R Z5066 u112 112),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1551 u86 86),(R Z6781 u80 80),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2852,(R Z7409 u80 80),Z2852,Z2852⟩,(R Z4000 u8 8)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5583,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 Z1896 101),Z6918,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z3052,Z7655,Z3052,Z3052⟩,(R Z4226 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4532,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1206,Z6150,Z1206,Z1206⟩,⟨(R u101 Z2313 101),Z7085,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3359⟩,⟨⟨(R u1 Z415 1),(R Z4751 u8 8),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u27 Z1400 27),Z6594,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u116 Z2677 116),(R Z7247 u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3724⟩,⟨⟨Z677,Z5135,Z677,Z677⟩,⟨(R u91 Z1598 91),Z6818,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2898 116),(R Z7450 u80 80),(R u116 Z2898 116),(R u116 Z2898 116)⟩,(R Z4032 u8 8)⟩,⟨⟨Z933,(R Z5691 u112 112),Z933,Z933⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z6945 u80 80) u128 128),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z3150 121),(R Z7704 u128 128),(R u121 Z3150 121),(R u121 Z3150 121)⟩,Z4302⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4586 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1253 u86 86),Z6254,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨Z2392,Z7126,Z2392,Z2392⟩,Z3432⟩,⟨⟨Z497,(R (R Z4819 u8 8) u112 112),Z497,Z497⟩,⟨(R Z1495 u85 85),Z6728,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2732 101),(R Z7304 u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3792⟩,⟨⟨(R Z718 u80 80),(R Z5177 u112 112),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6847 u128 128),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2943 121),(R Z7511 u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4084 u100 100)⟩,⟨⟨(R Z1014 u52 52),(R Z5782 u100 100),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u121 Z2093 121),Z6982,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3211,Z7788,Z3211,Z3211⟩,(R Z4396 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4448,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 (R u21 Z1104 21) 22),(R Z6028 u128 128),(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,⟨(R u110 Z2162 110),Z7037,(R u110 Z2162 110),(R u110 Z2162 110)⟩,Z3274⟩,⟨⟨Z247,(R Z4660 u112 112),Z247,Z247⟩,⟨Z1354,(R Z6398 u128 128),Z1354,Z1354⟩,⟨Z2541,Z7178,Z2541,Z2541⟩,Z3569⟩,⟨⟨Z570,(R Z4930 u112 112),Z570,Z570⟩,⟨(R u22 Z1518 22),(R Z6763 u128 128),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2815,(R Z7361 u128 128),Z2815,Z2815⟩,Z3881⟩,⟨⟨Z784,Z5372,Z784,Z784⟩,⟨Z1788,Z6899,Z1788,Z1788⟩,⟨(R u121 Z2979 121),(R Z7566 u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4164 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4498,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1164 21),Z6082,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u112 112),Z7065,(R (R u108 (R Z2274 u100 100) 108) u112 112),(R (R u108 (R Z2274 u100 100) 108) u112 112)⟩,Z3327⟩,⟨⟨Z382,Z4712,Z382,Z382⟩,⟨(R u91 Z1388 91),Z6516,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2584,Z7227,Z2584,Z2584⟩,Z3661⟩,⟨⟨(R Z640 u5 5),Z5074,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1558 27),(R Z6788 u80 80),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2859,(R Z7425 u80 80),Z2859,Z2859⟩,(R Z4008 u8 8)⟩,⟨⟨(R u22 Z884 22),(R Z5598 u100 100),(R u22 Z884 22),(R u22 Z884 22)⟩,⟨(R u101 Z1901 101),Z6927,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7679,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩,Z4250⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4542,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1226 u8 8),(R Z6166 u128 128),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u110 Z2365 110),Z7093,(R u110 Z2365 110),(R u110 Z2365 110)⟩,Z3376⟩,⟨⟨(R u65 Z441 65),(R Z4759 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1404 27),Z6682,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u116 Z2684 116),Z7262,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3754⟩,⟨⟨Z685,Z5139,Z685,Z685⟩,⟨Z1622,Z6826,Z1622,Z1622⟩,⟨(R u57 Z2916 57),(R (R Z7460 u80 80) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4040 u8 8)⟩,⟨⟨(R u27 Z941 27),(R Z5734 u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1996 101),Z6950,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z3173,Z7730,Z3173,Z3173⟩,Z4310⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4600,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6302 u80 80),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2404,Z7135,Z2404,Z2404⟩,Z3441⟩,⟨⟨Z507,(R Z4846 u8 8),Z507,Z507⟩,⟨Z1500,(R Z6733 u80 80),Z1500,Z1500⟩,⟨(R Z2748 u85 85),Z7318,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3820⟩,⟨⟨Z733,Z5191,Z733,Z733⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6855 u128 128),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2947 57),Z7520,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4106⟩,⟨⟨(R u116 Z1031 116),(R Z5849 u112 112),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2117,Z6990,Z2117,Z2117⟩,⟨Z3234,(R Z7796 u128 128),Z3234,Z3234⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4460,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1108 22),Z6036,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u108 Z2198 108),Z7042,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3278⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4668 u112 112),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1358,Z6454,Z1358,Z1358⟩,⟨(R Z2563 u52 52),(R Z7190 u80 80),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3613⟩,⟨⟨Z586,(R Z5020 u100 100),Z586,Z586⟩,⟨Z1533,Z6768,Z1533,Z1533⟩,⟨Z2831,Z7395,Z2831,Z2831⟩,(R Z3978 u8 8)⟩,⟨⟨Z796,(R Z5535 u112 112),Z796,Z796⟩,⟨(R Z1814 u100 100),Z6905,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7640,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4180⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4512,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1195 u85 85),(R Z6098 u128 128),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z2291 37),(R Z7071 u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3337⟩,⟨⟨(R u104 Z389 104),Z4720,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u91 Z1392 91),Z6524,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2594,Z7235,Z2594,Z2594⟩,Z3670⟩,⟨⟨Z668,Z5110,Z668,Z668⟩,⟨(R u91 Z1584 91),Z6794,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2874,(R (R Z7433 u80 80) u128 128),Z2874,Z2874⟩,(R Z4016 u8 8)⟩,⟨⟨(R u22 Z901 22),Z5605,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1958,(R Z6932 u80 80),Z1958,Z1958⟩,⟨(R u121 Z3132 121),(R Z7686 u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩,Z4264⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4550,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1236,Z6186,Z1236,Z1236⟩,⟨(R (R u110 (R Z2379 u102 102) 110) u112 112),Z7113,(R (R u110 (R Z2379 u102 102) 110) u112 112),(R (R u110 (R Z2379 u102 102) 110) u112 112)⟩,Z3384⟩,⟨⟨Z459,(R Z4770 u8 8),Z459,Z459⟩,⟨(R u91 Z1424 91),Z6715,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z7290,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3763⟩,⟨⟨(R u110 Z704 110),(R (R Z5150 u100 100) u112 112),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1629,Z6830,Z1629,Z1629⟩,⟨(R u57 Z2929 57),(R Z7486 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4048 u8 8)⟩,⟨⟨(R u91 Z977 91),Z5747,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z2000 101),(R Z6958 u128 128),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u110 Z3192 110),Z7739,(R u110 Z3192 110),(R u110 Z3192 110)⟩,Z4378⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4620,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6314 u80 80),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2427,Z7143,Z2427,Z2427⟩,Z3469⟩,⟨⟨Z511,(R (R (R Z4861 u8 8) u100 100) u112 112),Z511,Z511⟩,⟨Z1504,Z6743,Z1504,Z1504⟩,⟨(R u22 Z2768 22),Z7334,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3833⟩,⟨⟨Z768,Z5234,Z768,Z768⟩,⟨(R Z1734 u38 38),(R Z6882 u128 128),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2951 57),Z7528,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4116⟩,⟨⟨(R u22 (R u21 Z1044 21) 22),Z5958,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R (R Z2140 u44 44) u46 46),Z6999,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,(R Z3260 u128 128),Z4412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4468,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1112 22),(R Z6044 u80 80),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2222,Z7050,Z2222,Z2222⟩,Z3282⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4682,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1379 91),Z6482,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u116 Z2571 116),(R Z7199 u80 80),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3632⟩,⟨⟨(R u108 Z600 108),Z5061,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1542,Z6776,Z1542,Z1542⟩,⟨Z2840,(R Z7401 u80 80),Z2840,Z2840⟩,(R Z3986 u8 8)⟩,⟨⟨(R Z802 u8 8),(R Z5550 u100 100),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u37 Z1885 37),Z6914,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7647,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z4198⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4524,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1199,Z6130,Z1199,Z1199⟩,⟨(R u110 (R u101 Z2304 101) 110),(R Z7080 u80 80),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,Z3352⟩,⟨⟨(R u104 Z398 104),Z4728,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u27 Z1396 27),(R Z6566 u128 128),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u116 Z2623 116),Z7239,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3713⟩,⟨⟨Z672,Z5116,Z672,Z672⟩,⟨(R u91 Z1591 91),Z6801,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 (R u104 Z2891 104) 116),(R Z7441 u80 80),(R u116 (R u104 Z2891 104) 116),(R u116 (R u104 Z2891 104) 116)⟩,(R (R Z4024 u8 8) u112 112)⟩,⟨⟨Z929,(R Z5637 u112 112),Z929,Z929⟩,⟨(R u37 Z1972 37),(R Z6937 u80 80),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z3142 121),Z7695,(R u121 Z3142 121),(R u121 Z3142 121)⟩,(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4574 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1247,Z6226,Z1247,Z1247⟩,⟨Z2383,Z7118,Z2383,Z2383⟩,Z3390⟩,⟨⟨Z475,(R (R Z4777 u8 8) u112 112),Z475,Z475⟩,⟨(R u91 Z1428 91),Z6720,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2700,(R Z7295 u80 80),Z2700,Z2700⟩,Z3783⟩,⟨⟨Z714,(R Z5165 u112 112),Z714,Z714⟩,⟨(R (R Z1655 u80 80) u128 128),Z6839,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u121 Z2939 121),Z7503,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4066⟩,⟨⟨Z1001,(R Z5760 u100 100),Z1001,Z1001⟩,⟨(R u104 (R (R Z2060 u100 100) u102 102) 104),Z6977,(R u104 (R (R Z2060 u100 100) u102 102) 104),(R u104 (R (R Z2060 u100 100) u102 102) 104)⟩,⟨Z3202,(R Z7762 u128 128),Z3202,Z3202⟩,Z4386⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4644,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1329,(R Z6340 u80 80),Z1329,Z1329⟩,⟨(R Z2432 u112 112),(R Z7166 u128 128),(R Z2432 u112 112),(R Z2432 u112 112)⟩,Z3509⟩,⟨⟨(R u91 Z541 91),(R Z4882 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u22 Z1508 22),Z6750,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2790,(R Z7342 u128 128),Z2790,Z2790⟩,Z3860⟩,⟨⟨(R Z773 u80 80),Z5264,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6886 u80 80),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u57 Z2955 57),Z7536,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4126⟩,⟨⟨(R u22 (R u21 Z1096 21) 22),(R Z5972 u80 80),(R u22 (R u21 Z1096 21) 22),(R u22 (R u21 Z1096 21) 22)⟩,⟨(R u108 Z2147 108),Z7007,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3266,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4436,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u22 (R u21 Z1101 21) 22),Z6010,(R u22 (R u21 Z1101 21) 22),(R u22 (R u21 Z1101 21) 22)⟩,⟨(R u108 Z2157 108),Z7034,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3271⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4654 u112 112),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1350,Z6366,Z1350,Z1350⟩,⟨(R u121 Z2516 121),Z7174,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3550⟩,⟨⟨(R u91 Z557 91),Z4910,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u22 Z1514 22),Z6759,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2806,(R Z7352 u128 128),Z2806,Z2806⟩,Z3875⟩,⟨⟨Z780,(R Z5297 u112 112),Z780,Z780⟩,⟨Z1765,Z6892,Z1765,Z1765⟩,⟨(R u121 Z2976 121),(R Z7560 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4486 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1151 21),Z6056,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u112 112),Z7057,(R (R u108 (R Z2270 u100 100) 108) u112 112),(R (R u108 (R Z2270 u100 100) 108) u112 112)⟩,Z3317⟩,⟨⟨Z348,Z4704,Z348,Z348⟩,⟨(R u91 Z1384 91),(R Z6491 u128 128),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u116 Z2580 116),Z7212,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3642⟩,⟨⟨Z618,Z5069,Z618,Z618⟩,⟨(R Z1552 u86 86),(R Z6782 u80 80),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2855,(R (R Z7410 u80 80) u128 128),Z2855,Z2855⟩,(R Z4002 u8 8)⟩,⟨⟨(R u65 Z859 65),Z5587,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1897 101),Z6920,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z3074 u52 52),Z7657,(R Z3074 u52 52),(R Z3074 u52 52)⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4536,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1212 22),Z6158,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u101 Z2316 101),Z7086,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3372⟩,⟨⟨(R u1 Z424 1),(R Z4752 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1401 27),(R Z6598 u128 128),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u116 Z2678 116),Z7252,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3739⟩,⟨⟨Z679,Z5136,Z679,Z679⟩,⟨Z1606,Z6819,Z1606,Z1606⟩,⟨(R u104 Z2901 104),(R Z7451 u80 80),(R u104 Z2901 104),(R u104 Z2901 104)⟩,(R Z4034 u8 8)⟩,⟨⟨(R Z934 u86 86),(R (R Z5710 u100 100) u112 112),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6947,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z3155,Z7724,Z3155,Z3155⟩,Z4304⟩⟩,⟨⟨⟨Z139,(R Z4588 u100 100),Z139,Z139⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6256,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2394,(R Z7127 u128 128),Z2394,Z2394⟩,Z3433⟩,⟨⟨Z501,(R Z4827 u8 8),Z501,Z501⟩,⟨Z1496,Z6729,Z1496,Z1496⟩,⟨(R u101 Z2734 101),Z7308,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3810⟩,⟨⟨Z724,Z5179,Z724,Z724⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6851,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2944 121),Z7512,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4094 u112 112)⟩,⟨⟨Z1027,(R Z5785 u100 100),Z1027,Z1027⟩,⟨(R u121 Z2100 121),Z6983,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3213,Z7789,Z3213,Z3213⟩,Z4398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4454,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 (R u21 Z1105 21) 22),Z6030,(R u22 (R u21 Z1105 21) 22),(R u22 (R u21 Z1105 21) 22)⟩,⟨Z2170,(R Z7038 u80 80),Z2170,Z2170⟩,Z3275⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4662 u112 112),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1355,(R Z6400 u128 128),Z1355,Z1355⟩,⟨Z2547,Z7183,Z2547,Z2547⟩,Z3570⟩,⟨⟨Z576,(R Z4972 u112 112),Z576,Z576⟩,⟨Z1527,(R Z6764 u80 80),Z1527,Z1527⟩,⟨Z2827,Z7367,Z2827,Z2827⟩,Z3891⟩,⟨⟨Z787,(R (R Z5375 u100 100) u112 112),Z787,Z787⟩,⟨Z1789,(R Z6900 u128 128),Z1789,Z1789⟩,⟨(R u121 Z2980 121),Z7633,(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4174⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4502,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,Z6090,Z1167,Z1167⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u112 112),Z7066,(R (R u108 (R Z2275 u100 100) 108) u112 112),(R (R u108 (R Z2275 u100 100) 108) u112 112)⟩,Z3331⟩,⟨⟨(R u104 Z383 104),Z4714,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u91 Z1389 91),Z6521,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2585,Z7228,Z2585,Z2585⟩,Z3663⟩,⟨⟨(R Z642 u5 5),Z5076,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1565 27),(R Z6790 u80 80),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2861,(R Z7429 u80 80),Z2861,Z2861⟩,(R (R Z4010 u8 8) u100 100)⟩,⟨⟨(R u22 Z894 22),Z5599,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u101 Z1902 101),Z6929,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7680,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4544,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1232,Z6172,Z1232,Z1232⟩,⟨(R u110 Z2374 110),Z7107,(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3378⟩,⟨⟨(R u65 Z443 65),(R (R Z4761 u8 8) u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1421 91),(R Z6688 u128 128),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u116 Z2686 116),Z7284,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3755⟩,⟨⟨Z688,(R Z5141 u112 112),Z688,Z688⟩,⟨Z1626,Z6827,Z1626,Z1626⟩,⟨(R u57 Z2917 57),(R Z7480 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4042 u8 8)⟩,⟨⟨(R u27 Z945 27),(R Z5735 u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1997 101),Z6954,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z3182 u46 46),(R Z7731 u128 128),(R Z3182 u46 46),(R Z3182 u46 46)⟩,Z4312⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4608,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6303 u80 80),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2406,(R Z7136 u128 128),Z2406,Z2406⟩,Z3443⟩,⟨⟨Z508,(R Z4847 u8 8),Z508,Z508⟩,⟨Z1501,Z6734,Z1501,Z1501⟩,⟨Z2753,(R Z7319 u128 128),Z2753,Z2753⟩,Z3823⟩,⟨⟨Z739,(R Z5228 u112 112),Z739,Z739⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6875,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2948 57),(R Z7521 u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4108⟩,⟨⟨(R u116 Z1034 116),(R Z5851 u112 112),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z2126,(R Z6991 u128 128),Z2126,Z2126⟩,⟨Z3257,Z7846,Z3257,Z3257⟩,Z4406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4462,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1109 22),Z6038,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u108 Z2201 108),Z7043,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3279⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4670 u112 112),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u27 Z1374 27),Z6458,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2565 u52 52),(R Z7191 u80 80),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3614⟩,⟨⟨(R Z588 u44 44),(R Z5041 u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1536,Z6769,Z1536,Z1536⟩,⟨Z2833,(R Z7396 u128 128),Z2833,Z2833⟩,(R Z3980 u8 8)⟩,⟨⟨(R Z798 u8 8),(R (R Z5544 u100 100) u112 112),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1815 u100 100),Z6906,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7641,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z4186⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4516 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1196 u85 85),(R Z6100 u128 128),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z2294 37),(R Z7072 u80 80),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3339⟩,⟨⟨Z391,Z4722,Z391,Z391⟩,⟨(R u91 Z1393 91),(R Z6530 u128 128),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2606,Z7236,Z2606,Z2606⟩,Z3707⟩,⟨⟨Z669,Z5112,Z669,Z669⟩,⟨(R u91 Z1585 91),Z6795,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2886 116),(R Z7434 u80 80),(R u116 Z2886 116),(R u116 Z2886 116)⟩,(R Z4018 u8 8)⟩,⟨⟨Z911,Z5607,Z911,Z911⟩,⟨(R u37 Z1969 37),(R Z6934 u80 80),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z3136 121),(R Z7687 u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩,Z4270⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4552,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1237,Z6194,Z1237,Z1237⟩,⟨(R u110 (R Z2380 u102 102) 110),Z7115,(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,Z3385⟩,⟨⟨Z460,(R Z4773 u8 8),Z460,Z460⟩,⟨(R u91 Z1425 91),(R Z6716 u80 80),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z7291 u128 128),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3775⟩,⟨⟨Z705,(R Z5156 u100 100),Z705,Z705⟩,⟨Z1634,Z6834,Z1634,Z1634⟩,⟨(R u121 Z2931 121),(R (R Z7487 u80 80) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4054⟩,⟨⟨(R u91 Z980 91),Z5749,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u104 Z2047 104),Z6971,(R u104 Z2047 104),(R u104 Z2047 104)⟩,⟨Z3193,(R Z7740 u128 128),Z3193,Z3193⟩,Z4380⟩⟩,⟨⟨⟨Z172,(R Z4622 u112 112),Z172,Z172⟩,⟨Z1307,(R Z6337 u80 80),Z1307,Z1307⟩,⟨(R Z2429 u112 112),(R Z7144 u128 128),(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3470⟩,⟨⟨(R u27 Z518 27),(R (R Z4864 u8 8) u100 100),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u22 Z1505 22),Z6745,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u22 Z2771 22),Z7338,(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3840⟩,⟨⟨Z770,Z5236,Z770,Z770⟩,⟨(R Z1735 u38 38),(R Z6883 u128 128),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2952 57),Z7529,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4118⟩,⟨⟨(R u22 (R u21 Z1047 21) 22),Z5962,(R u22 (R u21 Z1047 21) 22),(R u22 (R u21 Z1047 21) 22)⟩,⟨(R (R Z2143 u44 44) u46 46),(R Z7000 u128 128),(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,(R Z3262 u128 128),Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4470,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1113 22),Z6046,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u108 Z2252 108),Z7051,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3283⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4684,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1380 91),Z6484,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2573,Z7203,Z2573,Z2573⟩,Z3633⟩,⟨⟨Z605,Z5062,Z605,Z605⟩,⟨Z1545,Z6777,Z1545,Z1545⟩,⟨Z2841,(R Z7402 u80 80),Z2841,Z2841⟩,(R Z3988 u8 8)⟩,⟨⟨(R Z803 u8 8),(R Z5559 u112 112),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6915,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7649,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z4199⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4526 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1200 u85 85),Z6132,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u110 (R u101 Z2307 101) 110),(R (R Z7081 u80 80) u128 128),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,Z3353⟩,⟨⟨(R Z400 u80 80),Z4730,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u27 Z1397 27),(R Z6568 u128 128),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u116 Z2626 116),Z7243,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3716⟩,⟨⟨Z673,Z5123,Z673,Z673⟩,⟨(R u91 Z1592 91),Z6803,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2892 116),(R Z7442 u80 80),(R u116 Z2892 116),(R u116 Z2892 116)⟩,(R Z4026 u8 8)⟩,⟨⟨(R Z930 u86 86),Z5649,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u37 Z1973 37),(R Z6941 u80 80),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z3143 121),(R Z7696 u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩,(R Z4288 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4576 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1249 u86 86),Z6228,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2385,Z7119,Z2385,Z2385⟩,Z3412⟩,⟨⟨Z478,(R Z4781 u8 8),Z478,Z478⟩,⟨Z1447,Z6721,Z1447,Z1447⟩,⟨(R u37 Z2703 37),(R Z7296 u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3784⟩,⟨⟨(R u110 Z715 110),Z5171,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6843,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u121 Z2940 121),Z7507,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4068⟩,⟨⟨Z1010,(R Z5767 u100 100),Z1010,Z1010⟩,⟨(R (R u104 (R Z2061 u102 102) 104) u112 112),Z6979,(R (R u104 (R Z2061 u102 102) 104) u112 112),(R (R u104 (R Z2061 u102 102) 104) u112 112)⟩,⟨(R u110 Z3203 110),Z7766,(R u110 Z3203 110),(R u110 Z3203 110)⟩,Z4388⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4646,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1330,(R Z6342 u80 80),Z1330,Z1330⟩,⟨(R Z2433 u112 112),Z7170,(R Z2433 u112 112),(R Z2433 u112 112)⟩,Z3510⟩,⟨⟨(R u91 Z544 91),(R (R Z4887 u8 8) u112 112),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u22 Z1509 22),Z6752,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7343,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3861⟩,⟨⟨(R Z774 u80 80),Z5267,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6887,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u57 Z2956 57),Z7537,(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4134⟩,⟨⟨(R u22 (R u21 Z1097 21) 22),Z5976,(R u22 (R u21 Z1097 21) 22),(R u22 (R u21 Z1097 21) 22)⟩,⟨(R u110 Z2150 110),(R Z7008 u128 128),(R u110 Z2150 110),(R u110 Z2150 110)⟩,Z3267,Z4424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4442 u112 112),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u22 (R u21 Z1102 21) 22),Z6018,(R u22 (R u21 Z1102 21) 22),(R u22 (R u21 Z1102 21) 22)⟩,⟨(R u108 Z2159 108),(R Z7035 u128 128),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3272⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4656 u112 112),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1351,Z6390,Z1351,Z1351⟩,⟨(R u121 Z2525 121),Z7176,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3564⟩,⟨⟨Z560,(R Z4914 u112 112),Z560,Z560⟩,⟨(R u22 Z1515 22),Z6761,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2811,Z7357,Z2811,Z2811⟩,Z3879⟩,⟨⟨Z781,(R Z5366 u112 112),Z781,Z781⟩,⟨Z1773,Z6896,Z1773,Z1773⟩,⟨(R u121 Z2977 121),Z7564,(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4148⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4488 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1152 21),Z6062,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R u108 (R Z2271 u100 100) 108) u112 112),Z7058,(R (R u108 (R Z2271 u100 100) 108) u112 112),(R (R u108 (R Z2271 u100 100) 108) u112 112)⟩,Z3319⟩,⟨⟨Z349,Z4706,Z349,Z349⟩,⟨(R u91 Z1385 91),(R Z6492 u128 128),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u116 Z2581 116),Z7213,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3644⟩,⟨⟨Z621,Z5071,Z621,Z621⟩,⟨Z1553,(R Z6783 u80 80),Z1553,Z1553⟩,⟨Z2856,(R Z7423 u80 80),Z2856,Z2856⟩,(R Z4004 u8 8)⟩,⟨⟨(R u65 Z866 65),(R Z5591 u112 112),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1898 101),Z6922,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z3075 u44 44),Z7658,(R Z3075 u44 44),(R Z3075 u44 44)⟩,Z4242⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4538,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1214 22),Z6162,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u101 Z2317 101),Z7090,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3373⟩,⟨⟨(R u65 Z434 65),(R Z4754 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1402 27),(R Z6600 u128 128),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u116 Z2680 116),Z7254,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3750⟩,⟨⟨Z682,Z5137,Z682,Z682⟩,⟨Z1620,Z6820,Z1620,Z1620⟩,⟨(R u116 (R u104 Z2904 104) 116),(R (R Z7452 u80 80) u128 128),(R u116 (R u104 Z2904 104) 116),(R u116 (R u104 Z2904 104) 116)⟩,(R Z4036 u8 8)⟩,⟨⟨(R Z935 u86 86),(R Z5718 u112 112),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6948,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z3158,Z7725,Z3158,Z3158⟩,Z4306⟩⟩,⟨⟨⟨Z141,(R Z4594 u112 112),Z141,Z141⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6276,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2398,Z7132,Z2398,Z2398⟩,Z3436⟩,⟨⟨Z504,(R (R Z4831 u8 8) u112 112),Z504,Z504⟩,⟨(R Z1498 u85 85),(R Z6730 u128 128),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2738 101),Z7309,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3811⟩,⟨⟨Z726,Z5180,Z726,Z726⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6853,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2945 121),Z7517,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4096 u112 112)⟩,⟨⟨(R u116 Z1028 116),(R Z5788 u100 100),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u121 Z2106 121),Z6987,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3219,(R Z7790 u128 128),Z3219,Z3219⟩,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4456,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1106 22),Z6032,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R Z2193 u44 44),Z7039,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3276⟩,⟨⟨Z284,(R Z4664 u112 112),Z284,Z284⟩,⟨Z1356,Z6450,Z1356,Z1356⟩,⟨Z2558,Z7185,Z2558,Z2558⟩,Z3572⟩,⟨⟨Z579,Z4976,Z579,Z579⟩,⟨Z1530,Z6765,Z1530,Z1530⟩,⟨Z2829,Z7389,Z2829,Z2829⟩,(R Z3974 u8 8)⟩,⟨⟨Z789,(R Z5381 u100 100),Z789,Z789⟩,⟨(R Z1812 u100 100),(R Z6902 u80 80),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u121 Z2981 121),Z7634,(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4176⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4508,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1193,Z6092,Z1193,Z1193⟩,⟨Z2276,(R Z7068 u80 80),Z2276,Z2276⟩,Z3333⟩,⟨⟨Z385,Z4716,Z385,Z385⟩,⟨(R u91 Z1390 91),Z6522,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2586,Z7229,Z2586,Z2586⟩,Z3665⟩,⟨⟨Z665,(R Z5081 u112 112),Z665,Z665⟩,⟨(R u27 Z1570 27),(R Z6791 u80 80),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2863,(R Z7431 u80 80),Z2863,Z2863⟩,(R (R Z4012 u8 8) u100 100)⟩,⟨⟨(R u22 Z896 22),(R Z5601 u112 112),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R u101 Z1903 101),Z6930,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z3106 57),(R Z7681 u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z4258⟩⟩,⟨⟨⟨Z88,Z4546,Z88,Z88⟩,⟨Z1234,(R Z6176 u80 80),Z1234,Z1234⟩,⟨(R (R u110 (R Z2376 u102 102) 110) u112 112),Z7108,(R (R u110 (R Z2376 u102 102) 110) u112 112),(R (R u110 (R Z2376 u102 102) 110) u112 112)⟩,Z3380⟩,⟨⟨(R u65 Z450 65),(R Z4765 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1422 91),Z6713,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u116 Z2688 116),Z7285,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3756⟩,⟨⟨Z702,Z5142,Z702,Z702⟩,⟨Z1627,(R Z6828 u128 128),Z1627,Z1627⟩,⟨(R u57 Z2923 57),(R Z7481 u80 80),(R u57 Z2923 57),(R u57 Z2923 57)⟩,(R Z4044 u8 8)⟩,⟨⟨(R u27 Z954 27),(R Z5736 u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1998 101),Z6956,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z3183 u46 46),(R Z7732 u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩,Z4370⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4612,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6304 u80 80),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2407,Z7140,Z2407,Z2407⟩,Z3446⟩,⟨⟨Z509,(R (R Z4849 u8 8) u100 100),Z509,Z509⟩,⟨(R u22 Z1502 22),Z6736,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2764,Z7332,Z2764,Z2764⟩,Z3824⟩,⟨⟨Z764,Z5230,Z764,Z764⟩,⟨Z1712,Z6876,Z1712,Z1712⟩,⟨(R u57 Z2949 57),Z7522,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4110⟩,⟨⟨Z1036,Z5870,Z1036,Z1036⟩,⟨(R (R Z2138 u44 44) u46 46),Z6996,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R Z3258 u128 128),(R Z7847 u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4464,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1110 22),Z6040,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u108 Z2203 108),Z7044,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3280⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4672 u112 112),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u27 Z1377 27),Z6460,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u116 Z2568 116),(R Z7192 u80 80),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3616⟩,⟨⟨(R Z590 u44 44),Z5059,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1538,Z6770,Z1538,Z1538⟩,⟨Z2834,(R Z7399 u80 80),Z2834,Z2834⟩,(R Z3982 u8 8)⟩,⟨⟨(R Z799 u8 8),(R Z5546 u100 100),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1822,Z6907,Z1822,Z1822⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7642 u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z4188⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4518,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1197 u85 85),Z6122,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z2296 37),(R Z7073 u80 80),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3341⟩,⟨⟨(R u104 Z392 104),Z4724,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1394,(R Z6532 u128 128),Z1394,Z1394⟩,⟨(R Z2616 u52 52),(R Z7237 u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3708⟩,⟨⟨Z670,Z5113,Z670,Z670⟩,⟨(R u91 Z1586 91),Z6796,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u104 Z2888 104),(R Z7435 u80 80),(R u104 Z2888 104),(R u104 Z2888 104)⟩,(R Z4020 u8 8)⟩,⟨⟨Z918,(R Z5616 u100 100),Z918,Z918⟩,⟨(R u37 Z1970 37),(R Z6935 u80 80),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z3137 121),Z7692,(R u121 Z3137 121),(R u121 Z3137 121)⟩,Z4272⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4562 u100 100) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1244,Z6221,Z1244,Z1244⟩,⟨(R (R u110 (R Z2381 u102 102) 110) u112 112),Z7116,(R (R u110 (R Z2381 u102 102) 110) u112 112),(R (R u110 (R Z2381 u102 102) 110) u112 112)⟩,Z3386⟩,⟨⟨Z463,(R (R Z4774 u8 8) u100 100),Z463,Z463⟩,⟨(R u91 Z1426 91),Z6717,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u116 (R Z2698 u100 100) 116),(R Z7292 u128 128),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3776⟩,⟨⟨(R u110 Z706 110),(R Z5158 u112 112),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1653 u80 80),Z6836,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2932 121),Z7501,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4058⟩,⟨⟨(R u91 Z982 91),Z5750,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u104 (R (R Z2058 u100 100) u102 102) 104) u112 112),Z6972,(R (R u104 (R (R Z2058 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2058 u100 100) u102 102) 104) u112 112)⟩,⟨(R u110 Z3194 110),Z7760,(R u110 Z3194 110),(R u110 Z3194 110)⟩,(R Z4382 u100 100)⟩⟩,⟨⟨⟨Z175,(R Z4624 u112 112),Z175,Z175⟩,⟨Z1324,(R Z6338 u80 80),Z1324,Z1324⟩,⟨(R Z2430 u112 112),Z7164,(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3472⟩,⟨⟨(R u27 Z522 27),(R (R Z4867 u8 8) u100 100),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1506,Z6746,Z1506,Z1506⟩,⟨(R Z2774 u38 38),Z7340,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3854⟩,⟨⟨(R Z771 u80 80),(R Z5258 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1736,Z6884,Z1736,Z1736⟩,⟨(R u57 Z2953 57),(R Z7530 u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4122⟩,⟨⟨(R u21 Z1053 21),Z5964,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z7004,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,Z3263,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4472,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1114 22),Z6053,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u108 Z2253 108),(R Z7053 u80 80),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3284⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4688,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1381 91),Z6486,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2574,Z7204,Z2574,Z2574⟩,Z3635⟩,⟨⟨(R u108 Z606 108),(R Z5063 u100 100),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1548 u86 86),(R Z6778 u128 128),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2847,(R Z7406 u80 80),Z2847,Z2847⟩,(R Z3994 u8 8)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5568 u112 112),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1894 101),(R Z6916 u128 128),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7650,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4528 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1201,Z6134,Z1201,Z1201⟩,⟨(R u110 (R u101 Z2310 101) 110),Z7083,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,Z3355⟩,⟨⟨Z406,Z4732,Z406,Z406⟩,⟨(R u27 Z1398 27),Z6582,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2646,Z7245,Z2646,Z2646⟩,Z3718⟩,⟨⟨Z674,Z5124,Z674,Z674⟩,⟨(R u91 Z1596 91),Z6804,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u104 Z2895 104),(R (R Z7443 u80 80) u128 128),(R u104 Z2895 104),(R u104 Z2895 104)⟩,(R Z4028 u8 8)⟩,⟨⟨(R Z931 u86 86),(R Z5656 u112 112),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u37 Z1974 37),(R Z6943 u80 80),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z3144 121),Z7700,(R u121 Z3144 121),(R u121 Z3144 121)⟩,Z4292⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4580 u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1250 u86 86),(R Z6236 u80 80),(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨Z2388,Z7123,Z2388,Z2388⟩,Z3413⟩,⟨⟨Z480,(R Z4782 u8 8),Z480,Z480⟩,⟨(R u21 Z1455 21),Z6722,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7297 u80 80),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3786⟩,⟨⟨(R u110 Z716 110),(R Z5172 u112 112),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6845,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u121 Z2941 121),Z7509,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4078⟩,⟨⟨(R Z1011 u52 52),(R (R Z5773 u100 100) u112 112),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R u104 (R (R Z2063 u100 100) u102 102) 104) u112 112),Z6980,(R (R u104 (R (R Z2063 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2063 u100 100) u102 102) 104) u112 112)⟩,⟨(R u110 Z3204 110),(R Z7767 u128 128),(R u110 Z3204 110),(R u110 Z3204 110)⟩,Z4390⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4648,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1331,Z6354,Z1331,Z1331⟩,⟨Z2445,(R Z7171 u128 128),Z2445,Z2445⟩,Z3512⟩,⟨⟨(R u91 Z546 91),(R (R Z4888 u8 8) u112 112),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u22 Z1511 22),Z6753,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7348,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3862⟩,⟨⟨(R Z775 u80 80),(R (R Z5270 u100 100) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6889,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u121 Z2973 121),(R Z7538 u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4140⟩,⟨⟨(R u22 (R u21 Z1098 21) 22),Z5982,(R u22 (R u21 Z1098 21) 22),(R u22 (R u21 Z1098 21) 22)⟩,⟨(R u110 (R u108 Z2154 108) 110),Z7028,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,Z3268,Z4426⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23614 ok23614)
