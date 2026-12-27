import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s39454 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195245) (lf 999889283538616356) (lf 57349)) (node (lf 1342130966965354530) (lf 1144024269602144328) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6376005711) (lf 90169349136420) (lf 6376005711) (lf 6376005711)) (node (lf 110621361574202983892762670) (lf 891787498379329544) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7379454313395251101828) (lf 136349106659448) (lf 8781713136357328388164) (lf 7379454313395251101828)) (node (lf 434227) (lf 1135039060579942512) (lf 434227) (lf 434227)) (node (lf 16711868617) (lf 12013928596) (lf 16711868617) (lf 16711868617)) (node (lf 16443416757) (lf 108864268763206) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429659287) (lf 900812293779554344) (lf 14429659287) (lf 14429659287)) (node (lf 9150449853405299277976) (lf 9150422822457658785832) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510338129) (lf 135804585640030) (lf 6510338129) (lf 6510338129)) (node (lf 70927023841401) (lf 1062952875682791438) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1017911383462019235) (lf 900827139937992756) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11953940565910847266882) (lf 8855446071655795523656) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16712081637) (lf 999876092217769992) (lf 16712081637) (lf 16712081637)) (node (lf 3375413) (lf 130851816718416) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597579) (lf 3252619) (lf 1062957276011003972) (lf 1597579)) (node (lf 1062952877965025444) (lf 1008923973604081750) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 12396716473473078771784) (lf 108863664783430) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1974385) (lf 96766553849870) (lf 1974385) (lf 1974385))) (node (node (lf 1216014782356905990) (lf 864774700667502616) (lf 130850474541136) (lf 1216014782356905990)) (node (lf 134702591025301) (lf 1080958478233501740) (lf 134702591025301) (lf 134702591025301)) (node (lf 1117010369560772760) (lf 98417297801252) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2039993) (lf 108861047439430) (lf 2039993) (lf 2039993))) (node (node (lf 12416393365) (lf 1134999474403246120) (lf 12416393365) (lf 12416393365)) (node (lf 106115557138605) (lf 7822257251347178405932) (lf 106115557138605) (lf 106115557138605)) (node (lf 1876069) (lf 135804585738334) (lf 1876069) (lf 1876069)) (node (lf 70926621089889) (lf 8781650056275731136526) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 8412490009117514285188) (lf 878307492936286266) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023044231) (lf 8855446079352376918102) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449976939) (lf 738671711876317192) (lf 7449976939) (lf 7449976939)) (node (lf 3178821) (lf 108863463571526) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 3309953) (lf 129754184286316) (lf 11074183301)) (node (lf 131404458745999) (lf 1080987065200279648) (lf 131404458745999) (lf 131404458745999)) (node (lf 5704933445) (lf 135805659086958) (lf 5704933445) (lf 5704933445)) (node (lf 2056437) (lf 122055723941982) (lf 2056437) (lf 2056437))) (node (node (lf 792713258540826760) (lf 1135014318682636312) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 2023609) (lf 1144024266179592264) (lf 2023609) (lf 2023609)) (node (lf 1024091) (lf 129754385825900) (lf 1024091) (lf 1024091)) (node (lf 9372081034554964132026) (lf 81373390569486) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 87421577519247) (lf 1080971124496269356) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341883) (lf 9372080991117006307372) (lf 8523341883) (lf 8523341883)) (node (lf 15906676901) (lf 1071964470836232243) (lf 15906676901) (lf 15906676901)) (node (lf 3178761) (lf 891802896105521188) (lf 3178761) (lf 3178761))) (node (node (lf 15503515783) (lf 954868683447631936) (lf 15503515783) (lf 15503515783)) (node (lf 1646791) (lf 135799082385416) (lf 1646791) (lf 1646791)) (node (lf 13429788193594314408036) (lf 999883788799164424) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178833) (lf 107762475335748) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13356032135) (lf 105562781081664) (lf 12617515088) (lf 13356032135)) (node (lf 97318390276241) (lf 1117018065000661092) (lf 97318390276241) (lf 97318390276241)) (node (lf 12618104419007622332438) (lf 891811142040076302) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121131093) (lf 882795696313892900) (lf 8121131093) (lf 8121131093))) (node (node (lf 117110136283283) (lf 1116979578335592478) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543145) (lf 1144050654458658936) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862871) (lf 1112519960850972708) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023726655) (lf 738668409583337486) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 4362330137) (lf 1008913530592428078) (lf 4362330137) (lf 4362330137)) (node (lf 106115691421873) (lf 8855446063959214129210) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007367) (lf 130849870561360) (lf 15504007367) (lf 15504007367)) (node (lf 3227941) (lf 122058408362078) (lf 3227941) (lf 3227941))) (node (node (lf 11342766217) (lf 1144019867797536832) (lf 11342766217) (lf 11342766217)) (node (lf 1695939) (lf 1112497968739041288) (lf 1695939) (lf 1695939)) (node (lf 9298226494919463764140) (lf 1062946278210371592) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3162463) (lf 1071953479344177188) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 9518817198302440767492) (lf 3211631) (lf 8781713118765142343716) (lf 9518817198302440767492)) (node (lf 164933992292388) (lf 1008922877850550356) (lf 164933992292388) (lf 164933992292388)) (node (lf 7449731143) (lf 11812306995) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058031) (lf 891787501600555016) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155211) (lf 139647641542782) (lf 1062958370958999622) (lf 1155211)) (node (lf 1482931) (lf 1135043458626453624) (lf 1482931) (lf 1482931)) (node (lf 16711950549) (lf 107764153221188) (lf 16711950549) (lf 16711950549)) (node (lf 974951) (lf 130854501318766) (lf 974951) (lf 974951))) (node (node (lf 14429708439) (lf 963862688562855976) (lf 14429708439) (lf 14429708439)) (node (lf 138001394393243) (lf 9371846801737359360040) (lf 138001394393243) (lf 138001394393243)) (node (lf 1056865) (lf 135805525164140) (lf 1056865) (lf 1056865)) (node (lf 70927023808625) (lf 882783597659455502) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 55528357437477) (lf 1026919680415924276) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377247941) (lf 9371981927318366765128) (lf 125908377247941) (lf 125908377247941)) (node (lf 16711983273) (lf 666610819303325704) (lf 16711983273) (lf 16711983273)) (node (lf 3359031) (lf 1071986463619268716) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 999907980739330118) (lf 7158066364012550996100)) (node (lf 3154436111) (lf 1080981567642140758) (lf 3154436111) (lf 3154436111)) (node (lf 1513271053890756680) (lf 12013633616) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 70926084186193) (lf 78074721468430) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 87420906365063) (lf 954870333587488792) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702322458773) (lf 1008905282241953844) (lf 134702322458773) (lf 134702322458773)) (node (lf 778331) (lf 12013928602) (lf 778331) (lf 778331)) (node (lf 8389615675) (lf 9396289616) (lf 8389615675) (lf 8389615675))) (node (node (lf 837756402512576650) (lf 783720902490964012) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 864795044787683500) (lf 7896161321232462676012) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 59930162274341) (lf 130854501638254) (lf 59930162274341) (lf 59930162274341)) (node (lf 116061638510497148659695712) (lf 1071934785230585870) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 1368103) (lf 1008913531397734458) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 9298194964217533874272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 876643) (lf 891794099207192584) (lf 876643) (lf 876643)) (node (lf 3342661) (lf 130853696127086) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1006706695) (lf 107212988088350) (lf 999906882033008708) (lf 1006706695)) (node (lf 1071961176731410574) (lf 1117015865977405536) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14295916693) (lf 98416223961102) (lf 14295916693) (lf 14295916693)) (node (lf 2056439) (lf 90170289389604) (lf 2056439) (lf 2056439))) (node (node (lf 96766755192968) (lf 878294296917508126) (lf 96766755192968) (lf 96766755192968)) (node (lf 1564839) (lf 1008923973939626070) (lf 1564839) (lf 1564839)) (node (lf 1024085) (lf 98418103189540) (lf 1024085) (lf 1024085)) (node (lf 8658067565) (lf 81373390962702) (lf 8658067565) (lf 8658067565))) (node (node (lf 122608365592731) (lf 1135014320024813612) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575599) (lf 9298113871936450363438) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079493) (lf 135802974240838) (lf 134706081079493) (lf 134706081079493)) (node (lf 3162383) (lf 1071946881200668708) (lf 3162383) (lf 3162383))) (node (node (lf 31338833158153) (lf 1008911878976176192) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490495625) (lf 135799619256328) (lf 13490495625) (lf 13490495625)) (node (lf 13429788193594314358828) (lf 846766899026231304) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3293521) (lf 122056126218320) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9740205143286557491204) (lf 116557897359444) (lf 129754989592684) (lf 9740205143286557491204)) (node (lf 132503030833297) (lf 1144039662764933220) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967038151) (lf 999897533097164814) (lf 14967038151) (lf 14967038151)) (node (lf 7852564565) (lf 1062939681409040420) (lf 7852564565) (lf 7852564565))) (node (node (lf 954846693886673028) (lf 1144001176099864606) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8120639529) (lf 9371954879332323426328) (lf 8120639529) (lf 8120639529)) (node (lf 140202699612319) (lf 12617908343) (lf 140202699612319) (lf 140202699612319)) (node (lf 69827243532351) (lf 103365905334286) (lf 69827243532351) (lf 69827243532351))) (node (node (lf 794649) (lf 1035935128356700206) (lf 794649) (lf 794649)) (node (lf 106115624304816) (lf 9372062984415078187066) (lf 106115624304816) (lf 106115624304816)) (node (lf 131407143297191) (lf 1071978769118249054) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457321) (lf 891820488291565636) (lf 3457321) (lf 3457321))) (node (node (lf 101716168319113) (lf 1008916277022687304) (lf 101716168319113) (lf 101716168319113)) (node (lf 1794243) (lf 1112511162878771208) (lf 1794243) (lf 1794243)) (node (lf 69826572574827) (lf 891816089439748104) (lf 69826572574827) (lf 69826572574827)) (node (lf 3342687) (lf 999902482375884836) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 12617908304) (lf 1335429)) (node (lf 103915728511117) (lf 1035944475614822484) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731087) (lf 12617613363) (lf 7449731087) (lf 7449731087)) (node (lf 140203773452463) (lf 74775381278728) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552868493) (lf 878294296514854936) (lf 8781650087062056714310) (lf 112711552868493)) (node (lf 1482805) (lf 1144052856904466556) (lf 1482805) (lf 1482805)) (node (lf 16711852185) (lf 12013699152) (lf 16711852185) (lf 16711852185)) (node (lf 2023655) (lf 999906878811783236) (lf 2023655) (lf 2023655))) (node (node (lf 1677910025) (lf 1026913083346157608) (lf 1677910025) (lf 1677910025)) (node (lf 1126003273486450842) (lf 9371900844932887904296) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6913040483) (lf 12013928576) (lf 6913040483) (lf 6913040483)) (node (lf 70927023743041) (lf 882783600880680974) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 99517413499043) (lf 1080971125033140276) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670170696942895236) (lf 8855446078252865290324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16711753897) (lf 846754804398145544) (lf 16711753897) (lf 16711753897)) (node (lf 3506487) (lf 891802896508174372) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 122057602613328) (lf 4630814725)) (node (lf 61026049777679) (lf 1135024763170685014) (lf 61026049777679) (lf 61026049777679)) (node (lf 6107586579) (lf 122057804316766) (lf 6107586579) (lf 6107586579)) (node (lf 16175194289) (lf 78074721861646) (lf 16175194289) (lf 16175194289))) (node (node (lf 7600770206283894702214) (lf 1026904287253135384) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9002839869819446395028) (lf 1116998270368809024) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967070931) (lf 107764153270340) (lf 14967070931) (lf 14967070931)) (node (lf 17114833147) (lf 1071986463082397804) (lf 17114833147) (lf 17114833147))) (node (node (lf 8043618172539877081226) (lf 878307491996762156) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1135011022429913260) (lf 9371900847131911159852) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 13134604253569890156580) (lf 16577429632) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3195139) (lf 108861987127366) (lf 3195139) (lf 3195139))) (node (node (lf 11342766243) (lf 1116994971498381370) (lf 11342766243) (lf 11342766243)) (node (lf 40136939708425) (lf 9298276029010826690656) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 1071938084302340104) (lf 16846266603) (lf 16846266603)) (node (lf 3260743) (lf 129754989805676) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9597689991) (lf 107213927612460) (lf 108864268271686) (lf 9597689991)) (node (lf 132503030849709) (lf 1144037459983581280) (lf 132503030849709) (lf 132503030849709)) (node (lf 16443416725) (lf 1112479277443743758) (lf 16443416725) (lf 16443416725)) (node (lf 2056371) (lf 108861987061830) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 878307491057238046) (lf 10134659219) (lf 10134659219)) (node (lf 2023591) (lf 1117015862554853472) (lf 2023591) (lf 2023591)) (node (lf 69825498701855) (lf 103365099839524) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105000128748) (lf 882790198889971726) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 999886538786652302) (lf 878300895061114926) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819325087) (lf 9298239972726016966702) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 1062958370958917683) (lf 1892455) (lf 1892455)) (node (lf 3326223) (lf 11812372560) (lf 3326223) (lf 3326223))) (node (node (lf 10920724715757726105608) (lf 1035933476740448320) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 876623) (lf 98418102960136) (lf 876623) (lf 876623)) (node (lf 132507057823917) (lf 8191093033839028895752) (lf 132507057823917) (lf 132507057823917)) (node (lf 3408215) (lf 1071978767440527454) (lf 3408215) (lf 3408215)))) (node (node (node (lf 84122371432583) (lf 123154967126112) (lf 8781541999571487998020) (lf 84122371432583)) (node (lf 132504104607889) (lf 1117019164512288870) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798001593970114710) (lf 1071934784022142990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114405) (lf 107763951829060) (lf 16712114405) (lf 16712114405))) (node (node (lf 954862087250813060) (lf 783718703467708456) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416622745) (lf 8265042151815214858270) (lf 12416622745) (lf 12416622745)) (node (lf 8265145767599913156766) (lf 135802840809540) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 140204578824383) (lf 999895883829723150) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1335331) (lf 1116999921649516590) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 9298167925027583557696) (lf 581699) (lf 581699)) (node (lf 15504023753) (lf 81373256810504) (lf 15504023753) (lf 15504023753)) (node (lf 3195179) (lf 1071964473386713156) (lf 3195179) (lf 3195179))) (node (node (lf 12416589993) (lf 1035937878545055816) (lf 12416589993) (lf 12416589993)) (node (lf 1925259) (lf 98415821291534) (lf 1925259) (lf 1925259)) (node (lf 69826572574767) (lf 1071960074534895624) (lf 69826572574767) (lf 69826572574767)) (node (lf 3457381) (lf 882795692287361060) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1335431) (lf 3391859) (lf 12617908352) (lf 1335431)) (node (lf 130304812884133) (lf 1117009268907638868) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040845519) (lf 107764153155652) (lf 16040845519) (lf 16040845519)) (node (lf 8855513644349823500462) (lf 8781713103371979554824) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 918828891648401546) (lf 878297595049787416) (lf 1071978764487606352) (lf 918828891648401546)) (node (lf 11363716797751741530148) (lf 900812294115098664) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16711753881) (lf 135805524934764) (lf 16711753881) (lf 16711753881)) (node (lf 13872528070710259515448) (lf 108861047046214) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268893333) (lf 1080956278874701864) (lf 10268893333) (lf 10268893333)) (node (lf 139101174472891) (lf 9298239969427482083368) (lf 139101174472891) (lf 139101174472891)) (node (lf 15369789603) (lf 108864268591174) (lf 15369789603) (lf 15369789603)) (node (lf 70926889590849) (lf 8781541969884674048014) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 125906229502117) (lf 1135014320561684532) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 9298239993616737894484) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117019166727536808) (lf 8190993954647226564616) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3440955) (lf 1071946881603321892) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 1062971569662165086) (lf 13221568645)) (node (lf 105015240155279) (lf 1026943869671735392) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698602707) (lf 135805524869228) (lf 14698602707) (lf 14698602707)) (node (lf 958547) (lf 12617678988) (lf 958547) (lf 958547))) (node (node (lf 79724190736521) (lf 1080971123154092056) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515699) (lf 1026930675867746376) (lf 1515699) (lf 1515699)) (node (lf 16846119067) (lf 108861986889798) (lf 16846119067) (lf 16846119067)) (node (lf 17114816747) (lf 96766956519438) (lf 17114816747) (lf 17114816747))) (node (node (lf 6375596047) (lf 1008900883859898412) (lf 6375596047) (lf 6375596047)) (node (lf 4362592303) (lf 9371954890327439704108) (lf 4362592303) (lf 4362592303)) (node (lf 130307497681093) (lf 135802840023108) (lf 130307497681093) (lf 130307497681093)) (node (lf 3416479) (lf 10335977600) (lf 3416479) (lf 3416479))) (node (node (lf 11745419427) (lf 1144016569262653498) (lf 11745419427) (lf 11745419427)) (node (lf 1477224663142137864) (lf 9372063014101892137072) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1941613) (lf 103364428890120) (lf 1941613) (lf 1941613)) (node (lf 3244363) (lf 107762474942532) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10134610055) (lf 98965711314996) (lf 108864268664902) (lf 10134610055)) (node (lf 106114751783057) (lf 1035953271707844708) (lf 106114751783057) (lf 106114751783057)) (node (lf 52232641470535) (lf 135802303660046) (lf 52232641470535) (lf 52232641470535)) (node (lf 9224480056518695862450) (lf 130852219617390) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161207443) (lf 1026907585788018718) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 1117024658647875696) (lf 4362543157) (lf 4362543157)) (node (lf 105784551419033653416149022) (lf 98417297195044) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104597409980) (lf 792723703900438542) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 8191210140077751713934) (lf 900827139535339566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 8855446060660679245876) (lf 17114325151) (lf 17114325151)) (node (lf 13208400242012121219110) (lf 135804584968272) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375385) (lf 11812372608) (lf 3375385) (lf 3375385))) (node (node (lf 92919941079177) (lf 1116998270033264704) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679555) (lf 882803942382665736) (lf 1679555) (lf 1679555)) (node (lf 9298240007368016167116) (lf 882802293115224072) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3539287) (lf 891809494249029668) (lf 3539287) (lf 3539287)))) (node (node (node (lf 110511187435657) (lf 126453502009446) (lf 1071964470836330564) (lf 110511187435657)) (node (lf 8855301943827497320592) (lf 1144040762276560998) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430150809) (lf 90169886007332) (lf 14430150809) (lf 14430150809)) (node (lf 16980549845) (lf 129754184384620) (lf 16980549845) (lf 16980549845))) (node (node (lf 5838725143) (lf 837761898996252712) (lf 5838725143) (lf 5838725143)) (node (lf 16711688377) (lf 7822194198753371848744) (lf 16711688377) (lf 16711688377)) (node (lf 6510338129) (lf 135802975027270) (lf 6510338129) (lf 6510338129)) (node (lf 1148555360443678910) (lf 882808890587643918) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 811043) (lf 1144021519413788718) (lf 811043) (lf 811043)) (node (lf 1728707) (lf 9372062987713613070400) (lf 1728707) (lf 1728707)) (node (lf 16175128745) (lf 103363489366024) (lf 16175128745) (lf 16175128745)) (node (lf 3326251) (lf 1071965572898340934) (lf 3326251) (lf 3326251))) (node (node (lf 3959808045) (lf 1117002671837872200) (lf 3959808045) (lf 3959808045)) (node (lf 15906480269) (lf 9933258871) (lf 15906480269) (lf 15906480269)) (node (lf 110621361578709332567834702) (lf 8191237149027105013768) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3457383) (lf 882795695508586532) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 286727) (lf 3244397) (lf 1071946878650286116) (lf 286727)) (node (lf 1342130966965370914) (lf 963886877818667092) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 7449747535) (lf 98417297686564) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735787) (lf 8191246156226359771144) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7379454317793297612932) (lf 136352529252472) (lf 1062957272789778500) (lf 7379454317793297612932)) (node (lf 483379) (lf 1144046256076603504) (lf 483379) (lf 483379)) (node (lf 14430052505) (lf 11812372599) (lf 14430052505) (lf 14430052505)) (node (lf 9298276040562678857908) (lf 12617613392) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10671546515) (lf 900827139132686376) (lf 10671546515) (lf 10671546515)) (node (lf 1531963) (lf 9297996775047603634216) (lf 1531963) (lf 1531963)) (node (lf 8657838175) (lf 129754184122419) (lf 8657838175) (lf 8657838175)) (node (lf 70927023841393) (lf 1071960074937548814) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1351717) (lf 954870335466537012) (lf 1351717) (lf 1351717)) (node (lf 11953868501719538221060) (lf 9298167929425630068808) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16175112393) (lf 1062926487001071624) (lf 16175112393) (lf 16175112393)) (node (lf 3391797) (lf 9933160528) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335443) (lf 3375481) (lf 1071964475265761348) (lf 1335443)) (node (lf 1062946280693858444) (lf 1008923977362178134) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1513262256791076936) (lf 108861047365702) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 70926084202605) (lf 103363623616526) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1216014783430647814) (lf 878307490654584856) (lf 8781713150650979549278) (lf 1216014783430647814)) (node (lf 103915996881045) (lf 1135001673762045996) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117015867253129368) (lf 90170289217572) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2056315) (lf 122055186694224) (lf 2056315) (lf 2056315))) (node (node (lf 12416393353) (lf 1135014319756378152) (lf 12416393353) (lf 12416393353)) (node (lf 139101174472885) (lf 9297996777246626889772) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930162520133) (lf 129754990010476) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926621089857) (lf 999877191192526862) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 8412526037914533249156) (lf 900827140340645946) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489772093634) (lf 9298167937122211463254) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 893035) (lf 96766956470280) (lf 893035) (lf 893035)) (node (lf 3195205) (lf 11812421712) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 83572548526104) (lf 130853695914094) (lf 13221666949)) (node (lf 855780697969049742) (lf 1080987063388209219) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7852433477) (lf 12013633664) (lf 7852433477) (lf 7852433477)) (node (lf 2007267) (lf 129752305336428) (lf 2007267) (lf 2007267))) (node (node (lf 79724123619464) (lf 1143997877564981272) (lf 79724123619464) (lf 79724123619464)) (node (lf 1564851) (lf 1008922874427998292) (lf 1564851) (lf 1564851)) (node (lf 8389402709) (lf 130853897453678) (lf 8389402709) (lf 8389402709)) (node (lf 2072701) (lf 999880490666934286) (lf 2072701) (lf 2072701))) (node (node (lf 122606218076311) (lf 1116987274916986924) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228243487) (lf 9150422825756193669166) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 1112519962998456388) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 90169886244900) (lf 3211529) (lf 3211529))) (node (node (lf 8486285992611741450374) (lf 954870336271843392) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512009) (lf 806222407751811080) (lf 13490512009) (lf 13490512009)) (node (lf 13429734148749317144620) (lf 1062934183582466056) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3211601) (lf 108861986570310) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7305658333200028598407) (lf 107215269789760) (lf 1062971570467471454) (lf 7305658333200028598407)) (node (lf 132503030833321) (lf 1135032459752079460) (lf 132503030833321) (lf 132503030833321)) (node (lf 12618104422856248573974) (lf 1112497969141694478) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121131061) (lf 891802895568650276) (lf 8121131061) (lf 8121131061))) (node (node (lf 99516071190661) (lf 1116999920575774750) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543129) (lf 8265006119719660945432) (lf 4362543129) (lf 4362543129)) (node (lf 123710025162911) (lf 98417297588260) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023595583) (lf 8191093037137563779086) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 6509813785) (lf 1026916381881040942) (lf 6509813785) (lf 6509813785)) (node (lf 106115557171377) (lf 9150666026733141884986) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911047) (lf 135805658841168) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 129754989756524) (lf 3309861) (lf 3309861))) (node (node (lf 101716705222821) (lf 1144021520621748288) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794255) (lf 98415418146824) (lf 1794255) (lf 1794255)) (node (lf 9298240007367613317292) (lf 1071953477465128968) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3211615) (lf 882808892064038948) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1106053) (lf 3260783) (lf 1062939680603734052) (lf 1106053)) (node (lf 103915728511141) (lf 1026937272601968724) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302181903) (lf 12013928588) (lf 5302181903) (lf 5302181903)) (node (lf 140203907735759) (lf 999873890375827464) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1171595) (lf 139651064135806) (lf 1071965570347958342) (lf 1171595)) (node (lf 1532083) (lf 1144050654123114616) (lf 1532083) (lf 1532083)) (node (lf 15101239449) (lf 108861583835187) (lf 15101239449) (lf 15101239449)) (node (lf 974935) (lf 12617613440) (lf 974935) (lf 974935))) (node (node (lf 14429642887) (lf 963877533915988008) (lf 14429642887) (lf 14429642887)) (node (lf 855787295844221082) (lf 8265096200508301541416) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8657838161) (lf 130853695766579) (lf 8657838161) (lf 8657838161)) (node (lf 70927023808609) (lf 8191237152325639897102) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 55528894308389) (lf 1026927929504596020) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670172896167502018) (lf 9372026963314640552008) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16712081609) (lf 693632417067548680) (lf 16712081609) (lf 16712081609)) (node (lf 3408183) (lf 96768030359588) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3473785) (lf 1062958375522631750) (lf 1089541)) (node (lf 4228243471) (lf 1080981571400237142) (lf 4228243471) (lf 4228243471)) (node (lf 5839167571) (lf 9396215888) (lf 5839167571) (lf 5839167571)) (node (lf 1657395039200723052) (lf 999877191997833230) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 96217938927759) (lf 963853892469833752) (lf 96217938927759) (lf 96217938927759)) (node (lf 6936804533563976614036) (lf 1116994971833925690) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 745555) (lf 11812421751) (lf 745555) (lf 745555)) (node (lf 8523833451) (lf 1062971567246245982) (lf 8523833451) (lf 8523833451))) (node (node (lf 981871590588432522) (lf 878297596391964716) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9298023808194401697964) (lf 8265096202707324796972) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 64328208785445) (lf 12617515059) (lf 64328208785445) (lf 64328208785445)) (node (lf 116061638510497148659564608) (lf 90170289455140) (lf 116061638510497148659564608) (lf 116061638510497148659564608))) (node (node (lf 3154452519) (lf 1035930178205564986) (lf 3154452519) (lf 3154452519)) (node (lf 8486466157489704943750) (lf 9150666047623862812768) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1007723) (lf 81372987916296) (lf 1007723) (lf 1007723)) (node (lf 3162439) (lf 11812421760) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764803079) (lf 92368641548328) (lf 1062957276816310340) (lf 4764803079)) (node (lf 1071961176664227982) (lf 1135030260728823904) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 117112149942421) (lf 135799619305486) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023651) (lf 11812421772) (lf 2023651) (lf 2023651))) (node (node (lf 96766755176584) (lf 783713205909569566) (lf 96766755176584) (lf 96766755176584)) (node (lf 1564823) (lf 1026943870007279712) (lf 1564823) (lf 1564823)) (node (lf 1567320846489043028) (lf 135801498533924) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 14020102025499227619436) (lf 738675010813853710) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 122606218043535) (lf 1144008872681259052) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575583) (lf 8855446057362144362542) (lf 12953575583) (lf 12953575583)) (node (lf 130307497435301) (lf 999907975236206643) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211535) (lf 12617908372) (lf 3211535) (lf 3211535))) (node (node (lf 10920724715757726105608) (lf 1008913531800387648) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13490495625) (lf 98416626565128) (lf 13490495625) (lf 13490495625)) (node (lf 132507057873125) (lf 7231862342004387381256) (lf 132507057873125) (lf 132507057873125)) (node (lf 3342673) (lf 129752707727440) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9740205152082650513412) (lf 116561319952468) (lf 130854501220462) (lf 9740205152082650513412)) (node (lf 106114751733905) (lf 1080990363735162982) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967038103) (lf 1062927584633184270) (lf 14967038103) (lf 14967038103)) (node (lf 7852564533) (lf 1071946880663797796) (lf 7852564533) (lf 7852564533))) (node (node (lf 954862087250813074) (lf 1144021518340046878) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8120639513) (lf 7822194193255813709854) (lf 8120639513) (lf 8120639513)) (node (lf 140202699579551) (lf 16577429680) (lf 140202699579551) (lf 140202699579551)) (node (lf 69826438225983) (lf 882802293517877262) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 794689) (lf 1080959577409585198) (lf 794689) (lf 794689)) (node (lf 106115624272048) (lf 8265042170506912530496) (lf 106115624272048) (lf 106115624272048)) (node (lf 9076870067985174806694) (lf 1071986461069115443) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506473) (lf 107762072289348) (lf 3506473) (lf 3506473))) (node (node (lf 12416524453) (lf 1008916274136809539) (lf 12416524453) (lf 12416524453)) (node (lf 1925315) (lf 1062947927477813256) (lf 1925315) (lf 1925315)) (node (lf 62129856929839) (lf 103363220471816) (lf 62129856929839) (lf 62129856929839)) (node (lf 3514795) (lf 1071960076413943844) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 122058408591454) (lf 1597573)) (node (lf 130304812916909) (lf 1080980468130512980) (lf 130304812916909) (lf 130304812916909)) (node (lf 14966972615) (lf 12617613431) (lf 14966972615) (lf 14966972615)) (node (lf 140203773255855) (lf 8707863076682223829000) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 774698310208405636) (lf 774702708119928856) (lf 8781713137456840015942) (lf 774698310208405636)) (node (lf 1387139475112869924) (lf 1008893187614048286) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16711950537) (lf 16577101904) (lf 16711950537) (lf 16711950537)) (node (lf 2023639) (lf 1062957273595084868) (lf 2023639) (lf 2023639))) (node (node (lf 3825410057) (lf 1026927928699289640) (lf 3825410057) (lf 3825410057)) (node (lf 1126004372998078618) (lf 8855446054063609479208) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181475939) (lf 16577331328) (lf 7181475939) (lf 7181475939)) (node (lf 70927023611969) (lf 891790796914212878) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 125906229436579) (lf 1116991672963498036) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172895966150788) (lf 9150593983432754987092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1117024664420122824) (lf 7231763262812585050120) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3522871) (lf 90170288898084) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 129754184122448) (lf 9463472261)) (node (lf 11142328850567594819598) (lf 1135024766928781398) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430150867) (lf 129751768203315) (lf 14430150867) (lf 14430150867)) (node (lf 16175177905) (lf 10335977612) (lf 16175177905) (lf 16175177905))) (node (node (lf 7600842263877932630150) (lf 1026927927625547800) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9002857884217955877012) (lf 1144019868133081152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16846151899) (lf 135802840629316) (lf 16846151899) (lf 16846151899)) (node (lf 16980599019) (lf 129751768367212) (lf 16980599019) (lf 16980599019))) (node (node (lf 1302559) (lf 900827139401121836) (lf 1302559) (lf 1302559)) (node (lf 1135012671898681516) (lf 9298122878036193493036) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15906676963) (lf 891820490371940420) (lf 15906676963) (lf 15906676963)) (node (lf 3227907) (lf 10335977552) (lf 3227907) (lf 3227907))) (node (node (lf 11745435815) (lf 1116999922454822970) (lf 11745435815) (lf 11745435815)) (node (lf 44535120453641) (lf 9372063005305799114848) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943843) (lf 81372988309512) (lf 16040943843) (lf 16040943843)) (node (lf 3490121) (lf 130854501433454) (lf 3490121) (lf 3490121)))) (node (node (node (lf 10134560903) (lf 95667176431662) (lf 999907981544636486) (lf 10134560903)) (node (lf 106114751783081) (lf 1144037459110920259) (lf 106114751783081) (lf 106114751783081)) (node (lf 134704470204565) (lf 98418103009294) (lf 134704470204565) (lf 134704470204565)) (node (lf 1859795) (lf 10335912016) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 954870333990141982) (lf 10403094675) (lf 10403094675)) (node (lf 2023575) (lf 1135030261064368224) (lf 2023575) (lf 2023575)) (node (lf 69825364451359) (lf 882803944261713956) (lf 69825364451359) (lf 69825364451359)) (node (lf 1139548161054703804) (lf 891797398144729102) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 999903581552459926) (lf 864786795295408174) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325179) (lf 9298276001523035996206) (lf 17114325179) (lf 17114325179)) (node (lf 61029808365639) (lf 1062958375723958342) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391763) (lf 122057603055710) (lf 3391763) (lf 3391763))) (node (node (lf 1333096278779019272) (lf 1035935129564659776) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 876635) (lf 135801498304520) (lf 876635) (lf 876635)) (node (lf 139104396091565) (lf 8707601867903835865096) (lf 139104396091565) (lf 139104396091565)) (node (lf 3424599) (lf 1071986464021921900) (lf 3424599) (lf 3424599)))) (node (node (node (lf 84122371432581) (lf 123158389719136) (lf 891820486949388356) (lf 84122371432581)) (node (lf 7084346957107568115856) (lf 1135033559263707238) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 15101255893) (lf 1071955127135223822) (lf 15101255893) (lf 15101255893)) (node (lf 16712114389) (lf 108863463456838) (lf 16712114389) (lf 16712114389))) (node (node (lf 2080579607) (lf 878297596123529256) (lf 2080579607) (lf 2080579607)) (node (lf 16711622837) (lf 9371846796239801221150) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161129118) (lf 108863462883379) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 140204578693311) (lf 1062946278613024782) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 303139) (lf 1135002772938129454) (lf 303139) (lf 303139)) (node (lf 680003) (lf 9371954901322555981888) (lf 680003) (lf 680003)) (node (lf 15504023721) (lf 84671791693832) (lf 15504023721) (lf 15504023721)) (node (lf 3244331) (lf 108861583917126) (lf 3244331) (lf 3244331))) (node (node (lf 11879653513) (lf 1080973871060746312) (lf 11879653513) (lf 11879653513)) (node (lf 8634058124478226382986) (lf 135799216635918) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 61030076833839) (lf 103363220865032) (lf 61030076833839) (lf 61030076833839)) (node (lf 3359079) (lf 8191237164420267802660) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1597575) (lf 3473779) (lf 891820490170613828) (lf 1597575)) (node (lf 130303739076749) (lf 1135023663659057236) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972559) (lf 107761535737924) (lf 14966972559) (lf 14966972559)) (node (lf 9372026984762365821102) (lf 81373391061006) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 918828891447050372) (lf 810731505138958360) (lf 122054381387856) (lf 918828891447050372)) (node (lf 103916265447589) (lf 900814493138354220) (lf 103916265447589) (lf 103916265447589)) (node (lf 1117015867253227720) (lf 130851816718387) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1693419988264583224) (lf 999907978323411014) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10268893321) (lf 1080971124227833896) (lf 10268893321) (lf 10268893321)) (node (lf 103916399665325) (lf 9298275998224501112872) (lf 103916399665325) (lf 103916399665325)) (node (lf 15772475619) (lf 12617932880) (lf 15772475619) (lf 15772475619)) (node (lf 70926889525345) (lf 891790800135438350) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 125906229436549) (lf 1144013270727770164) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217785703672605851654) (lf 9298276022413756923988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664419893416) (lf 8707502788712033533960) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3473723) (lf 90170289291300) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 1071978768916922462) (lf 10000375941)) (node (lf 131404458762415) (lf 1026943873429831776) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 130851279847475) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 107762072780868) (lf 811091) (lf 811091))) (node (node (lf 97316511015053) (lf 1116976279800709144) (lf 97316511015053) (lf 97316511015053)) (node (lf 1564857) (lf 1080973871396290632) (lf 1564857) (lf 1564857)) (node (lf 1126021967331868826) (lf 135802974847046) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17114816731) (lf 103364026286094) (lf 17114816731) (lf 17114816731))) (node (node (lf 6375858207) (lf 1008913530458210348) (lf 6375858207) (lf 6375858207)) (node (lf 4362592287) (lf 9298194935630231552044) (lf 4362592287) (lf 4362592287)) (node (lf 125909316706469) (lf 999906881429028932) (lf 125909316706469) (lf 125909316706469)) (node (lf 3482023) (lf 96768030310436) (lf 3482023) (lf 3482023))) (node (node (lf 15503515811) (lf 1144021520219095098) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 76974941167624) (lf 13490512069) (lf 13490512069)) (node (lf 62129722662957) (lf 882790198487318536) (lf 62129722662957) (lf 62129722662957)) (node (lf 3260747) (lf 999906879751307332) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11208351879) (lf 107214464483380) (lf 122058407919696) (lf 11208351879)) (node (lf 132504104607919) (lf 1080989264223535204) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232641372183) (lf 882783596854009870) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007157) (lf 10335912064) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 1026927928028200990) (lf 14161240211) (lf 14161240211)) (node (lf 3825639465) (lf 1135039057157390448) (lf 3825639465) (lf 3825639465)) (node (lf 105785658228184424664121374) (lf 135800692539428) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2089087) (lf 846766899428884494) (lf 2089087) (lf 2089087))) (node (node (lf 253977) (lf 954870335063883822) (lf 253977) (lf 253977)) (node (lf 1581121) (lf 9371954894725486215220) (lf 1581121) (lf 1581121)) (node (lf 13208400238163494748198) (lf 129754385449040) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490073) (lf 107764757200964) (lf 3490073) (lf 3490073))) (node (node (lf 11342766245) (lf 1116999922857476160) (lf 11342766245) (lf 11342766245)) (node (lf 1794253) (lf 1112496869227397128) (lf 1794253) (lf 1794253)) (node (lf 9298240007368016167084) (lf 891809492369981448) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3178845) (lf 96768029753380) (lf 3178845) (lf 3178845)))) (node (node (node (lf 110512261177481) (lf 126456924602470) (lf 8707863109667572662340) (lf 110512261177481)) (node (lf 8855301943827497287824) (lf 1117024658312331376) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 15101255881) (lf 90169886564388) (lf 15101255881) (lf 15101255881)) (node (lf 16980549813) (lf 130853696012398) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893331) (lf 878304193193394216) (lf 10268893331) (lf 10268893331)) (node (lf 12416524441) (lf 9297933724652820332584) (lf 12416524441) (lf 12416524441)) (node (lf 8657838175) (lf 12013928528) (lf 8657838175) (lf 8657838175)) (node (lf 1148555360443547838) (lf 891816089842401294) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 11208532131) (lf 837768496066019380) (lf 11208532131) (lf 11208532131)) (node (lf 1859779) (lf 8265096218100487585864) (lf 1859779) (lf 1859779)) (node (lf 16711999689) (lf 882782501905924104) (lf 16711999689) (lf 16711999689)) (node (lf 3391789) (lf 108861584310342) (lf 3391789) (lf 3391789))) (node (node (lf 7181033517) (lf 1135017066589290568) (lf 7181033517) (lf 7181033517)) (node (lf 129756131000460) (lf 16577101964) (lf 129756131000460) (lf 129756131000460)) (node (lf 110620845065368920025317422) (lf 8707745983091911983112) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3506535) (lf 891802891542118436) (lf 3506535) (lf 3506535)))))) (node (node (node (node (node (lf 548871) (lf 3260781) (lf 90168544067620) (lf 548871)) (node (lf 1417261) (lf 963886881576763476) (lf 1417261) (lf 1417261)) (node (lf 5436465167) (lf 90169349693476) (lf 5436465167) (lf 5436465167)) (node (lf 140203907735783) (lf 8707754990291166740488) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7379454317793767399558) (lf 138548129915004) (lf 1071964472044535876) (lf 7379454317793767399558)) (node (lf 417827) (lf 1144046259834699888) (lf 417827) (lf 417827)) (node (lf 16711868569) (lf 16577331348) (lf 16711868569) (lf 16711868569)) (node (lf 991351) (lf 122058408296542) (lf 991351) (lf 991351))) (node (node (lf 14429642899) (lf 954855489308098600) (lf 14429642899) (lf 14429642899)) (node (lf 1414197357364863026) (lf 8265006128515753967656) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 8657838161) (lf 129754386006124) (lf 8657838161) (lf 8657838161)) (node (lf 70927023841377) (lf 103363623518222) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 55528088969251) (lf 1008905281906409524) (lf 55528088969251) (lf 55528088969251)) (node (lf 11953940559313576148996) (lf 9371954905720602493000) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175112361) (lf 1071933686255829000) (lf 16175112361) (lf 16175112361)) (node (lf 3424565) (lf 1062971567783116894) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3408249) (lf 107763951730756) (lf 1597587)) (node (lf 1062952877965025420) (lf 1026938372113596502) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1513271052884099144) (lf 135802974732358) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 62129856946257) (lf 882783601685987342) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1216014783430770703) (lf 900803497686532120) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 134702859460773) (lf 1116988374764159022) (lf 134702859460773) (lf 134702859460773)) (node (lf 1117015867118911640) (lf 135800693145636) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8523849851) (lf 129751768203344) (lf 8523849851) (lf 8523849851))) (node (node (lf 828746454143238280) (lf 1144006673658003496) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 139101174472877) (lf 9298059827641410191404) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930162520101) (lf 135805525262444) (lf 59930162520101) (lf 59930162520101)) (node (lf 70926620958785) (lf 8781713106670514438158) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8412526040113556504708) (lf 963872584167505978) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7896134315035445444742) (lf 9298185957018279116896) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255299691) (lf 103364026236936) (lf 8255299691) (lf 8255299691)) (node (lf 3227973) (lf 122057603104862) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 107212585435160) (lf 891820490975920196) (lf 13221798021)) (node (lf 1071961176731410598) (lf 1080987068958376032) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1531287650685304900) (lf 16577036416) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2007251) (lf 130851816964206) (lf 2007251) (lf 2007251))) (node (node (lf 792713258540826760) (lf 1144021517937393688) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1466535) (lf 1026937272937513044) (lf 1466535) (lf 1466535)) (node (lf 794709) (lf 135805659201646) (lf 794709) (lf 794709)) (node (lf 8658067579) (lf 1062930885450235918) (lf 8658067579) (lf 8658067579))) (node (node (lf 105014032031887) (lf 1116999921515298860) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341871) (lf 9371846805035894243374) (lf 8523341871) (lf 8523341871)) (node (lf 16443547813) (lf 107764153057348) (lf 16443547813) (lf 16443547813)) (node (lf 3227913) (lf 999889287162609700) (lf 3227913) (lf 3227913))) (node (node (lf 1384489) (lf 963875882702389312) (lf 1384489) (lf 1384489)) (node (lf 13490512009) (lf 1112467182413004808) (lf 13490512009) (lf 13490512009)) (node (lf 13429788193594314407980) (lf 1071941382837223432) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3244369) (lf 1062958374046236742) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122313) (lf 109960827592776) (lf 1071978769722228830) (lf 1122313)) (node (lf 106114751766673) (lf 1135032463510175844) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967038163) (lf 98415820800014) (lf 14967038163) (lf 14967038163)) (node (lf 8389566565) (lf 90169349373988) (lf 8389566565) (lf 8389566565))) (node (node (lf 117110136316053) (lf 1134993976845107230) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120705081) (lf 9371846792941266337816) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862815) (lf 12617908275) (lf 140202833862815) (lf 140202833862815)) (node (lf 69827243663455) (lf 8707601871202370748430) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 6510092319) (lf 1026927929101942830) (lf 6510092319) (lf 6510092319)) (node (lf 869299194305118384) (lf 9298239979323086733370) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040911015) (lf 12013535312) (lf 16040911015) (lf 16040911015)) (node (lf 3375401) (lf 130854501384302) (lf 3375401) (lf 3375401))) (node (node (lf 97318121808009) (lf 954873085252239432) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925327) (lf 135798813491208) (lf 1925327) (lf 1925327)) (node (lf 1957999) (lf 96766151098376) (lf 1957999) (lf 1957999)) (node (lf 3277151) (lf 891816091318796324) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 107764757430340) (lf 1138821)) (node (lf 97318390243469) (lf 1026937276360065108) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 11812307063) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735727) (lf 1062924286098538504) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1269899) (lf 711652313336627224) (lf 108860241739846) (lf 1269899)) (node (lf 1466531) (lf 1144050657881211000) (lf 1466531) (lf 1466531)) (node (lf 16711852233) (lf 108863664848966) (lf 16711852233) (lf 16711852233)) (node (lf 2040055) (lf 891820487754694724) (lf 2040055) (lf 2040055))) (node (node (lf 7895918115861830975622) (lf 1008898684836642856) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126004373065261234) (lf 8855392010868080934952) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1843422) (lf 130853897633902) (lf 1843422) (lf 1843422)) (node (lf 70927023808577) (lf 8707745986390446866446) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 55528894341157) (lf 1035935128759353396) (lf 55528894341157) (lf 55528894341157)) (node (lf 7822338331541218279556) (lf 9372081006510169096264) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16712081577) (lf 6051171642093026263048) (lf 16712081577) (lf 16712081577)) (node (lf 3424567) (lf 103365100126244) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3506553) (lf 1071965574777389126) (lf 2483101701)) (node (lf 7449600047) (lf 1117010364661170262) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 16577036368) (lf 6107619411) (lf 6107619411)) (node (lf 16175194349) (lf 1062927586781134862) (lf 16175194349) (lf 16175194349))) (node (node (lf 113810124972175) (lf 1008889888743620632) (lf 113810124972175) (lf 113810124972175)) (node (lf 9002857885867424759972) (lf 1008911879311720512) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1007707) (lf 16577331354) (lf 1007707) (lf 1007707)) (node (lf 8523833403) (lf 1071978766501003358) (lf 8523833403) (lf 8523833403))) (node (node (lf 981886983952621706) (lf 878300894926897196) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1135012671898730676) (lf 9150539918246993887276) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 13134604257418382426180) (lf 12617932928) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 116061638510497148122693696) (lf 11812421780) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 6912548903) (lf 1080966174479351866) (lf 6912548903) (lf 6912548903)) (node (lf 1646665) (lf 9298240000213807661152) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 999880490264281096) (lf 16040960235) (lf 16040960235)) (node (lf 3211591) (lf 107764757250116) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1543626759) (lf 107213659177000) (lf 1071964476071067716) (lf 1543626759)) (node (lf 106114751783085) (lf 1135030259721961539) (lf 106114751783085) (lf 106114751783085)) (node (lf 16443416773) (lf 98416626614286) (lf 16443416773) (lf 16443416773)) (node (lf 2056419) (lf 12617728140) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 837756401438113822) (lf 1204243) (lf 1204243)) (node (lf 2023615) (lf 1035951069262037088) (lf 2023615) (lf 2023615)) (node (lf 1826911) (lf 103365099282468) (lf 1826911) (lf 1826911)) (node (lf 139105067180221) (lf 96767359172622) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122608365592719) (lf 1144021519279570988) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114341567) (lf 9298167915131978907694) (lf 17114341567) (lf 17114341567)) (node (lf 134705543946405) (lf 999907980940656710) (lf 134705543946405) (lf 134705543946405)) (node (lf 3244303) (lf 107763951894596) (lf 3244303) (lf 3244303))) (node (node (lf 1333096278779019300) (lf 1026926277485690944) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1646729) (lf 135800021909512) (lf 1646729) (lf 1646729)) (node (lf 139104396091621) (lf 7305649318299359805448) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391829) (lf 130852219371600) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9740205152083657170950) (lf 117657408987222) (lf 8191246189211708604484) (lf 9740205152083657170950)) (node (lf 132504104607913) (lf 1080990367493259366) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430036119) (lf 1062947927880466446) (lf 14430036119) (lf 14430036119)) (node (lf 7852433461) (lf 90169349767204) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230218758660702340) (lf 774711504212951080) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526453) (lf 9297933719155262193694) (lf 12953526453) (lf 12953526453)) (node (lf 140202699514015) (lf 107763951239219) (lf 140202699514015) (lf 140202699514015)) (node (lf 115457138711704186634747966) (lf 891809492772634638) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 6510092313) (lf 1080971124630487086) (lf 6510092313) (lf 6510092313)) (node (lf 106115490054320) (lf 8855446067257749012544) (lf 106115490054320) (lf 106115490054320)) (node (lf 16175128805) (lf 135805524770924) (lf 16175128805) (lf 16175128805)) (node (lf 3522857) (lf 999906879348654148) (lf 3522857) (lf 3522857))) (node (node (lf 11342749833) (lf 1008916280780783688) (lf 11342749833) (lf 11342749833)) (node (lf 1925339) (lf 1112518859460280328) (lf 1925339) (lf 1925339)) (node (lf 69826572574823) (lf 999902480496836616) (lf 69826572574823) (lf 69826572574823)) (node (lf 3375461) (lf 103365099913252) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 129754989985900) (lf 1138823)) (node (lf 130304007577741) (lf 1080980471888609364) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 16577429644) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762366017742) (lf 8781650052977196253192) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 918813498284261508) (lf 878296495538143256) (lf 1062958372301406278) (lf 918813498284261508)) (node (lf 11363716797751741530148) (lf 783718703803252776) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15101141145) (lf 122057804382302) (lf 15101141145) (lf 15101141145)) (node (lf 2039929) (lf 1071964472849842244) (lf 2039929) (lf 2039929))) (node (node (lf 1261038683667218440) (lf 1035920282600914984) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 106115557187765) (lf 9298167911833444024360) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504023779) (lf 107764757454916) (lf 15504023779) (lf 15504023779)) (node (lf 70926889590897) (lf 8191246159524894654478) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 99517413531813) (lf 1116999922052169780) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 9298167936022699835476) (lf 1630279) (lf 1630279)) (node (lf 1117024664420122792) (lf 7305550239107557474312) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3359035) (lf 999889287565262884) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 130853695766608) (lf 10000343173)) (node (lf 97318524477583) (lf 1144031962425442390) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698586323) (lf 129754385711212) (lf 14698586323) (lf 14698586323)) (node (lf 132507124990128) (lf 90169886736420) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7600842271574581174410) (lf 1035911486507892760) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 466983) (lf 954873081829687368) (lf 466983) (lf 466983)) (node (lf 14967070875) (lf 108861986488371) (lf 14967070875) (lf 14967070875)) (node (lf 16980599003) (lf 130851279994990) (lf 16980599003) (lf 16980599003))) (node (node (lf 2080563215) (lf 954857688331354156) (lf 2080563215) (lf 2080563215)) (node (lf 1564735) (lf 8855446056262632734764) (lf 1564735) (lf 1564735)) (node (lf 15369789637) (lf 1112497972765573188) (lf 15369789637) (lf 15369789637)) (node (lf 3318163) (lf 129752708055148) (lf 3318163) (lf 3318163))) (node (node (lf 11342766215) (lf 1135009370007896122) (lf 11342766215) (lf 11342766215)) (node (lf 44535120437257) (lf 9372081019704308629600) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846282987) (lf 738675010411200520) (lf 16846282987) (lf 16846282987)) (node (lf 3162443) (lf 12617728128) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208302727) (lf 95667175841838) (lf 1062958376327938118) (lf 11208302727)) (node (lf 97318524493969) (lf 1144037463741677664) (lf 97318524493969) (lf 97318524493969)) (node (lf 1098995421161226388) (lf 135801498353678) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1859763) (lf 122056126595166) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 963857191004717086) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361316282518) (lf 1144037460319125600) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825364418591) (lf 891811143516471332) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105000128700) (lf 84671925452814) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 999903581552459918) (lf 878307492130979886) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819226783) (lf 9372062977818008420398) (lf 12819226783) (lf 12819226783)) (node (lf 61029808136231) (lf 1062958371697426502) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490067) (lf 129754184450156) (lf 3490067) (lf 3490067))) (node (node (lf 1333096278779002888) (lf 1080969473014235200) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 1486246157188972610) (lf 103366106611720) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 132507057627309) (lf 8781388844198808289288) (lf 132507057627309) (lf 132507057627309)) (node (lf 3473751) (lf 129752707891308) (lf 3473751) (lf 3473751)))) (node (node (node (lf 110511187370117) (lf 125353990381668) (lf 999906875724660804) (lf 110511187370117)) (node (lf 8855301943827497320616) (lf 1135033563021803622) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430150857) (lf 98415821193230) (lf 14430150857) (lf 14430150857)) (node (lf 16712114357) (lf 11812307024) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838675991) (lf 810740301231980584) (lf 5838675991) (lf 5838675991)) (node (lf 12953526441) (lf 9298113863140357341214) (lf 12953526441) (lf 12953526441)) (node (lf 9371950412022486253726) (lf 108863665078342) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 140203773386943) (lf 1071953477867782158) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6644080675) (lf 1135014320159031342) (lf 6644080675) (lf 6644080675)) (node (lf 1614019) (lf 9150666030031676768320) (lf 1614019) (lf 1614019)) (node (lf 16712081639) (lf 738667313829806088) (lf 16712081639) (lf 16712081639)) (node (lf 3260715) (lf 999907978860281926) (lf 3260715) (lf 3260715))) (node (node (lf 12416524425) (lf 1080973874818842696) (lf 12416524425) (lf 12416524425)) (node (lf 15906480325) (lf 9933258803) (lf 15906480325) (lf 15906480325)) (node (lf 69826438324271) (lf 7305793433487435923464) (lf 69826438324271) (lf 69826438324271)) (node (lf 3408231) (lf 8707745998485074772004) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1204363) (lf 3506547) (lf 107763951337540) (lf 1204363)) (node (lf 130304812884109) (lf 1135023667417153620) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040714383) (lf 135802840514628) (lf 16040714383) (lf 16040714383)) (node (lf 9372026984762097385646) (lf 84671925944334) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1171471) (lf 878300893584719896) (lf 1071986461069115472) (lf 1171471)) (node (lf 103916265447573) (lf 954857688666898476) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008923978503880856) (lf 130853897404526) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1693423836756623416) (lf 1062958373106712646) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 101715094446217) (lf 1116985075893731368) (lf 101715094446217) (lf 101715094446217)) (node (lf 139100906021045) (lf 9372080988917983051816) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504007331) (lf 16577429584) (lf 15504007331) (lf 15504007331)) (node (lf 70926889525313) (lf 1062927584633421838) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 6641602578041397330052) (lf 1144021519816441908) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821735768159698950) (lf 9372062998708729348180) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664285675688) (lf 8781289765007005958152) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3350935) (lf 12617908378) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 122057602891870) (lf 11074117765)) (node (lf 131403519221903) (lf 1035951068926492768) (lf 131403519221903) (lf 131403519221903)) (node (lf 8043744303020015894674) (lf 130853897338990) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111830139851395718072385586) (lf 108861584408646) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 97316511015049) (lf 1116999920173121560) (lf 97316511015049) (lf 97316511015049)) (node (lf 1515687) (lf 1117002668415320136) (lf 1515687) (lf 1515687)) (node (lf 8389353557) (lf 12013748304) (lf 8389353557) (lf 8389353557)) (node (lf 17114816699) (lf 882786900355088398) (lf 17114816699) (lf 17114816699))) (node (node (lf 52228882882575) (lf 1026927928967725100) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341807) (lf 9298239971626505338924) (lf 4228341807) (lf 4228341807)) (node (lf 16443613413) (lf 1112511166905303108) (lf 16443613413) (lf 16443613413)) (node (lf 3514795) (lf 103365100077092) (lf 3514795) (lf 3514795))) (node (node (lf 11745419399) (lf 900825487919087680) (lf 11745419399) (lf 11745419399)) (node (lf 13490512069) (lf 98415687041032) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930605) (lf 891797397742075912) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293515) (lf 1062957274534608964) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355835527) (lf 102264246198330) (lf 129754989428816) (lf 13355835527)) (node (lf 132503030849681) (lf 1080989267981631588) (lf 132503030849681) (lf 132503030849681)) (node (lf 12618104422856248672326) (lf 882803942785318926) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389599349) (lf 96768030244900) (lf 8389599349) (lf 8389599349))) (node (node (lf 7748434236364146507923) (lf 1080950781316562974) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639449) (lf 1144046256412147824) (lf 3825639449) (lf 3825639449)) (node (lf 105785658228184424395685918) (lf 1071946878650048548) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70927023824959) (lf 7231862345302922264590) (lf 70927023824959) (lf 70927023824959))) (node (node (lf 532511) (lf 963865987097739310) (lf 532511) (lf 532511)) (node (lf 8657575999) (lf 9371846811632964010042) (lf 8657575999) (lf 8657575999)) (node (lf 13208400242012120989734) (lf 130849266335795) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3326241) (lf 108864268828742) (lf 3326241) (lf 3326241))) (node (node (lf 97318121824393) (lf 1135012668542779456) (lf 97318121824393) (lf 97318121824393)) (node (lf 1925325) (lf 891787497708085256) (lf 1925325) (lf 1925325)) (node (lf 8855504637150434525356) (lf 96766150705160) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3195229) (lf 999895885306118180) (lf 3195229) (lf 3195229)))) (node (node (node (lf 6198790635083801870468) (lf 131951060148336) (lf 8781650085962545086532) (lf 6198790635083801870468)) (node (lf 8855301943827363070096) (lf 1117024662070427760) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16711950551) (lf 135800693096484) (lf 16711950551) (lf 16711950551)) (node (lf 16443547861) (lf 11812307072) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671562903) (lf 864783496760524840) (lf 10671562903) (lf 10671562903)) (node (lf 16711622825) (lf 9150368779262130241576) (lf 16711622825) (lf 16711622825)) (node (lf 794719) (lf 16577331280) (lf 794719) (lf 794719)) (node (lf 1148553160883421374) (lf 103363623125006) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 15235063971) (lf 864790093830291508) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 9298113886230101524552) (lf 1613893) (lf 1613893)) (node (lf 16711999657) (lf 891789701160681480) (lf 16711999657) (lf 16711999657)) (node (lf 3440943) (lf 122055723565136) (lf 3440943) (lf 3440943))) (node (node (lf 1342130966160048162) (lf 1135017070347386952) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1695823) (lf 12013748364) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567638062) (lf 8781532959386884407304) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3539303) (lf 8191246171619522560036) (lf 3539303) (lf 3539303)))))) (node (node (node (node (node (lf 286739) (lf 3309933) (lf 8707863092075386617892) (lf 286739)) (node (lf 7315234853) (lf 1008922874092453972) (lf 7315234853) (lf 7315234853)) (node (lf 6375989319) (lf 135800693030948) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058063) (lf 8781541966586139164680) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7379454317793767399556) (lf 138551552508028) (lf 999907975236288582) (lf 7379454317793767399556)) (node (lf 417811) (lf 1135043454868357240) (lf 417811) (lf 417811)) (node (lf 15101239497) (lf 107762072191027) (lf 15101239497) (lf 15101239497)) (node (lf 1040503) (lf 129754989690988) (lf 1040503) (lf 1040503))) (node (node (lf 10671546503) (lf 954870334661230632) (lf 10671546503) (lf 10671546503)) (node (lf 105016045559963) (lf 8265042157312772997160) (lf 105016045559963) (lf 105016045559963)) (node (lf 794705) (lf 129754184212588) (lf 794705) (lf 794705)) (node (lf 70927023841345) (lf 7305793436785970806798) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 29140078370853) (lf 1008913530995081268) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940565910645915652) (lf 9371972920119112007752) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16711983305) (lf 76974941798408) (lf 16711983305) (lf 16711983305)) (node (lf 3473717) (lf 1071978767037874270) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597603) (lf 3424633) (lf 108863462965318) (lf 1597603)) (node (lf 1433647) (lf 1026938375871692886) (lf 1433647) (lf 1433647)) (node (lf 1513271053890756686) (lf 9395896371) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084202577) (lf 891790800940744718) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 9961593105864873598982) (lf 900827138058944536) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 134702859460757) (lf 900818891184865332) (lf 134702859460757) (lf 134702859460757)) (node (lf 1794139) (lf 11812421683) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 130851279847504) (lf 8389615707) (lf 8389615707))) (node (node (lf 102815008776339) (lf 1144021519011135528) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100905971885) (lf 9371846803936382615596) (lf 139100905971885) (lf 139100905971885)) (node (lf 55531981545509) (lf 130854501072947) (lf 55531981545509) (lf 55531981545509)) (node (lf 70926084087873) (lf 1062927585975828494) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 8412526040113757855876) (lf 1008908580441292858) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486430125394151096454) (lf 9371972933313251541088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909419) (lf 882786899952435208) (lf 909419) (lf 909419)) (node (lf 3293509) (lf 129754184499308) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 86871082819614) (lf 107764756643908) (lf 1105927)) (node (lf 1071953480082833550) (lf 1117015862219309152) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14295916741) (lf 81373390331918) (lf 14295916741) (lf 14295916741)) (node (lf 2007219) (lf 9933258880) (lf 2007219) (lf 2007219))) (node (node (lf 96766755192972) (lf 756691608145297438) (lf 96766755192972) (lf 96766755192972)) (node (lf 1466519) (lf 1135023663994601556) (lf 1466519) (lf 1466519)) (node (lf 1024097) (lf 12013748352) (lf 1024097) (lf 1024097)) (node (lf 8658067573) (lf 1071938084704993294) (lf 8658067573) (lf 8658067573))) (node (node (lf 122606218076303) (lf 1135001673426501676) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575611) (lf 8265096203806836424750) (lf 12953575611) (lf 12953575611)) (node (lf 15369543845) (lf 108863664291910) (lf 15369543845) (lf 15369543845)) (node (lf 3326217) (lf 1062939681945911332) (lf 3326217) (lf 3326217))) (node (node (lf 22542605918217) (lf 963877535526600768) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646789) (lf 98416223911944) (lf 1646789) (lf 1646789)) (node (lf 13429788191944845590572) (lf 792723703497785352) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3260753) (lf 1071965573300994118) (lf 3260753) (lf 3260753)))) (node (node (node (lf 40134926082057) (lf 109964250185800) (lf 122058408198238) (lf 40134926082057)) (node (lf 132504104607917) (lf 1144039659006836836) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134471) (lf 135799216144398) (lf 14430134471) (lf 14430134471)) (node (lf 8389566517) (lf 999889286625738788) (lf 8389566517) (lf 8389566517))) (node (node (lf 810731505810817156) (lf 1135014319085289502) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825541145) (lf 8855446045267516456984) (lf 3825541145) (lf 3825541145)) (node (lf 140202699612375) (lf 12617932976) (lf 140202699612375) (lf 140202699612375)) (node (lf 69827243663423) (lf 8781388847497343172622) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 532505) (lf 1035923581135798318) (lf 532505) (lf 532505)) (node (lf 106115624304824) (lf 9298276008120105762874) (lf 106115624304824) (lf 106115624304824)) (node (lf 15503777959) (lf 1062971569863491678) (lf 15503777959) (lf 15503777959)) (node (lf 3408169) (lf 12617678976) (lf 3408169) (lf 3408169))) (node (node (lf 11879653541) (lf 963880284506996808) (lf 11879653541) (lf 11879653541)) (node (lf 1695883) (lf 999897532694511624) (lf 1695883) (lf 1695883)) (node (lf 62129856929895) (lf 882808890184990728) (lf 62129856929895) (lf 62129856929895)) (node (lf 3318163) (lf 103365099520036) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 108864269058118) (lf 1204357)) (node (lf 130304007577765) (lf 1035944471856726100) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989263) (lf 16577331340) (lf 6375989263) (lf 6375989263)) (node (lf 140203773485231) (lf 1071931485487497224) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95117487743109) (lf 756688309610414104) (lf 8707863110767084290118) (lf 95117487743109)) (node (lf 1466515) (lf 1144052853146370172) (lf 1466515) (lf 1466515)) (node (lf 14295834777) (lf 108861584236614) (lf 14295834777) (lf 14295834777)) (node (lf 2089207) (lf 107761535418436) (lf 2089207) (lf 2089207))) (node (node (lf 1253401) (lf 1008913530189774888) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 9298113868637915480104) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859683) (lf 135805659381870) (lf 1859683) (lf 1859683)) (node (lf 70927023743073) (lf 8781532962685419290638) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 88255274414894044026257412) (lf 1080962875944468532) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412634141899923931268) (lf 8412724220483030745172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16174882985) (lf 792711608869699592) (lf 16174882985) (lf 16174882985)) (node (lf 3473719) (lf 882795697253416996) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 108863463358534) (lf 4630585349)) (node (lf 7449468943) (lf 1117010368419266646) (lf 7449468943) (lf 7449468943)) (node (lf 5839151123) (lf 122055186694195) (lf 5839151123) (lf 5839151123)) (node (lf 132507192107185) (lf 1071934786035892238) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 6420178585566483398790) (lf 1008913529116033048) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857885867424759956) (lf 1080969473349779520) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8255168603) (lf 12617932954) (lf 8255168603) (lf 8255168603)) (node (lf 8255135803) (lf 122055186972766) (lf 8255135803) (lf 8255135803))) (node (node (lf 981886983751221386) (lf 864785695783780396) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1135012671898730668) (lf 9298113870836938735660) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 13134604257418382426148) (lf 12617515127) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3162371) (lf 107762475499588) (lf 3162371) (lf 3162371))) (node (node (lf 6912598055) (lf 1080971125435793466) (lf 6912598055) (lf 6912598055)) (node (lf 44535120453701) (lf 9372026976508780085344) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726115) (lf 1062930885047582728) (lf 15906726115) (lf 15906726115)) (node (lf 3227975) (lf 12617728080) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764852231) (lf 94567664803884) (lf 107764757037124) (lf 4764852231)) (node (lf 97318524526737) (lf 1135030264486920288) (lf 97318524526737) (lf 97318524526737)) (node (lf 14295802005) (lf 806234502782550030) (lf 14295802005) (lf 14295802005)) (node (lf 2056403) (lf 107762475434052) (lf 2056403) (lf 2056403))) (node (node (lf 1234031381231878163) (lf 864777999202385950) (lf 1234031381231878163) (lf 1234031381231878163)) (node (lf 1368215) (lf 1080987065535823968) (lf 1368215) (lf 1368215)) (node (lf 69825498701911) (lf 103366106841124) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104664527037) (lf 103364428939278) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 855771350710796430) (lf 810743599766863918) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819325103) (lf 9150666020136072118318) (lf 12819325103) (lf 12819325103)) (node (lf 9003074083391570215076) (lf 999907976914124870) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260687) (lf 108863463522374) (lf 3260687) (lf 3260687))) (node (node (lf 1333088032240467976) (lf 1026927930309902400) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 745551) (lf 1112479277041090568) (lf 745551) (lf 745551)) (node (lf 132507057823949) (lf 738665111048454152) (lf 132507057823949) (lf 132507057823949)) (node (lf 3359063) (lf 1062971568185770078) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205152083657170948) (lf 117660831580246) (lf 8707755023276515573828) (lf 9740205152083657170948)) (node (lf 132503030800529) (lf 1117019160754192486) (lf 132503030800529) (lf 132503030800529)) (node (lf 122609976631495) (lf 1112518859862933518) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980582645) (lf 12617908364) (lf 16980582645) (lf 16980582645))) (node (node (lf 954862087049461892) (lf 878296496611885096) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416622761) (lf 8264979101420431556638) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161194702) (lf 107764153450564) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 140204578824415) (lf 96766553358350) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1297089473536049176) (lf 1116988374428614702) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 565315) (lf 9150593972437638709312) (lf 565315) (lf 565315)) (node (lf 16711999717) (lf 639588122027474952) (lf 16711999717) (lf 16711999717)) (node (lf 3162411) (lf 1062957274131955780) (lf 3162411) (lf 3162411))) (node (node (lf 101716705222793) (lf 1026930679290298440) (lf 101716705222793) (lf 101716705222793)) (node (lf 1794187) (lf 1071931485487259656) (lf 1794187) (lf 1794187)) (node (lf 62129856897071) (lf 1062952875280138248) (lf 62129856897071) (lf 62129856897071)) (node (lf 3391845) (lf 7305793448880598712356) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1204359) (lf 3359091) (lf 130854501613678) (lf 1204359)) (node (lf 103915460010125) (lf 1117009265149542484) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893165199) (lf 107761535320115) (lf 13893165199) (lf 13893165199)) (node (lf 9372026984762366017710) (lf 999873892657643528) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7527046280383705464964) (lf 783709907374686232) (lf 1062971565098647632) (lf 7527046280383705464964)) (node (lf 1387172460663054386) (lf 837761899331797032) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 16711950489) (lf 129754385776748) (lf 16711950489) (lf 16711950489)) (node (lf 1693423836756623476) (lf 107761535811652) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 84122774184073) (lf 1035935127954047016) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115557187757) (lf 9371954888128416448552) (lf 106115557187757) (lf 106115557187757)) (node (lf 15772459235) (lf 108864268189747) (lf 15772459235) (lf 15772459235)) (node (lf 70926889590881) (lf 8707754993589701623822) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 125906229469349) (lf 1135006071473012788) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687899719) (lf 9298185950421209350228) (lf 56630687899719) (lf 56630687899719)) (node (lf 1080990369708572840) (lf 639585919246123016) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3391803) (lf 1062939682348564516) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11812208720) (lf 11074084997)) (node (lf 131403519221927) (lf 1144031966183538774) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916691) (lf 129751768293484) (lf 14295916691) (lf 14295916691)) (node (lf 958563) (lf 11812372620) (lf 958563) (lf 958563))) (node (node (lf 7600842271574514024582) (lf 1080947482781679640) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 93696104730989123072213014) (lf 1008916277358231624) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14698569883) (lf 108863664898118) (lf 14698569883) (lf 14698569883)) (node (lf 16980598971) (lf 738671712278970382) (lf 16980598971) (lf 16980598971))) (node (node (lf 4228112399) (lf 954870334929666092) (lf 4228112399) (lf 4228112399)) (node (lf 4362592315) (lf 9298167914032467279916) (lf 4362592315) (lf 4362592315)) (node (lf 15369789605) (lf 107764152664132) (lf 15369789605) (lf 15369789605)) (node (lf 3326211) (lf 130852219682926) (lf 3326211) (lf 3326211))) (node (node (lf 15503532199) (lf 1135014320964337722) (lf 15503532199) (lf 15503532199)) (node (lf 1477224663142154248) (lf 9298276037806919712880) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1126030764565946594) (lf 96767359123464) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3195211) (lf 891820488694218820) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355786375) (lf 107214061830190) (lf 1071965575582695494) (lf 13355786375)) (node (lf 132503030849705) (lf 1035953267949748324) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761367) (lf 103366106660878) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 129752707989612) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 1008893187278503966) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 1135032460087623780) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424664186958) (lf 1112497970618089508) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139105000063164) (lf 1062934183985119246) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 999903581552427150) (lf 900815592314437678) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114325167) (lf 9371846808334429126708) (lf 17114325167) (lf 17114325167)) (node (lf 13208400242012121219142) (lf 1112519963132674118) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3522835) (lf 130853696077934) (lf 3522835) (lf 3522835))) (node (node (lf 97318121824421) (lf 1080971125838446656) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695949) (lf 135802303610888) (lf 1695949) (lf 1695949)) (node (lf 139104127590573) (lf 103365905285128) (lf 139104127590573) (lf 139104127590573)) (node (lf 3490135) (lf 882802294994272292) (lf 3490135) (lf 3490135)))) (node (node (node (lf 92919001391241) (lf 125357412974692) (lf 1062957271447371844) (lf 92919001391241)) (node (lf 8855234388183685070992) (lf 1144040758518464614) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16711868629) (lf 12013748372) (lf 16711868629) (lf 16711868629)) (node (lf 16980549861) (lf 122057602990174) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838659603) (lf 878300894658461736) (lf 5838659603) (lf 5838659603)) (node (lf 12953526425) (lf 8855446048566051340318) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 108863463284806) (lf 1843297) (lf 1843297)) (node (lf 1148555360443678942) (lf 96766553751566) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 319523) (lf 1144009972192886830) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 9372026958916594040896) (lf 1630403) (lf 1630403)) (node (lf 16175128777) (lf 96766419599368) (lf 16175128777) (lf 16175128777)) (node (lf 3309867) (lf 1062958373643583558) (lf 3309867) (lf 3309867))) (node (node (lf 6789194545579406164104) (lf 1117002668079775816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13758931085) (lf 12013699212) (lf 13758931085) (lf 13758931085)) (node (lf 69826438291503) (lf 882780299124572168) (lf 69826438291503) (lf 69826438291503)) (node (lf 3424615) (lf 8781532974780047196196) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1335435) (lf 3539315) (lf 999906881227702340) (lf 1335435)) (node (lf 846773498580074636) (lf 1144030866671910996) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 62128917192777) (lf 108861046964275) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372022478413690945710) (lf 738668413609869326) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1215997190170861574) (lf 837753102903230488) (lf 129750962896976) (lf 1215997190170861574)) (node (lf 101716973625493) (lf 1008900884195442732) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867253227672) (lf 90170288660516) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2040053) (lf 1071965572361470022) (lf 2040053) (lf 2040053))) (node (node (lf 10268876937) (lf 1116999921246863400) (lf 10268876937) (lf 10268876937)) (node (lf 139100906021037) (lf 9297942734051098345516) (lf 139100906021037) (lf 139100906021037)) (node (lf 8634112179769926238370) (lf 122058408616030) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889394241) (lf 8707863079980758712334) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8412526040113757855906) (lf 864793392365174842) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127007083520135) (lf 9372081013107238862932) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925227) (lf 84672328564744) (lf 1925227) (lf 1925227)) (node (lf 3547567) (lf 107763951943748) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3178881) (lf 1071986465498316908) (lf 13221601413)) (node (lf 131403384938639) (lf 1035951072684589152) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 130851279921262) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 9933258832) (lf 2023669) (lf 2023669))) (node (node (lf 97316510998665) (lf 1134990678310223896) (lf 97316510998665) (lf 97316510998665)) (node (lf 1515671) (lf 1135017066924834888) (lf 1515671) (lf 1515671)) (node (lf 745557) (lf 16577151056) (lf 745557) (lf 745557)) (node (lf 16846250171) (lf 891794099609845774) (lf 16846250171) (lf 16846250171))) (node (node (lf 52231030431759) (lf 1080958477897957420) (lf 52231030431759) (lf 52231030431759)) (node (lf 4228341791) (lf 9298276000423524368428) (lf 4228341791) (lf 4228341791)) (node (lf 15906676933) (lf 1062957276212330564) (lf 15906676933) (lf 15906676933)) (node (lf 3383707) (lf 882795696850763812) (lf 3383707) (lf 3383707))) (node (node (lf 15503581351) (lf 900827140743299136) (lf 15503581351) (lf 15503581351)) (node (lf 110514274869385) (lf 76974941724680) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792429613) (lf 84671522799624) (lf 68726792429613) (lf 68726792429613)) (node (lf 3342667) (lf 1071964473789366340) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355901063) (lf 107214867136570) (lf 130854501072976) (lf 13355901063)) (node (lf 106114751766697) (lf 1117018061242564708) (lf 106114751766697) (lf 106114751766697)) (node (lf 12618104422856248672278) (lf 1112496869630050318) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121131109) (lf 103365100011556) (lf 8121131109) (lf 8121131109))) (node (node (lf 99516071190675) (lf 1080971123556745246) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639541) (lf 1135043455203901560) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862875) (lf 1071946879254511652) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023726687) (lf 7305649321597894688782) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 794655) (lf 1008901983371526190) (lf 794655) (lf 794655)) (node (lf 8657575993) (lf 8486511182484352008250) (lf 8657575993) (lf 8657575993)) (node (lf 16040911075) (lf 130853897093200) (lf 16040911075) (lf 16040911075)) (node (lf 3195173) (lf 12617678928) (lf 3195173) (lf 3195173))) (node (node (lf 11879653543) (lf 1135014321366990912) (lf 11879653543) (lf 11879653543)) (node (lf 1679499) (lf 891811141637423112) (lf 1679499) (lf 1679499)) (node (lf 9298240007368015970476) (lf 999895883427069960) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3277149) (lf 1062946280089419812) (lf 3277149) (lf 3277149)))) (node (node (node (lf 7379382255801213173892) (lf 131954482741360) (lf 999906878006476868) (lf 7379382255801213173892)) (node (lf 1466419) (lf 1135039056821846128) (lf 1466419) (lf 1466419)) (node (lf 15101255833) (lf 11812372531) (lf 15101255833) (lf 15101255833)) (node (lf 16443547829) (lf 107764757135428) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893319) (lf 878307491728326696) (lf 10268893319) (lf 10268893319)) (node (lf 16711622809) (lf 7822257249148155150376) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329681) (lf 122057804611678) (lf 70925010329681) (lf 70925010329681)) (node (lf 9408965512754617893054) (lf 999902480899489806) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15235080355) (lf 878307492533633076) (lf 15235080355) (lf 15235080355)) (node (lf 55531042054213) (lf 9371900862525073948744) (lf 55531042054213) (lf 55531042054213)) (node (lf 15503794345) (lf 76974941405192) (lf 15503794345) (lf 15503794345)) (node (lf 3457327) (lf 129752305074256) (lf 3457327) (lf 3457327))) (node (node (lf 1342130966965370924) (lf 1144024265844047944) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5436465223) (lf 16577151116) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332299202606) (lf 882780302345797640) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3178861) (lf 8781541981979301953572) (lf 3178861) (lf 3178861)))))))
set_option maxRecDepth 524288 in
private def p39454 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16041c7869f07de00742428491092e10f44f49115223e0b840e987650ed61cfc39e87cf0fe61ecc1db913714ae282c5128a390d1210ac1cb84ff08b944de89b8505147944de34485110ab60e5c2858a20a23f022c4e889cd138a44e44e05115802a0f9c1d383df001a00841c782710102447a4f4c02107e2007c2ba85810a3e162c34689e8914b06ac00a83e70b1615d41d3802107e2007c2c0851f07be00341c7869f0d1a0fbc00e9137114a12142488497087a44ec4f4c9e9227a26f41389114a27b1c7c38989fb13fe1ac437c82c30cb144ee032808b224221b4434887910ea44e61cb837f20e208bc78348b5939a062449748a587be0034010838f003e229445888b507721444344826904e2068444988a103120b840e687650e7e1fcc2ad83b307623fc289bc0650116022403391358186219288bc289055929ae53580890116445a158c289056129ae48c81ab002a00345359137092e44d289bca41226e12442628a12a26f005400691358106448443e51338116383c1178d96a243022c04480c294d7124c2bd8499091a12045208a6b116e284c514868905ce10ac07a81d30eca1cfc3e7850308bd44668909118a263005400683cd22360202507c6b10da1280e43283b980ce210a1dbc3b70772280c1cb8a5706fe283a501ca2506fe280a897c015001a44ae08f8082a253081c73c50b98d7a42e2893c1f91361448689085752251448e1e68080a243448c0458089002a0034890912707ce0f7c0108015001a01f444088790b02162c1c78875074e21946ed839710da11dc434837f1bb144861f383df00420054006911b110216042c5848509220e3c1d39120a2470f9c1ef808b0112008400a800d00ca0314440884b0b0215d42c5838f10ea21e41d3886500ce210c242849110da21a4885c39706fe406a124c08b011209242f2910b223218b4304860d22460194062884b22562204421858b225b019c432512b8116022403280c510f222241f783e707be008400a800d22560e9c4408581090a124424b838f09de219443a886d10d221c4267839706fe41b2895c08b01120194062858b1101448e8919129a2362202893c0c5224b0f3404151238116022400a800d0b02162c8918083018a212c43a88790d12022404580c5035a42943f9873f0eca44941738842a24b022c04480c503a2060c0c48223109d448e00a83e7074e0f7c0068021071e1214248911b22430204432911f90ea21e4436886906fe44761cb8df4a237022c04480c6a233022c0448015001a446c88c80c70101446604580892231446e0458089079a4466062887ca217092404580890c6229ec885911780ca030c43e511383120732885c6311232179488589f30af6161c24c8a6b14b622dc34481ad05ce42940e9910f8fe620f43b2510b8c6224642f2910b0ade29ac34481ad10fa09644ea82e103a61d9439f87f30aba0e5c514847d090a29040b688b6a2170eb43188015001a165c3088a832216020c040849704b2290438989d4a2172a0c8878a410e26442a887ca5b07be0eb40068021071e02242448a1306fe35ea124c3ef07ce0f7c0458021002a00341239113075a092434881bf04960d241ab8355222e246453d89d5150623742b7910f071e296c5208497091211f404188b7142628a427a806706fe13546fc511784ba15d444051138116091c889825d110244562c58864a227022c1238a7b13e61a342498a41221e442e4ea825910f9092604582470492442c48c8a7b14d606b4346868910fa09644ea82e1221e290424b848908fa22dc5098a2900ce03d41cb842b03a611843b29111907a1f3a887c71f0e2629fc5418357221b1ac437c510b84ba16044404249875a165c2cc825d04a2096c43c800d003e06841d680150102092442551098112441e6bf8d7b075e35f2882c0891ae909260d6868907be0eb40068021071e21d4430884f05c206240e687650492144439f886d0fe60e5c2ad424988ee1214434884306fe019c6e54247848e0b24124510382f6070a880c28b061a192416a42ab85120aaa36cc6d90c821b5a1b6c28b0d6e0c421b4c36d05760da287fcb73175e1c8c5d950fd869a1bea87dc0890076025287cc469074943de044821b07f200f404b480390061e9641087a488c71a2c23150b3807e42ca3bec233056e1df4414878c874f0ddc1d350f5811200fc1fb8096a1e72a2c523871313b143c610680968eff20543bf40fb81fa03ec27883ef005143be04580b2a1db022c05880b3010201fc084835505f642ea271c4e302a543ae418876ea1d30bb41b347df901a1f7a873c36f0a520e12872c36f0a5200c41c24777837606e430c47358e6a1dda871c5ad07e51d8e018836f070a063c3d387e70ec5438625886588ee320cc3b850df814643068608770a1bb12d41f950db83e6020286cc4bd0b8d435e17b836aa1ab117c31e87d1106e20623d5c8310f55434e2d185c2a1a30adc3c090cf907a1e22866c2270c4209da865c1e50101432602780a2a18f07b404050c586b21ac485e50c390621d22860c8330e951d864108760a17f10ac22f50bd8d1e139437d50bb8d2206dc16a50b986a60c4a85bc3530d7a0c3a85ac41d016d42ce1fb838ea1631a3c30890af837e15aa856c5110a5d42ae16c90a98502063414a50a783e2077c16a50a58a22156234bc6850d2d) (ReplayFast.packedGroup 6 0x125c308c99301851206393870f13c1107e4308711111105ae0b58497090a107c444870f10e1107e1f783e709de0234045911b2242096408d8151083e1c3c0af88e8883f18841f883e70c360fbc277808911ae257c5288a210be21354756416b811602244c980c31086222438788710912124c4328067003a0034074816a8773059431083f107be022c04483b9069a23844a18993083e1204062888110e21a8434f85870e360d9444283250d6217743684481883e250c4c988e107720594240808b01121daa240c993069a18841f883ef01160224010801f003a1a8434f857b0b0e1234240851f087a184438d8367018627dc34783ef07ce0234045891509e2053c16382cf0cb21bbc125441f9286264c47083b902ca22ec20f8611811602240618870883f264c04580890e36107c35880c31109107e38d86a113260d34347862107e20f9c04580890df61be4308861910b2107c4328259018921661f883e70c42186400a802121f2280c42c8259046e0b542358a1310ca019c7008879072e21b242cc08b0112007c0068365018a210c442886506460c940338859033a213c0c38dce9407022c1628be30486096450146118d1e0d3437c86a11326184438d8621011602241b58367018627de13b8325110922ee4c9868f0c42291c25188bb094a166c2ce89f70e3619f42198515083e019c5438be30d6219624c9c015001a44924a1c8e107720d340b28621002a003417b8a0b1326046c040836b06ce099412c8a2d144a291c38d8942945b1a3c1f883e70df61bf4328896f94d618624a1c94312de2a1c18c912694170d3434784990906291c07d871b0df61ac4543499387724484470834d0d1e0594440848501f61bec35888710e36221207dc3ef07ce02340458021003e005400684f101f6053a470c3b9069a059431083e70116022401080151416125417b8497091611fc2cd859d074a28b450b8515216225bc0d5876b0d161a3c046808b00ca44bc08d814f11c203e44c987650e7e1f3c85f84cd0df61bf43288a6b8aca0b524c9c1d3039e0b6c0c1899314bf19fc1584a0b802a0034892808b0112030c440801d001a122424980e91416284e044808b0186210a505c0890116030c896816a92c71a3c1ab86fb0dfa194411b82d492bb0ebc5ef43b98d1e05944ae83570772258c50586b10df6284c512c3ef07ce02340458015001a0f34041811b090a053c2784a13811602240618a130112022c4d8c0c310c10ee64ae81650c42022c0448015001a0ee4512869f092e124c04180c304fa218438e89b0922b0d5c34786fb0ca224524d8c0890116030c4d88884944b0d5c34781650c42022c04489d90e3a2a1c35886f90c22166c2ca83cd0cee030c4d8827c8773022c04480c7077125760b2862112ba09ec51283b991020f9c1ef8021002a003424b848908fa44c4249838d074a21941dc8ddd1bb6295e1d78dd8944b2184509c72710e125760b286210116022400a800d0186031c1e6808304ea25744b1869f1362282e50587270e362772505c9c90e3a292a4d8c6b10da2084c36a496393b21c9c523495d82ca18841ef8021001a125c245859b0b3a27641c685150e3a2a1c35886770bae1b4c105854e92af19dc28a869107e20f9c00f800d04b2099430d856b058a0b2432c83670d9a0c8c494c19d0a9d2456046808b003a00541ab86fd02aa08dc484c10d05a91ece0e182d4876f007400680e884931a2c2f783970ab905ae0468d9e82cb446412483f107ce022c0448015001a0edc0b2863114f6186430d86a10af615bc2b287b3121209ec4ea80c30106125c0b58a409213099443e48a58e7a1d6a3d9ca5b07be0034010838f13e6246400f8015127e09dc13a81a103120d343d988b7010624223d9c68d011602242488a1301860dfc08d8cd305a90ede1f3801512de23c44b585810aea162c1d3896710a609a413883b705c2254a1dbc9630a2223c40d6868912ae0f7c0068021071e00544948189039a1d9439f87f30ab60e5c4ae84850106225c033910882cb44640458089076e29ec0b289f7079a1dae061888082b313ac0ac4165923a0f9c00a800d075a1ecc1be88a50ada0e9c53789150ed6020c04086890356023413482711286276417081d30eca1cfc3f98165145a0e5c2ae85f7151607e44d889e9851642e20b2c9d90d2611fc52390f30e3e2a1c35886f709d60594470491581160ed41d88f13045e422a452c7b3075a247400f8015001a166452f869106fe285c440826904e206844a18189114a020c45d890980ce4412452c9d907de0f9c23c848b148e43cc38f8a870d621bdc37c835909e11ece1d6863307be008400688a50f660e3429a8543088e22041348271128627640fc89b112022a2c3838a870d6e1b42480c28b0d1e1af432c48a5875a0f7c010800d071e1ece04487b3045e3a523d9c08b011238921dbc3e707be022c0108015001a29ac2c085750b160e3c1d383b7122a244448087b3090a1244484913912091ece4808089002a0034041876b0f6622941d88e98914b022474747b381120ed41d98e8c8ed744cc3b583af0f650ede00a83e7223229ac2c58575074e0f7c00680210b020e3c45283b7010644cc3b587b3075e022c04491348f67022c6ca822f1c0d1dae0458d93045e37f21dbc8a5035600541f3858b0aea0e9c1ef800d0042)) (q (ReplayFast.packedGroup 6 0x15b44e8485d85d21a14884484f82ca213c442871910c1214e40a8768909f022c0448269018d03060b2808b0112222406089470e2a24fc474884e81830d340b280c110ba21f40b2834d01822174892885290bb022c044885d11d222b242ec08b04b20dac15e824281831b5c42e80c1090e280e1db88e081830d344cb81650116022400a800d0106030413881f9223d21761a6899703f221724d3c08d011613940a849098d1e007400a86f90df605ac89d84e51211265e046898f85161af41894889801a0074444832111ad25ce15b87890e7e2446411869a91af039c4704889869a0594488888912421c5448c826711ad244610288bf0e2a22dc54588d7843e0bb41b2488982ca0d3446b90e9111123d607a80f311a9222610f88ad0356222407a80f314421c54514815911b9235e045824d04860af41b248ad92d61c544b9421f8112099c10f822491130ba44448685223e0a0c19e82b70f121cfc3c08823115a29fc4c7865d052d22b617486850e2a265c331869a90fb221438a887c843f022400f800d04ce17440d1821e8daf0594044801f001a23d4488890d115a24e4174893511ae1b5c4ab9135069a4494133895f0356269c112821f06ca174417681a2934f292c32e89570d0a0c8418b8a03134e0a0419e90d1052d1b5e49c8935121a007c00e800d0d6242e44e487231482174c36b86d114de19dc4c280e7034628e40c59118a1730c9436c86d50cf644548794935a2862944384912714f62902488c8f502ca1c8438b870b122223b449a91312282252c19290b891db2484476891914f70c944dac5d30db124d6488834d02ca1c5c47a8685011a0ba449a8947226a22fc133912512e606ac5108a7b226604543ac873f0f120adc19e89b505160c5c1855133811a09fc1408283140626d4190830a94f7022c0448065018a2212510c0f501e628c40ac88e4926b24440b2872111ea007c00686b1126a24fc19286d90daa175c33d81a314b6263c0c5913e926b24441a6868f0d621be40b28695126a127c33c862d0da124d6488834d0d1e1ac437c88f50116022400a800d126a19e423a86d50da2020c192862f018a213a49ac9350c5a1b6249ac325098a24d2488c1650e4a29ea47ac16511ea449c4888a0b93c21c94528491191ea143c45681671391209e41488268a1f05944ab82050e421c944ea88fd0a1e27dc4be450f85d21ac4347868507de0f9c144867b0da216e42e688b5139a197c34d88250e721fbc297850f0a2219644e886050df21bdc1ac846509e123d60b28911142623d45059143062a0bb489948d781ea03cc510815911ad450e8a08a510e02292a8a0c7170e162a3a899d13522661c5c4da912503f225ca892c08b04b64492899c34d226544ee00f80150c0a18340e15133a2660daa89ad13514821c5c53f51358e2a1c84525511f936a1c544d6491182ca23d4102801f001a0c8c18c819d122244d488f89f712f544d6006801d01ce44ec3859135130944ee4cd9135830e446288fc68f069a1ac437c8a2593ee26143908a25131d44660468f2a9223059447a8319121a1c843858925069a1ac488f48f5840a007c00691350e421c5c385913b2232248449286d90d62173436a81a1122219ec47a818d227d446610291350e421c5c385913b003e003489e834d223245041b282ed033a280c0c3913ea28309c4442513f811a3e3288cc68f0db21ac488c513d840a023400f800d151e1b642e681a114ce06247c6513b87e20f7c5418a7f0db21ac489cc5dd226f19dc36a5135921a0da48998a410e121c545288a4b13ee1ac448e8984a26709c443851318e421c2c5418267129544be452882c85670a24159512d911e27dc44d51278e161c344e451258c1a091a88fc8f91232249434786f90c1a23c60fc88f0911302341458888a23318b437c511584ca21c2884c1d30d3644163b48815105543ce044801f001a087c2eb81a2a173022454190b91295250e14482ed055d1b4e3698942a173174c1124a8b9126099c45b46d38e421c2c39289e1125e275435885d30da529ee0b488a094df0c8c193892f0e4a24e2523c537034128b64fb8984944b18340fc894e9427243438b8920941727dc501c9850e2e265a4fbc2e90d0a0a04331818713b31a6c14a89938ed620924abc94314961c644e449438e2e1c944ee415592721c5c4a3415182a20b2c0aa40fb8d1e03ea0acc35902b1247633d86d4922b19ec35886d491d309c406348e1811a022471948bb869a0daa444c347061521e634083230da90566046808b0212056242cc2ed0d020a2400f800d06460ab436c85cd0ba60682421c7d50ff320543fc48178e7e205c31e47b3a2221d623b5c8370f05184615f82bb011a022c0a744818d7a1bea20fc73f0f120ada1dcc83d0fe505ae00f80150df21bec306860508d61eca0b2c16502d624741dc8481083e212a240c68d092e121448687270e3623f449080fb869a1ac407d86fa883f022c0448610877318841f883e7011a022c04489250e1e1c4448688fd092e12244c9884b0182096430d88f1076e17c479b416b82ca18841dc816b15161c3c3888703148e2764543888107de0f9c1ef808b0112008400e8015001a030c06383cd1326166c2ce82f7091611fc1c6843d074a255a0b5c08b011205ac240841f10861c443b589c89087022c0448a510ed7) (q (ReplayFast.packedGroup 6 0x5ae34784e10df60b2c23840fb8502198c07d41658cee1b5a0acc34b06d503ee34282df13b103060fb801f85920daa00ac3570c3100360b281d5002a0034392801f07ce23f435880c1123a25f407d867913ee1b4a07dc4c51381030600a816503aa007c1f3800d0e4a23f439089d5018225f42878a6e81830ba434280890502198c4fb869b125e20942e987390f060a540c1822304d2218200fc165001a1c2c390801503aa030417b801f12322a0c347834d0d62265c37c8367135a0c941918a25127d007e0b2800d0e16005436181d5018203ec492801f06460da489e9130803f1c2c492801f13360c9439e41558d0a198485f869b115a1f3a07dc2f70d1e03ec1a686b102b21be41b5816b0c5e1b4200fc08d06da1c2c17b836906ce0d341a489b9076e44c2006c01503aa03040b2890d08ba1cec52887091482087c0ea816501820054486845d0e7629443848a4105ee007c00682890cf60c8c1b482ad02aa09fc0d0421f921a26143b4821f0e7d1da6192873f93ee24e239dc2f7069a0d9c1928323145a24e222ec16503aa2434174801501821a1404483e713921ac43918a4108ba1e2434d882b0e761da40e681830e7e26144fb89390ba6088c13488708e7f060c144867b05e20ab453781890e7d1e2632d865f0e7f28e436bc5cd0da118e60e682b7219e1d9222ec08b035206b40d58a3d10fa257a1f3d12714150556102913112690056060816503aa0f9c4ab913522860d344cb91250d1e284c17482f70d0a007c00a836706d62384133827102aa0cc414480e505aa11740d481c30ada1a6c415873b0ed207340c4887487cf0464470416b8d1e0fbc1f386410c8e1bec0b584f088bb19743308a1a852f0a0414b41d5818211fc24a848b02ca238408f81d50a19111634786b10ded0ede0fc897683ab00841f38015074a1334890886d109600341ef8021071a219443482e90856198434280890d36208c412873f0e721f3c3e6845d088a0ec488340c191c2059406081d5076e1b5c00e800d0c722494547865d01d20bac342848708e627fc51a806701ea1a6c3add12f02291cf64fb894a8c73059406081d5076e1b5c384870114fe007400680e912420bac342848708e627ec518806701ea04543ac875b0e7e1cf43e7882d0d3618e432f846114c60e5c2b68a72876f22fc38088c283ab03040b2801d001a07541db88c30e1222dc3c480e710b203a23c4c4d51136223c3c4832511111e261b4912d15150ede470801d001a039c1db81d501821b5c0b2801d001a03a421f848710b2213c0338788876f059417581d50dae007400683b711c2039c074811506460bb42398367069623d23f9c4f50a190ede0b282eb0d0a1d6c39e882d076e198434d43b7876e280a26ac28906460bb433d82ae876f213c3ad873d105a059417581d501821b5c34a86850cf2121c1db86210e121a6c331859d13360a2419182ed055a150436c43b785d613541db8a8289ab11cc3f9875b0e7a20b43ac873f0f9e0bac342808d011628a434d80f50c72117c26684d502a223723f9c01d001a1fca427c1d50182059400e800d124a241438489190fe7216446b478993fe1c244f943b78d0a121c239878883ab030436b81650d0a23841db848708e60754391870d05ca2a0c49288c30f1327fc51a806701ea04543ac875b0e7e1cf43e7882d0d3618e432f846114ce0e5c2b68a7683ab278445088fd05d61a14046808b090e11cc4de89c500ce03d408a87590eb61cfc39e87cf105a1a6c31c845f099a13540a888ce8183059436b80c103aa1fcc272884f10f21e240ad88a0911327dc44948798d6200740068a0310f2235a427c35b0e461e240b088b68fe71ac434790fd0df60cd41a9835906ae1e2442787f311421c8c45b484f91fa1c8c48c47f381e60bac3f986770da2175c4448723135a213c4b54889933e254c0fc892e8fe71a144448723133e254c3f989cc91131a144d6896b14b61fce14181ab0cbe25ca3c4c8cf0e46237213fc5cd0db1075635889a704fe075432d865f0da217344e688d902c222c20eac27f134e0754444888e83ab1ac434781d5116a1bdc270835706a60cd413f89a70d0a0ba43f9869b10461cfc3c4889f111a225c45581ab01f20ada44fc6b10d1e1bdc27089a711ea227a45ac6f50a19227e1748357066a269c342869b10461cfc3c482b70356254c0b088ca8fe70a0c4cf88b5113d075613f89a70d621a3c4cb86f90df61794302860d099a13840ea82eb11ea22243f98283133e22d60b088cc911323f40b088c684ff269c31086b10d860d348928997111209fc47688f111f109fe34790fd09c244941a68997099a1be430281d511ea0bac2f287f304fe0a0448482ed11691fce34287f312ce26ac0d5833d12e51fce34281ad0d36208c39f87890f9e1fcc15b85590c76117c4d2833f11a922d6342894f12f606ac19e828312e522b641e88229113196c32f86630daa1b4419185cd13110756342888f111a225c44f88ab05d206ac19e828301f20adc3c487910e7e1cf441187d70d3618e422f40c181820752442c6851221213e0fc893e83ab05940ea884f0e321c544ea484f94fe1c8c4ee41d58dae213c0ea88bf13ba05844d388e490fb18141ab824a83ab059438c865d11fa0754045808900ca26c20eac2e90d0a1a6c415873b0ed221740ea81ad116a) (ReplayFast.packedGroup 6 0x42ce33c86d4a15f0fd4319853f0bb942ae01f83f7077a151c1c750a5807603ba547c03d041a024a545c1ed00f92a0e1df805700fd29fe0818107005129de86180a0814f029c86081fc94e705cc0fe4a6f8ac60e8a533c521077a2032531c41921b9296e11380a294a30f241c64a4180ae00a251ec479074928e623483a2946b168c3c8499b93360e12518c3d7012928b62548a25944a07f2514c22f02e614a40fe88ab0b8528963bc879494430fdc01f8094918f05f44634a138dea0b52505c7e70fe9280e11781fc93ff12a43ca49fb882e017411380b693e705ec01449e1889619624eec5650c31276621f80e88a9b14ec2a6865893ab0f1c1c549d1901e17ea4e6c0d302552726853827a938b168c3c649c1882a26f62b1861893730124050494b847a02d2484c4150749231e29b855f0a3d230e11780a2916b012405148b1882e017405b484b83da020a420c6bd06a60c3241ec3c1074d20ee2b183a683df01743ce41dd83ba07bc16a4837882e0174058483380a243b2418c3ff129520a601a883c9043106445a421f8d16087a40fc6891075207620990f89037022487848198d1242922adc6890ab51576344855c8aaf1a242ab45598d1215621c1c36f07050e1e1b7838687030dbc1c0438586de0e1222fc68b08bd205634590be8d331a1434c469b8d0a1a6a230c68b08c10e761b8839c87370dc41cd429385020a4a14cc28105310e661b883988fe30a2c458479f8f3e231a3f5c41b12111e7e1ff88c28f3b105442547538f3e1d4a3b6c79f0ed91d5e41487568e6f1e7439b47798f3a1de23a8c79d0ea11e464198790801320cc004475f90661d7a067c7eb019d1f5e3f587d68fdf20543f847e7906e2062398c8370e611f8641b87ee8f2f20dc3cb477b906e1dea3dec7e710811cce41087328f5f20843d7478d90621e32397c8310e5d1eee41887e08c7b207c31e47b9903a18f23dbc81b0c790f563dd83d48f6b1ee41ea47918f6e0f523c7c7bd07a91e363da83d4856f1e4415b478b8f1e0ada3abc78d056d1d563c582b6819f1d5406747538eae033a398c753019d002639880088e6f1cdc00447338e660022397c72f001126c620590c88f9b00e41c747bf86ea1efa376c0890f990d161a286ec935b1a3c88646fb86ea1bea4d5c68f21f904b6046812c82530234094412f811a04ba098c08d02610eae1bb83aa87470ddc1d140af811602ba4d3c08b216902de04580b68def1a3c37b431385160c4a188c28b06211bfe34786fe8df31a3c37c412b811a04aa21ec3790879026604480988137022404d40938112024a1c6c37507191bf634786fc81bb0a3c06e42af85120aba4d2c691215d15ae348856a933f19ac85543a986ee0ea21d2c3770749147e1bd851e87170dd41c5439386ea0e4a1c8c37507210e3e1ba838e83030a340c040b5811602d2058c08b0161025e0448096812b022404a44718d2611c2059c41d016520361ba90b29017202c3f2c80d0fc9266e3698742932f10541f94989846a0b52407c7e7101d261629a85430cb125f636f85fc92f710744bbc23d0c3125ae02081a092bf014c4af49678aa2165a4afc05505a918e6173863892af443c0e64953870a253e40185c28e8f1e743a3494b87661092043c1f3010b02140058086834f07ac16a419f834e00440cf40b38116016c11f80b2927f050416a48c7918e101c204909892730f3403f493583ea0b523c9c2b70f3e1e4a497c59d0b3614542b54925806e07b40d34909811612d40a3890892430dd4022838e92331b248274893811a224a488c28b216d24364e589e30e16276a484c12b002e02c2470c6bb05591dbe470876e920b2acc556870b15610c3e145830e91fb160c0d147f790521fda47cc4330cb123d60f4811d00f9206640c863c91e300ec476c0d301dd23a600c81a091cb006c1f948018fba1f0a037c80110661f0a036c06f000201b2470c8310f411f4e41487d291bb06cc122430d85160c3246cc051017243ba46bc051006602e4040475d8f3a1d7246ac3f3119f16d42d986589143022c45048cd86ea00e41e4838e91970a7c16a48c79186422c20690869187100c2009090917f00941f948b7821e03a245ac6f509e522c635b830c915b0dec32c48aba1d61ffa3eec8330fb9228605a80b7113f0144065489b8112014405c80b0912f0dd41fb803f0a8e0e3a449c0d3096a04aa447c6930d1e13d2446c3db07ae2226349868f09dd21f61ee83d70ac621e6318861890eb00e4041486d80ae0efc1d348698486187a432c44f01d1218622780d3008603a242cc3d907be213e147828d0051212e2b183bd074d007600e800f07f2026a41ec1f5023a020a41dc1ad2149201e28384288f9f1f9c40347cd87ee026a37dc04507211206305860307e50c2e347835309010ab634786fa83230a2c18d82af055a0c2c020819101a600a23dfc03907920e42376c6a50d0e1c0c2f886ec8e931d2441887408f4715940e147958f7e0f523c4c6d30f851d1641087448f0b20cc400478388fe13d23b4c34d05f20daa39fc08d0112392a182c28306091cf615f82bb029d1cee41e883a8e730b2c1b546d78e961b4e41987a28d3b1ebc410874c8a1f136c213845d8fc220c43e043e7823e01fa1dbc8290f090db641e8794852b1a1434e427f8a66196210fc0f9085611820eac993052d)))) (q (q (ReplayFast.packedGroup 6 0x224ecc7af0f891f663ec845e91ab45c422f487d86ee23523b7c0310ede439a3afc0170105001e7af887d075a3a0c0038deb00661d7c08f8faf01a6039c8a3901105de02fc04248cb896a055a43ec0071bd63a0c7af875f1fce476474180071bd600cc87d8a2101260f6c1fc9047040a417401885a30a523ebc1c280d30f4e04bc39a830323e11d7e0038deb1d06404404fc0bf151d001e741800707ee411c04f83b120a20eb47af83db1f5e2734069812f06a200ec01783f920ba0f5c68d8d1d0ebe3bf443e88cb00c2017c7f3901105aa05cc294812120be27641c3475f9d06001c1fb9047013e0ec48288f5f07b63ebc4e6813306de0f5c3af48cb9d06001c1fb9047013e0ec482883ad1ebe0f6c7d789cd01a604bc1a8803b07ae346c68e9011041a079c43e801900c2017c465819c90fb44241d2846d02ad027e74180071f5e0f6c7af80d3025e0c0c1fb9047005e0fe482e85a323a6027c808475fa412017482d84fd0952480a04fc75f1d06001c7af83db1f5e273409992051dfa01248ba87a1218626e404f8411044e21f28bace83041a001c7af83db1f5e2734069812f06a200ec1fb9047005e346c68e83850706148421f81e70342067c074817b05e245d282fce83000e0fe482e85a31ebe0f6c7d780d3025e0c0c3d387350406089c117887d90fa417a3afd0511d06001c7d783db1ebe034c097830307ee411c01783f920ba168c808875f23a73f9c0b98529040e474a3afce83000e0fe482e85a300963d7c1ed8faf139a04cc069803b07ee411c01792051dfa102c3af89b9097e1d2c8f4c6d3070546ee2d6861a800f3a0c00391bb1ebd1d7e1b787910f1a1d0c3d088b6800f481c823802f06de01947418efd00923d7c01d90fb23d2026c0648205042a083482e8fe70a5205cc7d791eb13721d2c3af86d30012001c8f9520d8ea21e5236bc02f08160ec44dc86d70709482e29f8220a413051c44952079d0600fc8c18f5ea37700ec8dd49d193a21e3a8ddd1bb0129481605d8a8e8d7f0c3435f83f2a4070f0441d83a520be115c20685a72282136249cc11f1271480619e877ca27b102489e51ff8e8e01aa8fec98923f7052c05851f98a2a19628fbc03b07ee460a8fac4b307e547ce0188529070d47c6741820102e640445478fe6a3df013c20580a0a3db11b41d248b7805e0e0c45b8068a3cf12b4255802f07620e6403480f523cd47a68f48fae916f10fc45b51eb81a61044205840f20be414482d8377096a298c4e6812f0b6a052418651e9826604e44e684b520b5479e1c1838507320e6c221851121a947961e68084800f10fc0035125879644928c1c3c7230546d622791b4a3c7226c1aa88d8a3c3106c0a6889aa3bf136422b83a491ab105446a515f825e457c09551dd878620ce20b8057074e20cc1d251db80ae0ddc1e1881ca363015c8d851d9817e40428ebd0c323ab08bc4d851d384021dbc1c251d1878220ea8e7c05d22130ddc88451cd825a13d48e5c6bd06a61be28e4c1331371471e1a8812e959b08bc86f8a0295932adc56483971599471620d81471135470e05f91c1842a025a8dfc4b9096e14e28dec5b3217146ee05d90108a7314e42a48658929702ec4a545178a2e16d485c51b9940643044d851b78376151c0c051b587760e328d9c1bb0a3a06028d8c3c5107546be253878ca35b04cc4e6493583c224d28d5c12302360b528d4c40d0f192626058898921dd469e17882aea34b0dfc4e751a3847e090416a51a18296053416a498986aa26228cfc03700a202f4865519d826613d28cdc0d3025d46661c6838f0a6a42e2003c0cd000e03bc148818ea32f0b54350859ca32b064c01451938a8e1bea8c8c2bb02a5463e2d381fca31b016402d82d4a1a30fd4868493f828a24fa8c5c1ad12ae207a8c4c6750d42445a8c0c07f2302020a8c3c043230b0fd48c1c44f071946060f980c6a2ff00640d1517d883e1d940e9517b919e298a8bcc61b0ada187a8bbc12122eb046416a5173822645c63c987d8932f0ddc4cb516f826602828b6d0c322cd44ae01a912aa2d700dc03f808303ca031a8b4c06105a9459e207813901414596232843ca2c716842f785c2a2c308bc0524a63811a298a8afc3510fe143462a590d0a2bb0124034515ba27a1d2a41dc4151075456627d84caa2af14fc40651558ac6165a8a9c3f9043600f404d49978b5a265a8a8c567075144961fa9124951700dc545514f81ce1a04074514d86920d928a5c5b1229316bc32c514781ce03a43409116a28b0e6c11385510c31280e2d381731405450e2908384a2831e443f1513f86ea0fd41f9513d8b4e1e4289dc1c500d52196021886492d70fd44b549bd8b5a105431689bca26b035421e5133804606824b5c54b12411a764b582ae81e30e6c34e89b081d703c400780eaa26312dc32c512f8a2206b42ac86690fea1f84297512d869e1fc2868c5ad041e4342893c41d11352a0e01c8a82a24b14fc3e651218a7e447e1e3880ca233085487a5115877a0e3a887c0450a960e4a37fc3530d7a1bfa13fc53d04fd44361ab86f8a2130f0440e50fd8a5e1fbc3db50f987ae0f942ee50f38ff21e2a878c0430a7e43b62278392a1bb16b4868c62f0bb9433e2d6862d0bb9432685790bf8b6216bc85cc447089a196285bc189070942d631985410bb9294601c844f14a1) (q (ReplayFast.packedGroup 6 0x224c7de52eb808e230a917c23d245d23a600588e89023102495a47798bf61de440852e980ae0e9a973c7e90ea20282972c40500921094971ce8300d5098e13782631d26024c01d8f6ea5c3430c46152df8546067296ec05d10754b6e0ec817b03394b6620b87c90f82203c3dd84db09ae04cc22b80b70756089c2a885fea5af13e42008426a5ab100c200907ca2eb0f6c8ba52d380720e42968c283067e1e4a967c1ad0ab714442ad52cd864a1b6243cc41d047a21e2965c13713714b262018625084d22fe04684b9061222fa924c40b24914b1e2018424a58b16842d290fca58715041fc821b219d451602790c30f56451405150e78342067c0be82a50cb11d8e01890e70f4e1cd43e7852902e6081c2d18763246a171c14883030d860cc2960c3f9043a026295fc06f0b854af601783b507054aee46c92b9a3c606ca8efc4a90f76430c27e91670272011c8ef52498f56430c02792410142115c92452b782ee206295ac04b07354ace2a085da88df12d423792b181b610f2957c37707762072956c303044e080a955c05d25530ddc40e52a786c609d2952d201040124861de8920a54703e440a515180c245428b4c05f22d14a861fb838ca53f0d64098529d80ee0bec092529b8dbe17e294cc82f0d354a5e2858503212d4a5601f8392a52701242029171a2e201a2948c1e7033d4a3e0e69105a20a1a6a946c34b25091d26024840513721d24934519d8db64672945ce8300d94a2602e8417074929be20a8a6ea50f09ac2ce528585ee0d9a941c69b0fc2209245fc8bf025d4a060198094a4ff0ed4211527d801645fa93dc26506d149e64118698a4ef01040768023034549d62059240a4e71014211527189ca0d6437e47578d0a0bac0798756a4df18a480c526d80ba20f2935c02f133649a2931c0e524c549a61da802f00d1499e20280a2a14b0a2414790a499a700bc0168cd2a4cb041401452638d020ac2930c4050149497e2028424906b0db441a525d87fe109292dc4051dd949661f683e324af1a443478614a4ab0124035525380be0e9a928c04101cd493e4af8082a49b0e342a7524b8b42100c3c644dd8266115c26e5249826613c2923c4a908021e42922c04f0735490e1aa8244836701fc04081b32355470e01991c2a483013c1cc483380720efc419523f87f243ea91ec3af1df948ee08e9239853a039a91bc001014148d62d18200a467012c1cc52318f120e0a518c03314622362917c41d21dd470e1fc91c2a45b107446c522b8786020c24283a48bc716040d045db8bb60f742f1522980ce2172913c6b1244b13844d55223896a04b235ac029109e06e416a46b38d661ad41f9518580860eec8c25221801600640d2521f89521e3a90ec3af0845486e331869aa4331ab4182521780ba105c877521586ae18344d65213880a10947f380a2a40716b42ef51d38d620ab28e4c4f9084110b621181c701ea10b24f0c9d9106105d61d6800713c205d46f48dd71af24724015803123a547266eb91c90f4a1f141ff842323d714146f951c99b4a141c01d83850a420ffc21187c1218647ac6f78215012e433c05d91c91be147ae6d2803b21ce474e6748dc8a39347546c849538a0a189c2104813887a41720bac36f075a00bc8f5817507a20ff41ff8403080a403c82b8efb047a02ec877862b00163f9404b8205042a415482c85290c52254a0bac02f075a05d48078f5d0076204c8e4905490273d7401d88131fca33a6106809a90270dbc2d18529040e474c4a94175875a05d44098cd18f4a3342409c04b005e0dbc1c283831dfa11043e187c10f8a1eac3a2839b073201a403586890a220444409881f227a479c1428ce5850e0022409c6690fea1fec3f087d70a5e20540b984a900121e3414385ab0fcd10b627c8505085905d61d681751026339467492031dfa1f043e292118f561d148f34175809600bc3d087a90f4a1eac3a387c507360e64034806b084620c408881130a0205d2409c02f21ce480c409920f8e8a33463e28efc9027204c6688ccd1dfa27648f34813809600bc03581c5070a148401e820d034205c440992078f823bf2409c04b005e0dbc3d5872f07360a1c34491e68fef10f48a5463b8f1a1ffc2e2462b807a206a216c62b10261fdc3e985590c76117a0bac1ad06de18942d187b5085a117c3ea87d10ff2214c3b5881f0ab2073431b8175040e0a5c3b1417782ee06bc0fe5203805e0e141b785a321ce1e4490187c30c4a20c20bcc17902ee416a901c04b0e861eb4034806b07360b9c8c551eba3d60ffc74051eb875a47aa8f8c745116d47ae017836f1822304c740804b1dfa1f0c3e087c50da61eac3a2838507060e6c0358669088214448f38791227a16ac505ca0b103d479e02584a923cd47664298786a38f471c4e6505b839a416c29751d38c5241628bac3ed0bb9416e3f0876693c3416c1d6800722ea0f1c822900d07fe0dc47ad803b1dfa1f0486189e10f1a168c82591c9842a026a4f0c4a709523eb48249209139a472477c445388a627828bac3c71cfd45c6741842294ef29dc3a0514987aa1f7c265505f8d1a165282ec5e30bba1acc8a4505b878e379a828c1e7041e09f2823c53f219d404653b87c09fcf1d443e54faf8f1a1f027afc7c1218626e277ec50708453a0e3a387ca9bd71b245b24d1d80121cc43aa4d1b819a) (ReplayFast.packedGroup 6 0x12c48b2494b883a252a8dac0432369253e4a78384a52b0c8c98f5263807e4a82638c3f72529231e17892628b6716cc4634bef97de31c29aac3e50bbd4d3e14182850403169c1005347a67e109234ec69d033d4cfe3c48384a63703f40ab52df85da0daa95cc735246949be0f68084a47312a426c52078be2136a287c4a909f217ac2fa850e88bb117426d4939806a24e28b5c1212471436e08f916a802b005430a4d27806e4c6a685c04125bd2fbe5f78c3a993718a4282842697df2fbc6854737880a0dbc143828500920ed401784250e6e1f2a5f7cd5d1a4e326c01586ed0126350405f802f17dd43661fb862a9937349c64d804921b1326e6938c9b21b32fbc05f90cb8066024a64dd0cb19351bb601f86eca19710146938287050a00ec3768d4106de0ed43979206a0d70efc3e64d279a1630ec1088d26a0d30fdc4665067809649a282cc3ff07664ad2827c7890841406610e80969fdb00dc8654fb5880a430c8b04f05a356020a745c0390796436a119c2331d1537ce0288033012a28c41eb92b884673ed411980069a63104c1f94d2d875e4392119c2331be634b483491c3203134b61198df31a5a3c1428384051fda1f0c98292c924de41ac05f8d311442416491e904e9fdb168c1198df3080a1e143699019013e02fc7f68a21040e413c1b7852923e643643c84d31846646c46f94d2d846637cc0198d311a5a02e402891c520ce4cfc44d88d903660eb40038501080212a41198df301722884827836f25020fe483480070b461e443c687c30f421084872926f240a3fb299fc2331be6471483383fd07ae105c20e800720b241ac2838371095240641198df3006602e404b82050c5608547f690690b4e189492587ff0f82170c21085210a520eb43e6904ea58b28d43e1520f81be00a2119c2331d15418623483c114dd3d9e02e91d09a5f100499f4d2b8092459a456c379115908ce83085071ece3ed4119840508024d1a119c0d3007608cc82783b5005e0dbc93f87c30f821f143698745257a0e1445b843f0886110426484bf008e012402580e911e21e3478290590242482428685131a5634bc8e883c120d62e0c96281832639275602388b68f37034c45b477f817648ba119ce8b007e0fdc0038233076641648da8f6684671dfc003920f04663a2c80c80bb1e0a01247da879b07ee00fc034802d19d23fb240dc3c7112d1e6e08788611ecd1dfe003840508020ffc782906726a64162119c007103641641d983ff240e275483480071d1643d41029355101a148440d90590b464afc312934f1fda05cc01683b307fe012c1b890c321d61eac3c6872f03fa080495a84a70d5e03340d78303067a3ed4098830502661e6c050877f04654afe95f8830a69f4d5444b8e8a90373a2c9aa880d0a8e3a2c40d90f513aa088240dce8b26aa203401f92a10cfa148487a8205000e0fdc04489d520d234c4696881b1fda14d49a7906b082a18c453785630866233c32c887d0d7618529a7c5a302e618942e187ff21d607f4501934ea6ab0eec74583f700ca05d23dbc7b70fde14c29a9c05d255d4d46201862508494d3e11392171e094d360b98732a6970dc425484070f194d261de817493ab14fc4ea50ed808643b24eac9d5089e3d9a4eac3f513a945b68b687c0a68f3c149049066a68b0fd41dd93438a7e0e2a8efc40f23bd443e1fa910ea68300e41df838c9ebf10147af8efca67f1404211533d80924b9a920c3b124814b9e09c840f09fa12a4973533b880a3bf299cc03b013547fe8ff87a8a66f12a48d4533580a202f4917461d863e44b230bc61d07ca185a999c3f901354cc6069812893e70ddc03089f28c271bf4185834d065d183e307861307e54cbe3358296a65b19ac854532b811a022472653298d0203948d35327835e17bc40c429585d20a52992c49101cd1a6632e8698a64706ac0e653218cce0a5a98fc2ed263b19ec88b531b83ca068298cceb3040e39b298bc3570df94c5619386d8a6270bbc33f8197056145161a5836694970bcc1574a0788164512438c87114961324503531180de171250dc005014521c626284c71435202e4398871005106ce1aa81b287cf00d41f345ff8bfe202c26b52e7a5ce13623f4c7510fd10bee17d82d4a61f0a8c928530d83b6159c881530b80ba00a2984c29b03d60672978c03d25e14c162838426a5ef00f410b8096a5eb0fac30f52f1842e026a971c60d0c69207602583b310394b8620b805d106e0e94099845709b12076971883085570bc41554263a0424b8497883ad20ee098c40e906f076637ec05e92f71d25207683b837725e20eb4970805d103a41ec2008417074e154431092f50c62420484186df084e4b6602e87c925b2203c1e985f8a5c341dc3108f0d260a37ec31892f525c128e62098a38a5c31014213908100924b843e053059e1a4c1474952f5a5ea41da983c05701014c1697883ad20ee098c31080bf0066020402b906f0c624204841850b080a109c8ebd1d70f814c0e20b8988a60308f497fc0bb242d4bc63108e9320ee3dbc01d904b04224bc404952fd87d600a297dd06f21024be611e92169f5f3ebc21052f78066014404052f181763c34202842501763c343e090c325e10136026813501414bd62859082a5e7047c0424a7794ee01a2978c0bf1bf601244dc916725df04cc976d07b1ede))) (q (ReplayFast.packedGroup 6 0x2744684800b0032016402e8e7307fe34044508241034e08949eb8424844b00bc3e186d3070a14841128e369a1302cc0588d0123a239ca680c5e503064f5c1ff802f103a20c43e187c10da61eac9e78385256a0b5c8c54a8b8ff220aa46ccf671cc5221620b926c90b30ee444241e9a15a20641dc87ec822f045c67e811727261a3c34989d103d202e40198d0919f20ffc42c8d0f0c4a168446c8ccb21ca00c429487a5129e1f1410291c90842025c68084f707ae0f6c27748d985a20b3412280b911b20f5c97b8cea90b3342401980b9245a089c67593cd0ede332a0f4cc0f022f27441b781171cea40cc0f490350b42226c7ed90e50f42216499b903090b343943d3873508364f6c46c41e9a45a089c0f4876f1fb507a689380b900a207a442c80fd1515216642c8f5083d310748f180b9016600cc67d805103d246ac03e4df3817224e602889388edf1dbc9d2411d823a4ef2425c037079a212a08bc9d1022e37cc8f053e58f4e1f3c2e4489b879a07b446b48598172107491691270166216444d53e38a522bc29f0c0d700514f7e144828d034537ce01980b900a2022c1e688d703da37cc1be86470caa213c664854f0a5227ba9eec3ff080240a29e6c2170125226e8f181531135478608b80b900a224e47aa48f5879a235a42cc0330172014447a885921f5134e1e692ba83d302e420d91e123f607a208bc4d31cf1034601a811701a203a20f4c1e903b20b5219ec33d0609134e26989d11ce64f3472e90e50f4a1f149ec53db844e4e929ecc3ff26f24f5e3148e7ca7ab233c30d53d38606080a9e8c3cd22554f3e605893f1c954f360f68051079a44ac71b42258342068c1518224a7971f5c40a53bd853e4942782c3cd1e09043608b80d10219049e081812689a70144045837709a602e4019884f23b94e962d1820714e5134e73c84d313a2397487291b123b64ef2578c5a1129d134e20b8377274a134c1e192ba89a7134c9e54381887e0e02269ce79236239ec4e8836f080618948e487c11c9614041bb93a5006e105c02883c503da0e941d380830aa2159c091847f25b224fc57884d324954f2e8ed8e76a39310048e448f5806e014405588f5127d4eee01b81e9277527ee09989fa97c3008c0ce49d193a24f2c9c98be117ca0ec46a44be1876a0ebc5f05393882e4e4a9e5c9d119fa1a4c34883ad00a20ea41d78cf8a6ef106c0a3937702614ef63d287c51cf639dc31292d693a3274467d83ad076a0ebc5e886550c8e0df40458051277a30846a980b90066235c42781ed19aa153c9e3c52910ed4ef6028808b06ee213c0198c0a93a327449de93c727954f26069803d042e0a8c978809301ce0f6c09089cd01524f229e5cddd0762409a9e2c93f0aca4f129e4c0d3007a022c1ec83db005227340bd893ea78f0eb49e380b91be54f1e9de8e74a78b24fc0559102a787492c3e053c1842e342a0d3c1db034d4efe06b8130a77b0ebc1da89d11bb64ef405c83ad1be54ef61d789d11ce54e9e2b2910293a301749d3910913a14eee14f819c93a340cc20b83ad00ba0e9c2a883a508ae4b7481a89d10c4640da4e8c36f0b4640d4818840d277602dc11389d0a77740d4818840d02664ec29dcc3050f2f1e5c3aa53b781a603a29dac0d324a14ec625483d50fca13f426c5365896a4d929d3d3a727614ece2a28658a7630ed420b83ad00ba0e9c2a892dd1bc2378c31284032212377c28092d725b21b7c6f253ab8f924c12921c8372486485a9d3c3ad082e4aec96e93a71cf639e431285a10a52476c10385c3275639da9d3c3ad082e4aec02e83a70ace154496e8e7b1cf2397431284030b42476c01b81ed1cee020c2808123084e1f2440785fb274e392a4e8c4a913a14ebe96b93ada48e1f0a9d3c227274d049e1a8812702a54aee02880b900664aea9d5c06f25ad4ea601b8222a74f24fc45053a58116014401b884e84f308e405a834b04f146560cd9194a747067c26a827ca267003c89953a183c60a7c0cf539f808e44ec474531f80a24c7a8fdc05923f54e760a389a72737005c098539987b60fb42ef539780b626229cac23901694e4e348869300ba0eaa9c8c4a91b81385e27c85051c2d4e3e0f8827ca71b1394275849e829701640a5846b01a20464086538b8d220eaa8c7c173231d4d561eb9354a71310249195387833e4884137825721dd46a625485a723514e1631992b2a707078c9b353818836014405e91fca6ff0a3c145812ea6fb040c07e9250a6f702c40a08988a6f30ebc212525d875e49729bbc01701614dd60698041054603ba9b9c4b922614dc61c187898f1210a29b7c3db07da17829b6c4670cb14dae009802703394da620d80b6a6cf0a6c0cf536581a604c29b1c3d707ca17829b0c67f222d4d7e349810905a9417e348905e92fb189c40e4773881a25f23b0c36304f9063e3b98761031d4d769a587c0a6b70e143c48d2ea6b30a8c0cf53578f8648f298fc0bd21dd143e1e8850ea3330f1c8cc4613888a184a91ec3ff247949ae1da926aa457015c915521f8802487a4a9c40312a5490620592408d331c5434c52db8cbe1a6a91dc035247541463199050a16b083c85a40cf850e033a3a9c2870ea51cc61438730849306bc124501987f24062950c03725b549162059244946302e451851838086460a90dc2df243548661a09218a2cb) (q (ReplayFast.packedGroup 6 0x2f8a947c2e9251d51369f5944b901e1f249a84cc58c524f922e3c5290b8d330e6618cc505a934263648d08a88f158c8e8841514de45542cd84670a8a1a844679446a893082c13a5447802a45a2a22c1332445510e2a78598a88319fc8d3543f80ae0ea2a1ec8e9221150ee2909132a873193c3685437802e0e92a1ac5a10c46170253bc04914ed50ce3478616a86312a426553c3a7864d42a17c31d025d50b6011801101dd4f5e31493d6a7974f2c3fd542b8d922b6aa14c4a91bd94f9629493e521c9509e8848ebea2ab0f048aa54258c521082684c6231a112bc6294862315e1508e3148abaa843082c9ac541fa2d24aa2a0ec5a10c4a1712a0dc5a10c4a170a300c6db0c0150669b98130a82f12e432c54158c4a10fc918d23108494c1e1e29306a827151433d819ea3d310fc8f454118b3a166c28a854e8c031544300540f80ba0e92a06c6870d1217e29dac2a32769502e34f82a908a21a0a4eac01713a950261ee861aa73b12d49ce5407879a431aa02c11f10951fc61a383190fe1500e3508300a80324fc45853ff86f605f401453fd85d61a6a9fdc28901d94fe633b854ea7d7100c9f553f782464d7a9fac2ed05a94fce20090a2a18f00dc86353f180ba105c1d39243a42e06fc92153ef8d42166a9f6c451055203b29f5c5a10bf54f8e31293e2a7d310fc95e53e7894e28d29eed1a90f814d762d1935d23914f6e14e8300a7b31e4440453d78a0a10a29e7d1cf1d59478602591e0a793233c00a51e1805e4784035483d882e20f28f0d2330736419c07a91e093a31004401c4a9258a34ba373c36f1469172603785c8844b1a34251411793a2045c11286e71bba40cc4018fdb0a5200bc2d182070b8e1b2481b48039ea23e8c0038cfd19f64f222e3c3851006171a9e6c5a1266d4b861b787ab23ce1e32928c2a32782008c92852b78b4210243c852778fae4a8a86ac44308824352036c2a3007a03ac077810f004601b40e293c0a25f000c91a4d0787824b82421c34d0df91ba6034806b021e071493b46e7844a39d206ac44901a9089608b89d1044a1b9c374840307fe40b402e8401221240ea374c6e90dce210c683912ea3c718942d08529040e253a897c36f225e1f0c3e086d321ca3f748d48fe09a0f3bf43e186d321ca3cec9048f8a93e713e49d6842090871ba43738d07007a210c017836f011644bc3e187c10f8a1b4c3a292bd070a10fc29091e3256e4f3445080d311e222dc852829f0096492c25389cd025e05141868649127e27cc80753cda3523d4a95bcf2d11423e728f1cf571142405a897cd2f084a189481d4d0790863bf48e78d0724123e846538cab225d341e63f8c83225e3d3a421cde30c4a210c6ef8db723921f0c36990e51b8e2f445e98da32792375a421cdb72412368a373c6e70dd2210c7b393dd0bca4adc68387c30da643948f18fd8a56f17940c193dd1dfa4f741b787c323c649b481451e3805e1f0c36983850f8a1d143e087ab00964ad4833806b12af207c0d6811312ad341e93f8d2f0a1640f2421c6e70dd2341c83088429a07089c30b48438bca13348f18d031085478e314850b08521f0c8f186d321ca3f62683d0610dce341c374512f86de4ef2683c84307fe141c68387c3085218a48174d0787fe3d3c01786d3257a0e1421f85211142403a421c5e50a0e49fc26688431e9e48247d048438b4600bc3e186d3070a4af43e287450f821eac3b891e324664ad483385bb01ea205442192b69a070ffc81746e79ece1ba46ed83ff0dce340c9bc46e79bb60ffc1b787c30b461b9c9238dde8dcf0dbc51a84a71b461b9c6db4d038c523792374c6e91a0640ac02e93cd00ba44bc81f4d038dd240fc6f08d031062189c8204d03a07e100c3e187c10f8a1eac3a286d3207e341c681836f23ce44f29e6cd2f221240e2897c36f0f8244248d490388dd337848978fdf1bc24f3c1ff93cd00960ffc2f2802f1a0e340c3e187c90f821f1436987bd0f561d1495e838524664ad4833806b0a56149c21580f5103e06b408987f50ff61ff41dc90410fce1f5c3c988230a160d74362845f0dd21a6c395512fa25e4f3e7b3902a8ad315a41d5512f87fe17940c1912f279b49fc2859040a25f012c1ff802f0f861f043e286d30f561d1495e8385256a44bc03540d581aa45929dec7c30f821f1436987ab0e8a4bde8f38a34a4db12a451a51e3805e1f0c3698385257a1f143a287c10f560ffc40e906724664ad408891e1902a210c40f518b81a6012c45b413b8276136a856c03d2799343e02e8469075534262d085c49a031e4425e85c4914300f410b82a3102f03bc01181a48dcf051c4e6452f8fde14ba112cc0f022e032c4e88e79044a397487287a50f8a1e9c39a93d91ce6148e9ed9216844b045c6bb802f1cf22744112841b083a39dc73d85010c4a4dc421f8e4b1c6e4dd473742258306045c6bb802f181a302473c80cb13a2089473d86250806168421287c30f921f043e286d3101e1eac3a292bd070a10fc2908523102e011c02d805d24d201ac739810f038a38dc95a86e724ee17f414f8227279e228240bc403084a1f244078c0d181243bc11385fb0bfa1544373883d1ce51b9e0178403084a1f0c3698385257a19a43e287450f821eac40e923320ce155421580f5022607343b2841f0dce205a112c117019602cc6bb8c0b1cf2) (ReplayFast.packedGroup 6 0x43d410292bf0a42447a353c7850b420dc479f8c7921ea44f410284ab0d4d52a61d794a92957478c6d054a9875e18942d084091062478c3e187c10f8a31e463d949b8da61d14970445fa4221edc7a1845f017643d49dec211000d484690287b6a3fb135413a47b78f6e38fa5fac4f308e613d23dbd34317ea1eda5fcd3bd26a12fd6204837117ea2fe491e85a70f861f043e2878d0da648424bec41b23f91ede0438d7112fa38ec3db81e70a8e01149ef83b306e2022c1e38391088e11345fd8e431c8e1684312883127ee1f0c7198205248e23a48998e391c824ffc8738147061250623dbc1e7041e1504319819f20be0a24a4d8e3a8d4f1894a0d85c50d4e19943db549b841e43229cdc3ad1df925f671a939b06fa117c9cd897d075e526a4bec0871ae218cc1d780311c8e142c313895312fa1f0c3e094a7038a1b4c3d586a10d3e0e1482c82b10a42062c2a88b590926165aa53c04b075e1f0c3e087c50da61eac3a2838520b201ac2908551038a16529cdd39b1c69432686487b4a73738ec9a1939b1c7d4fde4a9806f1a114eae1e38596a7374e6c10393aaa7374e6c9d5cbfb1c862fdc4088e38a7370ecc9a887c30f0a342472347dba3521f6a9a1c0871ae147063e793aa90230fd429f86330f6a111c82e47b587ea0f1c9a1473182e64e9491a822706064e6c05b46eb8a16189c213445f902210bc05d93f708bd1b961fc91c088bf02eca358f7e885f528c4088e3f294a3a9400381730b4e084c02586331856309c1d8803108120dc42f28e5301a6482475184fd095246a489e87b50f421eb43f18733070a4ad49c480f7085e033c290852b0a4e15542ed91750f7204ec28686131d5204bc372835f06322dca09dc42f0e621f443aa845f0dd613f4254813aa94b021c6bf54a3902241dc747949f817651ae1fc82150131458e0a39364902320448b194351cc9458ea358811286a102404391631afd51ae4088e8f286b02ec9fbc03b1932001a408c8111ed54e0636494349023021c6d583b11021458e1d890e50f421eac95a820721ca1e9c3e7852922c61dba99ac2e9039920460438f431b5614a487287a70f421dbc10387cf0f56458c408530386ea00e44274087a8d6021a3bcc5a70ef2463a1fec2071cc102f6496818b1279021e1fe80bd00a23a2c0438e3a840305cc100476184261d828fdc06f283532661088092810f51ac1fe8087017a014464bc1f32245021e04380371c6923d664c8c9705a922ae20d91fa810f021c1fec1f311e9021e99a88ab187a02f475383fd075a529420b8837242e503c043823504724fda1fed33511560ff475890e50f4a1f1499a83fd1d6230f462080bd03e60f34042812327023ab48e48a2d8c523ad2455c1f31c7e527c1d780bd075a0214091811b03060ff41be9443260614a45168227040e4e94455941a945b02f4a4f921714594c0e1fe8051017a30d49818e9ca93f527c71f53e380624f8aa4fc3fd2937390c8f1c03123c54c7e31386251d65487e5ff8bfd05a9467e01b946287fb51ac1fe8205017a07cc3198277046a527c0f9863323860f3490f43fda8d60ff41d6919f263e08e411a91c3017a07cc319921fa8ca02145fb91aaa33f0ff41d6919f23860dbc05e9335082e106ca5194a503e618cca328085293e169ca4d8227046a463c8d587351862487c614549b87fa0eb405e805103e60214319949b015d529675383af1d3d528e73283af1cc528b671f83af1c790ff605e93a3238638d48e18051017a4cd41fe931f0162089c51681471c6528b61b78e451c7e100c51643fda386106c71f93351c8a0ff41b794a3044e28b2a51c051017a02bc09993352386106c722841707fa0dbc71e8e4102e6169c9a584fd0952491c3e08a250fc6481c8e44a2d9c8205cc2d38a2ca943100c2008eaca3cb07cc8f2549f80a202f411c80af069609eaa4ec3510625526e13b827b04264a32195c6d10655510e34686910c7e192ca215499831603ea40bc2a30082205aa4bc8cb025d5106a20819ca85f067c899942e83c7078c0eb82d4902f0e141c18521087e205a9d1c20f274548761ff921ca92b1ad40de82d4a86f17748a583c108ce50dc40953a38c66079c2a093a32709523615e948ca927125c2ce5491895a1e32a47c2132311523615d824aa91719bc36a505d8426176c367905ca9130f04283850d156d318e6308c630cb1521e2018f2092cf14844b3548583e6517aa41c40f14ed520692b946c902745d4409547f823e4ed2a3ec3c5074951ee1518d0b004651e608f80e6a8ef23a4a0254758a8250823c4c7890709497e92f9272a8e7057c0b48a76a4bf141411950cd8b12176a58bc04924aa101492f80a3038a4332589c63321f12c165898b170e222c12a38c13923dd49de1e685969a07154468147fb835e206493b87faa8df0d3430d52f3879a4bcaa36c2d5046e186c13d86f50de226aaa2fc05727a108de11b945ea7f70a3c9fd546b817a24e2a34c36104e9519e1b0895ea8cb1a44346859aa8c70a24146819ca8c3106c0a380b0a8bf08ec16a545da14e09daa2dc36304f5465e8539196a8b3089c30d53f585124fd20b1c16324e5450e8a187c2a7ab1bd406a93d4a74f016c9d3545785f20d9a8a1c6d322853c6e9eb8f1aa8ab1b6c482870d0e262b42a29c3dd10f14e0e1059382a8a31484a10544f8762))))) (q (q (q (ReplayFast.packedGroup 6 0x51e4640440981d20bc40774127819a021c2048c7b024e27ec3128403260a1f0c3c28c370a424e0475049fb9afa18942018e8d076a00bc8f184251cc61f0c0f386d3070a1484a108e8083fb0af41648366824f0174884840918f607f4283805d082e0ef41d38551281e0ddc0458043109e4e4c31284030b424b243e187c90f0a203c9f585f9044e1b6c45881090ace158402186250b4246d42278c3708ce0f6c1ee85210a8615b42b985c12836196436182050d8209d4093835127ea03ba0fec05d221231ec04381fd1b020f044fd41fd881231ec672850703f920f6002924a83fb1f043dd87c9101e017420b8625080620f41e08551281e4fac22b8227116204cc0fe92391d2107f620187c10f76105c1e0940f08ae18943e4880f00ba20f42a893eb044e22c409990ed0f861b4c95e843f03fa48e472a50eda47230c20fec4170782503c236805d107a159c9c981fd0242105c1e0940f08da017441e8567272607f4350850d0949339631292d726a20ed47484c7b819a31ec74c4ccd81a60c240974c7b881230a402e8417272620f41e08567281e11b472981fd024207c4350800706c64f6a63ccc79106d30ce20b83bb00ba0e9c2278043072214541bb808b01a646dc01444098812033471e49fb8a0212a4964805d082e0e9c2a8940f08ae189420187c90f82203c3dd93eb13f61362204c05d08124abc6194c7984ba22c2619ce3f0812017420b862508060eec1d385511c82140496b92d90dbe391a60dc67f0cb11cce27e909a88134d0c71f80cd1c7a38ec02e8625080616841da84250f92203c41e91cf0aa2390494d8e468727081c2e141fd927e0b5411c80b6827714840ba880c819b0e4c05d8a21072607f4066813b007602ec3728c99010e37bc01d80bb193210241b880870e660ebc6f347338c4a00ec05d8c99010e141c21087c11b7246a49048dec827704ec1c9c0cd03fa306c1c983ad294a10240439187186e360c2a38d75040e18942d08c370a4247042e14393983603340fe8c33010e2f045de87331b060e4c6bc47338812141c31284210f86021c3994c33810e03346bf4c1b819a021c6bd80cd294a07f4043923d0f861cce2d383710aab491c6c092091ae50e06290838081ef168463c40cd819a07f48fb80cd03fa00ec05d86e5193203dc2aa92051fc6412c01683b3009610242d0862526a220743e187c90f821f140e381c9101e1eac3dd8745281a4e2463d80688aab033409dd43503f9033660d81fd182607f40668c1b19ca1a9c20483b31dfa1f043d590590aaa1a249c487c50e8a1eec3e1878500960dc461b8521199a30cc734802d02e601a43998113022204ea666c5a70c4a33342e086c91cd936ce2a38c3699cb30dc29085471cbe3a1c666c5a70c4a081c95f4c798c4a4afa61bc043089e0f1c1c84c1b83fa03dc0668c370766012c2048c1b1cfe1d4c730802d1dfa1f0c3e087c50f561eec3a29059271236cc0344c379d260ecc9a887c30b420dc4608d2471c9e482474847d98082082c0f382a318210e4e1fa80430a7e18cc1c9844b20b903360fe80f7019a1f64a518c1387ea43c23ecce8f0a960fd487640cd81ee07f400387d92946012c1b88ea51cca00b40b9820723060f6c60990eb0e5e03341004c13840e1ffc6848ea8819b0334181812f1ca5304607780231a151f6674786a783ce151ca1040f783fa1a9c07b87b7817610be01d8c9881ef1a9c2d381fd081203dc21785b902f300bc1d8804b06e23bf40bc87c30f821f140b986d300121eac3a282870f6e4162217c5a7085e169c1d8840906e23bf43e187c10f8a1e143c887450da61eac82c86890b4e102495e84bd186e50741038c0123cd10be0c1802f076210240bc8efd0c4a1f0c40e86d3038a51441c240f78d4e0df40fe80f7085e39923a9c1e728e903de10585a7005e0ec4025840906e2079c685942102e214841c287a10f561e348d4872f271212ac07b87530fb11a9e2d3802f0762012c20483710d4e001c9028efd0f861f043e286d30f221eac3dd874520b24e2483386890aaa044c08891e718f23332353c0070b4e0ec42048c1118261a9c77e4179805e0ec402583711dfa1f0c3e087c50da61eac3a292bd070a4164833806b08861a2408992e102f2339288cc4bd283930de6198c3725c11ede34492e08bcf079ca314553a48e1f0c8e4445f842243d20fed21108be1edc05d80870aa607f42f38daf2232369a2f3c40900960ecc2f3802d1dfa1f0c3e087c50f561eec3a29059271201a43448db38aaa044c63dc11118f310241b8817300120a1c09d45e79e7e44647a341fd8aa6117c3db80bb06e2021c1d781fd1b5e0fe410a85a7012e002c6d989530f86491c6d694611b3d07f622f83af242200bc63c81fd106220743e187c10f8a1dc436987ab0e8a0e1482c81890d1210242d3934f25c107f622f921118f200bc02583af08123bf43e187c10f8a1dc436987ab0e8a0e1482c806b0bce17bc0c2818903f931e61d7840918f231ec77e85a70d4f1f0c3e0949b0f89154e908845f0f6e02ec04394a90aa60ecc5108da68aa7021c3db845f242252a405d85531b4e43d41088da48aa752a431285a108120dc402588310f861f243e087c5101e1eac3dd8745281a41649c485550aa61a9c016881d00d20724088911f042243d4643813b2699447e31285a11eb6) (ReplayFast.packedGroup 6 0x22c20e88e5134d302e10781e70a82067a5fec3c10ac6166a146c08b051a0a3c1bb930a97ef3d9c9f84bf1810e045a5e3c3f5178d2f2e1e3896a978f14fc88a4bc387ea411a5dec53f27552ae604591c0913f10744d3889f016929061e79304924b42c42cd48f5805e529a39fc3f50a7e176232bc2190a82249232ad0c127490b1e0ad815f15c505e639f8179178e29041638bf111ea313c05f86550cae191c3288bbd18c631b41e68bc318ba153c1d7852915712f0e05f90f50422315a5decbf1011230c2163ca4118da2ef4163484f81120dd401f884e858f29046368bf10bce313c5e182c7076a0ecc62e8bf718c10b1e5e18089058a0a34163828f17961f0c36990e518ba0dd401f802900c62fde1de8c4917bf113c9314bcba6a234bc4188c7318d241846304bbd8c5231d2520c6550c8e2ef40448bf7179602fc0198a4111ea2f7c023804f2606213c6a98cd50a9e4f1c6994bdf811200cc52090c3080a0a2c14780a122ce04cc5ef8cb721e235325efc40521860284099916711ea00cc05f8371181633045ef87c30da632846968cb107ee2ff247ac20d11e92ff65fe809698170a2c1478131094e12d43c685a31acd2f2e5de88cb1796302c65883b51899302e3768bfd842232ba5fbc4050f82232c66093050c52331a5efc0890066290405f8cb7247a28846584bbd97fa302c0468c35080a2ef486187c117be4c125dec40523de26e46108bbd19ea2fda618c0331481179e106803d0bcd30663e092c897b328d43a54bc7978e05e45ec4c0b82660a2c1478bf117fa04e409884b51861232e16182c705160a3c09488cb26fd2f665ec8bf718160eb48c38c189817302c1da80351779302e1da8bbd05120a3ca3c4bd997b20a2c5f88405177a2ff45fb808d267633d43e08c212186013c8b380a1186204cc9b24bd997e20a2c7af8bfd17ee04cc09c936518612f1e0bc873f042a470c5ec8c0b178e0a2c1479333007631247af813302523136283802f189a31dc99d929300761f0c08786d327d24fea605d1c317b20ed410a8bc7a66600ec5e34bd997b20eb410a915719122f9e01d933297b3470c5f38c5d17b23d7c145828f026604e465890f11a752f9e10a8be7080a100c63985ad215d2f9e01f808906ea213c02391c305160a3c6058bc317964cec3e090c322ce028488f8be69807300c0504c0b858a0b1c8e1803f01120dd4427806307f2302c8da8c4898170b1416391c3007e02241ba884f00c6011c60189b922ce04cc6054c3d8f8a4cea605c3f905160a3c8da8c9521e231da601d0c30f824cea47ac1e5233d05e647a817917ed2f7e3148c4292bb25745ec83b31a6525761da895c82f323d40bc82c505860ae4163828b1862458c90f48f582f21cfc14580bb11ea48bc0058bdf2392326468f4bdf993232ba5e8c0bb144123d605d808b051a0a2c14788f5239235a40668d4d06ee0174014803b192923d616182c717a2054c8e788f5058a0b0c15c82c719852f4616282c305720b1c66180bb106e23d60668cb682f31cfc0bc82c3058e13340a988f517fa02ec01d894b106e326465b80cd1a5123d616382c3099a054c5fe80bb129620dc64e80cd191905e6200873f17a234bc3e1817917ee02eca3588f51442322247ac4a9058a0b0c15c82c706de28d447a41798e7e2f4469787c30802021c0bc8bdf17d62ef405d803b0dc92f7e2548087146a0dbc6058bbc82f31cfc5e88d2f0f821eac3e184a908022f7c0bc8c03181630841b88a34981702ec01d8a2119323452601cc030176288491f8d3e9807308461a80cd20b230f42a886e9847a10742d6862f0c3105e639f8bd108022f7c69787c50e8a1f043d587c30da60a24017935b257a148421f88f1184203340259059187a1ba42a88c0310f243942cf817897bf34bc3e0808b051a0a3c1bb805d0052010c01d8c1906de0f0496e91a918792f46045828d051e2f445ef83b3076a302c1bb805d0052010c01d8c1898170a241478c531a652f7e5e8808705120a3c6058bdf075e2f64629c043089e03ba605c08b051a0a3c1bb805d005200ec5de4bd1810e2fdc5e383b3076a3234045828d051e0ddc02e8029007e3222565c50d09391cfe39f8c8094830a341478377148127ee3e28d2e8e7f1cfc654837713f6484442749fb8e7e32a467a8bd1159633fc20089fb09ee011c02e8c5322ce430c3e0927f19de460c1fb8c0a99eb0ddc146828f006a2902654ccf519520ecc1d78bd119de113c8764ca985120a3c6548bd1006a51e2654cca9181634346294acb95962f446828cf5076646dc6058c811a1b42946734d0595962f4494d805d18a603246408d0519530a2c7af8133266232a2682cd110ca2191c1d683b5147233bc2b191871a1a341436886350c4e50aa94dc3770e7e213c64092118076302a565cacb0e7e48448db8051260633bc08b8c0b19020fe405c90faa36f0ffc6298efd236e1f2a908c3ff0e7e0ebc6779303224a34440288d0518a618a48db87cb260946de145828f236d472625a9376a383014498151b78ea247bc654911f826643c625a8130a1db00d408f93fa9993015c1f349fb93f6302a565d1db19e927ee67389fb0caa191c2838c81247e42b45108d051992153c6778529159527ee6738c0b13f6032464090a5807642942278cef19cb045c63dc21d266527ee144828f0066)) (q (ReplayFast.packedGroup 6 0x3bdc93f8cff022e043c961862d11ea44f41fc90cea27b08748c480eaa2530f1c88ace7d1eb2445488fcbdf2049445688a8ef7206e013c1d79014a22b1b4c73e84071eb2445405c90371bca14041d9804b08461f043e287ab0e8a0e6c2a88bdf204a00bc1c28aa700d614840e2862d0b2d445673e8f59247e045c5109024a22700fc886c8c307ee106485b50fda3f64b22878c04b19fd43b61038a02a1d70ed46f283af2149439e042808100aa46aa85bc37523ea4662461c3dd118542968ed902e848309044d35069886e10d4097506587f2087499c48358d521b2c41a8304a0c706ac88942ef85de4c7282ac34b02ad414e0ca9188a0971c445da5049a2523972823c057077e00e4541808108f215cca1f5015a2da34ba809d1671fce4b5a7f4c3f701724a027d8c28d23b93d8e0ed93a69ec31514a054f0180824fb263ac37122792ae606991c68cdb19b463a4833957220ca086c05302193bfe10793848d330ba434c4d5b82f2356a2ffc40d0bfd3a1e20692d89d0b4f7c87343e787ce001a741d1a902c537b61fb91b487cf0f9c8258e8707ee37b26f7c8210dea1e0a6f6d1831ec50f9e1f38e869aa70dbc9ee8d2e9a4b0124691c22f24cd0f9e7d8850707ce37bc80a83b51a4602ec7808d5324e5348e1f38def076a348c9398d2f1e021fac0b14d2387ce37bc80a83b51a4a348c3e187c50da61d1495e843f1aa63c047b1803b01a623c487d89d501d20f5c178937a9aa71f0486183e71bde01246a691670266058c4498f6287cf3d8c5f88f011d06415402783e702c6354c202933b0f82430c6f64e8387ce476c0b14ded9f6202846b4c0d31acf12d4099812a87cf40546b387c121862fc47808e87017e04e48b391ef008e41547b183c307cd359e6978d53875e415480a81f328be3d8a6a6c4050092404493f40f18c361854113855101e134fe20790c30f1a00148b34d318c4a4faa0b1c1631d0928f61df805703da151c43a8831a0d64b4c1eb8a3c82c7058c4188eff010e404a418d0131a6208144188163000e083410a8fe920c6280c87587ff283614842949069209134c60b18d31017e404a698d0cb02c534a602b90c6912f0f2c44b4cd197e202e487b4831a02620c404f816290633fa4832901302c6334482483f700660f2c1c6883120c6001c05f863103e60214283848b18ba2b3a668c0071062418c0b18bf11dfe10148d890531a5a1e943e28c5d26f120c60b191c32025058e418816319a23bfa690c03f178d058e04e883101863d84809816320c6347e10a8be682c720c400385b91d0a347c8248aa71dfe10140b14aa78176045a0b1d01302c63fa468f9049000e37b401783b5154e419431881e71a421f0c3e087c50da61eac3a28383070a14848f0915520a5348668f9049000e37b41da925e82c737b468f9049005e001c1da8e851062439480987a10f521e9405d90c30e8e1f140b18efe9a3f3a141fb8d1f02ea3a14931844f1ec1347e1fb91b51ec12a9e5538eff1062334674280bb20252a9e6688aa7209133466f68049000e189452dc3b514b52a9e74283f71a51296e117921292a71094741915c918716d48cc48319bda20c4461904907ee3a12461c9531dfe230c8318007202631747428007076a101421287c30da643945478fe892a7230c742906312a641941eb80071a42347c1fb9049022e48bc02e905307fe296c54dd22f00b208f4318827928b9296e00383b5041a3fa466890e492a73a144619063000e0fdc82483b5022e001c8f192051fd1230e1fc8e84906337b480988311536347c69082052192412401780070c6634c44619065219e480c29083850f421ea486187ab0e8e254c829804b07fe41640358551038a1ba413b8a5b1dfd254e2d68633137a10542b1823b23a61852461cd1f1a4208148649049005e18cc69888c312a61f0c3e286d30e8a0e0c1c2843f0a422c4c2ed8aa71fd2079c0669413286e414a553c2050a42176c6908d1f03120634035804b20a60f04a1b867b154d254e00389530465230e0038403040a34c477f80491d0a18ac7f48d3b0e9a230a69dc02f0e8a1e9485b92549a63001c6908d1f076a43248244a9b9d0a37b480988310dca00fc8248007076a085454d83c102e920c6003906318ba20c20b1c0490142058c8ae48319bda418c8098831209234a68c18f609063001c1da8e850c563fa48f190e520ca1e943e28831084a414c20292f91dfd34363ce800b178d34164068897241533fe1ff83b322e133d600a824299d3158c4cb8ccd8c2a00544704cc78762281a661c83b0ac6270402f825527de08da660c60d221932de00780170101095e12b88dc99633a340278e24995f12e466645138a2643f2654c471093d32863f484d6993b145485c4c99896a02341bb8d30992b43041014c8d8f824c121d3c057074e15cc04044f3828e13ca644c05126d1320607992d1253131de14c91d903a131d616e829894171a242888a0a97674d5430d4b7998ea2de45b7871117652de6387872716f131d639187210e122dca639c0410546069207fc0fd01fe02c2636d45515a931a62d7851e98c7158c41d8593002a318617e916898bb18a41194c57a1de0d540584c53806e45fc04141058876041406e4c4f807a33a2626c1791a6d27864f0905898930d3461ac3470d8130c602e8417074d3086860918e91cb) (q (ReplayFast.packedGroup 6 0x9c40498cff1f3b4a347ce513da66204bc89e91288a6f09b4133827105e20aac4748fed02490aa629b867f0cea4a1c154519fa14e1672154c5370cfe0aa415580e30cea18fc67f82890b3a097c8bfd0a70126403a154c5370cfe19d4154917f253a16728bfc1e70b3a166c0cc90a504ed31761f38c5d000d291e2a0859c8a6f45fc9428349069a0b2416682f1055e33fc29b900e93f724641f3453785e20abc06f80e3222e4ca41448c4f22a608341eb83d907b60f7436c861b0a6e1214875817d148d14de88b82890b3a166c49789fb0a6e0e84875517f85e2079c88b51719a0a166a8b6c0c31c9a016c09783e913f5458e5478e4d025e3ba489ec3e3272d1fde2ef93990fed44a61a590168fe70e341eb83db0fe5449e05a83a300c543ae21e86c10cb14366347834d27e942961a48691037e4fd280bcee9029d403e1a58f9da66239327a5c7bf02493ba6a4b81289a0b06ec6824e6f85e20a241bb91690369375e26484c7141134160e081b499ff0d1c9424ac38992131c5614ceb9872049c6204ce780b606d2664cac7098a2b4a5fbc2e902a907a62f781e893f746549b041b581c6483a0d8c1b5036120ce05c88328f5f1ebc4fd40f781ee001a28bc60d048903de28b8ee91992403407b8ce719fe403c8528bf699cf145c77480f712723d2a664ce6f0a2e3ba428380f719d6339c1fb803f21ea081466483cb224a233407f83e70a4243f480b4cc981ee43d486c8d0498c743645ef45178a2e403407b8a211cdd145e7a5840518c6403c28b923c98c7101428380f70a2e49fc99d8dd7075a332228bc0f70f861f043b890c31cde3e7401d90fb012648fc1ed820507ce27348cd8133060644bc05040f781ee145c80783c30a2e318c807451781ee39bc00380b91dd2145c80683af247a013c3e08f4b202a3e74861816301a6359c8f74c6381ee39bc019805721d6020c0f681f518c63d2a88fc13909521014283874b0f861f8c05292072609318e07b8e6f0066318c8a350eb81ee047c7a54e83926a493a28bc517018e03dc1fb8a511e95318e0698f9c8a2f03dc05c8e6e81ef032c0038dd701ee403428b9017080633fc80783b506de032477e91cf1d061f0228bc0f7201a145c43ec1170191145e07b900d19fe403c20a8dd7076a00bc8528ceb19ce16b428b81631a5e1f0c36983850a42158c3168c630b2d145e04480f7201a33fc80783f9132e42942d684150ac629bc31684e70c2903de8528dd7101a001c43e900f01ee14fc1f340f7901a148428b901721d603da28bc3b3011233ac67385171a5e438e88981628a2f203493183f706ea02246758ce721c6058c20c851707e612c425989848a2f33ac6738516a1c70ffc3e1837124d921f600390a5101a1484931867d007e0fdc0448ceb19ce2f1c1f38447130a438c0b184f9222a405c20a887d119e1e742b186bb0c2a45e431092dd008e089c96b8ee91fce499a88ad0fd21d7081437650e3a14a4aac06450d987ee4d22852c3c1078e403c67f900c8437086c0d050438ea234aa81ec139290533fe0038dd7076200bc0258f4b247a141c73787c319fe00ec369810f070610fc9db8f9c85f700548e940f1809e102c07840ff883a0144059807f0102315c07f82fa832b065417741b1836200a281bc6b90ded29ce1b791a8929f4c143ffc6291bc91de6045841d21c5108605d84210e6b51ac1f344218b46001c81e87791bd20dc421087351bce129c1fb803f019a37c41ba808b17ae2f5420e88c307e51de6003903d0b4602ec02e9217044e1de46f3836f0e6a1ffc1d692a928511ffe05d876f20851de602e877f1be2189405d9217044e40f487a90d9040a37243bc85510f1f0ef461844218f1e1e943e285a3000e0ebc2108dc9040e00c42948c5d129d108681e80bb0c5608341eb903723d610823c7c0bb000e34b482147358f1a1e843ff80bb000e1cd46f4878f07ce29cc6e4862b21b208341eb8de7206e0ebc8524a739bd21e3c1f38007040e34b46f383f702ea20342908c5d0b851e3e05d91148e6b1e3c39a80bb242e089c53990eb1b92081c1f391158dca00ec6d250eb8176485c113805d0efe37c43c8880921ee0f9c69886250aa230c41d690a5a3d63eba539ca7320872a3c6e4503d88060ffc6f893011bd140de5eb8bd50c4a2a6c6f8410386160d640a8815711c2040c09750259f9e04e476b41818a3206022e3c0310b8d3eae320864d0a9d3d6607e8ef789ca054a73ec3971c0d379681b81b39bca0eb473e81b3207a3d64875911e9bcb379481b46bf896a27348cd814925e21afa6f2cde5204a39f41fb91831eb137967ac81b3207a379477b92091f5537960d9903d1eb2141c99d87c121863eac25a89cd026635348f790a51bc941068f78fe7243940be36991f0836739f47ac903709f2445477b8401095206cc817823320ca41042d18d3f0f823bf496483ad208629bc41d8457008e4b9a88ac1b3205e3d6473e91151bda409288ace7d1eb2045c83282329f6302e47d84d13a49630620d9ce7d1eb206cc8fb9024836740dc1d784a90366410c6978d1198ea1f0a0d9d1150f861d2c7ac8e7d0076101c6888d13206e44a46f294711dee449c05c922d00a24e6c0d95129876634ba88ad129079a4452894d129204a44541d686d31cfa101c7ac8de5009600bc1c283830a4210fc81b90150a02) (ReplayFast.packedGroup 6 0xe4415191f504d6510c0af41f780ee47840fb4a9d83ba0664190807301c6026c1ed83d7100e01d419182f105122e3c5638497153a0daa563c34b069a1e0a2dfc3db07ae0d2c1a684f483bb201c03a807303320a8c19182f1242207742df8b8e83bb0bc403980e3100e0664151921100ea0e44190832303ba398456285bf892e047c2ce8271019507768fa819900e60a8c03a880705e248440ee85bf201609c4a4945bf8a520c841918b2b0b7e39b42848b8306fe2e520eed1f5033201cc151807501c60e445a481dc958b2cac0c4856883bb0bc4039880703320a8c908807523ea402c1b0827127ea165c2ce85650ace07747588e9d019a030a403c07500e6038c1c881990546037c8fa8321062a0c8c178828901262b145a48af51c9e201c56385bf1cad2b160cc8323158a132456b4b499872301c2948c1c95eb4cc48cd9129127e0f8c1f491ea82bf01cc03a819906c209ac13893f51a0a165a039c07505e201cc09281990642432c7a5815f06462bd45638e3a95eb1b2472346078c0e13242628b828c0f2df42638b7a82bf01cc8fa819906420bc409290cb1c8501ce03982f1024a47d472180bf1ea901ce178812500e63d2c94e807503320c8418a83230512181c3468675092e077424282b106d644cc0d0834d02fa2edc9158b2b02be16fc5c7415f82be2e942628b9682bf0bc41b5834b069216ec5a4857516a22bd40af8b9496a313145c18ba322162ea25a4cb6503f22d42303c2f1024a4a7403a91f503320c8419185990b3a4294303922d171e15a42df81891736197c7ce8b4897372ec42628b9aa45b0c841918b2a8c0f09c445d807306d6143431a834b1912181c063878307b6026a908c077240f09ac060500b81962fc40634a9d84e2481a403caa309922a72057c34b069202ba0eec6750d1a066419082f105120d840ee93f5245a201a5dbc3e307ca43aa403c2f1023e484415840758932066419184950f7e201c03a849500f20664178812504e209ac1b08321176e022404d83d9249e417c9fa4bb783320c8c5c78321165615a40c482f1024a0a8c8fa8c0727ea497c5db850920152ede0d481890b7616fc5db865f251d497e98c8e690d9216ec5d6524f9a0a165289ec3230f7d2d1e5a38b49969a13145a44b478992131c5a3480780ea0664191849523ea0c84178913d100e497c032812501be2cac5c781890ad207dc8f08fdf81364122403c495075a043c7ef8fdb249e2cac5c785bb100d44f60cc82f1054644f2927d24f1b8d497e943925e80eb0bc4071807502494a1e24a8117079a49ce06487bea4bf12541e38dd9249f01e43df480780ca2cac3df8b8f0196032455386ed1fae201c0c4928a92a710144a9524b822e4082595cb2b24962cda595c4c9098e2caa2b4d24f098e15a2927cb0f098a2c52898d19b195e44c2925c4c5165d0fc61f892fc87df0fbc1f48028a40f481c2ce4ac7958e2b5c1bf8abea47f06641518d0527ea0d84824521f8696487c82a522d80e6190c08f82b0a40f42ec2c941d983b2190a8fac199064247d490380332665487e043836aa40f0664191832123ea481c9b185db05e218cc1b5834b0692482c1e69211118e1efa905c0c700e202da903c19906460c8490590d926de4d8c903834b0f0548460f6920f91d2431a903c2f103320c8c19085db0c660daa8fac2f1024a03940cc832306424dbc90590d926c6481c1b591f506961efc3c1c7830a19481e0cc83210646481a905c19906460c8400f92078c66176a8fdc2d1272d47d60659065024947ae02d82c905a247aa8f8c3d907d617828f5c08b0d6a43ba00fc2f1003d47861ef83d9036147761f883eb0361471e19f8304a2ff0f8497a516d904e0a52057c051015d458e17481ab03a144161749062a01f001c6f383b3208933fe1fc85d8833306641b44b8f971e13142638b96971f2e3c2648ba499932a9c0644b0b82fa1962561c0770b311efe5618cc88ad32c2c2648b148a3b0d2c0a9439f869206f49fa42ab83123e72154c061082a15a20ccc199055233fc28e839f04e2160c94687bf1c9a4cc4094913305551efe547809301c60aaa321c17b03410e7e1cf82cd25090e7e178851d073e19fc15780df26c2066c0cc932b055233fc321807907821efc164900f013602ec1ec806323291efe154851d05e20e7c9b0867f055e190c03c8483092a33fc0cc825901be15c40cd932b075a4fd48b69103013602ec02383d707b644a477484f1000e058c80a8ece8c87037c0cc8cff05e20a2413b834922c64fd228ec19919fe0bc4144826b03ce0aac88b80e30c7e45fa1cfc2a9073e12642ca439fa0be066499582a919fe0bc4852827700f204941e080e3073e026c05d83d707b20f7468290d900c6186c0da851d0ad50e7e06f82f1051239340619331025e24fc1f48d048333099467f932905e244141ed839f025e037c1558125151e066410787bf07f50e7e88283dd07b20f5c133825f04ca4cac15482f10512393454782ab26c2445c8c4905f0c86165468291b328da06d41cf856aa20b09948828e4d151e43ec155510585520bc4882913d879a0492882ccff05e20a2406f90fb201e305489e93f485534cac1544f9d83564a3a29bc1ab266a0ba4330910485530bc429b82af19fe0aa488b8271151e3e728e0c68d236f1a442cc4537855219fc29b80e304ce)))) (q (q (ReplayFast.packedGroup 6 0xf7c894808b27ea201c1cf43df81c60924245819906421e0c1ba86ed071a1fcc1ef868f128e0fd491f478383320a8c06f848b003e01cc33f832106460a24a08873b28ca1fda39dc19906420c8c9cc935507be0f643c190d9073f34144a341b984920664190831505e21a640dc80e3154a2a5c0fc8a94868b39241038e56867b06641b0847f01c60c84178848b154a024c15180df00e619fc18a90d927ea192c31881cf0fe6461c6759128839f18cc2a741b985e201cc0cc8321062a06d652f847f024a066c44084951c66143425a9223025e0d2c54e8cb682bf092400f8199062a0c8c0af8b1b160206d40fc8afc82bf01cc1cf856d00e60e7c28a882703720924245801f0cfe0664190831506460bc4144883906d64fd40d48a1714be11fc09281830336220403280871c66143477480db2446196434b86a3039e1d941b6873b02be0cf45438b69068a2d0a543c1f924322d5219ecb67067a2d4a0afc15f16c5285e0e081bb00e6145400f867f03320c8419180e301be0a8c1f88aab1a0a2a1c2648a1695570dd41ec85df0a9d20e6039839f0a2a209c0cc834b06c22aac0cc832105e22b140718838958b11fc039867f03320c8418a82f10512297c092819b110204a4719812d01b6505a555c34d06961254039839f104e122c0cc8321062a0c8c1788aab14be04940ee8cb7025304a47194aab88fe145433f828901c6037c15187f3176e153c9cc8782873f125441381b900e60664190831505e20a244a3839f14be11fc092819b0a822204555836b06962b1403880c7134e18d2562c36b069632dc0948e4a95570d8413890e6873f06e44a38249003e0664190831505e2038c1cf8aa584e220e608f836b019611fc41c809a95474cc457a834b153b09c41b54947803e166a440d0cb017e026c1b588398b7e1432413c01f05e21a44166836b104e1254138859a904f06e4124801f03320c541cfcaa503f22aaa0dcc01f03320c8c17886ad15be06d60dc82f10d5a09240cc8839073e0bc4356801f1102220c0da439f8b7a35b49608c4483730bc43568699003e2b620dac2f106920dac356807327ea0e7c0dc81b5104d20e617886ad003e1c0c41c868f15c120e6178834906d61ab434c848b00e60664190832327ea0e7c0dc88270546037c33f828908fe003440381b4904f0bc452f8125092a3fb23cbc8230d691ab61a4825906d51a661a4825b06d50926245801f03320c8418a832305e2092434c8b3d15f62cfc5978b2315461984138836b11760d2c5a08aed0d5a1e5a34cc4c90d311e5e8e38799104e1ad6174869a8d33122c00f819906420c5457c8b2d16420ba4354869916621c0490c916d0f311a662458199062a0c845908283003e2cb434282f121b211fc34b81a916522bac19f91c701f21e5a124c48b003e066419083150d32092234bc34d09ca487c156851d195e0492124c48b003e0664190831506462bec59f8b2f16460ba4330824916821c2434b927884930664191848b06422cbc00f8b3f0cc20ba44a4894705e21a3c86c847f03522ccc42e869b00ca208c09284950772038c06f8d05164a1ad459d8249163d1a662648af9165a2c8434c86a910460db48e38aeb24322cc441ac4e50a191b2e35486cb106a20e41a08827173a1a64588487180e6047c989469786da4862303c6610cba2e620afc1f9169d02b605684c9163902b690c8799104e132458d86610d2d007e24b819902be0a8c06f80e501c601cc24c858106420c54191811f090a2b145958607168e007c894933124e6162413b8a9d20ca1bb404d83d707b613c40fc80ad040e36d47c983b51f1d02b68128fd5252e2bba00fc1990646057c072887106422cac14480730cfe1a342c080df0546121440380e3062a02b400f8519036a016c9fa834b0a6614d48248093154e4cc47cf401f85e2057c05688bb03320c8c0728ac50642121408f82a301be038c03984990cfe1a3418a8289176e007c9fa834b016a2a742b4d0650dda153a00fc01f015b01cc24c848525120664191815f01ca21c41908ac5051219fc346858101be0a8c40380e3062a0d842c493f504ee016c2b480bb036a02b40bf91310a3a035432c84b309de1bbc72c80cd1ca12b16144819906460c84039867f0d1a16040af80e501be0a8c242880701c60bc443886b4953b030c2b480ca8d6b0d241cf86b4900f0dd41bd83d90fee153a2b4c67f0b021a34190832306c20964135856f27ea016c05b81c307ae4d540bf924c82bf01cc24c819906420c5419182f114be4c4c0cd8491092e0494032913d00e2057c403809b11ae0f5c1ee82f11176125c2488a5f03064c4c2c08b2b0ad22a741b58349168e06ac6f281cf0ece1dec10481f91bd52a762b786151bca091c5a381ab039e1d9c3bd82090c52188c81a480780e64c4c1788a5f024a06642488497227a01c40af8e3683ef16b45d9415f8d1a0d8412c93f50ade440a039c073092201cc07288c703320c84178815f06c204940ec81e5091e46dc9fa41d9806e07620eec03d0125057e0af807301ca38da0afc199064201cc0728681062a1bb422a90691e5901d63648509166d01ce0cc832306420bc403980e301be0a8c40381dd0136057c0fb8a9d00ea0f5c1ed8ad7158a0e448fa811f01922a9c7eb4ad7958e0daa0afc199064201cc07181dd01360f64044880700ea) (q (ReplayFast.packedGroup 6 0xa3c4658aa7025e0f6c04c43a1815a021c168c17905a10e7e2d18551080618942fd432b815a0a360bc828d18510b464658cbc851b4ef437640df815a18cc6ad828d01be05e41038cd8851b179c0e5c1791851037e05680df0c66356a06fc17905a202b40e580df019a049c6a3803f05190b4616880ad0396021c06f832b073e0e8469b8d4512ba4fda1d0c08707420ebca2743a1810e0e845f18d6519b2334c57843a1a7c64fdc671439f9a8e34cc66a895d27c50cae16880ad01be072c12485b9010e1944323828b0512485c113825b04a20cac0038bd5199e34541da876e867b105c02e92890aee0eaa168c0ad01be072c2f38126852b15b42c18c30849302ec0934209817643d20e5c179185202b42f3817919b205e463281cb01be104442780471599072e0bc80df015a188431985e718ca34dc6ad8cd90b4228a20dac04914b5037e06f819982f2357a0cbc4fd247104a62e9870113bd041644580e58e1a220a071d0c124cd037e31880ad82f233ea03cc5051bc901d6275835902120ab4327847080e71e7400583bd14de0f742da838d071e10cc4c24071876a00bc02484050b761094909895325ca1f040d582e72186418c0508765003f0d0c079841e801b0bc40cc8323064201cc00f80ad00e201d409280e301ca00341b586ad069a032c999809b07ae0f748bc863500f23792057c2cd06d5003603a8271033201c4178812505460394056801f00e619fc1908323001a192c347856900f23112006c07504d609c40cc807105e2049415180df01ca038c056801f06420c541918105001a04a404d80bb07ae44a405780798a1201e45cd84c9172504a60cc836100e201d4135828906460c5419080730cfe02b4178812501c6039406f82a3020a0034094825904e22d1c59593f5068a4d540fc80c300b602dc28e80d52296177c1ec8d050c3214245af8b610bde3962094d3f500e20bc409280df00e619fc0cc83150512466c8988ee907d214646734105965609c41b0810526324e648cd8e5a820b4ccc05d8ee91faa081c7cd40af83320d849fa807504b209ac138807105e2049415180ad003e01cc33f8321064602bc241810501aa04a437c864d0d722aac8b8412985121bbc46788ad1a0a1862082c19906c24fd403a827100e20bc409283210c2626ac2da87770c9e39bc23840dd89ce2382057c2a301be039433f8289100e341405783ed0d76186437c40af887a13c430988cf0c3101e603c8bb50e122eb203cc7010e2a2eba03ac19900e20bc409280e5015a44f2038c0ad003e01cc33f819906420c541788289032e0a8c0cd80af00f201c403a80890136027c1ec83db06d646541a580dd025a041424d4075836a04a40cc8197054602b4190832300ea391a094c129036b06640398197054615047214129815e04a41388199062a065c17886ad054602b471f8e470a1618a45b081f9169504a605782f10d5a06640cb82a300e619fc18a828906d60d2c09481b501bb10dc0e580dc815f06640cb82a310e202b40398321062a0c8c0ee80af0696082400b81288413066c040848f0f7d02be17880af03320c840cb81dd05460c547198ee9002e501a0fbc37906ea11520e5c2cd069604b422a84b90a9906e60cd81930cfe0a240dc41b5815a007c03c849b00e6446c0da41b9a32a0fc41f780c0836b01c4063920b116232241f0847108764652057c087015e0daa0cbc07305e2047c52f40c18d8222b2056c073015a4c4c08f8073015a0bc40cb80c103be0bc40568289033201cc0cb80c106c242ec129931301c60c84903809308fe0c5424a8585037206d4245867f21b24fd430b864b0a9e1fcc675814e8373057c28641b580e602b42c2931303320c8418a83232732466c0cc8323064201cc056858527324d5498980df01c641940dc91e1158e06d20dcc19906460c8403980ad0b0a4e649aa931301be038c83285df158e47740dacbff27e902b624a81cb05e206641918321091602b434c81b901c62a940da82a301be0c5403985cb0cfe0a240fb836b11760b241a581810a6615b423f811f21d62edc89383ee83ef02b431981b483970bc40cc848b015a06e407182a300e606d42e7867f059a192c1b58495071a073a0dcc073036a0bc42a08a5e836b02b4039819906420c5417881b501c6066419082f1015a2a9404982a301be092418a828903722a8c1a241b985e2125405682cd05a20cf41b5415f896a466a056c2f103320c8403981f714be11fc0cd8125110238cc05684b5243e0e7a056c2f103320c840fb847f00e6297c0cd8125110238cc19183150916057c056849500ca060c1748249025a0d2c34b89470d224fd40d481cb0ece1db43bd882f04120a5494786c90cc2181c3848b9e815b0bc40cc8321037207dc23f807314be066c09288811c66057c124848b003e0c54191839f0d2e02b457f84c9160502b61d083df161e2c7438480ac87bf197426485bd0e2a1b2a1d0cb0d09922c621cfc49500e619fc0cc8315051204b425b84b9128e1a448fc41f7892a066415180e3091601cc33f82f128ca0e7c1b5834b069a251c28a81f70a9e11fc3f941f780e60bc40cc8323064219fc24582a328ca0e7c1b58349128e14541a6834b0592037c07182890e7607dc0c085df0fee15ac1d083f0873f066418a80df05120c8c19080730cfe122c151836108fe) (ReplayFast.packedGroup 6 0x1c5c53e4b2f93da27f438d89f4965b2c9c542870d14f92c9e59387110e462a32595cb2b0e221c745484b2b950a1c1c5404b2980ce22e2593c9e30e12276a592c06711812c8e59189df0e2a276a591c7230e3a2a22590c72314912c7e4418715110d2c6e17a85ba96172c2c1bb8ea11636004c0128b1f1d52391c91e80e90f8a043c08f874520ce361a58fcb0b188a310c1198e4708a222b46578e5a963b004c00d91808feb0fa43fa4b1b86ea2c2c74b41b7836e15aa58cc87b0bda222a58bc67b03452c4626489c2961f1d2c817874c961b46944e14b0b9bca0f6400982330422026a584c94903f225d2581c3d900260252580ca070f81086e01380130a82086a54ac54115292a6e1f583d904262a6a39cc2bf0e712bfe02b947c95fb140457ad2c915e73ed43e04ae5845e498247ec6290c4e40fa3fac02502551e0e012915e8c2300bc1da935a8c171cf48a2460385ea09b445d44f386460bb412d914c823b25d438c897080474eec011811c89db023402993e089d312d420d84f285270d2c1a480b483d30be40f48293168a0d24126836a852707a43058ae505f20a4c58481ab09da0b9c192831706422e345ae8b5701221e043c3836d10a61e0c0e68af306962b04301836a852707a43058ae505f2163412f85890afa2e2c1b4836b170e2e2418b832106961a240d7932716ba2d5c57987fd05ba2bd20f4c60b15ca0be459384e9052616342c4857d17162e1c5c485bb168a4c9c0f487f5171a1dac1918b5705ba4cb22ddc34904a60daa0f4c6650b7606bc0f4818d0c210a4e560860b15ca2c2417382f909d22c9c3568b4505262e3447286118c222d5a472c667030e239414c429385ce0c8c5ab8187052623968ec93228c2307e418a8b5c89d313a41b3460b892e2e1424884c516fd180e13582651612061c59345d5a282136a0cac327032913b693d8ac089d30d241a38b45164e07e45ae44df879221d224fc68b056e1f5c2314481a31a02da06ec0670fd1024616e9320811f127c138834d24f61a3c06f836b057a0bd42748089043a023c04886350c1a180c06e848109be17ba06ec27124f613a410e834d0bd6127c04780910c6a182c30690d701ba0f3406480b7154e005c07383c71e99120624088e500363c1406440dd84e218d4301860d01120d341b582f521ae13b406e848111ca006c04180c889db09c41a6836b05f2435c25144e9869a09c41b582bd093e032c06384e91086091464444e98c1a227a24fd27b062e0d34138836b057e184424f84ed202e415401284e90902024406344ed893e18341a6827106d6184417a82bf21ae49ec18b85eb0d1e02a427682ad09d24e742ea8481004a004c1ba80e71c6608745538f2e8bab02442ea80cb27520bd415e80df1e091fa6335818b18ed13b630586030d761bbc3f48152893f0d34138836b05f2435c2f588430df249c427684eb0c820094009849e8fd304bc45f800f004602442ea80cb044623f404144ed8d721aec1a6827106d6184442184ed0fd12bee34481af003d2be63b5829695eb03cc968449f81ce07dc24f47e987e6175431a45eb85da0c841b241bf8c2a06fc30d45e989521014283911f248e17ac2f480a50fd2136a578c33903560b848be4aef8b5a18b430a4aed81fa14723e3c2dd21e5089634982248f5f13e42548401047a10743e384db026602dc02387af07351f1e3f287c68a971b34367910f0a96112c5858a8695d72eac5d6871916d92b7e1a983128367189c0d94ad78c5a480a566c6930d220e8a563c6291f812b163179202954b0afc15d815695470fac1ec821d153728a42ef43938b460e4a54bca29043a47c254aca29043247c2543c21918e5296e24b80829497124c4df4a298d9a1b3c4564a1789521b248ac499b8cf60aba4bbc3f9007643ec41380c892bb0ffc1d98efc928f084437648e1835e17dc40c4881880a300a438c7a50f8a1ea43a387a121862c5a427c1f325e5209e10a93328fef001c42780bb017e3b6c6e488270fee3f8a413c50700920ed46a69015104e3cf2427c007109e0f6c1fb8fe310e2372404380331db622041d783f11fc92206202803326763cf43e187c11f1a047c36990c3276e273421f8133246e0e0a438c007109e0fdc7f183b507b63cf44388edb1ebe04cc4e68f8c90e3001c438840307fe3fac97c8fe490e30fe41f385a307ee3f8c1b78efd0f86491c0b192091f19213e87d8f3c9073129c26548279f1a35a40b14807896a04aa3fbcc631e791f1e3e38d2e8fe7107446789768fdf02fc94047b3845e081c8dc479d89ee43f2375c22f24ce1bac610479581a600ec81744e78872139c25d47838d52471a37dc547078e1bea3bdc0db28311dde9b692888e770f5c04d46eb876a012469d874d24cd1b2e62b81528d3b00bc4cd92548d2f106c95d4651817e2882326c0490f82430c6914647883a2a6a309c6cd0cb1181e1a3831906cd17be1a688e08bcf0d9c8a283470259173e90580ca8b970bcc33a869d231115a625984ee8a9b19d452545318cea0bcc158410b8216499228cc18d0cd219b429887ef0f0d145607a842b08c21ecc08a443ba06e11142ef443788061baa219c0bb0c550fc60f9930687df10142018e2e815b02b40bc8d5b1852001c8328c9087bf085487c428f8b4210443ca40ad82f230a40bc80070b7202b41088cbd0516))) (q (ReplayFast.packedGroup 6 0xac480690651ce1232658582450b0e0fac1ec88c90bbd1fb61ba8b3f07d60f642c185df0fda4032464cb3f06ea0da43f6c21d1ce1161e4df87ed0b0e2cea3f6c5830b022d0a335c37519e233bc335424586ea2cfc6788cef201a0914335ca971ce109165858375167e0ddc80d824502520d6c0e2801b0cd6160c2c0901d16860ecc6ec93d11e9919ae59f8375048a0d6c09481c51616004c00d8b3b0b0e19ac0418dd90fc21c7459489f48fc32c944fe466b961609141ad8b3b092e175e2848a450e3a293a296c51915221c4c52745198e3e1c1c52a42b596ca2a243928a4e848b2cfc5bd8b8882532cfc09482b504890bbe8298b68856b1a341ba900d06ea31345144245856a04a44aa85b916160fac1ec837b06ee175c122921521620d5c2ee85950b26474c0ca84cd05de0b943928723148a431427088df145603e40aa848714290bbe2668a6114fa29c44ca87270a2219ac524852d218a13843f688e3145e444424392a3143109162eb82b5025225541228b3f0b722c2c1bd837506ee2c9c3f080df0c5a174c4d288c9123e29844a28a71151a163c288871313f2292446e8a2912160e5c517847f08e622f450c8519132a0bbc0f6900e91bb0dd41bb86931a6a0e5c51748c985ca1c345348a790cbe1444941852c8fc30fac1ec85dd15f629f22ebc2b50252091458585cd165a04a41ba83790d1e1ac4626827e856b04a44aa8245167e2c2c1f583d906ea0de447f85d716d20ad434792150d621774677827e856b276c2dc8b2713c6275c38585cd0b1e15e44e589cf137e274c32f85110a5a1fb43f083b9104a0ad22adc2eb25b50ad632f869b056a0bac2ad88a3072e11fc4e345d7848a23fc0948b0b06ea0f841bb85d313ae175c59389e30b2215f438789bf15de274c4e585ed08fa41c41cb89c68baf091409488ff032a25fc2eb89cf0cd625542dc837b06ea0ddc34790b10d62274c288852d0fc2209490d89db0cde3134456412992aa09142dc8b0b11922dfc5c68b3b0c5a16142c7857916862d1c46e89db0252273c4ef8b8f262e1994288871711a2133429689cb0fda138488889c7072e03e423148dd961609144648b8d16462dfc46e8afb16af2a343838a8891bb2cfc4aa88c9161609145c68b3b0c5a2372485c37506ee406a464c955048a16e4585837b06ee23fc4918b4916be1c7438f90b11236243c48b862d0b16160493893171206244c46484cd09c21994288890b0a5a0e5c07c87ed2222118a4aac245167e2c2c1ba801b07c2255447f88f316ae248c5af871d0e3e246c487862d24e22df25abcb0b167e09144aa88ff170e1a341ba866f172e246c388892719de2d5a5cbcb0b167e09144aa8b870d1a0dd406f8b95945240325c3c8f311fe0dd400d83e11692247c392870d0e46243c493891b218a18b45bec0b7171504a64ed8b2713c604a44eb4afb8e321c3454885d3150925561228b0b17122bec4aa8b7d171a2d425becb0b16fa25e434783eb07c228a416180df135a25b430c87230afa25c25bec7110e1a25b42c6897095f72e241228b3f16160dd45c38b9516fa1a3457d4b95967e0dd43478afa96fb0dd45938b7d13ae278c06f862d0af228a44e985f71a852df61ba8b27172a1c345be8a7c972b0dd45be8a8497270d644d64b87848a2cfc585837500360f845c38b8d171602dc5c78b9315121c943868a4f24e22a425c9cb0b16ca1c64383927115192e3e58589df13b61c0438b89e324e2272a5c6c3eb07b216342c485d89717408c1178eea97132cfc37c49a992c207e44d446f986ea4032122cb3f06d2009412286f916fe0c5c1f4812f167e0dd47cf4b8787d60f641f0862d0c3215cc2ec4b7f87d60f642ef858523e11be612282f5167e1be45bd836496fb037c6788a2896f70dd457d837519e12da61f583d90b1a16242ee46f9967e0b3416186f891f707e442f4245967e0dd40138013048a23ec2e985cd11de244c0d0929511ee06347eb48fb96d2249c47d8b3f06ea0f8448d8b7b069246ec47985f120452dee59f836a96d323ec1228b3f06ea1a3c1a6836515f733bc51448fb848a2cfc16082b90df328a41b44245967e2c2c1bd837712462da43168b7b123e1c0438b8927121e0d3437c92710d7a232447d828311760af416b82f705da15ac44888f7122e486c4118afb048a23ca5bdc923098e13244878489120d2da6491891b0e2a1c0c48f8769124d2d8e5b38b6312452d9e48d82f513ad2d9638c871f149123761ab88dc96c71c5448f4b5f92461c1c4934b5d8d1e2d5e35888ac96ab0fac1f0860305ea1a6430f4b5393f227f43808a0096a304744aa4b499692248a03ec49900f92d3e4b689710e2a25d25a3cb4714e92d2647f8719123d2d1e538871913a52d0e4df89f90e3227f259fc3750c662cfc5a18c4d15352d165938a8514fa1c344eb4b4384260f641ba80130136307259fc63316160fac1ba83e1167e0b04166868d0d1e34e492b8d430c4e2a1453e870d06ce275a59fc00716160dd459f82151cfd2d06132887e967f0dd4626863307d60f641bc85dd0bbe09fc35883eb07b20dd400983e106ee39fc82291c30dca403c0ba80bb13ea3be431380f120992cf61f583e905f231241b34b3b96462a0453e871913ad2cde0618b1f10fd2cce0f993d096632cc45248a4f0e2a2912598cb3115021c845444b318e36) (q (ReplayFast.packedGroup 6 0x4bc42a646f9823a0f640098025092e122407485310a9a4bc459f466b92161152262cb9f121904761a2811d161613145ca89de865f122c451411d96160d142628b3b07b2004c08e809b012a09a437c8b0b098a2d5c15a89a5023a0f64009809b13d20d1459d809504d204a431a832f0dde1432197c345065a2c2c59d89a50d1e037c45682a70cd5047658584c5056a2d5c4d289e9023a13141a2832d1731047658584c5056a2d5c4d28345167604a459f891117320cbc1518bd524e22e2459d8bd506ea006c1f0811d016e2e2c1348bb5118e221c264886a976b2ed45944bd58c62088a5cccb0b098a0ad45ab89a506ea3eb2488c37b06f224441538900934b0fa4012812f134a04aa5abcb570e321c3454844c5898a2e645ea812907b2004c59f931501352f56094834516160f641ba80130db20c9c1518bb301362e1c386893097670a2433d8b5d07b20dd400983270546026c5c3894c97332e645d94bb78d1e1ac406f88ac9733004c01280ef0cf20d140948b0b0da2242c3588b9f1732272a5d9c12907d20f641ba8013004a1b6471d809b063e04bc3354ba586ea0f640098e3b0136283e1088f4c898b2c2c1a289db098a04a41ec837500260de436c8a0f0cf2115448583270546026c5d94a0f82521b64585834507b20dd40098025176e29f45938a0f0cf603bc5d28e3b063e026a5dbc1290db20f641ba8013176e1adc5d283270136251471d8e710fb22e1a5d2c013004a03bc5d24bb782521b641ba80270026009436881650cf629844ca80ef174a0c7c0d28945031a3cfa5d2c37507d200940978f2e898b2e7c524868f0d622e9406f88ad0cf2131450c4bb58e32221a5cecb9d0e4e1c4452a4bb3970e2512590cba5164229125d2c7270e4a29f25cfcb9f14aa1c345244b9f8e4a1c4c5464b9d950a1c4c5224b9b94761c945304b998e16278a5cbc37506ee1b248374a27872e11f45134b9582520dd44b68b3a925b019c88e492b928a24b447782e50e1a1c8c33180bd129a250414c92150f0e24ac4299322971f0dec1ba818703122664532867f0a9d2e361038fd6971309449714b7f80360f8405890ef0c1a49c25b4c269110d2d961bd83750ce2153a5a0c37b06ea153c2c4936a962f19bc507496d8d92098a4aaca7d150a1c0454048dd8e1629f23d1ca4f098a2872341c67303ed17b624480e8868b1a0c09485ed068a1e8c5a0894106ea237413581e716062e1a46ec94106ea009c5918b871a1638ea3d1c3450bda1a0c1ec837500261e8c4a088dd12da39fc04b826b123625541768367068e07e44d7495592820dd45bf8991030e3f8a46ec683068a17b412c887e8f470d142f686831681161e01380130cee2c5a1a2c5870bda1a0c0948b0b07d60dd41f08c4d16f6495c5be85bd068a0be43378367115a0c943588b7f1646186c12c88dc868b161c3418b0b02520dd45bd8b7d0b7a17b41f4802516ca0c9418c8b7f164604bc4aa83450f452d9609486d90b0d1e8e49d8721128916f619190e88b0f1a0c0948b0b07d20f641ba8013004a2da41768b7b16fa0d9c1908315013604bc2c38b2d16ca0a8c1fe8fbc8b0f00945b482ed0d062c2c094837516f62df41b383e9062a04bc190858710a2221c2de8fbc8b0f0f64176868316fa0d9c009832101360f841f59257051217b4585802700360094356826b0c321e8c782857b0ade4fd406181a1016e14c407e80e90912142449d8a3b121e2cbc0c48586970f0ff47494b7f83ce4daa5bec3eb07c22bee1a4946e91bb2bec46e4b7b96f618a4311907896f741dc313908096d317b45918b0b0d062da4009802516ca03bc248895516612da6009802501ce2d962f68b23167f0dd471d4b2387b2004c04a8265013517b61f48375004a0da42f68317025e3e7a2f6c68307d60dec1ba801b07c20ddc591836b05920d241a6834b0c3602dc5c5856b12da25e44b485ed20452c8e17b82ed07b2004c04d8b22965b252447dc9450e2a2502341c3d9002623ec341809a964b26644fb8a8892c324ec4878961130e2394527468391f62c0c1388369164a037c0948b0b07d60fa4009801b07c20c8418b8325011e18243608635165a1a641b5861f22f20b341a585790aee22b412086830192122c0414b2d804a0c5c1f4812f0642004c17b80e70cd52ca6471815b11792c8e1ba8013004a039c71d48fb82522c8c1ba826304ce09c412d826d10a2215c73f83fd26d60c5447d4b2582520dd41318027002616345928b031652099c2f18afa96532c945818b22964b0be434c8575025209c445d917f0c692c8e1ba8e7095f70ff44284a9785ee22ea4d2c4e5061525561ba8e3b1217004c01280e7091603ba46ec3751d2519ae1ba8f2e8c1318243358a550e02293a335c70b0e2e2a42304ca89151a1c14524458786ea0ddc7f78ff10766372a158c67908a909161bd83770c122692094cb3f06ea04a4335900c817b02f40c38189131504a61ba8b3f19e233bc5ca8375167e33bc678837904fe0ddc80d824502522c2c158858713be1fb42c0856d203a276c5a383b30cba23260d6885c8fdb277c5858b3b13ae15bc38d89d313960e5c23e89c68b0f2cfc09481c506ea0eb41bb901b07d60fa4009801b203a0ecc6ec808305ee435c45d8c3485630dd459f85411fae14f412281291616161c3f688c90ba224cc0c3898105da) (ReplayFast.packedGroup 6 0x1f84443855d05ee1ab42fb89748e33248c54482df0cc61a6c412876b14ca16640c584950cda2302382cb0b039a1b6c1ab8955023a16142c78a6506fe2d4a31bc1cd16161b6c1ab8955023a15b431b46e385920af454e463794ca0dfc2bb89fc8baf0734544866311910d5e38487031511073636d8b0b06ae07342eb84890c6e14b43718999023a11f42498497146627f4460837f05ba29942c4856f124618f453a452d89120a2429646e396161c0c0e685d7091218dc08e899108fa124c24b8a2b13ea22e413182dd0b1215bc48d8a6d0c7b019c1cb85148c6f28743818a148baf175c38187051489175e540870f149d07362c58581039a299436d811d07d2004c00d83e106ee27f41bf8a1d0bae15d42c6849108ee293c53a892301061f8451984ef099e0e5c70141cd8b02037c1ab86db16161c140e68a3b091214b424b8581092627bc2448013003600941bb88b301da15d42c68a590106244c0338a271b5107362c58b0b0e0a1b6c34383e90026006c1f08377039a127c2eb8a09092211dc457858d144613bc2ba890f010603d451f806705ce0e5c0d692cf17ba380c3fe86e30f25175e06f83570db6122429684970912260c2eb818b0c6d175e244847d140a16042eb86378b1a241a2ebc8a9004e004c00d8377038a019c0d180831b9a0e5c2ba8a10893f27b424489e4839b2c2c38280df06ae0be436d811d087e0dfc4f685750b1a27c4481852d1302073423e89e6839b062c16d81ad023a0dfc33286a50856127c3b681cc8a5b1a341f583e90026009424b8675115a1b0418a80e90a99127e28886870ffa18f44708281050625644c089a304b60c548a643578db604a408e8b0b13be14b4381848913ae270c19dc5810926273c1bf89be82530474585835b02521b6c383852d16ae2cac24984890b020b864fe816d943a0dfc532412982522a44585816d06b62a2417282e114ca197c19d885906ad0cee0948a91161605b415a835b15120b941708a65093e2d0c23d8a330cbe1a1493891cb11ce26dc19d828301f225cc5858b3b0bae163c5a4449f95120474585837f143a4b6c411882f077244441ab927111ce472c4db849f08e628ca24fc68501f24b440d4cb0b06f60ddc0d4856b168e06bc1cb8b5108c6133498b435796761794306860516a22d1c19bc1af10310b8631b8b0b06b605b40948a91167615b45a382b515120b9417083371692175c5a183570c1a330437e92710d7a133427088e7136e28cc19d8283072e03e424f463796160d6c0b6812915222cec2b68b4715120b9417083371692175c5a1811d16a21c7c4a4878703a618dc2f287188c6f1db441787650772156431b869a8f0f0ddc1da83b1110e09a4813471f85ca0ddc38f81d326460ed41d88183171e18cc813471f85ca1db4417869b06f60de432d81f9120226da38cc5d116d218d22ebcb3b035a06ac5a3824516a10cde585858516750b860b68b0b06b6160c59d416d82522a44585837b06f205b42c486710ade1604491890114ea175c17081ad136e1a2423e849705060cdc51988c101ea107c3b281d309261f820b6c129023a2c2c532816d0e32175a0b6c12914ca04740b68a4f0e33124c4fe837f091228720b6c12914ca04742c589fd06fe2874248816d11811b1e50589f08a5f2804534837f143d146646d837f11a50d164f885791205095e12b86050c1a2d1c0d78b5084af06a45858b3b06f60ddc2b58b47035e06b45a88b4906ae095a094cb0b0e3e1c6409483450a322c2c38f8345056a2d5c4d287190a5e057447143458d8e124424b8499068a27b2363c013004a03a4244853182ce22ba297c3591eb10b661ac90bc825304a416c8b0b056a1c64245851982ce22f216ccb0b0e32132450c412982521a0c585871d122215d42c685810d921b1c26489831422241c50682d9264214440c5852f0f0d0d1608e8b0b0bae28242c0832d86fe28ea131ca5d06fe2852094c3d9118e153434682890a622c2c3648a951c850476585837502520cb428c87a31656098c08e86c91521047658585190f461c1c486811d16160cb428c8345092e14b23d1c519065a0d140948b0b06ea278c4ef870312da275a296c52d13c6277c38289ca8df32e744f1870f13ad146608e866f0df214641a2812906ea1b6436886b70652283c71d46f98a320474009802513d1146608e834502522c2c1ec83750026146436c8327013638ec5d982a3170e17b44988713127517b60098025092e17b228cc51916160cb43d1811d165616345af85750b160dd4009801b06ee2a444fe8a750e26293c24b847d01061f8488e8a328a332c2c19687a30df214623d1c32d068a2c2c4f189df0e0a1be44e5432d868a24b43d189df065a1be4263c4c7139527a699280ee865b0d1449687a313be0474094837b06ea0de44fd832d120219cc588492d823a04a458b4911899228523d1c0130f46009408e8911092203bc1ba8ba51eb5244648687a300260094073812906ea3dbc3648b0a8f4704740948b0b06ea004c00d802506ee1be42eb858d0aea162c3d189e9010638ec07484771222230451989fd124624b453a49e9823a009437c8b0b0bae15d42c587a307b2004c46380e908ee27a23d1c11d02522c2c248848512221e8a4f4c11d0df204a45858575121a244638f8b97144627b41cb8a3e921b059c46048c78a62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32c8f88cc885b7095c1768883109a21dca4c885a8557037417682d704ce09c412d884d10a2215c472885a84af1a6445d826704e2220c426887710a2215c32e82aa83d3073408e40c181ba007c08e82f9018212240f48581092614bc45d8271039907a6060848901ba0be4346801f023a07a459e836705860d344568671092614ba0f4c0c1092607a2126c0bd122623dc0c688ee83d3030424480dd003e0474126852d03d214bc50f899d0b1215bc23e8497124e29e451b88c505b618f2126c0dd05f222ec59180dd01820be445d868d023a02b454d825705ba1224197833b049a07340608671168226941ab433b8d1a02b454d827704162d940e6432f81ba0be4060801b07c21ab40618835016d0b76009801b14b50a5e4b28913127a0b744c54257891204742c4826b039b21dc433837f10d5030606e82f9003e2c2c0138013003600940608257117607341358296839b0cec3418b0b0182037400f825705f20d341b388bb0d1a04740568a9b039a0cec248832f00260d0601280e6865f0de41bd867312020ddc19081f7065e0a8c5b28597216214244d4433b961603040e68b2f01ba0be400f825711761a341a68367023a02b454d802706762d9410585891a1619c41f4837b06f20094480812f164638ca19dc11d1616098c38d832d865a28220e6c48d1bad030606e801f0182073452a81e9091a130c50f41cd85f222ec138858b10cd030606e82f9075a073419d858101be1a3406e801f023a0fac1f4852f133a19cc0dc80c08677037458580270026006c01288bb04e2142440541cd875a037417c86990b02007c08e81cd087e0dfc29789651176180c133891305ba24f20e6c3ad01ba0be434c8581003e04740e684910a5e256c45d860304ce241c49b82dd85b623920e6c0dd05f21a6400f858d039a231444c889111760b6c47282671129073616e80dd05f21a642c0801f0b1a15d419d81cd14d2259445d88e504ce24f219dc92711760ade138884c839b0b7403387e9035306ac0d6896881bb04a458581cd12fe06a415b89cb0e36275c2c08575067e273c4e988a305ba0cec2c688ff035a037219dc12903520adc4e589bf091a130c4e142b7835204a40e6897f149604a415b847d138e12244e1811d06fe273c2c487ed11fe125c16d88a300ce145215bc48913860cec08e41a9961604a44ed8717139614340948b0b13b61c5c4e581cd12fe199c00f89e3099a138427289c711a203e41a088a303522d0c1db8815056d0ede09489db05be2be43e842b7890e270a0d4c12913b60a0416f82b7134206a43eb882d243506a609489db01f21a145858b3b003e278c231839713a6320430281a8856f03e409489db0d0a2c2c59d801f13c60dec1bc86bd1202472c66085e50c0a2d445a38343035e1e2c15b87f90fae206440a89cf0cfa270a1a0c129003e278c58589db0e2e272c27089c709ca234407c84cd039a25fc16f848b02aa270a0e6c01f0252278c585837b06f20d044ed871713960edc480841f09ca073220fc1290682276c58587170a1a272a1dbc1290d022c421a0c37906f6007c09489e30cea240458583e9004a04bc1ab89cb0e36275c2c58341137d0d5e1ec8013004a122424b80e9118e38ca1a0c129023a16044e7837f13861224263433f8b02273c08e849113860dfc24c89be865f24ec38d8940852f21fc38d880a84af2a1438d8a54839b04a446889a10d522c2c38b89cb238e1e6426489c3065e0cfc141801f0252278c5858b3b04ae1d5a010c34d131d007e0948b0b0db60734304835712aa008438089db0bae2c2c38081cf003e0d1c4ca83d9004e004c012836906d60c5c17a82f7128a026c48f819d01ce061c71a401f96161c044ca86a50d0e0fa401289b30682073c097801f123e0bd42bc8b550d3229c44b885f71f51007e39c866705b61c144b881ab003e0dac1a588e3238e1e641db8296803f0a0415d82f7117a4c843c0801f09c6107a382c2db05020d24122869914e20bdc0d688bd26421e041b6841f238e138e07a88e309c628ba370c1f91365175e0e681291616008438089db0db60d5c4aa82ed16161c040e7836b0e720d2c0068b28839f09c444141b985da0d1c18a8366804306e458581cd0db60d5c4aa812913be175c17686990c1200841f4801b07c20094286847b09ea0d2c8a2836b062a09c4877901683732c2c0e686db06ae255409489df0e0a1ce2010c6e1143a04a44ef85d705da2c2c0e686db06ae255406f811d06f60dd4010801b004a2d4c1bf8a650cfe198c38c800d06d60d9c16981cf062a06e238cc67f05da004c010801b004a03a44a1931314be0c54491808303721f845e446e1839a04a44ef8b0b0db60d5c4aa86e10e0b09c444346e18db62c2c0e6835712aa037c09489df0bae1a0496f866387d60fa41668347018118de1a58bf48baf0734544812913be2c2c36d835712aa266416f85d705ea15e453a858514ca4b6c41183b911c216ec4ba45d7924607344cc85d7124629940c58a890cc60b7c96d88250ed60a622ebc5d7143a073454489990cc60b7c1408b0b0db60d5c4aa86090ada160c53a8b53035a1a1c24584730d362304519882301ea0e5c1dc841f0dc215722ebc1cd1512266433182df0252277c58586db06ae2554304811d0c6e29d434d882307721c1449181ad0e32160c5a985d70762) (ReplayFast.packedGroup 6 0xd5e21f8347110607a433081c5017a096c1a484f321ae216c1ab88450cda264c9fe4347823a160424981cc865f0474585870b0e1e220c43f85810b160732129c32f068d07a621f80bd109a07a4111888b04a621fc585811d0e12220c2c885890399094e2c2811d0b1e07320f4c84d03d215e45aa41e9909a10fc5be81e905ea0daa0f4c3eb07c209b412986190ae615fc0f4436d87620db2197c4cd099e0cbc437436d875e37721abc84d10b6062c43b434789a2212219dc37b06f20a2460d4337845e3bba0dbc37b06ee06da197c37906ee0424238431785d60b8c4ed4129825200844ef401f8042007c548407d8026006c03e808085bb04e436b42db83062e3a16bc4f70df10b4e3388b40856f021c21042ab8a8e248214cc6610d690a5e01d93b6847f08fc7b1425f80c24c3212bc0ad1899088e1a689ac80431b0c01041d3879e479a054c0a92789073e3188cc283870b349ea41a9840e1cc2081d465288d0376a32892e81830dc495b40bd910e008606e8b0b0182008459880bd04e2040a05ec0bd01ba2c2c06080211662182430188bb05da0b5c15e834d0a2e06a448f894512e223944ca41a98e2e2582081c0270026006c01288830e2e202a05ec0dd161603040108609069a2cc41f48013004a099c04785eb11760da458182f7062e039c048c12f1c6500860d48495003e0084048815b11890246010809101ba02f4047815b108902f606e8091018206a408182d3065e02f44d9894503f225c205ec0dd018206a4048810305a622ec176860305ae19740d480910aee160c34d91f1052e208c412863507721dac2f280bd122e0cdc47940bd817a207c14c898c8207180c133827104b6220c426885710a2160c32e8f9d031221da010c021134a06a404880c101ba007c54688eb02060d2c1b582f505da249c4ce858301f6062c5344187828e1432010c09101ba007c08e8013004a0084475834b02061ce41b4836b029e045c1768c7b01ce38ca081c2711115008606e80910042040c45d836905da0cc40478b7f0e7a2122081c271109218c493840918352030406e801f1616006c0e1847b01221a1438a8a2b0446061c4c881b9135e0a0c24a88b905d603d40ad88df24e213942f28103013a48bc11e826b169e246c0d59200830f02440d48b0b0e2a061c24a88b8830f073c048c0dd1616007c06081c3069a04a453e8091169e061c1b4836b05ae0bd41768b63132a074c472806504ae2cb458f821d0195095e060811d1616019443e8b1e830f03044418b0b018202445a7801f03860cec06e4091818203740488259110502460608a7d01ba2c2c00f81c3069a1a3c08e836906d60ae40488065163e032c0648aa3154d024606080dd1616007c0e1834d06d60bb44ca866706ee0dec8588a7102520bd45b181ad05ee22f416b83690e7229f40128c77030e2cb418b89b30d5202443c0836d238e238c58f80ab225106a606080dd003e04a4585837b06ee06a40e1834d04ae27e412f836b05ea0bdc5b188bd00ce074c492897083a7030406e8b0b003e070c1a6836b05da265417b88bd02520bd45b182d70356074c16e876684bf03040d4825701ba2c2c1ec801300360f8415b891f05ea09ac2dd825f21de025c15542b7818206a412b8b0b003e070c06e81c5056e2d3c16d833b84ca23ec370832f869a1af44d2831285b7030444142b786f60ddc492425781ba2c2c00f80c10352070c1bd83770e2a088c12b891b05d20adc4928b4e856f2c2c43f826511f623940fc8991037226ba12bc0dd1616007c06081c30252197438a89f50446095c00d83e104d616ec58190ef055707cc59b425786f60ddc17b8b67117248a40d581ad169e42c4536422396161c5406e801f0182070c1a6836b05ee0bb445c8991039f0cbc90d41c3951a1c5454241a98182037400f811d01be06a417a826d0c0615e42dd836b151a29e44bc834b068e198c342865d035e23ac4dd85850a5e1a044ce82df19020b6a0d4c0c101ba095c15581a9123e0adc32e88bb05ae0bdc1768891067623da0d4c1a913f20ba44338271011e22ec169893305da25644728980835315b41a6868f01be0474013801b039e0bdc23f86991176070c13882d501fa220c32e848b0352088c8888796844721741d8886f1092087c43541cf8ada0d5c45e82e700ce073c2b68a71035a22ec16982ed12e2265433388e518ee25140c1808f0ba22c0c11143578cba0ba41ab81ab076e22ec91482ed113a239444a808f10890ede138922910890d5e32e835704b622644b481ad24510d5e174865d11760bb4169895106762262169c8bb057a0d3428b42ab84ae030406e801f16162a345a989270cba0ba4155899d05a625e434c82f7118a0cee34d832f904a0b763b5809085a7007c12b8b0b01822d4c49382ab133a2a34174865d01ba06ac16982f705ba0dac13388e512990b76174868506960d1c47589bb08fe28dc35a80f925a220ba169c92703560b72155c01f01822a3432e80df01ba0fac1f482ed037219fc34c86c112f222b40d582d3001a0b7212bc0c101ba007c08e8b0b04ae2a342978b53124e1974155869912f206ac24582dda452231216dc48b11890aae5348a8d124e0bdc17688c5133a156c033818b10561664429824522c625e212bc0c101ba095c155801300360374060825705ee020c08e82db011e)) (q (ReplayFast.packedGroup 6 0x9c41a690d7011e03941f583d903aa17844a488c115122994175855b06fe197c4128a1d0ed607dc854899883ef01f40478021129209c41a683d900260bb434083650136412415181f683ab01f40828271069a435c04780df01ca2d7414c865b0cf602f415a837f0842134490d82eb03a90ad64c18a0d126e063407d410581be03940828129053207a4862851902ba2c32082c0df020a07a40944105856a039406f89cf06fe04144e142b581be039458582b516ba0a6433b8b9b06fe28243928a1883d319dc5ae4105853204a2072c1e901be041407282b905d20f3c09442e981ca04144df89ed098627e215cc9bf13da28043898b0a83d304144df80e513da131c4fa410581ca27b415c81e905d20d3486b82fd13ea02b408242fd81be2d7433c866f09490ba60f482b901ca27b40138a0105d2037c585870b13f21a342c6858105fa0c8c4da85ca85fb0f64013801303460da41928a291fbe24ca174ca0101ca27b41ab89f48503026c80541e9857201f412c826512b224cc3f881f9134504165ae8b0b0cde1c844fc40e581ca27d408289f903d22804136c709161507a607289f504da04144fc807d16161c8c4df826b05ea22ea082c1e91402008408289fc83d309b42be89f10d120bf407289f500fa00844fe8497114e2c2c2c4847d0e2227bc4f389bf01ea09ac58d81e906d625644c08335035e238414087c684db09b415cc02113f909b613689f901ca27d403e83eb00260f840128497161612240828a010e2226fc17c81e90d5a181c076861b12b2268c2f88f5703f2099449941058cde0412136c0e50d2a167407289f51616008438489fd1402091633b8105815a2d72072c105120609b44fc82e900fa2c2c01089fd01ca27bc32f869b1056214c15c82450ba618d42cc860514021c344df82e3864a49ea122c9f9120627bc499910512b209142cc42b980fa0974134895920c624ca136c90300fa037c27b837b06f21a342c0847d093e00844f789e70cd227f4215866f0cb21adc4d1826d04ba09a44ac81f9126509b601089fd0d1a037c1368283945203da136c02113fa1a3406f837b06f219bc32c86b713460a0c351858113de18d42f285750d8d073603e83d9002609c41b480cb02d70c9404d4105820a16344fc41058af201f413780df004227f407289ef020a26fc17a836916aa0dac31a82cd1451041632f802113fa2c2c0e2834500fa09bc06f82e50e1a1a6c5008823104a48545ae83b90ed6256433d81af130220644cf85e51266174c31a40e580fa037c1ec86770b9a0b0c5858b5d14021c344df827120164bc41b440bd82d6286203ec07d04da0734072886b00fa037c05e867916ba0cbc0828b0a839b12241a3416b93f20dfc53040e5887e0474171826d02d6125c07281cc82d70b8c13684e308fa05ac072843f065e047458588770a5e0dfc38689f882d709b405e837906ee1ac40b540e5865e2c2c072807d017a19dc15c44e385c610fc03e826d068e1282210c8a706fe22ca171c32f04da124c24a842105c60b9445e4421817a1084271867710ed138e197807d1616138c386858314c1138e03e80df017a2d742c18a6889a319dc33d898a884301f406f80bd09a2220c271842116b9138e585832f0e1a222a268c8830cd21a6c412876b265d01f6585826d00fa02f4431887f09a21c8c86288831092125c0b0884489a32c2c03e886310fe1c4444544cf851219ec32c44c98d62522a263c7271615130e3928b0a84db09b458542c386f60dd42e6854e84db01f4161886304da21ca23fcb211396276c39089d6858702f433782c310e50b5e16b8b9d1395108633d885a876f0fac1ec837b06f20f84144854d0cb222fc719432f80fa218a161c07d10c602f4393871310fe0ae65db888a84db1c94441425381ce115203ec0bd00fa0f64009809506d20c64192885f10a2094c136836b069207e442b426d864a0c8c16082f514524dac824425380fa0ae4161836a80fb02f408e80ad065e19e45ae888b08420f841db826d04ce047405680bd065e19e45ae807d1616004c1bd802706f2009438588830d1a160424884770bc619642b49295049a039c1298f44884301f4439441f883e1c3c3848a48883f237452243b7883e01f458583b710e5107e08e80ad017a0cbc33c8b5d11150f3e3378b5c80fb01f443580bd07d60f641ba83790cf211544858323252a42d436c43b78e1e21fa1abc70f16150cbe03e886a853319e45ae42238762382a0f4c5ed09a90746384872114a901f60f480bd06f6009c009837900360094585807d0d1e1ac4111829910160cbc43f81d10e4219643378882865f179405e86b10d1e0dec1bc80df0c0a196443d86770cde19ec43b888310b6207c545921a853302f403e90c51092489c43780f9069a474c26686b10d1e07a41bd837903a219643378bf711050746056811c80fb047458581e9038a10fc1f583e106ee222c197887303a221fc3848883092e01f4249847d108a0734433886f00ce15bc30a887b163239f20e8c43f065e21cc08e81e9017a0dec1ba834711060ba41ab86770b9a153c2c1856d0306219c43d8299035a208c41583b910a607441d880670aba21142fb82f70d32215a1abc43f065e21cc08e8877039a0d5c42b83b711c215dc43d43b786ae215c21f8347110607a443b80bd0ffa1db48828a7b10a1) (q (ReplayFast.packedGroup 6 0x2a5c23f40e58d1e03940bc828281cb1a3c3588245004a004c0768c911452001a06ec0dd075e0ed470140dd8446421a05ec0ad02ca2c2c03b80fb0cde037434680e500fa0fa41bd801306f2006c012865916ba1adc097816d017a04140ca83290b1a09a443e80830922125c07c40bd96ca0b4c10580bc832b2c2c03b810505ae12240ca410580ee19bc1ec8013004a0c9404d810501de38ca0cac0e5161a098c388852e82db03ec36c816580ee03ec06e868d01ca009c0098377015a28a40b2858d0b9a174c0d1824d000e0ebc7f24165961601dc07d866f01ba1a3407283e906f6004c1bc802506ee19645ae8a290d6e04bc0a782d7092e039c00383af1e61053e01283e90d1a19bc1bd83790cb21adc0978a2906d22c8c72640fb80ee1a3403e80fb003e04a41a682f90ed202b41388a9b06cd04561f583d907c238cc45f8e38820b0dd40098379004a124412940fb81ba01dc072807d06f60de4010801f02520d3417c876906ce0994169833102da19cc48040dd80ee01f41bd837905e619d401080dd003e04a448087690d5a26dc1328b0881bb01dc06e810501f61a34144837b06f219d432c86b116161b641918327022a17b40a789cb02d2228a0a7c5310e26059c462411580260f6404d868d0cea0eda07dc0770922125c07d410585121a3403e83eb07b228a48c482ef043642d406540fb80ee1a34144837b06f219d432c86b11616039436c832305ae160407cc33f065a1c4c29740dd80ee1a34144837b06f219d432c83eb07c20f6407d88bf01ba03e4082811f1c6504165f88b1c81f7037407c8bf100ee19d4179801b222e436c2a640f980ee03e407d854d05de006c89540fb80ee1a3414483eb07b228a42f085810bbd03e603b868d051203ec51480f881f7006c2a690532255037600983d9013601dc00d80dd0106414c0ca80f9864204a206ec3d900ee047c46340bd80fa0f64978900a80ef01dc07c807d06f60dd400d83e11616007c33b80bd168a02b406e826b16360bd41b58369059a0d2c51480b7019207b42a740dd81f202f40568077161601f45a2801f07d60f841bb946501f60da412c917903fa037207dc67706f60dd40138013064a0c8c5148928817b01dc07c801f0cee01f41f583d9004e0f842e682c30b0a059436c88bf25e202bc1348d0b1c6502be805807c80ef03e408282df01f204145858b4501be02bc1ba826d0cf20de422a837701ca01dc245847301f601f41f4837b004e004c1f0850d09ea04542cc86910cb21adc0e682690c6218cc0d0856b0db20ad416782c9226214a40a782490179073603e80130196032408b85d3266504565a2837700fa15e4137811501920ed41d892091f85041603b826d01f20fac1f081cd0b3a041458d861a82d701f40098b0b02b209c406580c919ca0da20acc41f151a0744542407781f603e407281590d220b04166859903e60dac03e86910b3201dc3498065022a2c2a0acc0f902b205ac16fc4c5161505ae0ac826d015e19e41bd8379015a196435b80f900fa0fa41ec801307c2009416f847900ee0bdc277812f0b3a2bb413886990b9e05ac1b442df815e09b433c837906ea115413680130036020c0f692950681056603280fb015e09b433c80e501f20fa41ba837900360f8422a8473091620a489581f305be15e4585811506d618dc286411585d2056454688bd145e29c418b80f5072e144408a8759077244442ab86df08c5056632f82e50e1a1a6c51b815911890ba64ed89c7114603d4175875b0ab50b7e00d826d015e0dd433c837908aa20a407c807d07d60f84082861b0d5a07d65a28b0a81f702bc13680f914c203ec58541b78d222b0c1124159905a03d4452811481f729a433c807d07d20dd41bc801b07c21c343858709139e28ec52e81cd0a1a09c422a882902b22fd205ed003075e3ffa057c0f9003e2c2c0db80fb01be03e429780bd01ca01f41bd83770e1a2c3413886e3039a18d42b583690b3207d40578a2884db03e400f41b781f2007c07280fb01f214bc05e807d07b2004c0db8b0d04e20da4192809b0c5a402a0dbc70d161504162ce81b70b2503ee05e80e501f214bc136826281f303e408280fb0b3a01f409482df069a09ac1b542df82520bd42ce42b5856a0ec41d78e0c856b38141da908883d724d42ce40fb8d1e0dd41bc86b1048a07ac07d86790cd503ee58580fb01f2041407282630e4602f20f5c0fb06b604140eac47f161503ee34786b1048a03e408280e503aa03ec4c5837f13060ad40f58b0a856b19e434786b1048a0dd41bc866a848b0dec1bc84ce83d72644390898683ab03e405e8155815a0a6207dc6b101f2041407280ad0532098c586834d16161c84196922500fa0a44250928521ae0c94135824d01f503e6122810503aa0ad40948021151200841a6829107d60f6415c85df02aa26ac16c80f911cd05561ba8fab26d607ac0f3836a81f30b7c1f5837b099a138451980f901f605540c18a1d0cfa2aaa15cc02100fa0d3413290d70e722694460815b1dee239a15ac10503ef2cc458541d58042266409482ed069a1a3c19d86bd136e04141bd8377161607548588b4f06ce0c840fc8b2c83ab0bb403e836b04d6166a082c07d01be0414138802103aa07a454481f713320bb445d41f781be07a403e808f0042252430189f712450756082802100fa) (ReplayFast.packedGroup 6 0xecc03e80770aa21a7c3f94159841e302c77f863303ce056411e91fc832305cc10385a3254a4e920c3c771040e463c1008c75045a1abc9dc417587fe0ecc1b88bf882db18b401681830b5a0ffc1d9925d268e20744f088f50a42062c0e285510d42433c2ec85971bca04a4249850516b105ae10280e282d3074c63a4165802600fc46183f7011208f420e816507e503ce0248405005a4b944a984252426071c0e487c30f821e143b890c3014203cc1a1875502e6081c2d192350b8a170c35486650a4a1f9c1b98009086228d2071c22f01c6280a0b2c3f7007e0f1c8cc880d0d7645e208ac4a5022a128a0aec049080a1f043e290c30e8a028c050925522ba08ac11480f30c71056620e862d0b5a302c11e861b0d621d4c48e41558026034c0218028829f0a14143872e82530c9c98e411d82ba0b1a08ac67d11f1041e017838681fb1b2431480fd087e041c2e283d107a6109c40084ca820f20143e787df0f92290426540fd8c52498c63883ad0a4217249eb40fba03e045c77840f98026034c01d919b02562ae40ab8aa501fa041c8a7819101cd03961b69027076a376a06fc0130376070401440bd80ba485c20b8227073e0eaa057c31b26510246077848f01cd004e009811c811f013c809801b827217a2009c01b002604a203ec3ff243a27641cd407787fe23d42114025880610147814021809e4b9a00fca730f81004e01080130036007c544848d0179007e00d801f149e004c34a8077091e05a4460401f80261224243807680270d6c00d801f069a023c009802500fa0ae41b58b0b0042252417682f5164a2d8a03ec0130036023c0fb40258026006c03e826b04b209940488021004a2a22009c01b003e1a3c0108769015a004c24c80bc802701f41328949012209ac49182db04b225d450e88c100260b9c99187670ed619b44cc8675115a2c8c08a408f803e006c03e808f04e2008405785810b160b82057c02100360fac1ec80771512163c2c185e10c6a1834012409180fa0fac1ec827104ca177a012c923143a25d44a482db0a6d007e00d801e8027004c01280e88037024400d80df017a01f41ec8013004a2c2c0ac82d70d1a19bc17180ad115a123424c809b01d20452048c0bd0b16024400d80df00fa0f640098b0b098a0b8c13882808123024405e801b01be2c2c26283cd02d5024605e858b0036037c0488b0b015a053c16b40918036037c0ac8b0a804f3a9c0668e988037006c05e8493004e0c9c24384950026009404880e913350246585801b017a124c01380df00fa0fac1f082bd05760bb45a282690ba615dc08b88690c69009e05e80df0036009c01284950026121c07484d503e9009e01284950026121c07483d9013619ec1f480270b06163c0d082b300f70c74048401b817a125458580bd004a004c073801b0d6e190407d80e501be02bc796807d04d209bc194936b058601ea057c4931689006e056801b01ca037c05e83ad0d8601f4013801301f22c2c5a28b271216163c2c181a3015e08142e9826902a902be194807b804e004c0d1824d1e79006e585828b01f203ec07280df00fa0f640098025168a006c134826f01364dac18982cd115a19e433b80ef02c9006e06f828b01f203945a280fb017a0fa41ec801307c252740b6809b00360d3c187807b1452223c286407b87b2004c04d80ae80370a2c07c807d00360f8405b831306220314166807b115a28a49b58677209224ac498416d8c3a174c0b640fb87d2009409780fb063e457a0b6c6350aee45fa07dc3d90026026c1f4937f004a04bc35b80f900fa04ac09980e509ee037c5858b4501f605b40c380c682db18fc34880df00fa0fac1f0837704ba09bc30f936b058609346708cd719b641040668c5081f7039406f8b0b07d24dfc012812f0d6e03e45a283d90026026c03e8027115a19e433b80ef034a03ec514900b04de05961268e3481f70fa43c140f98d1a19bc45640e587d2009407287f1025d03961ec801300fa0b8c04d80ad017a039407c8a2912162fea07cc07d07b2004c171809b00360f841b4825901f602dc07c40fb86d20f641bb860b010e05d2072c07d07b2004c04d900b04d64dac0e6816481bf01f41ec802700261a3c358824501ca037c0b680fb015a026c4d281e9201606941358165849a392207dc16d0d62037c347824501f626940b2416d817a06542c8807d00f605b407281d104d607520e8c87d00f9065607286b1020a2c2c06f868f0d6209140ca41cd86f60dd49fc416d82da037c34786b1048a02f42c78b0b0b160656284893b130e243c4fb8a4882db037c34786b1048a02f42c78583049a4dac31083ad0d8603ec27b8b0b0db60f64009809b134a399421487c90f7a1cb41ad816595be0ca207dc0e50db1037e07280bd075a03ec2c7858300fa09a410286c30d1e1ac4122862101be0a64012801301de009c0d181559eaa4f9479d40fb81ca1ac407d81058cde1b4207dc0bd079a03ec03e80e510f903ee585820501ca1a3c3588245017a0eb4361807d002600941308265015a11fc4568299218a161c24a80ed0db21fd41088e531c6a331472140e58d1e02f403e83eb07b2006c1f080e50c6602b454d81e9099217745858265042a093c23f90c5016e01f407cc3cd018503960aa80bd07d20f8407284990906125407c862d088a2e4c27840f99616)))) (q (q (ReplayFast.packedGroup 6 0x389203bd23d0f861b4c3e083af000218cc0e1850702f207441578031070610fc17185ad00ee35c40c58d6f009e405450384191b01062e5e083af0c6608f420e86e9237615442b286db00fa1ebc0238d81134e06949c68121234101de01887c50e8a0ebc31983ff009601dc16d806b092615ec0c4818b0dd20b92171d23d0f861b4c1d7803107060abc29387c10f56430c1ff837105c62eec5df8d85019a35bc027901513620134922927521aa17cc256879085c748f43e186d3075e00c41c18441055e14ac3e287450f821eac3e487bd0c66141c1ff804b00ee0b6c82c906700d61a5424981130222071c0c4818b05c60334172c0c3153e523c55442e38d12206461d8eb50ffa0b7e50587930d8a1b741ae872a85b71f143a2804b005e44ec16b41c383860b7a157c3af247a00c499f41c3842a18bc0bc82d322420abc0e188270076369a0e1c3f90c5e0854901817905a616b4044895d05b600b40e182e192ee3af216fc2150c664484a4f82af05be37f417084371bfd0b868eb8d9285bf141c1d9804b05b600b487882df02b6220216fcebd20ca3be216dc9771e7d0abe1fc83ff06e20ebc91e87c30f821b4c86187ab055e0b6c01883850706148429385dd0b3e0b7c0279015009a491493a814f0f221a2425690d485bf25dc6c442db92ee3682157d23d0f8a1d143e087ab0f861b4c1d7850707fe0dc40bc804b005e0abc03b92bd246601ac1c2868d0d3e10fc22b81850a42346c40942d78f861f0436987ab070a259c1cd42b3883209b415942d3842a074a166ca0708323a42164c43f052d0b1e2af8c68858700cc160cc7b01ed0ace20c925721c209920f0d1b3005106062458479159105b66f98f4c81ff46a480f4001800203fc73883f5230638da0b4ce6107ea04a68c18e3481ff44841438f4c800305a409485ad075e16e431680ff000200c491e87c30da60e0c21f82c11c6d00061d78507247a38d43e187c10da60004055ce1f009e405450384191ccd00063d58c01180a301c1e683af07fe05e40288939083a4f4441481e10296399c9a585ab02da000403e83990aa2115c00a861905aa02ac086416d870a0e0c33484410a25052e0bc814b030103fe1e6862d0b5a17941d7817907f205b401880ff247a1f0c3e086d321861eac1c283830a4210fc67f90cf043a0acc0279015110226c492287fb24e90ace76782b31d7503fe20e925701fd05b631685ad075e48f43e08f3b1be63b640279015140e10647ee40ff806602e407f412982d205b406585e5075e18b40e880310a0e48f43e187c10f8a1b4c3d58745070a0e0c290852b088235dc604804b00ee416403586a10aa207140c4818b141637942cb86c509262aa454f812915a5074615c8d7482db0a1c1fc85ad0bca0ebc2dc862d058600c4283923d1b4631fc03b87c30f8a012c0b681d10d3e1b4c3a2807d0a4214ac1c1806b219e33fc2208a0b043a1a8c36a42c39b420ae601782ae85670a5c47882f126390abe1d7923d0f861b4c1c183850cd21f143a287c10f56141c2dc828882d305a415780311cba3cec91e87c1218637cc7f091d51db10abe0b483af055e48f43e186d307060acc15c8e3702d20abc1d7923d0f861b4c1c182b305720ebc91e87c30da60e0c21f82c19c96047c01a93b685730ebc91e87c30da60e1429383830f821eac86183ff06e205e41438c8318fe0f341608eb9009e405402689b1248a0ae493a42c1990a1a5c5398f52857317cca4890d4856739ec7ab843f023e0a5c7d442af875e48f43e186d3070610fc72e8f3b023e0a5c7c5416982d206cc14cce7b050e3d5a144c3af009643c482c806b022614440d6905a82d305a46d182871aed05a691e87c30da61f143a287c10f5627843448289050e3d5c63f816885132784344923d0f821eac3e287450f861b4c73d8c0902d10a1e83280f683d716b420c80d52376186437786f50abe09fc32c869f03d50a1626a823b289109862ce83cb0a8e4b4c33981f3186e1a84248884b18a623a410582ae802700e446183cb03e618c446692d30b2e16741eb844d088e15942af91b30d42196400982d5046e1bc430d4181a3460982085c3c900a200e420e808b14a2047c2278c37105244ac1ee81e10b0a15cc2c49257002a128416a81810215004e00984ec8507004c53f428180265252085c013021509c600986be8363004c0d8426f80261de2136c0130d6509ae009917a84d3004c531426580260fca014c013005102be1e585470b6607b4131926f119a4b4c907927d07b60f7499480af05e20c9c4af90b90de21b02131c3cb218d01be684806f086d09860bc91a1113d094e0f28037280e213c8f28019288223a2127c03528f5093610c92b2849318bc10981f323ca1d8413b811b046d09160f6822b045b031c979422b80a25012114d42107021f62111d1d51fce4d4210dc03301a6047c41491468403047c14b41fd8422074a0fbc4b50353051c0d441f583e2516a0f4c2fb15dd0756348943283a71dfc005841d017618c4323809707ba495a0e1c01300960ecc3e087c5140e07043a283e30832183c358806b038a070a0e8c02d00960ffc1d9838524d61e843d487a50f561d1c3e29059246610b403541cd842a2f0a0e1c9ab04e9070602590c30f56499c6819058837705e40b241a5883a1a7c35081c30347468424041958096) (q (ReplayFast.packedGroup 6 0x1fe40b48fae85b7013c2839081075e410480a8f890266428c4498fd28353013c2838ff5075e410480a81330351060603b82db0a0e01fc3288ef280ff0f2c93183f7119a00cc05c805111ae01fc2b98180862f112c657898485b701dc16d8bf106273bcc17dcec505df02fc42742db9e1a021c8104223829e06420c3c211041101de03b818704460b6c17782fb0f6602741888179011237c45eb85a305fa438a188c9470192288217dc7b31bfa379c2d182fd1bf237643188dbb02f2084417d42fd87fe0dc4254920d28e10bee5ed8da7083212d4044803b01a6273455c809b22d6050c1ee828112dd0bbe6fd8de105d3251c1f342db9b960bcc6e34223809e0ecc7af9015026606ec0d482db044606ec02783b312ba3d7c3e1901501120ffc1b8817905d20bbc7a48c7d22263d12177c13327ce2732174c08902f23e6465291131f290b6e79f8f8f11263fca0ddc95d07661f143a28f5f005a056c8ae41a99e8e3e5c4499006830f141c03b818705b60ba40dd92c90f861f0417781a91b1e251c6c841a98ee20dc40668db7235231d46ef84a7083606a2177cd8d019a371a0ddc3f707fe0bbc0dd87c3260a188417d82fd2306362217ec17905fa0594187c23d03a90bf61fb91831b450bee1fb91831b6106ee17d877101120dc40bc8173040e168c9d29235248e089c18181bb178a444c6cc41bb85fa4e745f481bb1bbd0bf66db8bcd03750bee3b883711bc6367405d8209040a05cc2d19235248e0c0c6e291c91c290bbe6c68bcf1baa06ec6e342e99b96364c1748dfd019a3762174c1791b4e0ffc17487c305d74c143148dfe85d30ffc1b887711bb2074c1028173146a48d42538303233636ea16dc077030e05e46fd8d9b17da378406681651c31061e0bc83b3009625743e187c10f8a1f743d5874520b2154434482db05d200b403580690392071c08882eb030e0bbc06691f7128e3aea177c08923ee2f447638c4b22260f1c76192631d9210fc50b4187876625743e28745009600b4034811100d6071c0e487c10f56416434487c30ee20bbc8fb8c7f030d0bbe8fb8c7f03210bae3b882ef05d6033462d818685d70bac643819085d70bec1758c5b03210bae05d82ea85f735040c842ef8ee233b40c38ced03210ba616d895d0f821eac82c855105d20bbc179c9470fed0bbe76e8f3f019a02ec7fb82eb8c6225ec1ee90fa85d30ba41fb91831e750ba64ae87c31dba3cfc1ff837105d249b47f942e9a4123e3a16dc2d705b60fdc5e891831d890b7e8c18f8885b73c341748f6e85af3d548fb902083a3106492c888880ef0ffc1d78507247a1f0c3e086d321861eac03b804f202a22044d8804d248a49d40998137035e1a2416482d71a5a36bc6e188931c2501de91e87c30da6074403b8d2d05b60b7c6d78d9b05d302ec21783e685bf18c42f2923d0f861b4c1d7803107061104157852b1a5a1f143a287c10f561f243de850702f2012c878905900d623d408981110d1207140e3881f0d2a1a843fe82e918d60b7c79342e98c6202ec0e9823d129608448a2827a85b748f43e186d31a5a0b6c6cd82e7819a386216dd23d0f861b4c1d78031070611041ff82af0a4e14ac69687c50e8a1f043d58507009643c482c923300d6043c08881c705b612a41738a731e490b9e1b880cd1ad6282c172c5ab0f210b6e21f88150faa1fe42ac80cd1d8a0a5c76b4077a47a1f143a287c10f561f0c369850706e201dc2f282db05c636846c685a3248e36d49048dd085c70ebc025802f21e24164035895707090b6e3e186d31e8e374c772803b005e43c495e877f021e10fc00b80e880ef48f43e287450f821eac3e186d30a0e0ffc1b88077019a40246ea8cdd19be4bda0e8c3af07fe141c91e87c30f821b4c86187ab031607440279015110226c4026924524ea04cc09b81af0d120b2416bcda11ba2224c6da42c986e200bc87892bd029e45cc95141d1822e3b620c5d23d0f821eac86187c30da6045c1d783ff06e20abc0188d2d0a4e0e0c779804f202a26c4026924524ea053c40a8689035e43543ea84ad0ff21e440b4c5a50ab101de6c68eb7005e43c495e8ecb021e0b22000c00100ee021c8e1912502d232c40c59125010e470c0b48e250a0e0ffc0bc83cd03a24c1416b8e91095204e4a3880210e961d3c22b87dd0fca136c16d843f1596047c71d42db8952132c3818e9685af44948e18e3b079a44948e18c1d0c6607cc08f92f327a2014c0f58259046e1a84180829d1cfd0b3620c83cd0b5a449404391c31c4a307431981f3218647bc4d88e4f0266089c8dd86190dea15948d58807001e1d7a0e8c5ad224a021c8e18e25183a18cc3e090c30f56459c8f789b11d2204cc11384190c3215441ce84571c760f3408681ea8317470c8928e950316070e21b8e968317449404391c323ae38920b4c63303e6021c8e183ff075e48f43e081690b5a02ac01883cd031505a691e83af07fe1f04861863303e6021c8e183cd02d200c40c5c2d7008e013c9e88e1a82d3021c8e1818b1cd501de00081c300ee05a20c5d1d51c3d05a60bc818b03a216b431983b3009625743e087c50f561d1482c81690aa200b4374806b038a2ef471290150599062e0bc818b03a32f046bd88111af1062e31983b3009625743e087c521861eac3a2905902d21544016806b038a2ef474a80cd23aa) (ReplayFast.packedGroup 6 0x334470a41698b720dc44ae87c102d2033401580fe82d325743e287450f821eac3e186d30a0e060c1ff837105c649b483e4013903605a417391530026226c6fd42e792ba1f048a982e6865f00bc9ad42e786e200ac8d4907a82d305a48a98013210105a6283818312ba1f0c3e087c50da61eac3a2816901760b8c87b908082d3454c08b9080829f05a4000814f05ce0c740938e37024e4824725432d9b0a021c73d431d8a8e30dc72242e78b720abc01581271ce10abe28381831d2a48f45f887c30f821f146c286d30f561d14171416982d200040a782898a8e2f2c111cc371c8505a6000814f02d200040a781f7019a38dc1158d7683ef36141158e4482d3141c0c1814b1d2a0334738414f829e05a41fb81f7044603340438db124123712111c5b9022e106c11191c51bb1088e0bc8dbb1966134a0fbc16903ee053a0d4c11703523d320fbc3f7030607dc4ae87c50e8a1f043d587c30da6141c06680bb05c63dc4217904c83ef0ecc1ff895d0f821eac919845707ee0f6c2dc841b022e07dc7978147239907de2dc811707ee06a20b4c14f103605a20ddd2f11b4905a621985b902d23d342dc8169035348247cf4169822e2a9c315414f829e206c8a99081019a40820a7c5070306052c8a98012829748743e287450f821eac3e186d3075e00bc95e838508860a22055c42700ff18a474b4077840e43f2015c0cd022d004e5f882e7022d000603f800100ee053c0d4802b015607dc11183ff02f2004c10385a305fa06b475740138c620f1c0dd83ff040e168c0b481ad044e361c0f994650296004a111c2af07fe0ff42d181ad1d2d07de1ff82070b4606b472d40ab87fe41242d181ad1bc900ae0bc8e49180e0ffc2d18e5d05fa18c473381f7005635d4009814b044e26c486187c1260a18a4736402b9cba18c46008c05180e02741d9895d02ba1f0401588c3015507de25a85071cc241048d68e348353000403b807f029e06a41ff87b3040e168c75a81ad8c521b249889304835301fc0a78507000201dc7358195a3ae4b220a5c03911860f1c1348389029505a632a89b0829f01fc00080771cd2053c7498e690376360c72b81111c85052e20c861922f215942b786f52356128427084a48223047c430410ba3aa430c3e084371d6501fe000807700fe04440a5810b1c3a387c0bc819517e6387c1ff8e21002614842d1820703521f3c3e48169260906a60b485c2832b38bc0bbc20700de38c20b4c6291c61042e0888087029601fc000807706e205e472e816902ee39ec0858e3682ef021c28392c90f861f043b88177032346a473b4177883607da0b4c0871c95052e03f800100ee052c70f82af1c49052e00080770222021c5f88e708223141c03f800100ee0ffc08880c31ade387c1d9895d055e00b43e08e2521e21eac1e3810f2466386c22b8c37089e12842c094231c61044603f800100ee05a40bb814b022235d41ff8d7303220ffc1b88771032a49b46c04195883a07da0c8c7c303174c14094c6291b0d04462f2850706e20ecc025895d0f861f043e287710f561d1482c85510d1221e41ee8129005a43c403581130222071c111414b8a0e0ffc0658d771cba303c05983b312ba00b43e090f10f560f1c08792331c6e115c2278acb09421a840a5417781fa05dc6ba82af1af505de2f2850712ba1f0c3e087c50ee21b4c3d5874520b2154434488790b3e062c157802d040e305c8788173274a48d40bb8113022248020c5c2e31cc105a62838169031603346c28c3b1cd630fc1d9804b12ba00b43e187c10f8a43c43b887ab0e8a044c088905900d606b40c8418b8a0e0ffc6bb8e5d0766257401687c121e2392c3d5810f078e38dc919844f2412115c565416981fa033473582af1d2903f608b8e7080ff000403b8e2d1cd201fc74980fd1b06021c73c40fd92ba1f0473c87ab019a41647588e430aa2514c8c1407f8a0e30e41ff8179075e2fc40c5923d1b06033472187c30f82012c75886d30f5601f431892bd246615444bd8195087e115c1f6913480ef01dc0b481a900fe03f41fb88cd0a42141c04481790b460bf4174894719963f74376820521fa444c7f042e98fee03da03fc1a902d201dc03f80fd8a0e081c07e8233128e379203fc50700fe194476c41a982d201dc0d482e9029e0c7419683ff064e2e340b985a305fa407c4a787c30f821dc4861923523de0c0ca22432d98ba168c10383ff260a1f0c3c289190b890c760d48f9f1f5a02fc10887b3040e3efc3188ac715410ba6174832d1fad0ba60278507075e410480a813305d20c74196c3270fed0c7679d88931fb90ba67c582ef1e5506a60d482af05d20cb425482af07fe0dc40438b8d02e6168c512822714610ba60d482e9055e0c74196ceeb1df20c9e05f8324863b021c8e2901e85d30abc17482af1da10ba60438f9e855f14a415741a983022fc475b82ef1db1060676e80871fad05a60b4837d05d20b5a0a7c31d029d05a60c081a900ee05a418e832186424082192c21121950c8605f884f1edd0c7e9778880863b013c28383af055e00c491e904100fa40543e187c1026a1b4c86187ab070626c493a93cb264d05a602783ff260a404c3e090c323de04cc976814f87fe4c143e090c3009a26c43d5804f2026141c1b883af055e00c403e937124ea149c0a78689035e205486a87d5095a))) (q (ReplayFast.packedGroup 6 0x79c3188547275505a60008013005603fc0a58001002600ac71b8db30001053e2a38c371c6d052e3e287450f821eac3e186d30a0e17940c1814b1ade0b8c712414b8f8a1d143e087ab0f86060c1b8814b0b4615546b8414b8da6141c2f2837105c638ec2d18c1081fb16e407e40ff8002004c015818302f203fc5f98d6f1c5a0ae42d6862d1c4a386c39f854b1c4503fe3e087ab0002004c01585e5030605e40a581591b0630e482c80ff0aa2390c74988790082230a0a5c7c30fba141c00080130056052c2a38223083a022c2d6862d221e1cfc89f843f0d8620e20a5c001002600ac6bb8013000200ac0c185e501fe39c2015c14f013e053c015814b10360ffc0b4895d247a0baa0b4c1a903ce18c4106803d07fe0dc43e187c10f8a1b4c51a90c30f561d1425389b123de089c0998275139a05a47ad812d02560c545f041698a0e17940c1816905c606ea0d4c1a912ba48f46dd41a983ce18c410685070bca060c3e187c90f821f1436987bd21861eac3a289b1044e09d41ad81a904523f046dd86290d921cb436d81c08453141c0c183af05c606446cf41a98f8a1d143e087ab0f861b4c6dc82e31f5905a61ee83d7075e2c0491e414f8056052c1ff8179029e253c2d182fd03da225c1ff87c30f821e1486191ef026605a41d78f9f203e379431486c9035a170410285212266201a0b4c7c10f5649d422b90c323de04cc1b883ff0f8628d425385a305fa03dc0f685b3042e05a44e68c851ea6036e91188070612036a0b4c2171e5a32b47d2810d054610649508023142613d206dc0db276644ca0a7c81b0a0e17940c183ff06e2053c3e187c10f8a1b4c51a90c30f561d1425391ef026605a46db89cd1b4505a61718f9f139a3d320a7c95d247a37620a5c02b02f2052c04f881b00fa053c4ae923d1b25053e0c185e50b46079c318850701120dc43e187c10f8a1dc436992470f561d140a782e31d7a3b44785841904e20f740b4414f9b26053c6c441698bca060c17190591d7a3be47688f0b0aa24f040af861902e24ab20a5c81b02960eb41d7816903da235c77541698766295a0a5c3ff1dfa1f0c0158371029607b42d1924702d23e7c80f91c51dd505a6668824a82970ffc77e87c30a0e00ac2dc85e503060dc42d1924702963bac0d4901e82971f143a287c10f561f0c369811705c6363a047c3cd21cd00ae40d92c3011e060c015814b075e0c820a5c1ed2586013c1ff8efd11021f0409990c30f5626c492282270aa205a47d3814b1ea905a60f6820d0c6202fc13b414b939a08a499883e307da210430f402b80560ebc1d98dfa8057013c04e9015005605a4709402b8a0e052c0154195896616d4132408f9036023c2f2818325863c3407f83131b3503fe91e87c50e8a1f043d587c30da6141c171408f903605e4961924b00fb08340e940138002004c047807d01fe08b42838195063a0002116c22d01fd093e3538e1a845b151c085cc371c3503fe07f822d0a0e065207fce2f1c4a141c96483af0f86386c3698e210322388a03ec81b01fe141c0ca80ff00fa042c04f9022821701f40858f57064e3d92085c507208204cc02783af202a01f404f8fa9112640ea03ec04f00fa37f47df83b31ebe4054099907d096a27347b8407d8a0e013c1d7923d00fa410480a87c30f821a240998135026e1b4c86187ab136249d40d782c91b8a36c44498e1481ff03fc08581ed013e092a0fbc20d03ed092e75c80f70453085c127417595720b52085c6250b420ffc28392c90f8a1d143e186d306e2042c0ba8ebd1df2079c3c294210a4217042608a3482eb18942d083ff0a0e4b243e4880f281a1f143a287c30da6053c6c48c4702e9053e1d7814f1b2206460f38228829f0ebc02592bd24d210fc087806d052e3b3a085c0c9021642b477c410b875e042c8568eba821700f48568d9123163b3a07fcf0f01fe367404f8ef481ff48f43e287450f821eac3e186d30a0e060c171408f8026000404780ff17963ac40858e2c81ff0004009808f01fe3ac4716824b1d2503fe0008013011e15040a7819103da08b4144820f0c6603fa144ce710497475c91e422d809e141c74a83af2082405472281331d5a224c72c41918a0e15040c180c30322083c31981e72746414413b80410692190c12541919aee052c738414f8a82060c7128e1b057235bc0f6822d041e51da07fcd2703b205f42b59276811f206c07f837122a6053c0c8907b011e3c320c8c3ff06e20ebc91e87c121861eac0c8804f110240544d892451f9e04cc7c285f3235e27320c8d23d0f8229cc78f40ff81fe454c0a7816903220c820fbc32704a5064691e87c1218606448ea82fa8323141c77990411f4e35a47aa41698a0e366c6fd90410266370c4498dae829f0b6c79240ff899a060c1d9804b0a0e052c8a9802b863e3c32009c00106e2053c009850701fe00ac19680cd259206443e0402b80560ffc1b883b3063a18942d089f31b663902015c5b90a0e0ffc1b882af00563a4425492c5259103fe07f8001029e004c14440ff8002053c00980ff03ee033473b8e710952344491e40ff8002053c009850703060dc44ae87c101fe46a40a58e9081ff3ac415c8e948027004c40d85b90a0e0dc40b482e7019a4b2401580ff0f810b9e1ff837105ce12a419880871bfa28d49ab43318b72045c81142e7a0fa) (q (ReplayFast.packedGroup 6 0x3a02008c0530012389c7398d7d00223a341da802d1ebe141c0ad9292827b0ed41b7802d009213e46978d4d0f861f1409e813f0da61d1495e838524aa11040e481c7030a3472008ce5102f216b48578213002108a636580b080a746c40294223878624220f8d1b30755014e02981f10012470c81341f180123a62029c05303d7470c161418b801239ca029c0091ce6062c109862d079a07cca3281790012394471e80d327a248ec029895f046e51a20c5c0091d01062615482d4821710042028f14819f1f0c3ee818a81070a0c16a404f84324d9a010c67f0b390026004822904560b4c000802104ae41947604021801208a40e6800104ae41947b5800907f208a410a8ac5011218bc86e8677045616b429982b30a42470c00081f0801308a40008009004205647144021800208a400480210ea638fa010c0010b5a0024114820f03ce18bc95994130a8223a45898c0b013a434474780211afe030c1d893a320a203c49d0834d06cd012e1e680828043212c9e891a6801308a4115862f0002095c1098c2d004238a411e841d0dd246ec2b2810b000208a4317825704262f0c74780211c52021c6bf83b10096107411e91bb0db61ba42a88e650062309c61583711d46101c25484fd256a05cc3d687b10da605a400487910fca0e141c185a909ae14ac220845b0495008600080211d461064027809d045216b4317825704262f0c7478e65006207ac25a80cf1afe030c1d88cc7044603c43a087a1195e2734754806b070a0b642848189153d033e00080211d4608a412b8c2d0456033c71f41eb8002394a067c62f03e60f3412493d1023e014c0f5823704b20a74a014021809e102c000822904ae084c5e18e8f1cca00c46138c2b06e212a48b3813909fa00843a5874f08b6116436987910fca136c35581730b52002406787b9088614ac1c3410b8dea042c95381a2802318bc2d6873f0a7e0fd43da83c7071e003c008915f058e12e492c90b884af0004003422b8656095a114c001045208ac83280068497033c3dc4241805609fc867423f87c617bc30d422d9926324432c405b80b6002c00b841d01aa1bd437781a30cb2114415080ec8457000473a422980023d42111c0011c7d07c67be82dd1b5500a604680d30051077e67a8618838302348df8264837710d421c849a836f00bc8ff8384808b0234069832b008a082c15181b727fe14ec91041b9835a37fa047c1e50a8e0f2c04741b7995e114c9ba408383da18b452385b30a82470401b82190cae0934474913322ea0a9436680830cb21214248843c835f08f420c8631047e079ca24836306c207540d141a9895e0b920cac6ef01e1062e27c943082d7189c7184169895a0b920a7c5390715052e6c280871c5d03ce51680f2826f05ac86441359dc6021c6e8410b8836077c0f881a281ff1b0c3ee84ca81fb4b1496b40afa1721ed2000c395000102a605f862a80ff492c7794051856e3642015c4190329004e47e8de480030004009802b01fe01fc0f6854707960144047c63104c101460bc81ed0a8e0f2c8e080af018e151c61b8e330a8e0f2c96981ed006e05e411f805104c6137c2458123092206dc78280a9048101fe07f8001002600ac03f408584324d6203fc3ff02f2021491e8efd260a0eb4738808f0a8201fc749408f8c4230740f680370b2e16742b28e970d4218a4749820f1dfe302c47494051e0a0a144cd408581fa07b42d983ff02f21f0c3e08785218651c44d891ef044e04cc0428631011e0eb41d794651c9e3a441668e931d2e168c31486c9035a17041028e7f0a42067c8998275054a06e4a0c408f810a18c407e87c1218647bc09989b107fe0134a3887ab0a0e05e493a92450d16154411386170d1e07b42d9803700ca0f342cb859b0a8a1a84047910301063c1424b86f5069a2c1c5b58c2f15e1023e347801712be1bd41a994191ca9021607e87c1218647bc0999471013a07b401b8179018e042c1d683af010a30747278e91011e12d420c8dee821703f404e80c70f82430c1ff804d28e21eac0f6850724ea0f340428ab71532125c2458abd17ee2ad207ec0fd247a38940438e7081fb0dc40bc87c3021616e41fd80fd010e2fcc2d192471c36387471581350a8a03541354135810e07b4a108e2281fb03f4710410b83da04d42a0810b010e083c47494051c35042e09a8541021504d67168bf11d25042e0f6810b018e4bcc70d410b83da18b4115810b043209348ba8129a85e38ca085c22b1c7103fe0008013005603fc04e80c307fe042c094813503160ffc3e090c31362089c6bb863103ce09dc2d18205035a361a09ac001002600ac07f810b0a8e25743e087ab20b2154409a863103ce4eaa09ac0ff0002004c015814f021504a60948d83178608646bc41298a8e013c1d9895d1ebe40543e0813304460ecc2d6862d1786281c0e0821907c61064420812d1ca9042e0278507021635ec8838d73208240546b8813311263602085c04f0a0e0ffc1d9895d1ebe40543e187c1026604d409b86d321861eac4d8923320b206bc34582c91c9e3a444498e3a81ff0004009802b07fe03fc4ae923d1dfa4c146bd83ad12d604a46c140ff8002004c01580ff0296151c0858001002600ac07f814b0f821eac3e183ff06e205a411e81a90aa241642d18a35248e129c6c08d73028e269c00b812a8353) (ReplayFast.packedGroup 6 0x517c72241cd880249fc3e090c31a5638bc8328ec6838f36140dfd0651b6106f674a904d20ca3dc202fc41700ba1b7c20084ff0f82017c74387bb044e154445884dd0755017e20b805d0c4e13fc20686df0f921f04743880f0f7615443b983ab07a6017a0d3c001203505665d7884316d901ee5bc81c700f61c943898bb880f7071c5bc8b770e162dd2029c3c1049209da01bc467074500465c08b6b0e222e12004c03703b600240088159258639ca027c04f050a2b643858adc809f2b545688709159d00de03d80370022014c1b4862d0b5a106457d8541009e0daa0cfd3932801066e1f6823e83271c7412b4155876a1a72042c2c50109042e1ff810a825302340aa41038782073a06cc3c10205021616791fa80f700dc02980110c5a150403d83690b5a086436690f9135606fa03dc053006e0044316824d06d1014e01b80110a82083c77f8c0b16260c8c0de85bc8097042c843840f1e2500de008800903b60acc03d804b258600dc1228e38806f00240ed82b300f600442a081ed041e23a40ec862d20be00dc58980531e0901ee0e680f70c5a004410c85b30a8200240ed82b321f2066c2d6925722ea4b0c03d846501aa064c04281a701b238cc0a18806810b18b42a0821922ea035412692c3025101ee316801125860734062807b1bca143415282ae80f718b4008824d0a82086487c80850afa01ea042c62d0b5a07a203dc62d0022150410c9175049a4b0c0cf9133010a01ea0e6c0112586083c31681e703990ae6185834f0c2d0ace0bc8d468497092c55f41df8a1a0a9455b41db83b6418431684150b5a158c0f441db8c5a16b400885411dfe10542b18f6703be076c8aa41bf95f606fa157caad15a21c8c56742a58a120a9214dcfbb02723b42137cbab04de2eb20cdc5ad24ae176c36786128327090437a84f4809f0bd402740838536064c0cd808285532b3413b42a58a0e1cca150c90528aa31b43928ae0853b2ebc5d6870716d90a265568acf0e222b52142c7210e1e2b8213bd16923da0b520c2c18515a509be3808bae8487090c13787230e222b82137cad90e1a2b72131caeb04c62ec43918b7084c71c7438d871516dd095e381871b16e5092e55e8701158103ae22880ea84931a4c9c54243955e2ac43848ab2835301740d48c30837f06fc121861a84830d641aa861a839b09f413a823d0185071e5bc90ff17561c345b641bd8c5e08ec48a91ba837711a427a40538c5e08ec8dd834d04e900460298009037600440de90651ee506f602980068377004420a85630c5a16b400a9257037602241fc8997038e092c02e81bc838f02241fc8997096a095a0ddc22b00b506a623a83aa80a7004400481bb00a641947a0801100a608740bc83f90112265c12081c680a706ec0088053001206a46e68fd904c63b7c02481cd04920ed47f7426382f20b4c7ec42498492098680a8ffc837705e40088261043a06ec120c3f90b5a022420c8265096218b492b824083770044130906500a600240dd82771b5106ee13b801104c208740048bc3050a098c10e83f915ae1b3486785330a7a18b40bc85ad083a09bc92b8ccd26e612ec286856f0ae206ea142d065050a0ed47b44285843a41940bc83f905a643742908f75065e09c4783427784ae0042130c1a904c209da067c43f019d09de00480531bd10986008826101ee09261fc85ad01121064132802b0c5e085412440cf819e34ba131ceed205233dc679813d20350986008800903520984131427180924052131cefb02c6346468b813d22424112130c01102f20b4c07b41bd81120fe44cb84150b5a26f431681bc84af02241fc8997038f10542d6862d0ac633320d4c62d04ae071c0d4801101120fe44cb84150b5a26f40dec563049606f40ef4257802202241fc8997038e0174125c4150ac62bbc1d586bb09cd09262ee91372731072606490f4838f18b400884150b5a02241fc8997096a33a20d4c011011210542d6862f07f208544cb939904da44e20d1c35923a5004600480111d323d9c31684150b5a158c00a89bd03460044614862d082a16b42b1801524ae016a0d1c24300c24742008c053002235d400880091cc6068c70f81a9038e343473041c780920ed480a41a98012398c8308e6683171b6c0c541a38022002446c418b880211742114185959e1c54568413f89d60eaa02fc45709ad004602f8f670021017e008841502f216b402f818b034618b46868563030a005409f856317e6184429091d10782455463085928347068c0d2d0611ced068e68681a30c5a06120d1cc0d181204f20c5c053002210546b78405137a158c1138aef0db641848e883c11b02011c53784f90952499c22b8ca080bf017c008413fa0c238aa02fc4150b5a18bc92b81791382158c8e883c1027d016e8e8805f00b50616712818520c23a420c2c049080a10542d684f9095227042b1822715de028c36d874f21861f943e084d71a5e056e22b83ad14dd04fe11d925300b745a485386a117f900460088053001235f40c58009184a10740bc85ad0c5e08f4374861b027e3a6c37a86ef1c7a15942af81a301aa0694090865900b611449c689a6827f16b420e862f047a186c36d802d1846307c20084f9095204fc746836f076a49fc9ad87c30f8214ac29386d30f764af426d84d70882087c3e881a90fcd04fe2d690af0426))))) (q (q (q (ReplayFast.packedGroup 6 0x2c566809b063a024a126c083080a4184000832283bb0ca478584010b46081c196419d80020024830906e810708ac055800103ba020c0ce90610626411410680011a6a106497883dd03ce18c42d980db04823da4126817b27810ca600090611e0d067600090611f6d020e0008ff71f7e41c410681e7209a00f46a18089221212d400b801900c223a4403812f033a0d4404141dd831607740008f0720e241b40248009202641bc3149072862700047f741dd8316077418980091e1a056e0ad907a86273fdc8a9908083bb062c18981dd0652056c77c432d835a3c42194c16303bb0ca40ee815b8092056a0eec2111dba317c0ee432984223fcc69e81dda5e2077418ec3dd02050c4e2dc907d1e1e01248098b7b2109062e0c580010626473c838894b028e3eda189c0bb00020c74836831308020c8e10385a3035a41ca18ec0bb0a0e4be418e946b21010c7683e84a9242e089c96a93a50eea1f946834313a0e2002497d418b817600049028ff725f23fba055cd7b0156062c18941c3a21211a425a8017026313d48e581308317000474691cf1d22070c0c5831d1d25062e0008e8d0c4a017c74b40ab9d2a0024749818b1c4a10142d183231d2213e425480ab1a7e1f02191c0011d1a418474a40ab801202ac749418b80023a3409f818b1d2104fe11e88b100ba10743188563027e185a0c5c0011d1a141c11e88b1026612a4318856325ba185c1d6818a8643009c842431f83ce036218ec633004e3a5a18cc4a913890c4e7128049045e499c86187c103850c160f3863101b1008e1518023139a2ae4950937d05a9096612c89cc85fb15e42c2886d07ae41aa17dc3d725d10bd61ff925a8567100415942eb8002398a173c405080238aa172c4051c4d0b8e000906e85bb27ec36c8bac85b7000477642d987fe0ebc8278d2c85a746c413242cd95b60b2636c8caf0da10ac6158867928710b1e00091db1d4103ae15380ea858b000474f42b3880a521a157c00107ee460c7a7422388ae088a10dd4050435088e02b822284e3045c1da82711c410a6e0f78de28533000473942199506015c1df8218850b1a441d442658002389a12ccab926364ed2068c9cd157203440ab415ba67a056c80a425787b62ae207ec4a906de100407e424da2ee4ed2124c5a3229108fe0008e8c843f000484a421d87ae30dca2f857310d9086610c904708f241ac1eb83a484334d041eb8039077e0e9c1c841fb8652001a0edc619048229aa0aac3c10ac605545fe41d9878a34a20aac593038a14840aa41cd8a520e4a0e3c0331f6106368d8903a819f0ef49f8404f819e009c02791211ce902be2d785b1015d033e27d804f03b2013c013853f001207340ed80cf0dbe44941fa90af038e16c45e5818d18e2082418890b2831b14fc5d381f9123a2d6c0c68e6483f30cac29f8811078e07a6348868d0b25033e19580091ac6033c86441db8bb607661098006819f08540ed404f8a1a07a40ec84ff004e14fc89286c3009e2b3c065915718e20eb406741d9804e1cfc0f4817903b21cfc2cf84ff14864eba0f4c04f004e00243138001205a348473d404f804e013c29f9121186e38e20ecc53f0f6a0f1c24490bf0d22164a0e6d037088a1cfa0c9c19320962dc2027c04f004e084c27f850d148642bc2cf93ae809f009c00480010c4e084c0bc90af21920f1c1f28acd1aad009e0b3804f004e03dc8328f5282cf013c0138e7682b300bc1da9346809f009c00482a50a1a013c10a815917ce3df20acc21517ce3db47c38163042a189c59a8be723860fe497892c1017610dc3e28dad1e8a3b0c1da8d3a809f009c751802702c6002401382a50a1a3ab4313821302b2390436d86270a1a0a9459a8a430806000421b8acf1d361f040278259169617d40fc878d16c2130418c8bac809f2db403d816715ce047c24284992512030a013c04f000e013c01381cd20ca3d420e6c04f004e39d20acc159175e0d6c222931704c6433413a4027809e0734013906503b2091428186df0b4e10341b784a907aa1f9426d81391d8107660048f80804f0734281804f001207640ed81e9004e12a4206836f0b4e0f543f284d708ae0f0494441e98a0610341b785a71c5212a409c85d483b7002475341d98dbe3a9a0e6c04f1d1e41947b541c788762ce20ded3931aad058681b86f70d760992027c4ff001214340ec81bd038e013c07b816103d239ea027c4ff02c2013a0e3c4ff038e39c481183f90dbe2ebc21d821d01ed071e27f81611d2a02ec56741bd89fe06f40e381618dbe2ebc0ac86fd0dfe210c37b8445066a0d645b086a304c62bdc0b0830500022b9c3cc848509221f4c5d0821f1721071e14c84ff03f6470c0ed81cd038d07ee20084ff084e1f048618a431c5e3a249d7813924c2084c0fd8b34837b13fc0de86df175e1bf437f86f706b21aec57b812d0535076628680090c4e076410c82990c4e013e04e8179047e013c15b814a809f13fc30885211d120fe405d821507be10ec027827928ae0a2211fc09d047e09140a5423f8426184429085db0d9e1b3411f824581764b0211fc00118823a7c44283c10ac21dda10cc1d90c4e3a54a4f902283b3189c0de81d9053107a68328f5683b3189c27f81d903b7076c6f891c31d11076e20084ff24fe1f048618d2b1e05076600081cd038e470c74f81f3039f) (ReplayFast.packedGroup 6 0x41888de881d3430c07441298c52382205bc0011af90116012801d016e2f4400e8025008a07bc05b4045804a01146b940ff824e360a022c01d004a02dc09d9353016e08ac6c2804501fe049c6d740ff8806385c20b939301160eec944846701fd011602e9393008a04a48d9878e827704ec6f840b7845602dc0fc8073062237c20fcc22b016e01cc6c240b7816e251c05b8ded1b4903a609c80e9049906e6a468280814f1684117820702e6289400280a6816f35e46b780b71b0618940dc8d8108064c143e090c3045e028c02392ae838305cc0ce41b9880604de96b87c1218608bc50d91a881d3143c9304025803a009409b8bd1003a009409b80e9027607e40938e3304560eec9448467082e4e4c04584030a0e390c07fc3f5042606e40e0838b0c4210fc85f8427227e17843e184a701fd07e609391851866395a0e0c3f50372417209dc127027638e20dcc3f50a92070209dd18507cd04de09b831101d204dc09d81b907762034290850721fa42ac10382e8837300fc1fb91b5104e3b1209dc13701d208ac4a383bd101a14841fb813b009200fc04481b9082611a45669199216e026c25986b9040a1e7427741b98c4a404c0b141778b72100c2f2841308d2070c25a8c99026616dc35c80a109de430c27b8c188277251c69083e6826f03a4115813b1c46100c16f8049080617940bb931f009204da0bbc1f9182638e209bcbcb182a04dc72f413b827606e412781771c3d0b7e31282de85c3396c0e18eae827703a409d80b71c5904ee02484030bca02dc09d81f9a60a404c72b87c11d56061e861916f038504ee05b931e81d307e4074812704120fdc10282110a0e04ec87e40e9819a03a405b81871d3907e60fc80010372389c1888efa85bf193498241f980020b7c319912103f10b7e00083c71d3a2f7c7bb41f983f23a020e0d14b038102de31981f8804b00741158025016e0b7c5e88e4517a23a241dd928908ce4e4c61b898517a232bc72c42df816e007401280011d3e08240b2c21120ad02de00e802503de0074012822b016e000411e863103aa059472840e997a23a0205bc001047a18c40ea8165078e107471e8e810086113c069916b118603a405b811903b502de11e841d016e005c005838d07b604aa012c02500390b3627c8d2f13d64eb2012c02504560b3416f80011d3e3ac48c28e44815f02bc64c42df801200040398e9c859b009406182df05c200041668e9e8387104c0e142cd9c8a0ef472c8049186e150c75a8629059a404c2b68a391d590b8601280c305c2000471e8e510c6230dc2a18ea1059b16e4364862905990bce64d8ea085bf009411582de85c308ac039c41507762b34318856300e6005402d42df9c5e000471380ab1c39062e1dd9263101a0fdc0448a3900563272012c3f7045600940c5800105be3cdc8da8fc685bf00041fb80091f8a46d479a418b928e00040c582df212625dc7bc42df80120f9a0c5c03f07ee02ac5e382de82633c944bb8ec681073c640048f16804b009400085a307ee206c041840505e6081c0d6813123063cc2098d1b51e71020e4a38ece804b020c200840507fe251c1fb822b004a316477d816300e63262055d0610261020e4a385a310361fdc10381ad046500760558083003a062c15b80bb085e369a0c5cd93031637ec4bb8da6833b08bc2d384b5100e04bc0998303192a2b920c5c22f0b4e141c20192c90f861f046dd8771218609340518ae51bf2000c09993d32445007604180ab045600740ce818a85bb105c02e846d08d208a20cecfad017610bc797418b845602ac041801d1f5a00740c5819d20ca3ef20cec01d1e5d062e28392c90f82430c6928ed0803b062c00e819d293e0f9a0cec0bb085e4b047b7401d833a189c00e8232833b0b8477c801d8316067416e86210c4e3c4400084030b4e05cc692822f0e96430c3b887c104063bf418183ad20e60844841801d025e0f8c25c84b722ea2b3413f42e19a4a430c3e0831c85bb100c98287c1218634941708f0c833b062c0ce8d2521861f0421b8ff922a6420a0cecf0d22a63b720c5c625031602ec066819d05ba0c4c3e1831d88064c12189c7710a46411216ec19d240a3f8a0cec0bb0c4a100c108842f0132481404983d7001643bc1138f3f260a06743e1418b831606e477c418b83160b7402480e3840e038a16ec20700de3c420c5c18b0373012411786250806499c8618c8c831718942018edd260a1f0c3c281e71d7a508429093811e21020e055822b0316020c0dc8dfc85730f6c8cd41b99b260ae46e580091bf610142d1820703710ae61068001062637d2126c4a91a7d06763b893a4826310540ee83c11599020e055818b0002020c098908120e218cc190910902b7002c4134131800200240ce8f0d02b641ba041c22b0156062c00080831a863c3c7df9071078204c483e933d08ae45448268f71042200ec069809b22d60f5c1ed8ab904ed04c6202800120e2104c25a910908d2005c8428c9b0f82430c4dc8133026107763188563082a474402d801704760ae400a861707da4a7a041c22b0156062c04181dd049a141c20280010c620b7483684a91a5604e43a5874f0ee21f9426d90451ed21b6c108803b01360f5c1ee945927490b7631885070b720f0418e850d0c520b741088312863b29bc22b933d20fd0c4e20a91d10782)) (q (ReplayFast.packedGroup 6 0x60c0f3816b01b24cec80a8d4f1a9605720b5c183005e00041da806d20c24cec65c8cb502b904c60248001076a04c40ad81af04c1056e01783b5045606bc05581a4826300040369061035e3e42036c405005e0ed444981330e9226e4087874b23d20a5a022c041003a0ed4022813100da3c8469787c31d8e056c4bb8f2482b70ed43698ec721ca0884773406d85660ed40368d1f1dfa1f045398ec280db0acc1da836f00da3b0c4018ec480db0ed40ef815b005e0ed4312935124621f1421f874500da3b3c1da93510f8a1d143e186d30f8205ac25f883c83bf0ed477e87c102b60ed41b791e30b424cdc771415b9aa63c7a098c15b02620ed476382131dce08843e181de84431b4c0c88f0284270ed478181ef84221d8a0efd3d71e51056e0ef81ef0002056ca1341ef9a3e077e20181ef03be08340f382130c4a3b12109c00102b21484474942683bf0ed40ef41ef805e100c00083b503de08340f382131e2e442477e914311d1084e0f3820d007600bc2018001076a18949a8923102b21f1421f85210e8a22849cf93a10c86084c25a88932336050c0a491008427442476941ef8076100c00083b51dfa1f0c3e286d30e8a07bc78b89d5221107be00083b523c63b7c7659109008e05aa0efceb723c63b12022c041003a01140ef8049076a4cec80a8fd10f861f143ca8f8682d700ec3cd4045803a077c00083b502d63d7c7bc80451e6d05ae00e804102d6077c68f83b51ebe3e246b48fd283bf00741da864d2675069664f8ca302ba4cea0b5c1af03be0834038802f00020ed40f3816b070a0694290943d1ef106960f3820d005e0ed41c18385087e148447481ef1126069414b41efa2123f1a0efc071076a3d7c7a48d691f3106be1da90e502d71e9461e4071880a00bc1da836f0b4218949a893c32462056439b87c30f9212f43c2880f283a5034038413f83ae190a079c0490dd5010600e8041045603cc09f8f67000200241da8e9b080212a469787c30dce3a7209fc001001204fc74e813f000200bc1da8ea10a0e18a43c485291cc606bc74040f380820074079801d008200240b59061018905ae000802f076a41847138c23183e4cec3e186d321ca0572079c001005e0ed411580f31c4e308c60f8e9b027b34bc09e815c81e7158c20a863101560f0401b8acd00b60054467869f02aa3872020c04101e600740b581df06fa18cc0f7820f82ce3ad20f7c001239e3a7a0efc403005e0ed41b78efd0f861b4c1c185a7036b12fc3c8416b80020ed474e8eb108063bf43e0805d221229cc755404182d62fbc00080f3003a00bc1da83ef1c5e3a7c7588049036a39ac10780c310e2141c77e8f5f202a0e0c1c292931c8a1f1472c81331d5a10fc290810f00821d1404680d3096a11bc9b2841308d24e7c9ff8f01120213d20dac0011d3e30fc09e8ead1d6a14146a68133038639620b5c01d02d6000471381b50c4e3a820b5c0f3003a0ed406181df1c5a0f04319816b1575077e00e80c3076a522400e80f301860ed40ef84cd078218cc55d86271ebe04cc17041df876a3d7c0228e56839318cc0b38e30834b04cc087874881e7007407981a50002069e0938e9e834b0fbc01783b506de000474f8c1f1846389c3129351268e48c43e193c300e21e1488c40f3803a03cc09385a300ba0ed41b791091d5a4eb469740f3803a0fbc07981a51c5e28b461f8c3b030600bc1da815d0849069600e83ef005e03cc1da862526a24d1c3e285210e8a0f040d2939f2212030c0ef41a5840a082c037823281e700741da80f300023a7c8f18e6281e70074079802f076a049c735852926b64f3a079c01d07de0ed40d28c3b187e38bc0798e6a834b00bc1da836f23c6168431293511c3e3004602934724621f0c03887851a01062e09c8afc81ff35bc07f8d8482c30004783414f8c66009a067c6291d4103160008e9c817b100c9f9403fa5120eb4a2580bc804b1a4c142401d803a00946ec803f018a033c0a78bd3045600040c58dda829f00246f087ff1b1e10146ef84f9084e1f0c3c281c9040a00046ed8de10ffe0eec406852121a5033e2f280010536376a01fc01d004a37640628de30002376c1fb8507007e378431292c90f861e1407b92f11b8e299c1c9403f807e00045e38dda818b00740128d76815f02bc0d34025804a00740d3801d004a02be1578298804b00947b380ae804b02bc012801d239e408c80f80b79bca017e21b862700bd02be012801d1dd6012405b800920c24084057901e816f009400e8eeb080a408c05b80c90a0e0314067813313723d7c86183ad0f824aa4964800b05ae406407b40cf83863e7a062ceeb0092407c0d99012816f009400e8e70804b007401281ef082e4e4c045822b077a30c494493530a0e02dc06283f7007e203493191990ade15b4239826d1bca058406740b7877a4a242338c310ac2105c9c9808b1a424d1405b80cb089a44fc9b982dc827739ec02f8e76819f23f413740c58196033a05bc3f50b6242fc0a74025803a02dc01283f7019243d418882ab044102de6908025804a00247108e7900920694057c7ff202500960128e4a808b04cc0e140259c4239ec28380c5004a39e432692c8804b303c11583f5004a02bc73b4025848e388473d8d25045e169c3a58855248d007600e8025008a04ec5e880b683f306b4704413b816e) (q (ReplayFast.packedGroup 6 0x17c00a8009037d017e02d804500a2017c1229065002a0dbc6d680cb1b11017e02d8051239e41941fc80151b12367c63d92f1001e07046d0405b81e6011400a801d0456017c6c08e170952016c6b9405f86de00246c28d812942020c6c080091b0a017c6c340f380a2011400a801d06fa03cc09b83fb20c20eb451c92a9008e35cc64c851b1b0636140bb80fe826f002407983ad25564aa40238d731b0a35bc1f781c31b0e04cc808843682634aa4030800b002e104c566815f060e45ac13b40f38262418407f933b01e635c43e18d750da60642098cd731ae212d4004920901a627340998d851ade2204001819c82131d8c6e640fd8c62272207ad2b90f4d03ce6c291e31b0502f6285942480ff36748f18d8c80a30054022807f0002014411580bc81b300246d740bd815637a2028c0bd008a005400e82b701b203cc1598df106de01f498287c100a203a40b1407d8c4a01f2079c0151be2036400a804500fe02f46d28507112604cc0288af507cd036600a8045017a08545f38da48197169c923911e817b00546bc407d80fa366a041cd6f003604da03fc0151b7101f6312801b1c2501b66d890611b51016e6c1836f0002344c6be80ab1b09011600a801d00b6045c6f080451bbe1ffc07e801c808b00546c784050002376c02283ad255241840238de30c4a4c146db81870f81011600a8d8f080a01146db84b501923bf46d187c30076224c8cd87710266024c1818881040a44ba02dc015003a0dbc0048de300b6377c2d381b3275d016e00a804500b625dc6d1405b802a00048e78dda808b35dc00ac05b002a007406c887d022e0df40368507008a49fc3e090c300fa01c47a98d2b1d7101f608b80cb1d9901c601d808921f6024c1ed80f880db045c03680f51d723d5403890611ead01b608b800100fa01fc0368eed20c23bd203fc0011f5241847d0407d822e000401783b506fa08ac2f2840300fa01b44498c551dda01fc041814923c6091c8bb825f1db101f62f280bd00f9036602d8015003a03642838009008249fc3e082871ea629cc7ab40d98012016c00a801d01b23d5c08480c921ee3ae40798f3a8213473c07ac0011e9d036602d8015050d032e01783b51f4a329c655813c817b3e9c0388fa88107045c1be807d1dea01fca0a829680fb045c766405b802a00741da805b1cee09c469780090f8229cc73d405b802a0004065801d1ce6016c08b8e791c4201c48308e7a80b7005400e83b5001239ec2018efd0f82430c02d8d251c41016e00480011ce6104c9218d0e808b101420080fa8083100c200903a806f1a4431f864b0d1a153c2ca40158082005400e802f076a0dbc0008037008a00244a593010efe35446aa8133008e016c847840109f212a469787c30f821f1436981690f221eec3a283830b521364934844308821ee407a87d708c1016e4a58001260200240a38fc4808b00dc0008041002a02ec00e83b50456011402d879f1dfa1f0403e86e5007603645398f7480fb000403e909280b7527c02d406b98ae01ac41b405b808a0ed405e805b01063e2202dc045240a016a041cefd003e3e1202dc0bb082e01749c980890076016c084937a80fb00046a9908e80d7054c15f8052808b02ec8e78735000202ec21787eb1e6100de0208015003a08ac01b807d2602141c022877f00b2011c0058017129602ec059841d047a16e4000863103a60754108806b028a24fc853827b05da4a1496682f90a1a039c0c28f7a80d718c4000802f076a0dbc0a9851d048209ec2cf81c500d606dc3a18529248e3ff2022c77f00b2002c00b894b260202ec0a68147016608f431881d505aa429c13d82ed03ea000494280e71e6100de02080150176007401b8211085e48141da80930132002c1eb90ef044e04c400083b523c61894a268551110a3d0201bc041002a481400e8041002a00dc00080bb076a08ac02281bd1f66020c02e8417242e4dec11381310213105c02e803b01a6102401491b30351020e00090911ffe14a4308405b80ba105c41b8229021207c41414045a3c60ba201bc041002a02ec00e822b008a084421787eb00b600dc8e780d8806f0004041803680b70ed402d80d9242e089c098c76f1e9103660008f7880b7478c79540458176016c902804481074e4c65d405b883600041da9209028e472425a8837016a210489684e909ea11ec23e824b1ef501161da80450002473c82b4045a3c63e3201bc02f076a100c312935102b21f14290874527064e7c4be4015808a0074115803701b200042f28083001200548308f1e802b002400085e50106158c318841518de0ed41b78d2f0f86491c02d859f0029036601b8045003a03641da836f026227447614131a0c2000475f40d9806e0114020801d045600041da836f01b204c478a810b100504c606c863102620c7c1da8ee30782168c28682cc826300bc1da852926b607bc0b140d980020ed483080d91dbe04c43d287c51e3504c60c88efa81b300041da81ef1df500de02280090082007411580d9026200dc0008f76826301240008009076a04c401b9015211d04c6000800900da00dc7e240d9803a011402080d90262060c0aa822b06090556000802f076a4cec6458c8f02b904c6000815b035e3d0201bc563082a18c41e08155159a00dc34f93c900b50366017804900020ed411586310262) (ReplayFast.packedGroup 6 0x4e00a80051d2239c400285010006021c7128013027246c457a8e94802b005c02f806d002a000c8ed800119f205e47d084b501ee085c0118f4e802b000c8ed811700023f6429487ff05ea0054982406d8006005c8ed829880bf000c8ed80ae802f000c00b80bf03ee017c0018017017e00cc1f8884f00da01bc1d783271eb901be00180bf109e021c87287a50f8a4cec1938eba80db00047a0405f8006005c022c0bf00660fc41938044802f0004001808703e6476c02f8e2700da1f048618e511c7a005c9e8406d8006021c8ed805f00020bca02fc3ff05c9016e8ed902c80a3476c1624045800a00048224013847e001600280450002004c00183c917be3d3a022c001002639ca01fc001205200962d1824c800b000c8d880048027000c00291b1000a0024001803f004a031400280032362000c002803f004a021c04780011c4e398c001828d000a01cc01f80250002168c2028207002501060008e50807f000c328828d000a01cc0008e80802706b47504005800200140098003010e3fa47394025817e117a009c003224a004c0028001205a000400980052056009428383f7000623342909114804b004c00282988027004c002800300023a7c05f816521e9004e0028013000601040128625007d01060008e9d04ca141c96487c1000203a474d403f817e43d410883e68027004c3128627000a087a009c0050026009600180bf21ea08440008efb0806141c21387c12186000c05f840325d63a2a009c005002500761b19466802700040098e2700060f2c2a387cd07b60f5c8c981f30806141c21387c121861f2440780011d3a16841178ae50bf617f409985510db6007427a40138806141c21387c30ee200047138e63045e4e9474e4005800644940028013207e00fc00280130006009441980b71d55009600281b3007e004c2838005000601bc063808900a2143401283e30dda3d5407c8151204a2bda012c3bf24c6203402b886d074a15cc0224005800601b40098005224a3ac2002c03f000601b40098179224a000c04383bf00ae00947558e2d01d21f0496b801b000a07cc973887508ae395c02d8aff07ae390c9a0831707cd004e009803f056601043ff8507084e1f0c3ee878500de031c6f28003077e498c21f805f142e40ea037c2190005017e00183bf101a14849c08de48083004c01f805f000628f4020406d877e02fc406904724c5017e0bc8003077e015c012821903e602fc43a805b1d12150c29a8e451cb20c5c9b980d08083004c01f82b30c4a4c143e187710f0a16e40018057077e08640f980bf10ea010402d852127024c6202dc057077e20c2020c003043202fc0378e31140639b2009c5b90006021c419803f00260104283842702763792028c003077e498c406805705fa15b443a8479287d011623c8874807f476c001401d88ee1662001c003003900663148c9b002b1f0c3c283928007011400a806d00be0ebc01f836f0006006470185a302524eba00cc01900da017c1d68179002a20ec537804708ae4b9c0558dc08007014402d8045042201b402f83af075a00fc00c8405002a000c1b78e071c2a04e425485a3146a4ec43a584570142011c6d883a500761cea036c01500be01b4022863100a2016c1d783ad02f201f40f3946520c236a40f38631083208449788d0b24a20f6c1ee817b0fb204848bb8119091608dc0ed882080fb005402f806d075e00fc00c840520c237342d1820703f101b6028805f075e0eb40bc80150006381c6e281311b61017e01f8019080a005402f8e1708461f0c36990e50f8201441b7809d0b4628d412684a7272236b412c8dd080bf000402f805100b60114108803f00320054001906126761f0c03686d30322042202fc051008a00fc00c801500064cec3e18db10da643940c88dd4807f017c00a8051007e01140008e05000638645f68beb03ba370a01fc01500be000470280031c322fb45f5805b1b86036425a889301a62ae401d814308d245ac0c44019802a0114028822b00b600640fe80011b2a02ac6c5401980b6014402280150006367405d842f1b61000e01f807d003218942d0840306de141c9828d130f861f042538771218608bc57292670266000c9e9812c802f005c023916f100d00fe028807d003218942d0803f000208ac00a836f1b2a4ebc6cc807f075a04c46c4407f880600643128015007e4c143e186d300a201142f2807f0322362203ec01501060eb401f807d003218942d0800108060dbc9d78507260a36f46e08d130f921f049548413147211a4253880f2186011c2a880a1233a17e2041c0190c4a4b1c3e186d323c6014402280151b3e06446da407d802a362a00cc03f00be00546cd8bed00023814028805b008a084411585e50106169c04c83ad00fa070c9548149002e002c00c9169033a4c240b98dd280fb017c00a836f1c2601f49d740998b4e0054201805f06de3bf43e187c11b5e491c86180d31c26359c572408380be00546e1403f8002014402d80450422005405d842f010600fc3f58a8f0126026400583d721de089c06583ad1c2e4b243e487c1101e34c42a88c3114e6380a065c015295500fe02d8045017601442178083000200546de82dd007d020e00a805f1b5d016e000801500b635f202fc05100be000400a808320ca36a2041c015000235f402fc05100b6)))) (q (q (ReplayFast.packedGroup 6 0x794318940704a6495c03741f5a36204d20f8c645287107be10385c683b70f740ed406f841601ba0f6c133139a06220cac5b50329075e02481c880c7075c03141df864e001a0edc1d503b5029e20880a6809f13340274085857a02120eec4b7256104561128114839310440e441d98822169c1178173039f325405241cd8272033a0e4c22f21be43b20e3ca0300e5000600081fa8387000411641c180020cda0dfc0011ac106f6000909c836f00045f241b3800232fa003c001000d06be0008c26835b000475341a9800230aa0d2c0011d4906760008c90831b00046ae418b800235fa0c4c0011ca5061e0008ea8830b00046b14183800235620c0c00118cd05e60008e0c82ef0004844416f8002425a0b6c001213d05ae0008f7e82d300048194167800240720b2c0012069058e0008cfc82c30004751415d8002426a0adc0011c1505660008df682ab000483b4153800241d20a5c0011e11051e0008f6a827b000469c413b80023df209bc0011f0104d60008daa8253000471f412380023e0a08dc001192504360008f508217000483c41098002426207fc0011c1d03ee00090a081f3000481840f780023ee2079c0011e6503a60008ed481c700047e540d980023f32068c0011f25033e0008fc8819700046df40c780023f0a062c0011f4502f6000908a8173000484340b780023dca057c0011c0102860008ffa8133000474c408f8002409a041c0011a910206000908c80ff0004708407d8002377203cc0011fe101de000900080e700047ed406d8002401202fc0011b9d016e0008f4280af000473240518002400a022c00119b501060008e8e807f000473a4025800230b2011c0011d81007e0008ee08037000478940178002365a009c0011c5100160008f1c80073bbc000c0030002021c0028013001239ec6f98f568003001400080130012000c71791c31de900160018017000a071c00991c300020a1c75c40178006004c00291c307f200040129280800b000c00b91db000a021c05b8e76800b000c8ed8004802f000c00d8016800b004c00080050392388200dc0870531005e1328001800a004c0008621002e009c00d8de4802f006c00b801e8037000c00991c3002e00043108009000a083c00180132386005c0048050802f000431380171bc9006623581430219005e001801323860004313801706de006400d8eae8033000c00991c30002189c16340178006004c8e180010c4e001474b4001802e006400080130012000c8168e7b00ae0f0c0198fa918f6086c7ab401f8002004c004805b0005006600180170032101428384270f82007c01982c10025007e0748e7680330004009800323b60b0c7394017802e000c00991c30012001416291db0c66083a00bc0030026470c2028005002e476c31981670a0e109c3e080e91d5d005e0018013238600042028041260a1f0486180e91d3612d45728133139a38f200ac0331126034c25a8ab9028648ec7414013800600545f88013002e3bcc20280012056476c81c8501027246c481f81b315e6109a00bc0130006000400b8033017e213c1f88f76802f004c00180c5290a390a00ac00500263a4c0098005000600cc81080bf07e20b8a009c0230006005c00a87ff0026001407d80192362071c7758ef5003e4b5a00cc023002a005c00280fb000600640f687ff002600fc08b88d720360eb49ae403f8b4600147758eed06de0ebc2a94025800602e416d4023880a006400a80170ffe000c00980010a0e109c3e08023004a00fc1e291df07ae4bc407b403f880a005400b87ff0a0e109c01f87c08047101428384270f82430c01184050006141c21387c9101e000481483c5045e058c69892f10aa20bea012c18d2051006600c8015002e1ffc0018013000a141c07d8025008a0dbc5f882d91dda12a48d88d131de901160028eeb000a05b40014025800a000c0c08bf11db1006600b87ff00324b5c01287c0804704e45724019802a005c3ff8019080a01e421387c30f0a07347ee4019800a407a00bc0030026027c0018013017e0c9400a8013002e006400180bf00660fc4043810b00461fdc77d836f1a5a0c643d04023800602fc01983f1010e00140b040198006021c05f803307e2042c00280651e1604d478a8d2d075e1e943e280bd1e45005e0018013013e00540018013017e00cc1f883a103e6005c00c8001079a479408d81230102011c02a90130c421fbc04983d707ba0844a4090568033000c05f803307e200044278f74802f000c05f803303e6189400b9013008e448a00bc017000602fc01983f103e600047fe91e3075a020402380e2802f011400140138006005c009900b0032076414c4019802a004c00b8e770ffe4b5c3e18e5d0f0a073200bc00300262fc403280170032008c036805e80df007413e406d8a020dbc2d093ad2591008e00181f30046062c03691b1039d01b60008c251d3e033c31881390a02000c1d081f320264b5c02387cb10961d74087811b024605bc11b835b2891008e0c5800100063a048d88e888033005c001801317e2019400c8e1f00be14a428080768033004c0018bf100da008c294801505ce01bc8d880191d6901be009800317e201b40118529002a000417380191d4101b60c5801680bf0b4c0a5402380060bac8d88e6a802f000c0f9801500023a6c02b93d11c81) (q (ReplayFast.packedGroup 6 0x15e012803702ee00641e38155005a038a01bc0251ab60f040718007026205aa016c16b0076224c0698036804b0094016805703d6006202bc07d015a059c208822f0092028c3a587710e9a027403280c9003243dc1fc805700c2280c0728d3a80c301944bb805a80af44240058097040a071a016c02d003a006402ac21517ce04da016c019238608540168be7026901362d3822f08221d2c40480a323aa029402380af0266104c23483ab0c020372016c02d003200d68328006805b08bc208804901461d2c36980250032051c017802d07060eb41d880b72552002c63d8006805b0094208814706de169c024822f014606d43a54025a2420066094801d035a00640038189096a4dd40af81ed00ae0c0c0ec4019800e11440168019034a035400e81ad031200940e584b5195e057c0f686590606076402b817d150d00b600c81a501aa00940e5827f031232bc0034019803200b404c8041089e00740d686fb0f66015a016c041089e00b406a8025039602748ed8469255e46d41dd80c300c228e41c8856f130a15b4250818722ee16fc3798242803306240e5801901320f040988006803300640c5802f01e20624255801d035a06bc0d484cd076200d4369838321ca10fc02b9375000d00d61d8802f009210443a1874b0f5a01a402689b125964904089823111a90066078803f006a062400c84a7004a072c5998055000e040e069916b02e903c61b7801d035a10441478751031212d4078818b03da26e2078c36f003a06b4147875123b6475404c40ef88262b34a0f40ed840a07fa06ec413037502e69af86a1233d02b600e816481530874528408d939a2ae45528157059e0aa203bc6230ee5005600a810a80eb06f4066817680df069409381ac8087021c07f80cd015d00e608480cd017100b6021803b008100ae2d1863a803b0274016801d01920054510806e803b00ac00a83c9007201d400a8bdf0366067400a8089221a007203ac189005701bc00e801507ee00b40b1832b005501be01f802d805a01bc00380150ca2027403a80f280df0624016c015013a00b4037802d002a007404e8025018604a400380d3089e010c25a808d0656057c4e68351081221940778143046e45dc18a831b036209ca016c01502220054328812880570f2401c808d04d20e3401591bc803b005400e91f7005901d61fb8947019243ea016c01d02c206240e58025002a113c02180d300ea062c99e845703ba001c657937510ca03bc02b810f054e00b481e8659075a14d41c840758222005200ec01d0252019400a809d00df0c44003401d83ea04d400e810d0ca2005200ec09906e200740b084a9001201bc0d2404b881e410c05540378266036a010c119024245dc11b89dc803b0274205804a802b002400e801502cd007600a801d0082008407b84191126050c00380d3189a04f403b4021803a05540a9802100f20bbc0ac8d2b0e961dc407b803b02e6081c003923504220c0c15c809a8043007404e800725e203dc1ed8258802b002401b802100ea031400e803b002a034c449813301b641840474015818a007403e809d1196047c1e6800702c6005203ac03f004300dc01080750152038c054801d20c2031c3188419000e0ec4017803b0422026c1ee8cc70f42439440b80d0815300748308893028604cc069803b015a106406d80830151036e02483b1161e47ba03ac0370042007417780cb015a01d400e88930286034c318841903a202a600380778c6200ec108916b013608dc0ed4075815a007425a80d3025e224c0a18ab90832139403a8649036e0c9c18640758c62007401d8007042245ac04d8237281100860108037003a0fec83080990762062401280ad01aa09a4135859f034a061c364807503de015a03ac45126ea1b647b04021806e02b40c4801d01a618c406a818b004a0fec01a811f079a07cc13584510d3e00840764037801202a403a8007003a019401b8077003a027406480db00e2073203bc03b00ca10bc1088631015a05bc0c1809b07ae0f7408180b901ba331c3d090e5032201da01bc01d00ca027409c803701b70324038815101b500de695874d0e8a1d2c3698751081e00ec024842f042218c4056809b07ae0f7492b810301e200dc07140f18076019406988b7056a168c055c36f13fd02a603a804902c206948b3840f0e960dbc936816080eb002403a80ab00fa03140b480f9003a080421f82a506de12a420780a8815703c40bc80cb02b604e420780ad06de49b43a591ef015602ba078c2ef0039036e28682a5152501d60c581610952103c0d2836f00df28d409c840f0e961f8c8f781970446026200ec009028e05ac094810d003a01bc83080b70762046c20c8631032a03cc03a80db08f6121c0ee800704221d8c02d803d0b66079c74285450385036e83080b7076218c407984b50832065408d802f24921d043d0925521ca0e141c181c500b6148421f803d041a44cc8b28e85000d01d600e806f20c202dc1d8840b0c6203cc0ce811b083200bca39800704221d8c02d85b303ce313c06d83dd024604cc07886c914ee139403a8b83021e0ac424e41e58d920202054cde50d920922037c13b003a00de1b784a9081e2f64695401d826a04340378129017e00cc115863103e60f3464b803721ce08ec13d801d000d01be1158129017e02a410683d707ba) (ReplayFast.packedGroup 6 0x1a7c02b888500720114364800b001a293436f93cd0031002e17f86d9020a0b2425c830900920492004c0010a1a021c020805700121244242802109324a240198039009e01ba004c001054a1434131807b0346474c22286b1134e0b2c15d80090da2002c09286790cf623b202bc0010456015c07d841d00bf012c0c380bb1296016e0a280fc80af00040668081242e02ec0c34033a4c600ca006c00125120a9428681bd031a06fc08480fb0d922d345b88ba3170602f41af8339072e116c0068ba9035615f458a402180021244043848503ba0bfc020822b083a012c092869f119e013430d86f10041015600081a7008900a6000802902dd01360008659119e157c4bd404b80020afc1658141090101260008141277d011e000893f0901008e00080bb0c5608341eb8279004501060008043019a0c3c0c24033800200cc05d822b04f6429c0a280410169011603a80008067000405d803300830f5c87d803c806f07a48cb40358c462b3a019c00100b20504058403181160002009c2050055000600080128047078c13e401f83124824094401b853e03840f0401783ca05da002c14d2729000e890800720ca0102000c0330006000400289770002001410a83f905a200dc864803c8003001c00b801f0066083401182d1006e0a8c0f3942124a2342c2a28121023205ec0be942d05aa11241b0865900021adc19940178046011c01a80330006005c168803b000e084404d83d707b61d8c1d683b100360114018404787ee460c011404582620232021d393010501061fc803d804601040168129008604ec8e7803d016d010e25484fd0b4e0dbc20683d50fca043406680bb1a0e02da020c02d026e04a40118009022e1dfc553800b012900f6066810c805b051c0b38041005a00d2006c00d0ef900de0068180806b00340a54031801a03a2011c00d0045007e006801e8037003400d4017801a005a009c00d002500160068004800700340188002806700340014031801a004c003800d017e10bc011402f81b203340634029824e0422012c135031600a4012800d002e056408b802d8f6e001a014c00d002e00a40ad800900fa473c0214029804a01f403f84cd029d009603e818b128e001a00ec01527b1006641f8728802b294c2228a4c801b003401281a50032058400a8411003a062c0948d2b18261d440198040803b003400c816109520054208801d22b6003400c8161027200542089160804b009400a85a1001a00640b08139031212a4208809d0316030c0948d2b0096034c3a5804101821e4404c884710ca46d412b931a804b0054006801902c204e42548411003a0a3c3a89160803b00341b7804106e202640548128801f168403b400d801e0034079400f800e00c4193800d001e00d400a85a7026a012c09d400f801a00c41938947042212d400e812b025a003c183809b07ae223c0a3801500520eb406b8025096a08ac09a802d0ec600bc369805b070a078ca1d401d801a007401ac031128e051a00ec143029200340188327004a12d4108822b002a046c09a8029009200bc01683ad03921b4c02d8385007a14849c1813f05a900360188089013a00ec01a8007042210bc04d80bf07b6011402380d3025e273455c8303009a055c044803b006210bc05f821101360f6c1ee8047139a034c0978303009a2ae41158015003a02740148057006e035424a800d054e015202bc03b0422026c1ed8ab901a604bc1ee808901d60a5c0738449062a121c02ac88d195e034c32c8103037206c406f817f04ea160c28f404d82660054208828302e208bc2d381ce808f005407180d103ae032a022c007006a01140718031128e03dc00a8031085e00ec108809b017e032c2d082a307b6012c3ec9291019e10fc290802d0da6041a022c031000e00ec108809b05460f6c04e8259006f034c00a8091005100d601d882700630434018803502d100c600a85a7013a0704086803b018a034c01b80f9096a00c409780c9005a0c0c049877101d900de0868015013a031406984cd095204e40388007014e0324039811f261d00ce2d380aa806300541e68028802b00740b2801d002a06f402a81ac802b007400a8109035a168c0568007064e251c07f804b0215005600e8031002a04da018c01d02ca00740d6820d0062042406c84b5007a066404f86ed026e001c07f810b1126034c55c82a30266036c8b5809101de02f2018c01d01b206b404e84cd015a313c1ed813704b2001a00ac019006247dc00a4031803a0364012801d00a2081c0b980310a52006425a8033233623c41818291031e48d2019c025003a01441038173096a10fc019844f2336042c18180f523e500ce00e81368053104400c822f00521d2c01b91db014647540238033011e02fc64b4037805212d4016c74b045e104445a804c805308bc01285a100321dc49d2802d006e4e9425a809d0076224c8cd80d3026605240a1828b0606080c0ff8171040a00a40498007026245ac022947f1a16018c0644045808a01e4050895f01b6017a01bc019004a08bc3b893a50b4212d402d803d006e081408681e700ae14840d0913302e24f4c09740578f0a4e040914037804a1e146848122805b0fdc003894725e201ca012c019004a00dc0bb805701c601840bc802d02aa2f7c0b54061804a00640ef816880af009402b83cd02f1))) (q (ReplayFast.packedGroup 5 0x1140078013000e10bc09b4013800203343118080801f000401c8baf00261b7c06680808017000405d800306b60a94310825b04ce018490b8209002600b4066836f0102005c8d486df107e1cb2004c001054a1434004800b0c4218c4319800f003200e400080450f3e12a400980cd0b42020400b86df002a04742ea4019800200c405d822b082e01749c9888507824a24236846717a226242bc8575094a0c0434084550076006a007c001001618c4319806e80170a9428680410016003c0b0400d800205741158039005222141e0928908da009c2b3853f001a00da007c00102ba000c05d816f001e00d4084400f800202ec115841d047a252c025805a8017000402080090a1a08ac0058f67110a0f04944846d0ac2159c00686fd214e0b5401b86a1022a1904007807b030d003e000822b00062f440119410801b000411582bb0472067a005c001008208ac0058081019a03ec20e823d00bd002e0208009054a1434115804f001601ec131844503e2474c358804d059619e4654400b80021434027804104561a7c005830b001a1bdc156804d028a194c3bd400d80022c5c18586a100820a94286864f09721ae4024896308e20044022800d0d9202ec569400d8002011400781270019004600086b9045610744bd86f10aca011a007c0010af625ec037400b80021a7c286804f054a002c00883c7051202ec1fd800f059200f2007c1930539002e000850d054a0024005804f010e00940338b05051215f405d82550c2e01ba005cae715c61c445744009800208ac004823d047208d4005804122ee04dc0008009001608e41158235008245dc06680b700021434004823d262e002c11c822b046a01048bb83c12512121403d812280170004004823d046a08e4113822b04a2002c066804322ee04ec00080cd0c660a94286840d00320204022801709521b7c2d0801d001d0066000840d0c661884115841700ba22141e0928918f20a54029855108ae04cc1789387095248e42ff87e30dbe1dc40b693a500d9002e000800904ba18cc310823d262e143407d8109002622142ba82a08013000400486210c6218cc030800b0066004e00081bd0f3e02f4037800106e203ec36484a90056081c90280508017000400486310c6601840058621054a1434066804300ae103436f84a900420cf400c804500aa005c2c780bb002a004c1394061800200e497f8028804300040668001020211e40108033a42e02ec03740218002143402a8471017607c43df4019800218cc31882a50a1a0cf424d8039008a10fc36f86c9142e00543ed400b8002002431886330c420a9428680870d1a1a542ba858b090a) (q (ReplayFast.packedGroup 3 0x10744a5877f0166004402c82d5001e09e2002c001008202ec115841b1156001404282d5000e08441b1938e80270004004802e80230afc8c8400d8006002e0c480098002002400580bb0fd5002e00f8000801314340058009002218cc006804f030d00460008009001601ba004c001001208ac20e823d0c620754025819b0022185c2b2801304560b541b085e68023000411e863103aa26ac008801386c6001a005c0010456002c0e9800f8422001a005c0010176000c004850d0456210c0058041001e105c02e888507824a242368bd1106e021414989890ac202e417b82f9022a48147d5400f800202ec00182a50a1a) (ReplayFast.packedGroup 2 0x12001c001800123ee00b2000c001000a045a004c0050219001e01f80058002003400280070c6201ba003c001000e02ec217800901e5001600580010176003c0048005082e0214115805d00d5003e0098001000a010405d822b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39454 : (runProg 6 (evenMask 217) (s39454,get4 s39454 0) p39454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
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
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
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
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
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
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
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
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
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
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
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
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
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
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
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
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h14 h16 h21 h24 h38 h46 h52 h80 h85 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u13 := (R u46 (R u16 (R u14 Z675 14) 16) 46)
  have u10 := (R u46 (R u16 (R u14 Z684 14) 16) 46)
  have u6 := (R u46 (R u16 (R u14 Z686 14) 16) 46)
  have u30 := (R u46 (R u16 (R u14 Z687 14) 16) 46)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s39454 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3811,(R Z7541 u104 104),(R u1 Z3 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4588,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1960 37),(R Z6045 u6 6),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2832,(R Z6848 u104 104),Z2832,Z2832⟩⟩,⟨⟨Z190,(R Z4038 u8 8),Z7766,Z190⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4716,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2257 108),(R (R Z6186 u10 10) u24 24),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2982 121),(R (R Z6983 u6 6) u30 30),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4274,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1446,Z5360,Z1446,Z1446⟩,⟨(R u16 Z2444 16),(R Z6476 u24 24),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3265,(R Z7125 u30 30),Z3265,Z3265⟩⟩,⟨⟨(R Z878 u85 85),Z4432,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1733 u38 38),Z5770,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u116 Z2684 116),(R Z6726 u6 6),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3563,(R (R Z7270 u10 10) u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R Z7649 u24 24),(R u65 Z30 65)⟩,⟨(R Z1143 u85 85),Z4622,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z2032 u38 38),(R Z6066 u6 6),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2859,(R (R Z6889 u6 6) u24 24),Z2859,Z2859⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4078,(R (R Z7817 u104 104) u128 128),(R (R Z322 u5 5) u8 8)⟩,⟨Z1349,(R Z4809 u8 8),Z1349,Z1349⟩,⟨(R u108 Z2273 108),(R Z6238 u13 13),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R Z7008 u6 6) u128 128),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u108 Z607 108),Z4306,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1537,Z5445,Z1537,Z1537⟩,⟨Z2541,(R Z6516 u30 30),Z2541,Z2541⟩,⟨Z3281,Z7165,Z3281,Z3281⟩⟩,⟨⟨Z932,Z4472,Z932,Z932⟩,⟨Z1811,Z5819,Z1811,Z1811⟩,⟨(R u37 Z2703 37),(R Z6750 u10 10),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3632,(R (R Z7334 u13 13) u24 24),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3891,(R (R Z7686 u24 24) u128 128),(R u65 Z69 65)⟩,⟨Z1194,Z4658,Z1194,Z1194⟩,⟨(R u46 Z2122 46),(R Z6096 u6 6),(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z2931 121),(R (R Z6912 u6 6) u10 10),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z400 u80 80),Z4116,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u91 Z1382 91),(R Z4867 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u46 (R u14 Z2339 14) 46),(R Z6282 u13 13),(R u46 (R u14 Z2339 14) 46),(R u46 (R u14 Z2339 14) 46)⟩,⟨Z3155,(R (R Z7045 u10 10) u104 104),Z3155,Z3155⟩⟩,⟨⟨Z761,Z4356,Z761,Z761⟩,⟨(R u27 Z1566 27),Z5508,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2580 116),Z6561,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3351,(R Z7206 u10 10),Z3351,Z3351⟩⟩,⟨⟨(R u91 Z982 91),Z4518,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5956 u6 6),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R Z2774 u38 38),(R Z6774 u13 13),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3689,(R (R Z7361 u13 13) u128 128),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4006 u8 8),(R (R (R Z7711 u30 30) u104 104) u128 128),(R u65 Z130 65)⟩,⟨Z1239,Z4684,Z1239,Z1239⟩,⟨(R Z2194 u44 44),Z6134,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2949 57),(R Z6949 u6 6),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z495,Z4242,Z495,Z495⟩,⟨(R u27 Z1399 27),(R Z4902 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2414,Z6396,Z2414,Z2414⟩,⟨Z3220,(R Z7087 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u16 Z783 16),Z4396,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1634,Z5689,Z1634,Z1634⟩,⟨(R u116 Z2623 116),(R Z6623 u104 104),(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3491,(R (R Z7243 u10 10) u30 30),Z3491,Z3491⟩⟩,⟨⟨(R u116 Z1025 116),Z4550,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1894 101),Z5996,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2804,(R Z6826 u24 24),Z2804,Z2804⟩,⟨Z3750,(R Z7510 u24 24),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3820,Z7564,(R (R u1 Z18 1) u5 5)⟩,⟨(R (R (R Z1121 u6 6) u24 24) u30 30),Z4596,(R (R (R Z1121 u6 6) u24 24) u30 30),(R (R (R Z1121 u6 6) u24 24) u30 30)⟩,⟨(R u37 Z1970 37),(R (R Z6053 u6 6) u24 24),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2839,(R Z6855 u128 128),Z2839,Z2839⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4046 u8 8),(R Z7773 u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4724,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2261 108),(R Z6194 u10 10),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6990 u6 6) u30 30),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4282,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1483,Z5381,Z1483,Z1483⟩,⟨(R u46 (R u16 Z2451 16) 46),(R Z6484 u24 24),(R u46 (R u16 Z2451 16) 46),(R u46 (R u16 Z2451 16) 46)⟩,⟨Z3269,(R Z7129 u104 104),Z3269,Z3269⟩⟩,⟨⟨Z896,Z4446,Z896,Z896⟩,⟨Z1755,Z5782,Z1755,Z1755⟩,⟨(R u116 Z2688 116),(R Z6731 u10 10),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3572,(R Z7290 u10 10),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R Z7655 u24 24),(R u65 Z34 65)⟩,⟨(R u21 Z1160 21),Z4634,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z6070 u6 6) u104 104),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2873,(R (R Z6893 u6 6) u104 104),Z2873,Z2873⟩⟩,⟨⟨Z331,Z4088,Z331,Z331⟩,⟨Z1353,(R Z4831 u8 8),Z1353,Z1353⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z6246 u13 13) u24 24),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u57 Z3112 57),(R (R (R Z7015 u6 6) u104 104) u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z665 u78 78),Z4314,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1547 u78 78),Z5473,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2560,(R Z6526 u30 30),Z2560,Z2560⟩,⟨Z3285,(R Z7172 u128 128),Z3285,Z3285⟩⟩,⟨⟨Z936,Z4488,Z936,Z936⟩,⟨Z1815,Z5845,Z1815,Z1815⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6755 u10 10),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3641,(R (R Z7341 u13 13) u24 24),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3984 u8 8),(R Z7692 u30 30),(R u1 Z89 1)⟩,⟨(R Z1198 u85 85),Z4664,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2147 108),(R Z6102 u10 10),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2935 121),(R (R Z6918 u6 6) u13 13),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4192,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u91 Z1387 91),(R Z4876 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u46 (R u14 Z2348 14) 46),(R Z6354 u24 24),(R u46 (R u14 Z2348 14) 46),(R u46 (R u14 Z2348 14) 46)⟩,⟨(R u46 Z3172 46),(R (R Z7052 u10 10) u128 128),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z766,Z4364,Z766,Z766⟩,⟨(R u91 Z1584 91),Z5557,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2584,(R Z6572 u104 104),Z2584,Z2584⟩,⟨Z3382,(R Z7213 u10 10),Z3382,Z3382⟩⟩,⟨⟨Z1003,Z4526,Z1003,Z1003⟩,⟨(R u108 Z1859 108),(R Z5964 u10 10),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2779 u38 38),(R Z6795 u30 30),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3694,(R (R Z7372 u13 13) u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4014 u8 8),(R (R Z7731 u30 30) u128 128),(R Z163 u8 8)⟩,⟨Z1243,Z4692,Z1243,Z1243⟩,⟨(R u108 Z2201 108),Z6150,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2954 57),(R Z6956 u6 6),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z507 u78 78),Z4250,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1403 27),Z5041,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2424,(R (R Z6451 u24 24) u30 30),Z2424,Z2424⟩,⟨Z3227,(R (R Z7107 u24 24) u30 30),Z3227,Z3227⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4404,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5706,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2639,Z6682,Z2639,Z2639⟩,⟨Z3512,(R Z7248 u10 10),Z3512,Z3512⟩⟩,⟨⟨Z1029,Z4562,Z1029,Z1029⟩,⟨(R u101 Z1898 101),Z6012,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2808,(R Z6830 u30 30),Z2808,Z2808⟩,⟨Z3757,(R Z7517 u30 30),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R (R (R Z7635 u24 24) u30 30) u104 104),(R u65 Z22 65)⟩,⟨Z1135,Z4604,Z1135,Z1135⟩,⟨(R u37 Z1974 37),(R (R Z6057 u6 6) u30 30),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2850,(R (R Z6862 u104 104) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z289,Z4060,Z7789,Z289⟩,⟨Z1307,Z4732,Z1307,Z1307⟩,⟨(R u108 Z2265 108),(R (R Z6202 u10 10) u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6996 u6 6),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z570 16),Z4290,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R Z1498 u85 85),Z5389,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u57 Z2490 57),(R (R Z6490 u24 24) u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3273,(R Z7136 u128 128),Z3273,Z3273⟩⟩,⟨⟨Z914,Z4456,Z914,Z914⟩,⟨Z1762,Z5798,Z1762,Z1762⟩,⟨(R u116 Z2693 116),(R Z6737 u30 30),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3578,(R Z7311 u13 13),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R (R Z7662 u24 24) u104 104),(R u1 Z45 1)⟩,⟨Z1167,Z4642,Z1167,Z1167⟩,⟨(R u57 Z2083 57),(R Z6082 u6 6),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u116 Z2892 116),(R (R Z6900 u6 6) u128 128),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z348,Z4098,Z348,Z348⟩,⟨Z1357,(R Z4856 u8 8),Z1357,Z1357⟩,⟨(R u101 Z2313 101),(R Z6254 u13 13),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3132 121),(R Z7034 u6 6),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z670,Z4328,Z670,Z670⟩,⟨(R Z1551 u78 78),Z5480,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2565 u52 52),(R (R Z6532 u30 30) u128 128),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3319,(R (R Z7179 u10 10) u13 13),Z3319,Z3319⟩⟩,⟨⟨(R u91 Z964 91),Z4502,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1822,Z5850,Z1822,Z1822⟩,⟨(R u101 Z2734 101),(R Z6762 u10 10),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3647,(R (R Z7350 u13 13) u30 30),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3992 u8 8),(R (R Z7697 u30 30) u104 104),(R u65 Z115 65)⟩,⟨Z1231,Z4670,Z1231,Z1231⟩,⟨(R u108 Z2159 108),Z6116,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2941 121),(R (R Z6923 u6 6) u13 13),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4212,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1391 91),(R Z4886 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2392,(R Z6359 u30 30),Z2392,Z2392⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z7058 u13 13),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R Z772 u80 80),Z4372,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1591 91),Z5582,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2594,Z6589,Z2594,Z2594⟩,⟨Z3390,(R (R (R Z7230 u10 10) u24 24) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R Z1013 u52 52),Z4534,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1880 37),(R Z5982 u24 24),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2792,Z6801,Z2792,Z2792⟩,⟨Z3718,(R Z7390 u13 13),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z172,(R Z4022 u8 8),Z7739,Z172⟩,⟨Z1247,Z4700,Z1247,Z1247⟩,⟨Z2222,Z6161,Z2222,Z2222⟩,⟨(R u121 Z2974 121),(R (R Z6972 u6 6) u24 24),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z511 u78 78),Z4258,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1423 91),Z5270,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2430,(R Z6456 u24 24),Z2430,Z2430⟩,⟨Z3252,(R Z7113 u24 24),Z3252,Z3252⟩⟩,⟨⟨Z830,Z4412,Z830,Z830⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5736,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2676 116),(R (R Z6714 u6 6) u10 10),(R u116 Z2676 116),(R u116 Z2676 116)⟩,⟨Z3519,(R Z7255 u10 10),Z3519,Z3519⟩⟩,⟨⟨(R u116 Z1033 116),Z4572,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1903 101),(R Z6030 u6 6),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2815,(R Z6837 u30 30),Z2815,Z2815⟩,⟨Z3780,(R Z7523 u104 104),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3835,(R (R (R Z7642 u24 24) u30 30) u128 128),(R u65 Z26 65)⟩,⟨Z1139,Z4612,Z1139,Z1139⟩,⟨(R u101 Z1998 101),(R Z6062 u6 6),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2855,Z6881,Z2855,Z2855⟩⟩,⟨⟨(R Z297 u78 78),Z4068,(R Z7810 u104 104),(R Z297 u78 78)⟩,⟨(R Z1331 u10 10),(R Z4789 u8 8),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u108 Z2269 108),(R Z6224 u10 10),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3074 u52 52),(R (R Z7001 u6 6) u104 104),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u108 Z595 108),Z4298,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1530,Z5413,Z1530,Z1530⟩,⟨(R u121 Z2523 121),(R Z6499 u30 30),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3277,Z7143,Z3277,Z3277⟩⟩,⟨⟨Z927,Z4464,Z927,Z927⟩,⟨Z1787,Z5812,Z1787,Z1787⟩,⟨(R u116 Z2697 116),Z6743,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3593,(R Z7318 u13 13),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R Z7679 u24 24),(R u65 Z65 65)⟩,⟨Z1182,Z4650,Z1182,Z1182⟩,⟨(R u121 Z2102 121),(R Z6092 u6 6),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2917 57),(R (R (R Z6906 u6 6) u10 10) u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z380,Z4108,Z380,Z380⟩,⟨(R u91 Z1378 91),(R Z4862 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2322 101),(R Z6259 u13 13),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3142 121),(R (R Z7041 u10 10) u24 24),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z733 16),Z4342,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u27 Z1558 27),Z5493,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2573,(R Z6540 u104 104),Z2573,Z2573⟩,⟨Z3331,(R (R (R Z7187 u10 10) u13 13) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u91 Z973 91),Z4510,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5870,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2753,(R (R Z6768 u13 13) u30 30),Z2753,Z2753⟩,⟨Z3665,(R (R Z7354 u13 13) u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3998 u8 8),(R (R Z7704 u30 30) u128 128),(R u65 Z125 65)⟩,⟨Z1235,Z4676,Z1235,Z1235⟩,⟨Z2181,(R Z6128 u30 30),Z2181,Z2181⟩,⟨(R u121 Z2945 121),(R (R Z6930 u6 6) u13 13),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4230,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1395 27),(R Z4898 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2404,(R Z6370 u104 104),Z2404,Z2404⟩,⟨(R (R Z3210 u110 110) u128 128),(R Z7083 u24 24),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨Z776,Z4384,Z776,Z776⟩,⟨(R u91 Z1598 91),Z5634,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2616 u52 52),(R Z6612 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3432,(R (R (R Z7237 u10 10) u24 24) u128 128),Z3432,Z3432⟩⟩,⟨⟨Z1018,Z4542,Z1018,Z1018⟩,⟨(R u101 Z1890 101),Z5990,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2800,(R Z6819 u24 24),Z2800,Z2800⟩,⟨Z3724,(R Z7503 u24 24),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z185,(R Z4030 u8 8),(R Z7746 u104 104),Z185⟩,⟨Z1251,Z4708,Z1251,Z1251⟩,⟨(R u108 Z2253 108),(R Z6177 u10 10),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2978 121),(R (R Z6979 u6 6) u24 24),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4266,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1427 91),Z5318,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u46 Z2437 46),(R Z6460 u24 24),(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨(R Z3259 u128 128),(R Z7118 u30 30),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4420,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5751,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2680 116),(R (R Z6720 u6 6) u30 30),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3525,(R Z7263 u10 10),Z3525,Z3525⟩⟩,⟨⟨(R u21 Z1044 21),Z4580,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1941 101),(R (R Z6035 u6 6) u10 10),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2827,Z6843,Z2827,Z2827⟩,⟨Z3789,(R Z7530 u128 128),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3813,(R Z7544 u104 104),(R u1 Z10 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4590,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1961 37),(R Z6046 u6 6),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2834,Z6851,Z2834,Z2834⟩⟩,⟨⟨Z191,(R Z4040 u8 8),(R Z7767 u128 128),Z191⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4718,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2258 108),(R (R Z6187 u10 10) u24 24),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z2998,(R (R (R Z6984 u6 6) u30 30) u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u91 Z550 91),Z4276,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1447,Z5361,Z1447,Z1447⟩,⟨(R u16 Z2445 16),(R Z6481 u24 24),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3266,(R Z7126 u30 30),Z3266,Z3266⟩⟩,⟨⟨Z883,Z4436,Z883,Z883⟩,⟨(R Z1734 u38 38),Z5772,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2685 116),(R Z6728 u6 6),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3564,(R (R (R Z7271 u10 10) u104 104) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R Z7650 u24 24),(R u65 Z31 65)⟩,⟨(R Z1144 u85 85),Z4624,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6067 u6 6),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2861,(R (R Z6890 u6 6) u30 30),Z2861,Z2861⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4080,Z7846,(R (R Z323 u5 5) u8 8)⟩,⟨Z1350,(R Z4811 u8 8),Z1350,Z1350⟩,⟨(R u108 Z2274 108),(R Z6239 u13 13),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3105,(R (R Z7011 u6 6) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u108 Z611 108),Z4308,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1539,Z5452,Z1539,Z1539⟩,⟨Z2547,(R Z6522 u30 30),Z2547,Z2547⟩,⟨Z3282,(R Z7166 u128 128),Z3282,Z3282⟩⟩,⟨⟨Z933,Z4476,Z933,Z933⟩,⟨Z1812,Z5821,Z1812,Z1812⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6752 u10 10) u24 24),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3633,(R (R (R Z7335 u13 13) u24 24) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3974 u8 8),(R (R Z7687 u24 24) u128 128),(R u65 Z70 65)⟩,⟨(R Z1195 u85 85),Z4659,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u46 Z2134 46),(R (R Z6098 u6 6) u128 128),(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 Z2932 121),(R (R Z6914 u6 6) u10 10),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4118,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u91 Z1383 91),(R Z4869 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u46 Z2341 46),(R Z6286 u13 13),(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨Z3158,(R Z7048 u10 10),Z3158,Z3158⟩⟩,⟨⟨Z763,Z4358,Z763,Z763⟩,⟨(R u27 Z1570 27),Z5529,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2581 116),Z6564,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3352,(R (R Z7207 u10 10) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z985,Z4520,Z985,Z985⟩,⟨(R u108 Z1853 108),Z5958,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2776 u38 38),(R Z6776 u13 13),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3690,(R (R Z7362 u13 13) u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z139,(R Z4008 u8 8),(R Z7724 u30 30),Z139⟩,⟨Z1240,Z4686,Z1240,Z1240⟩,⟨(R Z2195 u44 44),Z6136,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2950 57),(R Z6950 u6 6),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z499,Z4244,Z499,Z499⟩,⟨(R u27 Z1400 27),Z5005,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2415,(R Z6398 u128 128),Z2415,Z2415⟩,⟨Z3221,Z7090,Z3221,Z3221⟩⟩,⟨⟨(R u16 Z784 16),Z4398,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1643,Z5702,Z1643,Z1643⟩,⟨(R u116 Z2626 116),(R Z6624 u104 104),(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3495,(R (R Z7245 u10 10) u30 30),Z3495,Z3495⟩⟩,⟨⟨Z1026,Z4552,Z1026,Z1026⟩,⟨(R u101 Z1895 101),(R Z5998 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2805,(R Z6827 u24 24),Z2805,Z2805⟩,⟨Z3752,(R Z7512 u30 30),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3822,(R Z7565 u128 128),(R u65 Z19 65)⟩,⟨Z1132,Z4598,Z1132,Z1132⟩,⟨(R u37 Z1971 37),(R (R Z6054 u6 6) u24 24),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2840,(R Z6858 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4048 u8 8),(R Z7774 u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4726,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2262 108),(R Z6197 u10 10),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z6991 u6 6) u30 30) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4284,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1494 u85 85),Z5383,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u16 Z2455 16),(R Z6485 u24 24),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3270,Z7132,Z3270,Z3270⟩⟩,⟨⟨Z898,Z4448,Z898,Z898⟩,⟨Z1759,Z5785,Z1759,Z1759⟩,⟨(R u116 Z2690 116),(R Z6732 u13 13),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3574,(R (R Z7308 u13 13) u24 24),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3862,(R Z7657 u24 24),Z35⟩,⟨(R u21 Z1162 21),Z4636,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u57 Z2067 57),(R (R Z6071 u6 6) u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6896 u6 6),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z334,Z4090,Z334,Z334⟩,⟨Z1354,(R Z4846 u8 8),Z1354,Z1354⟩,⟨(R u46 (R u37 Z2281 37) 46),(R (R Z6247 u13 13) u24 24),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R u57 Z3116 57),(R Z7028 u6 6),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R Z666 u78 78),Z4316,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨Z1548,Z5474,Z1548,Z1548⟩,⟨Z2561,(R (R Z6529 u30 30) u128 128),Z2561,Z2561⟩,⟨Z3287,(R (R Z7174 u10 10) u13 13),Z3287,Z3287⟩⟩,⟨⟨(R u27 Z941 27),Z4494,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1817,Z5847,Z1817,Z1817⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z6756 u10 10) u104 104),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3642,(R (R (R Z7342 u13 13) u24 24) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3986 u8 8),(R Z7694 u30 30),(R u1 Z92 1)⟩,⟨(R Z1200 u85 85),Z4666,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2152,(R Z6104 u10 10),Z2152,Z2152⟩,⟨(R u121 Z2936 121),(R (R (R Z6920 u6 6) u13 13) u24 24),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4198,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u91 Z1388 91),(R Z4883 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u46 (R Z2350 u38 38) 46),(R Z6356 u24 24),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨(R Z3180 u30 30),(R Z7054 u13 13),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z768,Z4366,Z768,Z768⟩,⟨(R u91 Z1585 91),Z5568,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2586,Z6581,Z2586,Z2586⟩,⟨Z3384,(R (R (R Z7227 u10 10) u24 24) u30 30),Z3384,Z3384⟩⟩,⟨⟨(R Z1010 u24 24),Z4528,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u116 Z1860 116),(R Z5966 u13 13),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2780,Z6796,Z2780,Z2780⟩,⟨Z3696,(R (R Z7374 u13 13) u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4016 u8 8),(R (R Z7732 u30 30) u128 128),(R Z164 u8 8)⟩,⟨Z1244,Z4694,Z1244,Z1244⟩,⟨(R u108 Z2203 108),Z6157,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2955 57),(R Z6957 u6 6),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z508 u78 78),Z4252,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u27 Z1404 27),Z5213,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2427,(R (R Z6452 u24 24) u30 30),Z2427,Z2427⟩,⟨Z3231,(R Z7108 u24 24),Z3231,Z3231⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4406,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5710,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2646,Z6701,Z2646,Z2646⟩,⟨Z3514,(R (R Z7249 u10 10) u104 104),Z3514,Z3514⟩⟩,⟨⟨(R u116 Z1030 116),Z4563,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1899 101),Z6018,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2810,(R (R Z6831 u30 30) u104 104),Z2810,Z2810⟩,⟨Z3763,(R Z7520 u30 30),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R (R Z7638 u24 24) u30 30),(R u65 Z23 65)⟩,⟨Z1136,Z4606,Z1136,Z1136⟩,⟨(R u101 Z1995 101),(R (R Z6059 u6 6) u30 30),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2852,Z6875,Z2852,Z2852⟩⟩,⟨⟨(R Z294 u78 78),Z4062,Z7794,(R Z294 u78 78)⟩,⟨(R (R Z1328 u10 10) u30 30),(R Z4777 u8 8),(R (R Z1328 u10 10) u30 30),(R (R Z1328 u10 10) u30 30)⟩,⟨(R u108 Z2266 108),(R (R Z6204 u10 10) u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6998 u6 6),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z582 16),Z4292,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1499 u85 85),Z5399,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u57 Z2493 57),(R (R Z6492 u24 24) u128 128),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3274,(R Z7137 u104 104),Z3274,Z3274⟩⟩,⟨⟨Z918,Z4458,Z918,Z918⟩,⟨Z1763,Z5799,Z1763,Z1763⟩,⟨(R u116 Z2694 116),Z6738,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3579,(R (R Z7312 u13 13) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R (R Z7664 u24 24) u104 104),(R u65 Z62 65)⟩,⟨(R Z1173 u24 24),Z4644,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u121 Z2093 121),(R Z6089 u6 6),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u116 Z2898 116),(R (R (R Z6901 u6 6) u10 10) u13 13),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z349,Z4100,Z349,Z349⟩,⟨Z1358,(R Z4858 u8 8),Z1358,Z1358⟩,⟨(R u101 Z2316 101),(R Z6256 u13 13),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3136 121),(R (R Z7035 u6 6) u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z724,Z4332,Z724,Z724⟩,⟨(R Z1552 u78 78),Z5486,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u116 Z2568 116),Z6534,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3321,(R (R (R Z7180 u10 10) u13 13) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u91 Z967 91),Z4504,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1825,Z5851,Z1825,Z1825⟩,⟨(R u101 Z2738 101),(R (R Z6763 u10 10) u128 128),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3658,(R (R Z7351 u13 13) u30 30),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3994 u8 8),(R Z7700 u30 30),(R u65 Z116 65)⟩,⟨Z1232,Z4671,Z1232,Z1232⟩,⟨Z2163,(R Z6122 u24 24),Z2163,Z2163⟩,⟨(R u121 Z2942 121),(R (R (R Z6924 u6 6) u13 13) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4220,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1392 91),(R Z4887 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2398,Z6362,Z2398,Z2398⟩,⟨(R Z3206 u128 128),(R Z7059 u13 13),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z773 u80 80),Z4378,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1592 91),Z5584,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2606,Z6590,Z2606,Z2606⟩,⟨Z3403,(R (R Z7233 u10 10) u24 24),Z3403,Z3403⟩⟩,⟨⟨(R (R Z1014 u24 24) u52 52),Z4536,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R u37 Z1885 37),(R Z5984 u24 24),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2794,Z6803,Z2794,Z2794⟩,⟨Z3719,(R Z7395 u13 13),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z178,(R Z4024 u8 8),(R Z7740 u128 128),Z178⟩,⟨Z1248,Z4702,Z1248,Z1248⟩,⟨(R u108 Z2250 108),Z6162,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2975 121),(R (R Z6973 u6 6) u24 24),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4260,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1424 91),Z5276,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2432,(R Z6457 u24 24),Z2432,Z2432⟩,⟨Z3253,(R Z7115 u24 24),Z3253,Z3253⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4414,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5737,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2677 116),(R (R Z6715 u6 6) u13 13),(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3521,(R (R Z7257 u10 10) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u116 Z1034 116),Z4574,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1904 101),(R Z6032 u6 6),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2819,(R (R Z6838 u30 30) u128 128),Z2819,Z2819⟩,⟨Z3784,Z7526,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3839,(R Z7643 u24 24),(R u65 Z27 65)⟩,⟨Z1140,Z4614,Z1140,Z1140⟩,⟨(R u101 Z1999 101),(R Z6063 u6 6),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2856,(R (R Z6884 u6 6) u10 10),Z2856,Z2856⟩⟩,⟨⟨(R Z298 u78 78),Z4070,(R (R Z7811 u104 104) u128 128),(R Z298 u78 78)⟩,⟨Z1344,(R Z4803 u8 8),Z1344,Z1344⟩,⟨(R u108 Z2270 108),(R Z6225 u10 10),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7004 u6 6),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u108 Z600 108),Z4300,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1531,Z5415,Z1531,Z1531⟩,⟨(R u121 Z2525 121),(R (R Z6502 u30 30) u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3278,(R Z7144 u128 128),Z3278,Z3278⟩⟩,⟨⟨Z929,Z4466,Z929,Z929⟩,⟨Z1788,Z5814,Z1788,Z1788⟩,⟨(R u116 Z2698 116),Z6745,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3594,(R (R Z7319 u13 13) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R Z7680 u24 24),(R u65 Z66 65)⟩,⟨Z1183,Z4652,Z1183,Z1183⟩,⟨(R u121 Z2106 121),(R Z6093 u6 6),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2926 57),(R (R Z6907 u6 6) u10 10),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z382,Z4110,Z382,Z382⟩,⟨(R u91 Z1379 91),(R Z4864 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2325 u110 110),(R Z6260 u13 13),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u121 Z3143 121),(R (R Z7042 u10 10) u30 30),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z734 16),Z4344,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u27 Z1559 27),Z5501,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2577,Z6550,Z2577,Z2577⟩,⟨Z3335,(R (R Z7203 u10 10) u24 24),Z3335,Z3335⟩⟩,⟨⟨(R u91 Z977 91),Z4512,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1846 108),(R Z5953 u6 6),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2766,(R Z6769 u13 13),Z2766,Z2766⟩,⟨Z3666,(R Z7357 u13 13),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4000 u8 8),(R (R Z7707 u30 30) u104 104),(R u65 Z126 65)⟩,⟨Z1236,Z4678,Z1236,Z1236⟩,⟨Z2188,Z6129,Z2188,Z2188⟩,⟨Z2946,(R (R (R Z6931 u6 6) u13 13) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z450 65),Z4232,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1396 27),(R Z4899 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2406,(R Z6372 u104 104),Z2406,Z2406⟩,⟨Z3211,(R Z7084 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4388,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1606,Z5637,Z1606,Z1606⟩,⟨(R Z2618 u52 52),(R Z6618 u104 104),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3437,(R (R Z7238 u10 10) u30 30),Z3437,Z3437⟩⟩,⟨⟨(R u116 Z1019 116),Z4544,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1891 101),Z5992,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2801,(R Z6820 u24 24),Z2801,Z2801⟩,⟨Z3742,(R (R Z7504 u24 24) u104 104),Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z186,(R Z4032 u8 8),Z7760,Z186⟩,⟨Z1252,Z4710,Z1252,Z1252⟩,⟨(R u108 Z2254 108),(R Z6179 u10 10),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2979 121),(R (R Z6980 u6 6) u24 24),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4268,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1428 91),Z5325,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u46 Z2438 46),(R (R Z6462 u24 24) u104 104),(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨(R Z3260 u128 128),(R Z7119 u30 30),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z859 65),Z4422,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5754,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2681 116),(R Z6721 u6 6),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3528,(R (R Z7264 u10 10) u128 128),Z3528,Z3528⟩⟩,⟨⟨(R u21 Z1046 21),Z4582,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R Z1957 u104 104) u110 110),(R (R Z6036 u6 6) u10 10),(R (R Z1957 u104 104) u110 110),(R (R Z1957 u104 104) u110 110)⟩,⟨Z2829,Z6845,Z2829,Z2829⟩,⟨Z3791,(R Z7531 u104 104),Z3791,Z3791⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3814,(R (R Z7545 u104 104) u128 128),(R u1 Z11 1)⟩,⟨Z1095,Z4592,Z1095,Z1095⟩,⟨(R u37 Z1962 37),(R Z6047 u6 6),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2837,Z6853,Z2837,Z2837⟩⟩,⟨⟨Z192,(R Z4042 u8 8),(R Z7768 u128 128),Z192⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4720,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2259 108),(R (R Z6188 u10 10) u24 24),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6987 u6 6) u30 30),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4278,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1470 u13 13) u30 30),Z5366,(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,⟨(R u46 Z2449 46),(R Z6482 u24 24),(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3267,(R (R Z7127 u30 30) u128 128),Z3267,Z3267⟩⟩,⟨⟨Z887,Z4442,Z887,Z887⟩,⟨(R Z1735 u38 38),Z5773,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2686 116),(R Z6729 u6 6),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3566,(R Z7284 u10 10),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R (R Z7651 u24 24) u128 128),(R u65 Z32 65)⟩,⟨(R Z1145 u85 85),Z4626,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z6068 u6 6),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2862,(R Z6891 u6 6),Z2862,Z2862⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4082,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1351,(R Z4823 u8 8),Z1351,Z1351⟩,⟨(R u108 Z2275 108),(R Z6240 u13 13),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3106 57),(R (R Z7013 u6 6) u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4310,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1541,Z5471,Z1541,Z1541⟩,⟨Z2548,(R Z6524 u30 30),Z2548,Z2548⟩,⟨Z3283,Z7170,Z3283,Z3283⟩⟩,⟨⟨Z934,Z4482,Z934,Z934⟩,⟨Z1813,Z5841,Z1813,Z1813⟩,⟨(R u37 Z2714 37),(R (R Z6753 u10 10) u30 30),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3635,(R (R Z7338 u13 13) u24 24),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3976 u8 8),(R Z7688 u30 30),(R u65 Z71 65)⟩,⟨(R Z1196 u85 85),Z4660,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2141 u10 10) u44 44),(R (R Z6100 u6 6) u128 128),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2933 121),(R (R Z6915 u6 6) u10 10),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z402 u104 104),Z4120,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u91 Z1384 91),(R Z4870 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u46 (R u14 Z2342 14) 46),(R Z6288 u13 13),(R u46 (R u14 Z2342 14) 46),(R u46 (R u14 Z2342 14) 46)⟩,⟨(R u46 Z3161 46),(R Z7050 u10 10),(R u46 Z3161 46),(R u46 Z3161 46)⟩⟩,⟨⟨Z764,Z4360,Z764,Z764⟩,⟨(R u27 Z1571 27),Z5550,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2582 116),(R Z6566 u128 128),(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3353,(R Z7210 u10 10),Z3353,Z3353⟩⟩,⟨⟨Z989,Z4522,Z989,Z989⟩,⟨(R u116 Z1854 116),Z5960,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2777 u38 38),(R Z6777 u13 13),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3691,(R Z7367 u13 13),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z141,(R Z4010 u8 8),(R Z7725 u30 30),Z141⟩,⟨Z1241,Z4688,Z1241,Z1241⟩,⟨(R u108 Z2197 108),(R Z6138 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2951 57),(R (R Z6951 u6 6) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z501,Z4246,Z501,Z501⟩,⟨(R u27 Z1401 27),Z5020,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2418,(R (R Z6449 u24 24) u30 30),Z2418,Z2418⟩,⟨Z3225,Z7092,Z3225,Z3225⟩⟩,⟨⟨(R u16 Z787 16),Z4400,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1654 u128 128),Z5703,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2627 116),(R (R Z6626 u104 104) u128 128),(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3508,(R (R Z7246 u10 10) u30 30),Z3508,Z3508⟩⟩,⟨⟨Z1027,Z4556,Z1027,Z1027⟩,⟨(R u101 Z1896 101),(R Z6000 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2806,(R (R Z6828 u24 24) u128 128),Z2806,Z2806⟩,⟨Z3754,(R Z7513 u30 30),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R (R Z7633 u24 24) u30 30),(R u65 Z20 65)⟩,⟨Z1133,Z4600,Z1133,Z1133⟩,⟨(R u37 Z1972 37),(R (R Z6055 u6 6) u24 24),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2841,(R Z6860 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4054,(R (R Z7775 u104 104) u128 128),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4728,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2263 108),(R Z6198 u10 10),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6992 u6 6),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z560,Z4286,Z560,Z560⟩,⟨(R Z1495 u85 85),Z5386,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128),(R Z6486 u24 24),(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3271,Z7134,Z3271,Z3271⟩⟩,⟨⟨Z901,Z4452,Z901,Z901⟩,⟨Z1760,Z5788,Z1760,Z1760⟩,⟨(R u116 Z2691 116),Z6734,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3575,(R (R Z7309 u13 13) u30 30),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R Z7658 u24 24),(R u1 Z38 1)⟩,⟨(R u21 Z1163 21),Z4638,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u57 Z2076 57),(R (R Z6072 u6 6) u104 104),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u116 Z2886 116),(R Z6898 u6 6),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z335,Z4094,Z335,Z335⟩,⟨Z1355,(R Z4852 u8 8),Z1355,Z1355⟩,⟨(R u46 (R u37 Z2284 37) 46),(R (R Z6248 u13 13) u24 24),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u57 Z3118 57),(R Z7029 u6 6),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z668 u78 78),Z4320,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R Z1549 u78 78),Z5478,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R Z2562 u52 52),(R (R Z6530 u30 30) u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3288,(R (R (R Z7176 u10 10) u13 13) u24 24),Z3288,Z3288⟩⟩,⟨⟨(R u27 Z945 27),Z4498,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1818,Z5848,Z1818,Z1818⟩,⟨(R u101 Z2729 101),(R Z6759 u10 10),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3644,(R (R Z7343 u13 13) u30 30),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3988 u8 8),(R Z7695 u30 30),(R u1 Z99 1)⟩,⟨Z1229,Z4667,Z1229,Z1229⟩,⟨(R u108 Z2157 108),(R Z6106 u13 13),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2939 121),(R (R (R Z6921 u6 6) u13 13) u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z406,Z4206,Z406,Z406⟩,⟨(R u91 Z1389 91),(R Z4884 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2382,(R Z6357 u30 30),Z2382,Z2382⟩,⟨Z3193,(R (R Z7056 u13 13) u24 24),Z3193,Z3193⟩⟩,⟨⟨Z770,Z4368,Z770,Z770⟩,⟨(R u91 Z1586 91),Z5570,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2587,Z6582,Z2587,Z2587⟩,⟨Z3385,(R (R Z7228 u10 10) u24 24),Z3385,Z3385⟩⟩,⟨⟨(R (R Z1011 u24 24) u52 52),Z4530,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5968 u13 13),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2790,Z6797,Z2790,Z2790⟩,⟨Z3708,(R (R Z7375 u13 13) u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4018 u8 8),Z7736,(R Z166 u8 8)⟩,⟨Z1245,Z4696,Z1245,Z1245⟩,⟨(R u108 Z2205 108),Z6158,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2956 57),(R (R Z6958 u6 6) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z509,Z4254,Z509,Z509⟩,⟨(R u91 Z1421 91),Z5220,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2428,(R Z6453 u24 24),Z2428,Z2428⟩,⟨Z3233,(R Z7109 u24 24),Z3233,Z3233⟩⟩,⟨⟨(R u16 Z796 16),Z4408,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5734,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u116 Z2674 116),(R Z6708 u128 128),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3515,(R Z7252 u10 10),Z3515,Z3515⟩⟩,⟨⟨(R u116 Z1031 116),Z4564,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1901 101),Z6020,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2811,(R Z6834 u30 30),Z2811,Z2811⟩,⟨Z3775,(R (R Z7521 u30 30) u128 128),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R (R Z7640 u24 24) u30 30),(R u65 Z24 65)⟩,⟨Z1137,Z4608,Z1137,Z1137⟩,⟨(R u101 Z1996 101),(R (R Z6060 u6 6) u30 30),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2853,Z6876,Z2853,Z2853⟩⟩,⟨⟨(R Z295 u78 78),Z4064,(R Z7795 u128 128),(R Z295 u78 78)⟩,⟨(R Z1329 u30 30),(R Z4785 u8 8),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 Z2267 108),(R Z6214 u10 10),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3052,(R Z6999 u6 6),Z3052,Z3052⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4294,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1527,Z5401,Z1527,Z1527⟩,⟨(R u121 Z2516 121),(R Z6494 u30 30),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3275,Z7140,Z3275,Z3275⟩⟩,⟨⟨Z920,Z4460,Z920,Z920⟩,⟨Z1765,Z5800,Z1765,Z1765⟩,⟨(R u116 Z2695 116),Z6739,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3589,(R Z7315 u13 13),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R (R Z7665 u24 24) u104 104),(R u65 Z63 65)⟩,⟨Z1180,Z4646,Z1180,Z1180⟩,⟨(R u121 Z2096 121),(R Z6090 u6 6),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R Z6903 u6 6) u10 10),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z350,Z4102,Z350,Z350⟩,⟨(R u27 Z1364 27),(R Z4859 u8 8),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2317 101),(R Z6257 u13 13),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3137 121),(R (R Z7036 u6 6) u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z729 16),Z4334,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1553,Z5490,Z1553,Z1553⟩,⟨(R u116 Z2570 116),Z6536,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3326,(R (R Z7185 u10 10) u13 13),Z3326,Z3326⟩⟩,⟨⟨(R u91 Z970 91),Z4506,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1831,Z5852,Z1831,Z1831⟩,⟨(R u101 Z2740 101),(R Z6765 u13 13),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3661,(R (R (R Z7352 u13 13) u30 30) u128 128),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3995 u8 8),(R Z7702 u30 30),(R u65 Z117 65)⟩,⟨Z1233,Z4672,Z1233,Z1233⟩,⟨(R Z2168 u110 110),(R Z6124 u24 24),(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u121 Z2943 121),(R (R Z6927 u6 6) u13 13),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4222,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1393 91),(R Z4888 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2401,Z6366,Z2401,Z2401⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7060 u13 13) u104 104),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R Z774 u80 80),Z4380,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1596 91),Z5585,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2613,Z6591,Z2613,Z2613⟩,⟨Z3408,(R (R Z7235 u10 10) u24 24),Z3408,Z3408⟩⟩,⟨⟨(R (R Z1015 u24 24) u52 52),Z4538,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5986 u30 30),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2795,Z6804,Z2795,Z2795⟩,⟨Z3721,(R (R Z7396 u13 13) u128 128),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z182,(R Z4026 u8 8),(R Z7743 u104 104),Z182⟩,⟨Z1249,Z4704,Z1249,Z1249⟩,⟨(R u108 Z2251 108),(R Z6166 u128 128),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2976 121),(R (R (R Z6974 u6 6) u24 24) u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4262,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1425 91),Z5283,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2434,(R Z6458 u24 24),Z2434,Z2434⟩,⟨Z3257,(R Z7116 u24 24),Z3257,Z3257⟩⟩,⟨⟨(R u1 Z840 1),Z4416,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5747,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2678 116),(R Z6717 u6 6),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3522,(R Z7260 u10 10),Z3522,Z3522⟩⟩,⟨⟨(R u116 Z1035 116),Z4576,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1937 101),(R (R Z6033 u6 6) u10 10),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2821,Z6839,Z2821,Z2821⟩,⟨Z3786,Z7528,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3840,(R (R Z7644 u24 24) u104 104),(R u65 Z28 65)⟩,⟨Z1141,Z4616,Z1141,Z1141⟩,⟨(R u101 Z2000 101),(R Z6064 u6 6),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2857,(R (R Z6885 u6 6) u13 13),Z2857,Z2857⟩⟩,⟨⟨Z300,Z4072,(R Z7815 u104 104),Z300⟩,⟨Z1345,(R Z4804 u8 8),Z1345,Z1345⟩,⟨(R u108 Z2271 108),(R Z6226 u10 10),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7006 u6 6),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z605,Z4302,Z605,Z605⟩,⟨Z1533,Z5417,Z1533,Z1533⟩,⟨(R u121 Z2529 121),(R (R Z6504 u30 30) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3279,(R Z7149 u104 104),Z3279,Z3279⟩⟩,⟨⟨Z930,Z4468,Z930,Z930⟩,⟨Z1791,Z5815,Z1791,Z1791⟩,⟨(R u116 Z2699 116),Z6746,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3613,(R (R (R Z7332 u13 13) u24 24) u30 30),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R (R Z7681 u24 24) u128 128),(R u65 Z67 65)⟩,⟨Z1184,Z4654,Z1184,Z1184⟩,⟨Z2112,(R Z6094 u6 6),Z2112,Z2112⟩,⟨(R u57 Z2929 57),(R (R Z6908 u6 6) u10 10),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z385,Z4112,Z385,Z385⟩,⟨(R u91 Z1380 91),(R Z4865 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u46 Z2335 46),(R (R Z6262 u13 13) u104 104),(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨(R u121 Z3144 121),(R Z7043 u10 10),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z742,Z4348,Z742,Z742⟩,⟨(R u27 Z1564 27),Z5504,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2578 116),Z6552,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3337,(R (R Z7204 u10 10) u30 30),Z3337,Z3337⟩⟩,⟨⟨(R u91 Z979 91),Z4514,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u116 Z1847 116),(R Z5954 u6 6),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2768,(R Z6770 u13 13),Z2768,Z2768⟩,⟨Z3668,(R Z7359 u13 13),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4002 u8 8),(R (R Z7709 u30 30) u104 104),(R u65 Z127 65)⟩,⟨Z1237,Z4680,Z1237,Z1237⟩,⟨(R Z2191 u44 44),Z6130,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z2947 57),(R (R Z6947 u6 6) u24 24),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z455,Z4238,Z455,Z455⟩,⟨(R u27 Z1397 27),(R Z4900 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2407,Z6393,Z2407,Z2407⟩,⟨Z3215,Z7085,Z3215,Z3215⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4390,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u16 Z1616 16),Z5671,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R Z2619 u52 52),(R Z6621 u104 104),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3475,(R (R Z7239 u10 10) u30 30),Z3475,Z3475⟩⟩,⟨⟨Z1021,Z4546,Z1021,Z1021⟩,⟨(R u101 Z1892 101),Z5993,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2802,(R (R Z6821 u24 24) u104 104),Z2802,Z2802⟩,⟨Z3743,(R Z7507 u24 24),Z3743,Z3743⟩⟩⟩,⟨⟨⟨Z188,(R Z4034 u8 8),Z7761,Z188⟩,⟨Z1253,Z4712,Z1253,Z1253⟩,⟨(R u108 Z2255 108),(R Z6180 u10 10),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2980 121),(R (R (R Z6981 u6 6) u24 24) u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4270,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1429 91),Z5337,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u46 (R u16 Z2439 16) 46),(R (R Z6464 u24 24) u104 104),(R u46 (R u16 Z2439 16) 46),(R u46 (R u16 Z2439 16) 46)⟩,⟨(R Z3262 u128 128),(R (R Z7120 u30 30) u104 104),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u65 Z866 65),Z4426,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1712,Z5759,Z1712,Z1712⟩,⟨(R u116 Z2682 116),(R Z6722 u6 6),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3539,(R (R Z7267 u10 10) u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z4584,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1958,(R (R Z6038 u6 6) u13 13),Z1958,Z1958⟩,⟨Z2830,Z6846,Z2830,Z2830⟩,⟨Z3792,Z7534,Z3792,Z3792⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3816,Z7558,(R u1 Z15 1)⟩,⟨(R u21 Z1102 21),Z4594,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1969 37),(R Z6048 u6 6),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2838,Z6854,Z2838,Z2838⟩⟩,⟨⟨Z193,(R Z4044 u8 8),(R Z7771 u104 104),Z193⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4722,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2260 108),(R Z6193 u10 10),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6989 u6 6) u30 30),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4280,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1476,Z5375,Z1476,Z1476⟩,⟨(R u46 (R u16 Z2450 16) 46),(R Z6483 u24 24),(R u46 (R u16 Z2450 16) 46),(R u46 (R u16 Z2450 16) 46)⟩,⟨Z3268,Z7128,Z3268,Z3268⟩⟩,⟨⟨Z894,Z4444,Z894,Z894⟩,⟨(R Z1737 u38 38),Z5778,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2687 116),(R (R Z6730 u6 6) u128 128),(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3568,(R Z7285 u10 10),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,(R (R Z7652 u24 24) u104 104),(R u65 Z33 65)⟩,⟨Z1148,Z4628,Z1148,Z1148⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6069 u6 6) u104 104),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2867,(R Z6892 u6 6),Z2867,Z2867⟩⟩,⟨⟨(R Z326 u5 5),Z4084,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1352,(R Z4828 u8 8),Z1352,Z1352⟩,⟨Z2276,(R (R Z6245 u13 13) u24 24),Z2276,Z2276⟩,⟨(R u57 Z3111 57),(R (R Z7014 u6 6) u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z656,Z4312,Z656,Z656⟩,⟨Z1544,Z5472,Z1544,Z1544⟩,⟨Z2551,(R Z6525 u30 30),Z2551,Z2551⟩,⟨Z3284,(R Z7171 u128 128),Z3284,Z3284⟩⟩,⟨⟨Z935,Z4486,Z935,Z935⟩,⟨Z1814,Z5842,Z1814,Z1814⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6754 u10 10),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3639,(R (R Z7340 u13 13) u24 24),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,(R Z3983 u8 8),(R (R Z7689 u30 30) u104 104),Z88⟩,⟨(R Z1197 u85 85),Z4662,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2145 108),(R Z6101 u10 10),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2934 121),(R (R (R Z6916 u6 6) u10 10) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4190,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u91 Z1385 91),(R Z4874 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u46 (R u14 Z2345 14) 46),(R (R Z6290 u13 13) u128 128),(R u46 (R u14 Z2345 14) 46),(R u46 (R u14 Z2345 14) 46)⟩,⟨(R u46 Z3170 46),(R Z7051 u10 10),(R u46 Z3170 46),(R u46 Z3170 46)⟩⟩,⟨⟨Z765,Z4362,Z765,Z765⟩,⟨(R u91 Z1580 91),Z5552,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2583 116),(R Z6570 u104 104),(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3359,(R Z7212 u10 10),Z3359,Z3359⟩⟩,⟨⟨Z992,Z4524,Z992,Z992⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5962 u10 10),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R Z2778 u38 38),(R Z6794 u24 24),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3692,(R Z7368 u13 13),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z161,(R Z4012 u8 8),(R (R Z7726 u30 30) u128 128),Z161⟩,⟨Z1242,Z4690,Z1242,Z1242⟩,⟨(R u108 Z2198 108),(R Z6140 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2953 57),(R Z6954 u6 6),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z506 u78 78),Z4248,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u27 Z1402 27),Z5038,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2420,(R (R Z6450 u24 24) u30 30),Z2420,Z2420⟩,⟨Z3226,Z7093,Z3226,Z3226⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4402,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5705,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u116 Z2630 116),Z6678,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3509,(R (R (R Z7247 u10 10) u30 30) u128 128),Z3509,Z3509⟩⟩,⟨⟨(R u116 Z1028 116),Z4560,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1897 101),Z6010,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2807,(R Z6829 u30 30),Z2807,Z2807⟩,⟨Z3756,(R (R Z7514 u30 30) u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R (R Z7634 u24 24) u30 30),(R u65 Z21 65)⟩,⟨Z1134,Z4602,Z1134,Z1134⟩,⟨(R u37 Z1973 37),(R (R Z6056 u6 6) u24 24),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2847,(R Z6861 u104 104),Z2847,Z2847⟩⟩,⟨⟨Z285,Z4058,Z7788,Z285⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4730,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2264 108),(R Z6199 u10 10),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6993 u6 6) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z565,Z4288,Z565,Z565⟩,⟨Z1496,Z5388,Z1496,Z1496⟩,⟨Z2488,(R Z6488 u24 24),Z2488,Z2488⟩,⟨Z3272,Z7135,Z3272,Z3272⟩⟩,⟨⟨Z908,Z4454,Z908,Z908⟩,⟨Z1761,Z5796,Z1761,Z1761⟩,⟨(R u116 Z2692 116),(R Z6736 u24 24),(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3577,(R Z7310 u13 13),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R (R Z7659 u24 24) u128 128),(R u1 Z39 1)⟩,⟨(R u21 Z1164 21),Z4640,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u57 Z2080 57),(R Z6081 u6 6),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2889,(R Z6899 u6 6),Z2889,Z2889⟩⟩,⟨⟨Z347,Z4096,Z347,Z347⟩,⟨Z1356,(R Z4855 u8 8),Z1356,Z1356⟩,⟨(R u37 Z2290 37),(R (R Z6250 u13 13) u30 30),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3124 57),(R (R Z7030 u6 6) u128 128),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z669 u78 78),Z4326,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R Z1550 u78 78),Z5479,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R Z2563 u52 52),(R (R Z6531 u30 30) u128 128),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3317,(R (R Z7178 u10 10) u13 13),Z3317,Z3317⟩⟩,⟨⟨(R u27 Z954 27),Z4500,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1819,Z5849,Z1819,Z1819⟩,⟨(R u101 Z2732 101),(R Z6761 u10 10),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3645,(R (R (R Z7345 u13 13) u30 30) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3990 u8 8),(R (R Z7696 u30 30) u128 128),(R u1 Z101 1)⟩,⟨Z1230,Z4668,Z1230,Z1230⟩,⟨(R u108 Z2158 108),Z6114,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2940 121),(R (R Z6922 u6 6) u13 13),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z429 u10 10) u13 13),Z4210,(R (R Z429 u10 10) u13 13),(R (R Z429 u10 10) u13 13)⟩,⟨(R u91 Z1390 91),(R Z4885 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2388,(R Z6358 u30 30),Z2388,Z2388⟩,⟨Z3202,(R (R Z7057 u13 13) u30 30),Z3202,Z3202⟩⟩,⟨⟨(R Z771 u80 80),Z4370,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1590 91),Z5581,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2592,Z6583,Z2592,Z2592⟩,⟨Z3386,(R (R Z7229 u10 10) u24 24),Z3386,Z3386⟩⟩,⟨⟨(R (R Z1012 u24 24) u52 52),Z4532,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,⟨(R u37 Z1879 37),Z5976,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2791,(R Z6798 u104 104),Z2791,Z2791⟩,⟨Z3716,(R Z7389 u13 13),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4020 u8 8),Z7738,(R Z167 u8 8)⟩,⟨Z1246,Z4698,Z1246,Z1246⟩,⟨Z2207,Z6160,Z2207,Z2207⟩,⟨(R u121 Z2973 121),(R (R (R Z6971 u6 6) u24 24) u30 30),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z510 u78 78),Z4256,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1422 91),Z5251,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2429,(R Z6454 u24 24),Z2429,Z2429⟩,⟨Z3251,(R (R Z7110 u24 24) u104 104),Z3251,Z3251⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4410,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5735,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2675 116),(R Z6713 u6 6),(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3517,(R Z7254 u10 10),Z3517,Z3517⟩⟩,⟨⟨Z1032,Z4568,Z1032,Z1032⟩,⟨(R u101 Z1902 101),Z6021,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2813,(R Z6836 u30 30),Z2813,Z2813⟩,⟨Z3776,Z7522,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3833,(R (R Z7641 u24 24) u30 30),(R u65 Z25 65)⟩,⟨Z1138,Z4610,Z1138,Z1138⟩,⟨(R u101 Z1997 101),(R Z6061 u6 6),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2854,(R Z6877 u128 128),Z2854,Z2854⟩⟩,⟨⟨Z296,Z4066,(R Z7809 u104 104),Z296⟩,⟨(R (R Z1330 u10 10) u30 30),(R Z4787 u8 8),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨(R u108 Z2268 108),(R Z6222 u10 10),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7000 u6 6) u128 128),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z593,Z4296,Z593,Z593⟩,⟨Z1528,Z5402,Z1528,Z1528⟩,⟨(R u121 Z2519 121),(R Z6497 u30 30),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3276,Z7142,Z3276,Z3276⟩⟩,⟨⟨Z924,Z4462,Z924,Z924⟩,⟨Z1773,Z5805,Z1773,Z1773⟩,⟨(R u116 Z2696 116),(R Z6740 u104 104),(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3591,(R Z7317 u13 13),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R (R (R Z7666 u24 24) u104 104) u128 128),(R u65 Z64 65)⟩,⟨Z1181,Z4648,Z1181,Z1181⟩,⟨(R u121 Z2100 121),(R Z6091 u6 6),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2916 57),(R (R (R Z6905 u6 6) u10 10) u24 24),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z352,Z4106,Z352,Z352⟩,⟨(R u27 Z1377 27),(R Z4861 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2320 101),(R Z6258 u13 13),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3138 121),(R Z7039 u10 10),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z732 16),Z4336,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u27 Z1554 27),Z5492,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2571 116),(R Z6538 u104 104),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3327,(R (R Z7186 u10 10) u13 13),Z3327,Z3327⟩⟩,⟨⟨(R u91 Z971 91),Z4508,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5869,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2748 u85 85),(R (R Z6767 u13 13) u24 24),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3663,(R Z7353 u13 13),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3996 u8 8),(R Z7703 u30 30),(R u65 Z118 65)⟩,⟨Z1234,Z4674,Z1234,Z1234⟩,⟨Z2170,(R Z6126 u30 30),Z2170,Z2170⟩,⟨(R u121 Z2944 121),(R (R Z6929 u6 6) u13 13),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4226,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1394,(R Z4892 u8 8),Z1394,Z1394⟩,⟨Z2403,Z6368,Z2403,Z2403⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z7065 u13 13),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R Z775 u80 80),Z4382,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1597 91),Z5616,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2615 u52 52),Z6596,(R Z2615 u52 52),(R Z2615 u52 52)⟩,⟨Z3410,(R (R Z7236 u10 10) u24 24),Z3410,Z3410⟩⟩,⟨⟨Z1016,Z4540,Z1016,Z1016⟩,⟨(R u101 Z1889 101),(R Z5988 u30 30),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2797,(R (R Z6818 u24 24) u30 30),Z2797,Z2797⟩,⟨Z3722,(R Z7502 u24 24),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z184,(R Z4028 u8 8),(R Z7745 u104 104),Z184⟩,⟨Z1250,Z4706,Z1250,Z1250⟩,⟨(R u108 Z2252 108),(R (R Z6170 u10 10) u13 13),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2977 121),(R (R Z6977 u6 6) u24 24),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u27 Z528 27),Z4264,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1426 91),Z5294,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2435,(R Z6459 u24 24),Z2435,Z2435⟩,⟨(R Z3258 u128 128),(R (R Z7117 u24 24) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4418,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5749,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2679 116),(R (R Z6719 u6 6) u24 24),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3524,(R Z7262 u10 10),Z3524,Z3524⟩⟩,⟨⟨Z1036,Z4578,Z1036,Z1036⟩,⟨(R u101 Z1938 101),(R (R Z6034 u6 6) u10 10),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2824,(R Z6840 u104 104),Z2824,Z2824⟩,⟨Z3787,Z7529,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3841,(R Z7647 u24 24),(R u65 Z29 65)⟩,⟨(R Z1142 u85 85),Z4620,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2028,(R Z6065 u6 6),Z2028,Z2028⟩,⟨Z2858,(R Z6887 u6 6),Z2858,Z2858⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4074,(R (R Z7816 u104 104) u128 128),(R (R Z321 u5 5) u8 8)⟩,⟨Z1347,(R Z4806 u8 8),Z1347,Z1347⟩,⟨(R u108 Z2272 108),(R Z6237 u13 13),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z7007 u6 6),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u108 Z606 108),Z4304,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1535,Z5429,Z1535,Z1535⟩,⟨Z2537,(R Z6514 u30 30),Z2537,Z2537⟩,⟨Z3280,Z7164,Z3280,Z3280⟩⟩,⟨⟨Z931,Z4470,Z931,Z931⟩,⟨Z1801,Z5816,Z1801,Z1801⟩,⟨Z2700,(R (R Z6748 u10 10) u13 13),Z2700,Z2700⟩,⟨Z3620,(R (R Z7333 u13 13) u24 24),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3887,(R Z7685 u24 24),(R u65 Z68 65)⟩,⟨Z1193,Z4656,Z1193,Z1193⟩,⟨Z2117,(R Z6095 u6 6),Z2117,Z2117⟩,⟨(R u121 Z2930 121),(R (R (R Z6909 u6 6) u10 10) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z391,Z4114,Z391,Z391⟩,⟨(R u91 Z1381 91),(R Z4866 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 (R u14 Z2336 14) 46),(R (R Z6264 u13 13) u104 104),(R u46 (R u14 Z2336 14) 46),(R u46 (R u14 Z2336 14) 46)⟩,⟨(R u121 Z3149 121),(R Z7044 u10 10),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z744,Z4354,Z744,Z744⟩,⟨(R u27 Z1565 27),Z5506,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2579 116),Z6558,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3341,(R Z7205 u10 10),Z3341,Z3341⟩⟩,⟨⟨(R u91 Z980 91),Z4516,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1848,(R Z5955 u6 6),Z1848,Z1848⟩,⟨Z2771,(R (R Z6771 u13 13) u104 104),Z2771,Z2771⟩,⟨Z3670,(R Z7360 u13 13),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4004 u8 8),(R (R Z7710 u30 30) u104 104),(R u65 Z129 65)⟩,⟨Z1238,Z4682,Z1238,Z1238⟩,⟨(R Z2193 u44 44),Z6132,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2948 57),(R (R Z6948 u6 6) u30 30),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z488,Z4240,Z488,Z488⟩,⟨(R u27 Z1398 27),(R Z4901 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2411,Z6395,Z2411,Z2411⟩,⟨Z3219,Z7086,Z3219,Z3219⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4394,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u16 Z1625 16),Z5688,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u116 Z2621 116),(R Z6622 u104 104),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3489,(R (R (R Z7240 u10 10) u30 30) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u116 Z1022 116),Z4548,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1893 101),Z5994,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2803,(R Z6824 u24 24),Z2803,Z2803⟩,⟨Z3746,(R Z7509 u24 24),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z189,(R Z4036 u8 8),(R Z7762 u128 128),Z189⟩,⟨Z1254,Z4714,Z1254,Z1254⟩,⟨(R u108 Z2256 108),(R (R Z6185 u10 10) u24 24),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2981 121),(R (R Z6982 u6 6) u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4272,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1430 91),Z5354,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2443,(R Z6474 u24 24),Z2443,Z2443⟩,⟨Z3263,(R Z7123 u30 30),Z3263,Z3263⟩⟩,⟨⟨(R u65 Z872 65),Z4428,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1726,Z5760,Z1726,Z1726⟩,⟨(R u116 Z2683 116),(R (R Z6723 u6 6) u104 104),(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3540,(R (R Z7269 u10 10) u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z4586,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1959 37),(R (R Z6040 u6 6) u13 13),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2831,(R Z6847 u128 128),Z2831,Z2831⟩,⟨Z3810,Z7537,Z3810,Z3810⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39454 ok39454)
