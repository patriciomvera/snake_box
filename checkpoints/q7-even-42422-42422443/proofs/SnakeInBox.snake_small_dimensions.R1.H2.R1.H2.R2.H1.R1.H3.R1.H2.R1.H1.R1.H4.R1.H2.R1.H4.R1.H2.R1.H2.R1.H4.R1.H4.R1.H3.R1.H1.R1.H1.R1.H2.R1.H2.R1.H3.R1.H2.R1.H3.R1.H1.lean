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
private def s36793 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457321) (lf 7231862351899992031258) (lf 57349)) (node (lf 31338833158153) (lf 1080971124227833896) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412634141899923931268) (lf 8855148809891132719132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711983273) (lf 2023552) (lf 16711983273) (lf 16711983273))) (node (node (lf 110511187370119) (lf 3277151) (lf 8781496945983028166692) (lf 110511187370119)) (node (lf 131403384938639) (lf 1035930178205564986) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966972615) (lf 9150666010240467468316) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 8191047997842755108872) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840614172431630340) (lf 109960827592776) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564857) (lf 1035945571368353878) (lf 1564857) (lf 1564857)) (node (lf 15101239449) (lf 9298276011418640646208) (lf 15101239449) (lf 15101239449)) (node (lf 974951) (lf 129751768203276) (lf 974951) (lf 974951))) (node (node (lf 103914386137229) (lf 963856091493089308) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107741) (lf 1134993977180651550) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 1112511163147206668) (lf 1843297) (lf 1843297)) (node (lf 70927023808625) (lf 8191093037137563779086) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1335443) (lf 3408183) (lf 122056797306916) (lf 1335443)) (node (lf 12416589993) (lf 954870335063883822) (lf 12416589993) (lf 12416589993)) (node (lf 40136939708425) (lf 7822203199355556839452) (lf 40136939708425) (lf 40136939708425)) (node (lf 8255299691) (lf 846773490995847216) (lf 8255299691) (lf 8255299691))) (node (node (lf 1946263557) (lf 3260783) (lf 8707755012281399296048) (lf 1946263557)) (node (lf 62126769446953) (lf 1008913531800387648) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430150867) (lf 8855274917277769089064) (lf 14430150867) (lf 14430150867)) (node (lf 16175177905) (lf 8707601867903835865096) (lf 16175177905) (lf 16175177905))) (node (node (lf 5838675991) (lf 138548129915004) (lf 5838675991) (lf 5838675991)) (node (lf 3825639465) (lf 1117015865977405536) (lf 3825639465) (lf 3825639465)) (node (lf 6376087579) (lf 9150621006130030886998) (lf 6376087579) (lf 6376087579)) (node (lf 8523833435) (lf 7231970430594467725324) (lf 8523833435) (lf 8523833435))) (node (node (lf 999886538786652302) (lf 756691608145297438) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564735) (lf 1116988374764159022) (lf 1564735) (lf 1564735)) (node (lf 13134604257418382426180) (lf 792714906264010772) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 116061638510497148659695712) (lf 999877188910710798) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 129754989428796) (lf 11074084997)) (node (lf 499725) (lf 1144021519413788718) (lf 499725) (lf 499725)) (node (lf 1486246157188972610) (lf 7379535384781250838556) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 139104396091621) (lf 1112511166905303108) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 113810124972175) (lf 3449251) (lf 108860241739846) (lf 113810124972175)) (node (lf 8855301943827497287824) (lf 1008916277022687304) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1745093) (lf 9150666020136072118318) (lf 1745093) (lf 1745093)) (node (lf 2023603) (lf 891787501600555016) (lf 2023603) (lf 2023603))) (node (node (lf 10268893321) (lf 878307490654584856) (lf 10268893321) (lf 10268893321)) (node (lf 12416524441) (lf 1080990367493259366) (lf 12416524441) (lf 12416524441)) (node (lf 16980385949) (lf 738665109102297096) (lf 16980385949) (lf 16980385949)) (node (lf 114852675792889672658419772) (lf 76974404534284) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6778331173) (lf 1008913529518686238) (lf 6778331173) (lf 6778331173)) (node (lf 12819226783) (lf 1026930675867746376) (lf 12819226783) (lf 12819226783)) (node (lf 134706081079493) (lf 11006828580) (lf 134706081079493) (lf 134706081079493)) (node (lf 3326217) (lf 122055723565076) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3244369) (lf 15972810832) (lf 13355786375)) (node (lf 7449485359) (lf 1080962875944468532) (lf 7449485359) (lf 7449485359)) (node (lf 1679557) (lf 8265096193911231774748) (lf 1679557) (lf 1679557)) (node (lf 110621361578709332567638062) (lf 76974940848136) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1204243) (lf 83572548526104) (lf 1204243) (lf 1204243)) (node (lf 93091568007182266614972436) (lf 1026937272601968724) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430134471) (lf 8265042167208377647162) (lf 14430134471) (lf 14430134471)) (node (lf 7852564565) (lf 81373255860236) (lf 7852564565) (lf 7852564565))) (node (node (lf 8043618172539944263818) (lf 1143997877564981272) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738222026781) (lf 1144050657881211000) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825364451359) (lf 9395658764) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023726655) (lf 693632413309550606) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 6912548903) (lf 878304193193394216) (lf 6912548903) (lf 6912548903)) (node (lf 565315) (lf 1144052853481914492) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 13288529990) (lf 15503777959) (lf 15503777959)) (node (lf 3424537) (lf 8707754996888236507156) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 8191201130125690634266) (lf 1106053)) (node (lf 10920688686960707141640) (lf 1135014319756378152) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 56630687899719) (lf 6641584557038233780252) (lf 56630687899719) (lf 56630687899719)) (node (lf 16174882985) (lf 882803944261713956) (lf 16174882985) (lf 16174882985))) (node (node (lf 110511187435657) (lf 3514795) (lf 891802891542118436) (lf 110511187435657)) (node (lf 1071953480082833550) (lf 1116999922454822970) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14966972559) (lf 9372080982320913285148) (lf 14966972559) (lf 14966972559)) (node (lf 70926084202577) (lf 107761266884616) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 117108525703317) (lf 117657408987222) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564851) (lf 1117010368419266646) (lf 1564851) (lf 1564851)) (node (lf 16711950537) (lf 9371909869724328706120) (lf 16711950537) (lf 16711950537)) (node (lf 2023655) (lf 6936714439023520940044) (lf 2023655) (lf 2023655))) (node (node (lf 846763051944411276) (lf 1026906486276390940) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 103916399665309) (lf 837761899331797032) (lf 103916399665309) (lf 103916399665309)) (node (lf 1859683) (lf 98415686975500) (lf 1859683) (lf 1859683)) (node (lf 70927023743041) (lf 8191147080333092323342) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1089541) (lf 3522871) (lf 103365904662576) (lf 1089541)) (node (lf 385059) (lf 1008913530592428078) (lf 385059) (lf 385059)) (node (lf 1477224663142137864) (lf 9150368772665060474908) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16846266603) (lf 891809491229130800) (lf 16846266603) (lf 16846266603))) (node (node (lf 7526974222789667537028) (lf 3375473) (lf 7305793462074738245692) (lf 7526974222789667537028)) (node (lf 132503030849705) (lf 1035935129564659776) (lf 132503030849705) (lf 132503030849705)) (node (lf 1744981) (lf 8265006128515753967656) (lf 1744981) (lf 1744981)) (node (lf 958547) (lf 7305703361494888349704) (lf 958547) (lf 958547))) (node (node (lf 14429659287) (lf 702645114081869848) (lf 14429659287) (lf 14429659287)) (node (lf 4362543129) (lf 1144037463741677664) (lf 4362543129) (lf 4362543129)) (node (lf 1794259) (lf 9150666047623862812768) (lf 1794259) (lf 1794259)) (node (lf 16980599003) (lf 846753704350023692) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191210140077751713934) (lf 810734803673841694) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341807) (lf 864790094165835828) (lf 4228341807) (lf 4228341807)) (node (lf 13134604257418382180388) (lf 10335182874) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3227907) (lf 1062927585975828494) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 13153992772) (lf 13221601413)) (node (lf 3288637453) (lf 878307492533633076) (lf 3288637453) (lf 3288637453)) (node (lf 1925325) (lf 8855274910680699322396) (lf 1925325) (lf 1925325)) (node (lf 1080994218402152652) (lf 135802974240838) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7600842271574581174410) (lf 3187075) (lf 129750962896976) (lf 7600842271574581174410)) (node (lf 483379) (lf 1080973871060746312) (lf 483379) (lf 483379)) (node (lf 14295802005) (lf 8264979113515059462196) (lf 14295802005) (lf 14295802005)) (node (lf 1859795) (lf 8707863076682223829000) (lf 1859795) (lf 1859795))) (node (node (lf 828746454143238280) (lf 963853892469833752) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094124059) (lf 1135033563021803622) (lf 4094124059) (lf 4094124059)) (node (lf 1135030266031145116) (lf 846751500763291656) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 14020102025498824900668) (lf 1062926486464200716) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 125906229436579) (lf 1080971123556745246) (lf 125906229436579) (lf 125906229436579)) (node (lf 1581121) (lf 1008923973939626070) (lf 1581121) (lf 1581121)) (node (lf 9003074083391570215076) (lf 11812134960) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293453) (lf 6493992585651732906004) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355901063) (lf 3375445) (lf 14899216478) (lf 13355901063)) (node (lf 61026184060943) (lf 1135006071473012788) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679501) (lf 8265105201110486532124) (lf 1679501) (lf 1679501)) (node (lf 132507192058063) (lf 7305541231908302716936) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403111059) (lf 86871083409438) (lf 10403111059) (lf 10403111059)) (node (lf 134702859460757) (lf 1080980468130512980) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798001593970114710) (lf 9150666026733141884986) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114405) (lf 6493947545257412608012) (lf 16712114405) (lf 16712114405))) (node (node (lf 15944730714125) (lf 878294296783290396) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860085) (lf 783712106733486108) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424664121374) (lf 806234502648332300) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 115457101795695841518534718) (lf 107761669537806) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11342766215) (lf 900827139132686376) (lf 11342766215) (lf 11342766215)) (node (lf 1728707) (lf 8412417942723020161048) (lf 1728707) (lf 1728707)) (node (lf 15504023753) (lf 2023504) (lf 15504023753) (lf 15504023753)) (node (lf 3162395) (lf 8781650059574266019860) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 8191246166121964421146) (lf 1597573)) (node (lf 92919941079177) (lf 878300895061114926) (lf 92919941079177) (lf 92919941079177)) (node (lf 127008023060679) (lf 8264898035527627112476) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080990369708572840) (lf 90165322604580) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 7379454313395251101828) (lf 3506533) (lf 90168544067620) (lf 7379454313395251101828)) (node (lf 3288719401) (lf 1144021520219095098) (lf 3288719401) (lf 3288719401)) (node (lf 1513262256791076936) (lf 9371846796239801221150) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 70926084186161) (lf 129751499767816) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 6641530511650192507012) (lf 125353990381668) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564823) (lf 1144031966183538774) (lf 1564823) (lf 1564823)) (node (lf 1117015867253227720) (lf 9371981927318366765128) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 13872528070710259515448) (lf 8191093036038052151308) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10551960982613777399830) (lf 1080949681804935196) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139101174472861) (lf 1026913083681701928) (lf 139101174472861) (lf 139101174472861)) (node (lf 15772475619) (lf 738668407637180430) (lf 15772475619) (lf 15772475619)) (node (lf 70926889590849) (lf 8707709957593427836942) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 122057602613296) (lf 4630585349)) (node (lf 1342130966965370914) (lf 1035935128356700206) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 13490512009) (lf 7084360458003596869660) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 135801497845808) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3391859) (lf 8707755023276515573828) (lf 1171471)) (node (lf 106114751733905) (lf 1116999922857476160) (lf 106114751733905) (lf 106114751733905)) (node (lf 1531270608053633044) (lf 8486466136592473571368) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 111830139851395718072385586) (lf 7305793433487435923464) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7895918115861830975622) (lf 878294296514854936) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639513) (lf 1080989267981631588) (lf 8120639513) (lf 8120639513)) (node (lf 16846151899) (lf 9298276037806919712880) (lf 16846151899) (lf 16846151899)) (node (lf 17114816699) (lf 8707745985290935238668) (lf 17114816699) (lf 17114816699))) (node (node (lf 811043) (lf 864777999202385950) (lf 811043) (lf 811043)) (node (lf 8523341871) (lf 954865385248292922) (lf 8523341871) (lf 8523341871)) (node (lf 130307497681093) (lf 738675004706947098) (lf 130307497681093) (lf 130307497681093)) (node (lf 3449251) (lf 8707556838504631844884) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 3162443) (lf 13154385988) (lf 1105927)) (node (lf 7315267597) (lf 954870335466537012) (lf 7315267597) (lf 7315267597)) (node (lf 1925327) (lf 7822284264148849655836) (lf 1925327) (lf 1925327)) (node (lf 1957999) (lf 108863664685126) (lf 1957999) (lf 1957999))) (node (node (lf 97316511015049) (lf 3416479) (lf 97316511015049) (lf 97316511015049)) (node (lf 1532083) (lf 1135017066589290568) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 8855301945472603127860) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 6493893502061884063756) (lf 2007157) (lf 2007157))) (node (node (lf 10404224882845128286226) (lf 1026927927625547800) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 855787295844221082) (lf 1117024662070427760) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1826911) (lf 891811141637423112) (lf 1826911) (lf 1826911)) (node (lf 16980549869) (lf 6493920524759159963662) (lf 16980549869) (lf 16980549869))) (node (node (lf 1026919682362613922) (lf 1135014319085289502) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 106115557171377) (lf 1080989264559079524) (lf 106115557171377) (lf 106115557171377)) (node (lf 13208400242012121219110) (lf 12617441340) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3244303) (lf 792714903646765076) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40134926082057) (lf 3539285) (lf 7231916400593078714404) (lf 40134926082057)) (node (lf 61026049777679) (lf 864793392365174842) (lf 61026049777679) (lf 61026049777679)) (node (lf 6376005711) (lf 8412724189696705167388) (lf 6376005711) (lf 6376005711)) (node (lf 140203773452463) (lf 78074452492296) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 15944596496403) (lf 95667176431662) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857885867424759956) (lf 1135023663659057236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101255881) (lf 8855337980866691924032) (lf 15101255881) (lf 15101255881)) (node (lf 16980549845) (lf 693631317019148300) (lf 16980549845) (lf 16980549845))) (node (node (lf 1279055281468424212) (lf 878300893853155356) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4362575925) (lf 1026906486611935260) (lf 4362575925) (lf 4362575925)) (node (lf 140202833862815) (lf 882803942651101196) (lf 140202833862815) (lf 140202833862815)) (node (lf 1148555360443678910) (lf 129751902421006) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 11745419399) (lf 963877533915988008) (lf 11745419399) (lf 11745419399)) (node (lf 11953868501719538221060) (lf 9371846792941266337816) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16175128745) (lf 15839158380) (lf 16175128745) (lf 16175128745)) (node (lf 3326235) (lf 107762474844186) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1597575) (lf 3473717) (lf 103365099356196) (lf 1597575)) (node (lf 11879653541) (lf 878307492130979886) (lf 11879653541) (lf 11879653541)) (node (lf 8486466154191170060422) (lf 9371702679952213475356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 1071946878650048548) (lf 1925227) (lf 1925227))) (node (node (lf 1155211) (lf 3457383) (lf 882802289357127728) (lf 1155211)) (node (lf 62125695688745) (lf 954870336271843392) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728595) (lf 9150368779262130241576) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323012656) (lf 6936714436824497684488) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 7822230220957683957892) (lf 131951060148336) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2023575) (lf 1035951072684589152) (lf 2023575) (lf 2023575)) (node (lf 1117015867253129368) (lf 9150666041026793046100) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2039993) (lf 7305703363693911605260) (lf 2039993) (lf 2039993))) (node (node (lf 122608365592731) (lf 1134992877333479452) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298023808194401697948) (lf 837765197866680366) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 59930162520133) (lf 846775145766289422) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926621089889) (lf 8707745986390446866446) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 107764756545596) (lf 4630683653)) (node (lf 892977) (lf 1116999921649516590) (lf 892977) (lf 892977)) (node (lf 13490495625) (lf 8412526031313100505116) (lf 13490495625) (lf 13490495625)) (node (lf 8389501029) (lf 891820490371940420) (lf 8389501029) (lf 8389501029))) (node (node (lf 1216014783430770703) (lf 3252619) (lf 8781713136357328388164) (lf 1216014783430770703)) (node (lf 864788446912512144) (lf 1144021520621748288) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1745107) (lf 8855301942174068244526) (lf 1745107) (lf 1745107)) (node (lf 2007251) (lf 891787498379329544) (lf 2007251) (lf 2007251))) (node (node (lf 1261038683667218452) (lf 878300893584719896) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 16711622837) (lf 1135032463510175844) (lf 16711622837) (lf 16711622837)) (node (lf 16980386011) (lf 2023475) (lf 16980386011) (lf 16980386011)) (node (lf 2072701) (lf 8707754992490189996044) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 954870333990141982) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 1135009370343440442) (lf 17114341567) (lf 17114341567)) (node (lf 15906676901) (lf 1112496870435356698) (lf 15906676901) (lf 15906676901)) (node (lf 3383707) (lf 103364025614356) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764852231) (lf 3293515) (lf 130855172161606) (lf 4764852231)) (node (lf 7315365901) (lf 1026919680415924276) (lf 7315365901) (lf 7315365901)) (node (lf 1925339) (lf 8265042150715703230492) (lf 1925339) (lf 1925339)) (node (lf 61030076833839) (lf 135805658841168) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 792713258540826760) (lf 3383707) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 33538661720085) (lf 963886877818667092) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104422856248672278) (lf 8412670159695316156468) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121131061) (lf 8190993956846249820172) (lf 8121131061) (lf 8121131061))) (node (node (lf 102815008792731) (lf 1116976279800709144) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126004372998078618) (lf 1144046259834699888) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701911) (lf 1062947927477813256) (lf 69825498701911) (lf 69825498701911)) (node (lf 1139548161054703804) (lf 8707529813608332689422) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1026919682362613892) (lf 878297596123529256) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 106115624304816) (lf 1117024658647875696) (lf 106115624304816) (lf 106115624304816)) (node (lf 15504007367) (lf 13154312260) (lf 15504007367) (lf 15504007367)) (node (lf 3277077) (lf 7305793440084505690132) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205152083657170950) (lf 3473751) (lf 8707655926492527198244) (lf 9740205152083657170950)) (node (lf 131403519221927) (lf 954870335869190202) (lf 131403519221927) (lf 131403519221927)) (node (lf 5302181903) (lf 9150611967044938924060) (lf 5302181903) (lf 5302181903)) (node (lf 8855513644349823500462) (lf 81372987424776) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46731190542357) (lf 102264246198330) (lf 46731190542357) (lf 46731190542357)) (node (lf 466983) (lf 1008923973604081750) (lf 466983) (lf 466983)) (node (lf 14430052505) (lf 9150611986836148224064) (lf 14430052505) (lf 14430052505)) (node (lf 16443416757) (lf 107761535320076) (lf 16443416757) (lf 16443416757))) (node (node (lf 10537361557) (lf 878307490923020316) (lf 10537361557) (lf 10537361557)) (node (lf 68723839311901) (lf 963857191340261406) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918371161194654) (lf 891789700019830796) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841401) (lf 6936714440123032567822) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1384489) (lf 1026927928699289640) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 7379409283991684235292) (lf 125908377215173) (lf 125908377215173)) (node (lf 16712081637) (lf 15973376110) (lf 16712081637) (lf 16712081637)) (node (lf 3522847) (lf 129752707727386) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155655) (lf 3506473) (lf 8707601877799440515098) (lf 155655)) (node (lf 31339370061833) (lf 1116985075893731368) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670170696942895236) (lf 9297870667660967264284) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369576617) (lf 792723697793630244) (lf 15369576617) (lf 15369576617))) (node (node (lf 84122371432581) (lf 3318163) (lf 7305793448880598712356) (lf 84122371432581)) (node (lf 131404458745999) (lf 1080966174479351866) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040714439) (lf 9298239962830412316700) (lf 16040714439) (lf 16040714439)) (node (lf 70926084202605) (lf 90169080578056) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 83418980840616371454885892) (lf 109964250185800) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515687) (lf 1080981567642140758) (lf 1515687) (lf 1515687)) (node (lf 16711852233) (lf 9372062987713613070400) (lf 16711852233) (lf 16711852233)) (node (lf 974935) (lf 130851279847436) (lf 974935) (lf 974935))) (node (node (lf 10537312397) (lf 963877533110681628) (lf 10537312397) (lf 10537312397)) (node (lf 106115557187765) (lf 1144001176435408926) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329681) (lf 1062947927746248716) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023808609) (lf 8781388847497343172622) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1597587) (lf 3424567) (lf 129753378816036) (lf 1597587)) (node (lf 11879653513) (lf 963865987097739310) (lf 11879653513) (lf 11879653513)) (node (lf 44535120453641) (lf 7895990175650529263644) (lf 44535120453641) (lf 44535120453641)) (node (lf 909419) (lf 882803945067020336) (lf 909419) (lf 909419))) (node (node (lf 147336437276676) (lf 3285391) (lf 1062946276331094064) (lf 147336437276676)) (node (lf 11216124835161333678120) (lf 1026926277485690944) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14295916691) (lf 9150422822457658785832) (lf 14295916691) (lf 14295916691)) (node (lf 132507124990128) (lf 8781388844198808289288) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 5838725143) (lf 138551552508028) (lf 5838725143) (lf 5838725143)) (node (lf 3825639449) (lf 1135030260728823904) (lf 3825639449) (lf 3825639449)) (node (lf 6107586587) (lf 9150666042126304673878) (lf 6107586587) (lf 6107586587)) (node (lf 8523833403) (lf 7305757406889440149516) (lf 8523833403) (lf 8523833403))) (node (node (lf 999903581552459926) (lf 878294296917508126) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592315) (lf 1135002773273673774) (lf 4362592315) (lf 4362592315)) (node (lf 13134604257418382426148) (lf 882803943187972116) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 116061638510497148122693696) (lf 8707863079980758712334) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 130854501072956) (lf 13221568645)) (node (lf 892989) (lf 837768496066019380) (lf 892989) (lf 892989)) (node (lf 1695949) (lf 7822257242551085383708) (lf 1695949) (lf 1695949)) (node (lf 132507057823949) (lf 1062957276212330564) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 6420178585566483398790) (lf 3473785) (lf 1062958372301406278) (lf 6420178585566483398790)) (node (lf 1080969475564830864) (lf 1008916280780783688) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 2007253) (lf 9372026949020989390894) (lf 2007253) (lf 2007253)) (node (lf 2056419) (lf 1062924286098538504) (lf 2056419) (lf 2056419))) (node (node (lf 10268876937) (lf 900803497686532120) (lf 10268876937) (lf 10268876937)) (node (lf 16711622825) (lf 1117019160754192486) (lf 16711622825) (lf 16711622825)) (node (lf 16980287645) (lf 806234502379896840) (lf 16980287645) (lf 16980287645)) (node (lf 14020102025499227619388) (lf 8707863078881247084556) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 55528894308389) (lf 1026927928028200990) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325167) (lf 1080973871396290632) (lf 17114325167) (lf 17114325167)) (node (lf 134706081079461) (lf 16577232932) (lf 134706081079461) (lf 134706081079461)) (node (lf 3178765) (lf 129752305074196) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134610055) (lf 3260753) (lf 1048656) (lf 10134610055)) (node (lf 26941189316623) (lf 1080971125033140276) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906480325) (lf 8855392004271011168284) (lf 15906480325) (lf 15906480325)) (node (lf 110621361578709332299202606) (lf 6051162634893771505672) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1812111379) (lf 107212585435160) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447589) (lf 1026937276360065108) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967038151) (lf 9298059835337991585850) (lf 14967038151) (lf 14967038151)) (node (lf 7852564533) (lf 6051198665889813790732) (lf 7852564533) (lf 7852564533))) (node (node (lf 8043618171440365453450) (lf 1144021517937393688) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 1144052853146370172) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364418591) (lf 12013633548) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023595583) (lf 90169483231246) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 6912598055) (lf 864783496760524840) (lf 6912598055) (lf 6912598055)) (node (lf 581699) (lf 7084252369413516525592) (lf 581699) (lf 581699)) (node (lf 9076870067985174806694) (lf 16577511494) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473689) (lf 8781541973183208931348) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 7305793443383040573466) (lf 1138821)) (node (lf 10920724715757726105608) (lf 1144006673658003496) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 56630687948871) (lf 6862945485923151052828) (lf 56630687948871) (lf 56630687948871)) (node (lf 16711753897) (lf 1112496871106445348) (lf 16711753897) (lf 16711753897))) (node (node (lf 110512261177481) (lf 3375461) (lf 8707755005684329529380) (lf 110512261177481)) (node (lf 1071961176731410574) (lf 1135009370007896122) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16040714383) (lf 6420223629252828135454) (lf 16040714383) (lf 16040714383)) (node (lf 70926084202545) (lf 108860778528776) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 99516071190661) (lf 117660831580246) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466535) (lf 1135024763170685014) (lf 1466535) (lf 1466535)) (node (lf 15101141145) (lf 8855446071655795523656) (lf 15101141145) (lf 15101141145)) (node (lf 2023639) (lf 7231862344203410636812) (lf 2023639) (lf 2023639))) (node (node (lf 1302559) (lf 1026927927893983260) (lf 1302559) (lf 1302559)) (node (lf 139100906021045) (lf 864783497096069160) (lf 139100906021045) (lf 139100906021045)) (node (lf 6913040483) (lf 135799082319884) (lf 6913040483) (lf 6913040483)) (node (lf 70927023611969) (lf 8707655914397899292686) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 872488965) (lf 3359035) (lf 107763951239216) (lf 872488965)) (node (lf 483375) (lf 1026916381881040942) (lf 483375) (lf 483375)) (node (lf 13490512069) (lf 9297942725255005323292) (lf 13490512069) (lf 13490512069)) (node (lf 16040943843) (lf 1112497971423395888) (lf 16040943843) (lf 16040943843))) (node (node (lf 918813498284261508) (lf 3457393) (lf 8707746011679214305340) (lf 918813498284261508)) (node (lf 106114751783057) (lf 1080969473014235200) (lf 106114751783057) (lf 106114751783057)) (node (lf 46734814781461) (lf 9150449844055423057960) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007715) (lf 792708306576998408) (lf 1007715) (lf 1007715))) (node (node (lf 10671546515) (lf 878287699444989976) (lf 10671546515) (lf 10671546515)) (node (lf 8120705081) (lf 1035953267949748324) (lf 8120705081) (lf 8120705081)) (node (lf 2056411) (lf 9372026976508780085344) (lf 2056411) (lf 2056411)) (node (lf 16980598971) (lf 7305793435686459179020) (lf 16980598971) (lf 16980598971))) (node (node (lf 1335331) (lf 878300893987373086) (lf 1335331) (lf 1335331)) (node (lf 4228341791) (lf 900818891184865332) (lf 4228341791) (lf 4228341791)) (node (lf 15906676963) (lf 12013748250) (lf 15906676963) (lf 15906676963)) (node (lf 3318163) (lf 84672327663636) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3227975) (lf 122058944790596) (lf 11074183301)) (node (lf 7315267621) (lf 900818890849321012) (lf 7315267621) (lf 7315267621)) (node (lf 1679499) (lf 9150422815860589019164) (lf 1679499) (lf 1679499)) (node (lf 1135039063399416012) (lf 1062958375723958342) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 7600842271574514024582) (lf 3219847) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 417827) (lf 1080973874818842696) (lf 417827) (lf 417827)) (node (lf 16443416773) (lf 9150422829054728552500) (lf 16443416773) (lf 16443416773)) (node (lf 1859763) (lf 8781713103371979554824) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 1008889888743620632) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 1144040758518464614) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266031079580) (lf 846775145363636232) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 16980599021) (lf 1071933685718958092) (lf 16980599021) (lf 16980599021))) (node (node (lf 125906229469349) (lf 1116979578335592478) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862567473) (lf 1135024763506229334) (lf 70922862567473) (lf 70922862567473)) (node (lf 1892455) (lf 16577331248) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 6936714443421567451156) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13356032135) (lf 3391829) (lf 130857722298476) (lf 13356032135)) (node (lf 3154436111) (lf 1135014320561684532) (lf 3154436111) (lf 3154436111)) (node (lf 15906480269) (lf 8855401011470265925660) (lf 15906480269) (lf 15906480269)) (node (lf 132507192058031) (lf 630578719991365640) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161240211) (lf 107212988088350) (lf 14161240211) (lf 14161240211)) (node (lf 134702322458773) (lf 1080980471888609364) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101255893) (lf 9298239979323086733370) (lf 15101255893) (lf 15101255893)) (node (lf 16712114389) (lf 7231817308207136849932) (lf 16712114389) (lf 16712114389))) (node (node (lf 33537051025429) (lf 783712106397941788) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124061) (lf 837755302262030364) (lf 4094124061) (lf 4094124061)) (node (lf 105785658228184424395685918) (lf 806241099718197260) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 140204578824415) (lf 108861181181966) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 15503532199) (lf 954855489308098600) (lf 15503532199) (lf 15503532199)) (node (lf 1859779) (lf 7084360455804573614104) (lf 1859779) (lf 1859779)) (node (lf 15504023721) (lf 14899634270) (lf 15504023721) (lf 15504023721)) (node (lf 3195163) (lf 90170288537626) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1138823) (lf 3309873) (lf 8781541976481743814682) (lf 1138823)) (node (lf 11342766245) (lf 837765197531136046) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489772093634) (lf 8855193845887406506012) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117019166727536808) (lf 98417297195044) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 7379454317793297612932) (lf 3539301) (lf 7231970450385677025328) (lf 7379454317793297612932)) (node (lf 4362477615) (lf 900825487919087680) (lf 4362477615) (lf 4362477615)) (node (lf 1513271052884099144) (lf 9150666011339979096094) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 62129722499121) (lf 130851011411976) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7822122132367603810436) (lf 125357412974692) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2023615) (lf 1026943869671735392) (lf 2023615) (lf 2023615)) (node (lf 1008923978503880856) (lf 9372026963314640552008) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1693419988264583224) (lf 8707601870102859120652) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10551960982613777367054) (lf 1080971123422527516) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 139100905971869) (lf 1116985076229275688) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504007331) (lf 806234502782550030) (lf 15504007331) (lf 15504007331)) (node (lf 70926889525345) (lf 8781496933888400261134) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 129754184122416) (lf 1409392645)) (node (lf 401445) (lf 1080959577409585198) (lf 401445) (lf 401445)) (node (lf 13490512009) (lf 7379508363183486566428) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930661) (lf 882808889044140092) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 25840603750407) (lf 3473779) (lf 8781541999571487998020) (lf 25840603750407)) (node (lf 132504104607913) (lf 1135012668542779456) (lf 132504104607913) (lf 132504104607913)) (node (lf 1531287650685304852) (lf 8855446054063609479208) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2023669) (lf 8191237149027105013768) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 783709907374686232) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 1117018061242564708) (lf 12953526453) (lf 12953526453)) (node (lf 14967070875) (lf 9372063014101892137072) (lf 14967070875) (lf 14967070875)) (node (lf 16846250171) (lf 8781532961585907662860) (lf 16846250171) (lf 16846250171))) (node (node (lf 11208532131) (lf 878307491057238046) (lf 11208532131) (lf 11208532131)) (node (lf 12953575611) (lf 1008908580776837178) (lf 12953575611) (lf 12953575611)) (node (lf 130307497681061) (lf 806234503587856410) (lf 130307497681061) (lf 130307497681061)) (node (lf 3482023) (lf 8781343814799604269076) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006706695) (lf 3195211) (lf 13288210502) (lf 1006706695)) (node (lf 4093943821) (lf 963869285632622644) (lf 4093943821) (lf 4093943821)) (node (lf 1695883) (lf 8412580074508629049372) (lf 1695883) (lf 1695883)) (node (lf 69826572574823) (lf 135802974634054) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 97316510998665) (lf 3441021) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466531) (lf 1135017070347386952) (lf 1466531) (lf 1466531)) (node (lf 52232641470535) (lf 9150449850652492824628) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389599349) (lf 6936615359831718608908) (lf 8389599349) (lf 8389599349))) (node (node (lf 10404368998033204142098) (lf 1035911486507892760) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126004373065261234) (lf 1135039056821846128) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690034775) (lf 1112497968739041288) (lf 53332690034775) (lf 53332690034775)) (node (lf 139104664527037) (lf 6936642382528994508814) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1026913085091496068) (lf 1144001176099864606) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 869299194305118384) (lf 1117018061578109028) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13208400238163494748198) (lf 16577429564) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3293455) (lf 7231970434992514236436) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740061028098481635332) (lf 3359063) (lf 7305703376888051138596) (lf 9740061028098481635332)) (node (lf 61027123585039) (lf 878307492936286266) (lf 61027123585039) (lf 61027123585039)) (node (lf 7449747535) (lf 9150593952646429409308) (lf 7449747535) (lf 7449747535)) (node (lf 140203773255855) (lf 7231763262812585050120) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 46730922074131) (lf 107214061830190) (lf 46730922074131) (lf 46730922074131)) (node (lf 9002839869819446395028) (lf 1135023667417153620) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950551) (lf 8265096213702441074752) (lf 16711950551) (lf 16711950551)) (node (lf 16980549813) (lf 90169349013516) (lf 16980549813) (lf 16980549813))) (node (node (lf 1279055281468424204) (lf 837755301926486044) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 35738221977629) (lf 1116978479159509020) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699579551) (lf 1112496869495832588) (lf 140202699579551) (lf 140202699579551)) (node (lf 1148555360443547838) (lf 130851414065166) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 15503581351) (lf 1008898684836642856) (lf 15503581351) (lf 15503581351)) (node (lf 11953940559313576148996) (lf 9372026936926361485336) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16711999689) (lf 15838666860) (lf 16711999689) (lf 16711999689)) (node (lf 3490077) (lf 108861986488346) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204363) (lf 3506485) (lf 107763145932836) (lf 1204363)) (node (lf 101716168319113) (lf 900815592314437678) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486466157489704943750) (lf 6641611578635998052380) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449976939) (lf 1112519960850972708) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171595) (lf 3506535) (lf 8191237171017337569328) (lf 1171595)) (node (lf 62126769446959) (lf 963875882702389312) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167571) (lf 9371729708147047514152) (lf 5839167571) (lf 5839167571)) (node (lf 16175194349) (lf 7231862342004387381256) (lf 16175194349) (lf 16175194349))) (node (node (lf 7822230220957885309060) (lf 131954482741360) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361316282518) (lf 1080987065200279648) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867118911640) (lf 9298239993616737894484) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2056315) (lf 792710505600253964) (lf 2056315) (lf 2056315))) (node (node (lf 122606218043535) (lf 1135014318951071772) (lf 122606218043535) (lf 122606218043535)) (node (lf 1135012671898730652) (lf 864786795630952494) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 64328745918533) (lf 9932529684) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926621089857) (lf 8781532962685419290638) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 108864268189756) (lf 4630814725)) (node (lf 499749) (lf 1135002772938129454) (lf 499749) (lf 499749)) (node (lf 1646729) (lf 8855247889082935050268) (lf 1646729) (lf 1646729)) (node (lf 13429788193594314408036) (lf 1112497972765573188) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9961593105864873598982) (lf 3375481) (lf 1071964472044535876) (lf 9961593105864873598982)) (node (lf 1080969475564880040) (lf 954873081494143048) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14295916741) (lf 8265042160611307880494) (lf 14295916741) (lf 14295916741)) (node (lf 2007219) (lf 8191246156226359771144) (lf 2007219) (lf 2007219))) (node (node (lf 10330428896601853558792) (lf 837753102903230488) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526441) (lf 1144039659006836836) (lf 12953526441) (lf 12953526441)) (node (lf 16980386005) (lf 806221308240166920) (lf 16980386005) (lf 16980386005)) (node (lf 70926889607277) (lf 8781541968785162420236) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 2751766563) (lf 963857191004717086) (lf 2751766563) (lf 2751766563)) (node (lf 12819325103) (lf 1144016569598197818) (lf 12819325103) (lf 12819325103)) (node (lf 16443547845) (lf 1112511164086730778) (lf 16443547845) (lf 16443547845)) (node (lf 3178761) (lf 107762072190996) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3342667) (lf 13288603718) (lf 9597689991)) (node (lf 11068532865974057336844) (lf 1026927929504596020) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 1794187) (lf 8855337961075482624028) (lf 1794187) (lf 1794187)) (node (lf 69826438291503) (lf 12013535312) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 96766755192972) (lf 3408255) (lf 96766755192972) (lf 96766755192972)) (node (lf 93089501971846011145191444) (lf 963886881576763476) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12618104419007622332438) (lf 9371954894725486215220) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566565) (lf 8707502790911056789516) (lf 8389566565) (lf 8389566565))) (node (node (lf 120407194820755) (lf 1116999920173121560) (lf 120407194820755) (lf 120407194820755)) (node (lf 1548349) (lf 1135043454868357240) (lf 1548349) (lf 1548349)) (node (lf 53332690001951) (lf 74775381041160) (lf 53332690001951) (lf 53332690001951)) (node (lf 2089087) (lf 8781316789903305113614) (lf 2089087) (lf 2089087))) (node (node (lf 1368103) (lf 810740301231980584) (lf 1368103) (lf 1368103)) (node (lf 106115624272048) (lf 1144046256412147824) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007335) (lf 16577495108) (lf 15504007335) (lf 15504007335)) (node (lf 3293461) (lf 882786896194338836) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740205152083657170948) (lf 3490135) (lf 7231970443788607258660) (lf 9740205152083657170948)) (node (lf 105015240155279) (lf 1008908580441292858) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449862223) (lf 9298185919634883772444) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762365821102) (lf 7305577260705321746440) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 46732801155093) (lf 107214867136570) (lf 46732801155093) (lf 46732801155093)) (node (lf 417831) (lf 1008923977362178134) (lf 417831) (lf 417831)) (node (lf 16711868569) (lf 9150666030031676768320) (lf 16711868569) (lf 16711868569)) (node (lf 9298276040562678857908) (lf 108861046964236) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 103914386186381) (lf 900805696709787676) (lf 103914386186381) (lf 103914386186381)) (node (lf 4094074909) (lf 1008893187614048286) (lf 4094074909) (lf 4094074909)) (node (lf 9371954918371161129118) (lf 1112497969007476748) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023841393) (lf 7231862345302922264590) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 22542605918217) (lf 1035920282600914984) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377182341) (lf 7895918118056491204636) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175112393) (lf 16577839214) (lf 16175112393) (lf 16175112393)) (node (lf 3375401) (lf 130852219371546) (lf 3375401) (lf 3375401)))))) (node (node (node (node (node (lf 548871) (lf 3522857) (lf 8781442897289941483546) (lf 548871)) (node (lf 89462576903014139050622984) (lf 1116999921246863400) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8412670172895966150788) (lf 9371657643955939688476) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712081609) (lf 846775147242684452) (lf 16712081609) (lf 16712081609))) (node (node (lf 92919001325701) (lf 3342687) (lf 882795692287361060) (lf 92919001325701)) (node (lf 855780697969049742) (lf 1080971125435793466) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 13893165199) (lf 9372026939125384740892) (lf 13893165199) (lf 13893165199)) (node (lf 62129856946257) (lf 96766150443016) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516071190675) (lf 116557897359444) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515671) (lf 1080981571400237142) (lf 1515671) (lf 1515671)) (node (lf 14295834777) (lf 9372081002112122585152) (lf 14295834777) (lf 14295834777)) (node (lf 2040055) (lf 9396289548) (lf 2040055) (lf 2040055))) (node (node (lf 12684861589) (lf 1008892087766876188) (lf 12684861589) (lf 12684861589)) (node (lf 106115557187741) (lf 783718703803252776) (lf 106115557187741) (lf 106115557187741)) (node (lf 193522637217886) (lf 1112518859728715788) (lf 193522637217886) (lf 193522637217886)) (node (lf 70927023808577) (lf 7231916388498450808846) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1597603) (lf 3473719) (lf 130852890460196) (lf 1597603)) (node (lf 12416524425) (lf 963877534318641198) (lf 12416524425) (lf 12416524425)) (node (lf 44535120437257) (lf 8264925057125391384604) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 1112496871911751728) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720901) (lf 3309935) (lf 8781650074967428808752) (lf 86321394720901)) (node (lf 106114751783081) (lf 1026927930309902400) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134419) (lf 9297996775047603634216) (lf 14430134419) (lf 14430134419)) (node (lf 1007733) (lf 738665114269679624) (lf 1007733) (lf 1007733))) (node (node (lf 10268893331) (lf 139647641542782) (lf 10268893331) (lf 10268893331)) (node (lf 8120639541) (lf 1135030264486920288) (lf 8120639541) (lf 8120639541)) (node (lf 8255135771) (lf 9298239994716249522262) (lf 8255135771) (lf 8255135771)) (node (lf 17114833147) (lf 8707709956493916209164) (lf 17114833147) (lf 17114833147))) (node (node (lf 999903581552459918) (lf 783713205909569566) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592303) (lf 1144009972528431150) (lf 4362592303) (lf 4362592303)) (node (lf 13134568224772871192612) (lf 1112496870032703508) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3162371) (lf 8781650056275731136526) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 12617515068) (lf 10000375941)) (node (lf 892941) (lf 878304193998700596) (lf 892941) (lf 892941)) (node (lf 1679555) (lf 8264979100320919928860) (lf 1679555) (lf 1679555)) (node (lf 9298240007368016167116) (lf 1071964475467087940) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7600770206283894702214) (lf 3506553) (lf 1062971565098647632) (lf 7600770206283894702214)) (node (lf 1466419) (lf 1026930679290298440) (lf 1466419) (lf 1466419)) (node (lf 1745045) (lf 9298276001523035996206) (lf 1745045) (lf 1745045)) (node (lf 2056403) (lf 1071931485487497224) (lf 2056403) (lf 2056403))) (node (node (lf 12416393365) (lf 900827138058944536) (lf 12416393365) (lf 12416393365)) (node (lf 16711622809) (lf 1117019164512288870) (lf 16711622809) (lf 16711622809)) (node (lf 1135030266031145164) (lf 792708304630841352) (lf 1135030266031145164) (lf 1135030266031145164)) (node (lf 14020102025499227553852) (lf 999876091680899084) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 6778429477) (lf 1035914785042776094) (lf 6778429477) (lf 6778429477)) (node (lf 17114325151) (lf 1135017066924834888) (lf 17114325151) (lf 17114325151)) (node (lf 130307497435301) (lf 11811577904) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195149) (lf 130851816718356) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208351879) (lf 3293521) (lf 129757271130206) (lf 11208351879)) (node (lf 34637904994319) (lf 1116991672963498036) (lf 34637904994319) (lf 34637904994319)) (node (lf 13758931085) (lf 9150539909450900865052) (lf 13758931085) (lf 13758931085)) (node (lf 132507192090855) (lf 6493884492663606050824) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10403094675) (lf 85771571781660) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 1035944471856726100) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038103) (lf 9371846811632964010042) (lf 14967038103) (lf 14967038103)) (node (lf 7852433461) (lf 7231790286609372577804) (lf 7852433461) (lf 7852433461))) (node (node (lf 8043618172539877081226) (lf 711654512359882780) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094124085) (lf 1144052856904466556) (lf 4094124085) (lf 4094124085)) (node (lf 105785658228184424664186958) (lf 9396215820) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 115457138711704186634747966) (lf 96766553096206) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 11342766243) (lf 878307491728326696) (lf 11342766243) (lf 11342766243)) (node (lf 1614019) (lf 7379400274593406222360) (lf 1614019) (lf 1614019)) (node (lf 16175128805) (lf 655411) (lf 16175128805) (lf 16175128805)) (node (lf 3490073) (lf 1062930883168305172) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 8191237158922709663770) (lf 1204357)) (node (lf 10920724719606218145800) (lf 1144021519011135528) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 98530627489893313900199942) (lf 7084306414808068325404) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664420122824) (lf 891811143516471332) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 6198790635083801870468) (lf 3391845) (lf 891802894763343908) (lf 6198790635083801870468)) (node (lf 1071961176664227982) (lf 1135014320964337722) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192777) (lf 7084360459103108497438) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856716849) (lf 9127460872) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136316053) (lf 123154967126112) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466519) (lf 1135024766928781398) (lf 1466519) (lf 1466519)) (node (lf 16711950489) (lf 9371954905720602493000) (lf 16711950489) (lf 16711950489)) (node (lf 2039929) (lf 7305649320498383061004) (lf 2039929) (lf 2039929))) (node (node (lf 52228882915343) (lf 1035913685531148316) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557138589) (lf 900812294115098664) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504023779) (lf 12013649934) (lf 15504023779) (lf 15504023779)) (node (lf 70926889590897) (lf 8781442890692871716878) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1409359877) (lf 3440955) (lf 108863462883376) (lf 1409359877)) (node (lf 876579) (lf 1026927929101942830) (lf 876579) (lf 876579)) (node (lf 13490512069) (lf 9371729701549977747484) (lf 13490512069) (lf 13490512069)) (node (lf 16846282987) (lf 96762392371248) (lf 16846282987) (lf 16846282987))) (node (node (lf 918820095555379338) (lf 3482023) (lf 8781541995173441486908) (lf 918820095555379338)) (node (lf 132504104607919) (lf 1080971125838446656) (lf 132504104607919) (lf 132504104607919)) (node (lf 64327135043605) (lf 9371810772940340330536) (lf 64327135043605) (lf 64327135043605)) (node (lf 811091) (lf 7231970428395444469768) (lf 811091) (lf 811091))) (node (node (lf 14429642899) (lf 711652313336627224) (lf 14429642899) (lf 14429642899)) (node (lf 3825541145) (lf 1035953271707844708) (lf 3825541145) (lf 3825541145)) (node (lf 1794203) (lf 9150666049822886068324) (lf 1794203) (lf 1794203)) (node (lf 17114816747) (lf 882782498147827724) (lf 17114816747) (lf 17114816747))) (node (node (lf 303139) (lf 837756401438113822) (lf 303139) (lf 303139)) (node (lf 8523341883) (lf 864793392700719162) (lf 8523341883) (lf 8523341883)) (node (lf 15369789637) (lf 10335739930) (lf 15369789637) (lf 15369789637)) (node (lf 3326211) (lf 7231817312605183361044) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 129755526299716) (lf 13221666949)) (node (lf 4094042125) (lf 900827139937992756) (lf 4094042125) (lf 4094042125)) (node (lf 1695939) (lf 9297996768450533867548) (lf 1695939) (lf 1695939)) (node (lf 1135037413930598604) (lf 1112518863621029958) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 79724190736521) (lf 3375485) (lf 79724190736521) (lf 79724190736521)) (node (lf 417811) (lf 1117002668079775816) (lf 417811) (lf 417811)) (node (lf 14295802005) (lf 7822284277342989189172) (lf 14295802005) (lf 14295802005)) (node (lf 1728691) (lf 78074720927756) (lf 1728691) (lf 1728691))) (node (node (lf 32437673631771) (lf 1008913529116033048) (lf 32437673631771) (lf 32437673631771)) (node (lf 105016045559963) (lf 1144040762276560998) (lf 105016045559963) (lf 105016045559963)) (node (lf 1135026967093543068) (lf 882803942382665736) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 139105067180221) (lf 81373390077966) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 125906229436549) (lf 1116999920575774750) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806208975238779568176) (lf 1144031962760986710) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 61029808365639) (lf 12616958003) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162383) (lf 738671708118220820) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7305658333200028598407) (lf 3473749) (lf 15838740588) (lf 7305658333200028598407)) (node (lf 4228243471) (lf 1144013270727770164) (lf 4228243471) (lf 4228243471)) (node (lf 1695823) (lf 9298122869240100470812) (lf 1695823) (lf 1695823)) (node (lf 140203907735727) (lf 8707493781512778776584) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7748434236364146507923) (lf 92368641548328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 1117009265149542484) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711868629) (lf 9372026955618059157562) (lf 16711868629) (lf 16711868629)) (node (lf 16712114357) (lf 8191048000041778364428) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537051025421) (lf 878297595318222876) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107771) (lf 954848892573876252) (lf 8389107771) (lf 8389107771)) (node (lf 140202833862871) (lf 1112485874379390988) (lf 140202833862871) (lf 140202833862871)) (node (lf 140203773386943) (lf 9530114062) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11745419427) (lf 954870334661230632) (lf 11745419427) (lf 11745419427)) (node (lf 1613893) (lf 9150395792063801491480) (lf 1613893) (lf 1613893)) (node (lf 16712081639) (lf 16577708126) (lf 16712081639) (lf 16712081639)) (node (lf 3244315) (lf 96767358402586) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 1062934181703188506) (lf 1204359)) (node (lf 11879653543) (lf 878304193596047406) (lf 11879653543) (lf 11879653543)) (node (lf 7896134315035445444742) (lf 9150341751067296202780) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117024664419893416) (lf 135800692539428) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 7379454317793767399558) (lf 3359079) (lf 7305757426680649449520) (lf 7379454317793767399558)) (node (lf 7583703087) (lf 900827140743299136) (lf 7583703087) (lf 7583703087)) (node (lf 1513271053890756686) (lf 9298239963929923944478) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926083956785) (lf 9127854088) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 7822230220957885309074) (lf 126453502009446) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1368215) (lf 1026943873429831776) (lf 1368215) (lf 1368215)) (node (lf 1117015867253227672) (lf 9372081006510169096264) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1693423836756623416) (lf 738667313292935180) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 87421577519247) (lf 1116978478823964700) (lf 87421577519247) (lf 87421577519247)) (node (lf 864795044787683484) (lf 1134999474738790440) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 8634112179769926238370) (lf 1112479277443743758) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889525313) (lf 7305793436785970806798) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 130853695766576) (lf 2483134469)) (node (lf 499761) (lf 1080971124630487086) (lf 499761) (lf 499761)) (node (lf 1646789) (lf 7822230220953321111580) (lf 1646789) (lf 1646789)) (node (lf 7584194661) (lf 891816085010481203) (lf 7584194661) (lf 7584194661))) (node (node (lf 1216014782356905990) (lf 3506547) (lf 1062957271447371844) (lf 1216014782356905990)) (node (lf 132503030800529) (lf 1135014321366990912) (lf 132503030800529) (lf 132503030800529)) (node (lf 12544308434414017740820) (lf 9298275998224501112872) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056437) (lf 8707745983091911983112) (lf 2056437) (lf 2056437))) (node (node (lf 13745439023113) (lf 878297595049787416) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622761) (lf 1117018065000661092) (lf 12416622761) (lf 12416622761)) (node (lf 14698569883) (lf 9372081028500401651824) (lf 14698569883) (lf 14698569883)) (node (lf 16846119099) (lf 882782501369053196) (lf 16846119099) (lf 16846119099))) (node (node (lf 15235063971) (lf 900806796221415454) (lf 15235063971) (lf 15235063971)) (node (lf 12953575599) (lf 1080966174814896186) (lf 12953575599) (lf 12953575599)) (node (lf 16443613413) (lf 846761396367941658) (lf 16443613413) (lf 16443613413)) (node (lf 3514795) (lf 90169885884436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 122059079008326) (lf 2617319431)) (node (lf 7315365925) (lf 1008905281906409524) (lf 7315365925) (lf 7315365925)) (node (lf 1794243) (lf 9150449837458353291292) (lf 1794243) (lf 1794243)) (node (lf 62129856897071) (lf 129754385449040) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 792713258540826760) (lf 3539325) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1466515) (lf 1144024265844047944) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 9371810779537410097204) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131109) (lf 7231763265011608305676) (lf 8121131109) (lf 8121131109))) (node (node (lf 10404369013426366930962) (lf 1080947482781679640) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9224227824150620029082) (lf 1135039060579942512) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701915) (lf 98415418146824) (lf 69825498701915) (lf 69825498701915)) (node (lf 16980549821) (lf 7231790287708884205582) (lf 16980549821) (lf 16980549821))) (node (node (lf 8412526037914533249156) (lf 1144021518340046878) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 869299194305118384) (lf 1144039659342381156) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13208400242012120989734) (lf 13153894451) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3326223) (lf 7305757411287486660628) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9740205143286557491204) (lf 3408215) (lf 792723699739787300) (lf 9740205143286557491204)) (node (lf 91277957943850287122137102) (lf 900827140340645946) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465167) (lf 9371954881531346681884) (lf 5436465167) (lf 5436465167)) (node (lf 9372026984762366017742) (lf 7305550239107557474312) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46731190509587) (lf 98965711314996) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857884217955877012) (lf 1144030862913814612) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101255833) (lf 9150539929242110165056) (lf 15101255833) (lf 15101255833)) (node (lf 16443547861) (lf 96766418878476) (lf 16443547861) (lf 16443547861))) (node (node (lf 1279055281468375052) (lf 878304192388087836) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 68723839311925) (lf 1134992877669023772) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194702) (lf 891789696731340812) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1148553160883421374) (lf 9530507278) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 15503515783) (lf 1008913530189774888) (lf 15503515783) (lf 15503515783)) (node (lf 97926681115941660810297348) (lf 6198817663272125448220) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16711999657) (lf 16577822828) (lf 16711999657) (lf 16711999657)) (node (lf 3359007) (lf 10335420442) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335435) (lf 3522869) (lf 108862657576996) (lf 1335435)) (node (lf 12416524453) (lf 900827139535339566) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 6862972507520915324956) (lf 1646665) (lf 1646665)) (node (lf 893035) (lf 98417297588260) (lf 893035) (lf 893035))) (node (node (lf 1269899) (lf 3539303) (lf 8781532981377116962864) (lf 1269899)) (node (lf 4362477609) (lf 963877535526600768) (lf 4362477609) (lf 4362477609)) (node (lf 6107603027) (lf 7822230227550390878248) (lf 6107603027) (lf 6107603027)) (node (lf 132507192107185) (lf 7305649318299359805448) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1237015) (lf 136349106659448) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 1080987068958376032) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 9372081013107238862932) (lf 1794139) (lf 1794139)) (node (lf 8523849851) (lf 8191147079233580695564) (lf 8523849851) (lf 8523849851))) (node (node (lf 122608365592719) (lf 1144000076588236828) (lf 122608365592719) (lf 122608365592719)) (node (lf 1135011022429913244) (lf 1026916382216585262) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 59930162274341) (lf 12013699092) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926620958785) (lf 891790796914212878) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 12617121852) (lf 9463472261)) (node (lf 303117) (lf 1135014320159031342) (lf 303117) (lf 303117)) (node (lf 745551) (lf 9150395794262824747036) (lf 745551) (lf 745551)) (node (lf 132507057873125) (lf 107764152664132) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 87420906365063) (lf 3408249) (lf 1062958370958999622) (lf 87420906365063)) (node (lf 1080961229026295952) (lf 954873085252239432) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14295916741) (lf 9371846805035894243374) (lf 14295916741) (lf 14295916741)) (node (lf 2056439) (lf 8707754990291166740488) (lf 2056439) (lf 2056439))) (node (node (lf 1261038683667218440) (lf 878304192119652376) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953526425) (lf 1144039662764933220) (lf 12953526425) (lf 12953526425)) (node (lf 15101239453) (lf 12013600776) (lf 15101239453) (lf 15101239453)) (node (lf 70926889558125) (lf 891789700623810572) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 55528088969251) (lf 963877533244899358) (lf 55528088969251) (lf 55528088969251)) (node (lf 12819325087) (lf 1080969473349779520) (lf 12819325087) (lf 12819325087)) (node (lf 16443547813) (lf 11006271524) (lf 16443547813) (lf 16443547813)) (node (lf 3211529) (lf 108861583835156) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3178833) (lf 14898937936) (lf 10134560903)) (node (lf 1433647) (lf 1035926879670681652) (lf 1433647) (lf 1433647)) (node (lf 1925259) (lf 9298059818845317169180) (lf 1925259) (lf 1925259)) (node (lf 110621361578709332567834702) (lf 16576938064) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 96766755192968) (lf 3473791) (lf 96766755192968) (lf 96766755192968)) (node (lf 93091568025198314593337380) (lf 1008922874092453972) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104422856248573974) (lf 9372026952319524274228) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389566549) (lf 8781289767206029213708) (lf 8389566549) (lf 8389566549))) (node (node (lf 6862900449933387776138) (lf 1134990678310223896) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738222026805) (lf 1135043458626453624) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701855) (lf 639588116323221516) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023825007) (lf 84671925010446) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 2751782947) (lf 878300894658461736) (lf 2751782947) (lf 2751782947)) (node (lf 106115490054320) (lf 1135043455203901560) (lf 106115490054320) (lf 106115490054320)) (node (lf 16040911047) (lf 13288128563) (lf 16040911047) (lf 16040911047)) (node (lf 3375385) (lf 8191237155624174780436) (lf 3375385) (lf 3375385)))) (node (node (node (lf 84122371432583) (lf 3539287) (lf 7305757420083579682852) (lf 84122371432583)) (node (lf 131404458762415) (lf 1008913531397734458) (lf 131404458762415) (lf 131404458762415)) (node (lf 6375989263) (lf 8855473069064303984668) (lf 6375989263) (lf 6375989263)) (node (lf 9372026984762097385646) (lf 84671522357256) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 46732801187861) (lf 105562781081664) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123072213014) (lf 1026938372113596502) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101239497) (lf 9298239982621621616704) (lf 15101239497) (lf 15101239497)) (node (lf 991351) (lf 9395896332) (lf 991351) (lf 991351))) (node (node (lf 10537361549) (lf 954848892238331932) (lf 10537361549) (lf 10537361549)) (node (lf 8389107765) (lf 1080950781652107294) (lf 8389107765) (lf 8389107765)) (node (lf 9371954918370892693662) (lf 98415686582284) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023841377) (lf 7305649321597894688782) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 26940786663433) (lf 1035935127954047016) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172896167502018) (lf 8264852999531353325596) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175112361) (lf 1048627) (lf 16175112361) (lf 16175112361)) (node (lf 3408169) (lf 10335813658) (lf 3408169) (lf 3408169)))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3244331) (lf 7231970438291049119770) (lf 9518817198302440767492)) (node (lf 10920724719606218145828) (lf 1134999474403246120) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1630279) (lf 6420223628153316507676) (lf 1630279) (lf 1630279)) (node (lf 16712081577) (lf 846766897885577252) (lf 16712081577) (lf 16712081577))) (node (node (lf 92919001391241) (lf 3440993) (lf 8707745998485074772004) (lf 92919001391241)) (node (lf 1071961176731410598) (lf 1116994971498381370) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040845519) (lf 9298275991627431346204) (lf 16040845519) (lf 16040845519)) (node (lf 62129856946225) (lf 103363220307976) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 99516339658901) (lf 116561319952468) (lf 99516339658901) (lf 99516339658901)) (node (lf 2023609) (lf 1117010364661170262) (lf 2023609) (lf 2023609)) (node (lf 16711852185) (lf 9371900862525073948744) (lf 16711852185) (lf 16711852185)) (node (lf 2089207) (lf 6493992581253686394892) (lf 2089207) (lf 2089207))) (node (node (lf 12684861581) (lf 1008913529384468508) (lf 12684861581) (lf 12684861581)) (node (lf 139101174472891) (lf 810740301567524904) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843423) (lf 1112519959240359948) (lf 1843423) (lf 1843423)) (node (lf 70927023743073) (lf 7305703364793423233038) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 11006902308) (lf 7158066364012550996100)) (node (lf 6789194545579406164104) (lf 1008901983371526190) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1477224663142154248) (lf 8486285986010308657180) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 15906726115) (lf 891809487940640816) (lf 15906726115) (lf 15906726115))) (node (node (lf 702640716170477700) (lf 3342703) (lf 8781713125362212110384) (lf 702640716170477700)) (node (lf 97318524493969) (lf 1035933476740448320) (lf 97318524493969) (lf 97318524493969)) (node (lf 8043744303020015894674) (lf 9371783751342576058408) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958563) (lf 7231916385199915925512) (lf 958563) (lf 958563))) (node (node (lf 10671562903) (lf 139651064135806) (lf 10671562903) (lf 10671562903)) (node (lf 4362543145) (lf 1144037459983581280) (lf 4362543145) (lf 4362543145)) (node (lf 1827035) (lf 8855473106447699329120) (lf 1827035) (lf 1827035)) (node (lf 16980599019) (lf 8781496932788888633356) (lf 16980599019) (lf 16980599019))) (node (node (lf 999903581552427150) (lf 878297595452440606) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592287) (lf 837768496401563700) (lf 4362592287) (lf 4362592287)) (node (lf 13134604253569890156580) (lf 98416223453204) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3195139) (lf 8781713106670514438158) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 108864805060676) (lf 11074117765)) (node (lf 4094042149) (lf 864790093830291508) (lf 4094042149) (lf 4094042149)) (node (lf 1794253) (lf 8412553052910864777244) (lf 1794253) (lf 1794253)) (node (lf 1135039063399416036) (lf 1112519962998456388) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7600842263877932630150) (lf 3539321) (lf 1071986461069115472) (lf 7600842263877932630150)) (node (lf 434227) (lf 1035937878545055816) (lf 434227) (lf 434227)) (node (lf 16443416773) (lf 7084387492795500675124) (lf 16443416773) (lf 16443416773)) (node (lf 2056371) (lf 74775381278728) (lf 2056371) (lf 2056371))) (node (node (lf 12416393353) (lf 954870333587488792) (lf 12416393353) (lf 12416393353)) (node (lf 1531963) (lf 1135033559263707238) (lf 1531963) (lf 1531963)) (node (lf 1008926177527169180) (lf 806241099449761800) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 14020088513050675347516) (lf 8781713105571002810380) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 99517145063587) (lf 1080950781316562974) (lf 99517145063587) (lf 99517145063587)) (node (lf 9371810785588751483038) (lf 1144024266179592264) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 134705543946405) (lf 12013928496) (lf 134705543946405) (lf 134705543946405)) (node (lf 3244301) (lf 9933160468) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3342673) (lf 130856782774366) (lf 13355835527)) (node (lf 61027123601455) (lf 1116999922052169780) (lf 61027123601455) (lf 61027123601455)) (node (lf 1941709) (lf 9298113862040845713436) (lf 1941709) (lf 1941709)) (node (lf 140203907735783) (lf 7231754255613330292744) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161191059) (lf 107212853870620) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460773) (lf 1035944475614822484) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430036119) (lf 8855446063959214129210) (lf 14430036119) (lf 14430036119)) (node (lf 16980582645) (lf 84671790792716) (lf 16980582645) (lf 16980582645))) (node (node (lf 1286173) (lf 756690508633669660) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 756690508969213980) (lf 33539064504349) (lf 33539064504349)) (node (lf 105784551419033653416149022) (lf 16577036300) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 115457138711701987074490430) (lf 103363622961166) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 11745435815) (lf 900812293779554344) (lf 11745435815) (lf 11745435815)) (node (lf 1630403) (lf 7822122132363240767512) (lf 1630403) (lf 1630403)) (node (lf 16711999717) (lf 1466448) (lf 16711999717) (lf 16711999717)) (node (lf 3522841) (lf 8707863083279293595668) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335429) (lf 3440943) (lf 8707745992987516633114) (lf 1335429)) (node (lf 10920724719606218129416) (lf 810743599766863918) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 98531217785703672605851654) (lf 7379454319987958022172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664420122792) (lf 1112497970618089508) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 7379382255801213173892) (lf 3457381) (lf 1062939679261327396) (lf 7379382255801213173892)) (node (lf 1450033) (lf 1144016569262653498) (lf 1450033) (lf 1450033)) (node (lf 12396716473473078771784) (lf 8855337962174994251806) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 70926084186193) (lf 122054918258696) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 117110136348821) (lf 123158389719136) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564839) (lf 1144031962425442390) (lf 1564839) (lf 1564839)) (node (lf 16711753881) (lf 9371972920119112007752) (lf 16711753881) (lf 16711753881)) (node (lf 1693423836756623476) (lf 738667310071709708) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 52228882882575) (lf 1035935127148740636) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472885) (lf 954855489643642920) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789603) (lf 16577052686) (lf 15369789603) (lf 15369789603)) (node (lf 70926889590881) (lf 7305757407988951777294) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 2483101701) (lf 3473723) (lf 11811815472) (lf 2483101701)) (node (lf 876603) (lf 1035923581135798318) (lf 876603) (lf 876603)) (node (lf 1646791) (lf 6862999529118679597084) (lf 1646791) (lf 1646791)) (node (lf 1126030764565946594) (lf 98418102501424) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 918820095354028164) (lf 3359091) (lf 8191246189211708604484) (lf 918820095354028164)) (node (lf 132503030849681) (lf 1116998270033264704) (lf 132503030849681) (lf 132503030849681)) (node (lf 1531287650685304900) (lf 9371846801737359360040) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 811059) (lf 8707709954294892953608) (lf 811059) (lf 811059))) (node (node (lf 14429708439) (lf 756688309610414104) (lf 14429708439) (lf 14429708439)) (node (lf 8120639529) (lf 1080989264223535204) (lf 8120639529) (lf 8120639529)) (node (lf 14967070931) (lf 9372026978707803340900) (lf 14967070931) (lf 14967070931)) (node (lf 17114816731) (lf 8191237151226128269324) (lf 17114816731) (lf 17114816731))) (node (node (lf 319523) (lf 878304192522305566) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 900822189719748666) (lf 4228243487) (lf 4228243487)) (node (lf 15369789605) (lf 16577151002) (lf 15369789605) (lf 15369789605)) (node (lf 3416479) (lf 693635711844433940) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221798021) (lf 3490121) (lf 130855037943876) (lf 13221798021)) (node (lf 7315365937) (lf 954862086377865268) (lf 7315365937) (lf 7315365937)) (node (lf 1794255) (lf 9371783744745506291740) (lf 1794255) (lf 1794255)) (node (lf 1135039063399366860) (lf 1112519963132674118) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 97316511015053) (lf 3391869) (lf 97316511015053) (lf 97316511015053)) (node (lf 1482931) (lf 1117002671837872200) (lf 1482931) (lf 1482931)) (node (lf 16443416725) (lf 8265006135112823734324) (lf 16443416725) (lf 16443416725)) (node (lf 9224480056518695862450) (lf 6051171644292049518604) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738724379) (lf 1026904287253135384) (lf 50031738724379) (lf 50031738724379)) (node (lf 138001394393243) (lf 1117024658312331376) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135030265628426396) (lf 891787497708085256) (lf 1135030265628426396) (lf 1135030265628426396)) (node (lf 16980598973) (lf 6051198666989325418510) (lf 16980598973) (lf 16980598973))) (node (node (lf 810740302977712260) (lf 1134993976845107230) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 106115691421873) (lf 1144037460319125600) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808136231) (lf 12617932860) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211535) (lf 8191093040436098662420) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1122313) (lf 3490133) (lf 15972958318) (lf 1122313)) (node (lf 7449468943) (lf 1144021519816441908) (lf 7449468943) (lf 7449468943)) (node (lf 5436465223) (lf 9371909845535072895004) (lf 5436465223) (lf 5436465223)) (node (lf 140203773485231) (lf 630578723212591112) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220629) (lf 107213659177000) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 1117009268907638868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150809) (lf 9298276008120105762874) (lf 14430150809) (lf 14430150809)) (node (lf 16980549861) (lf 8781343810401557757964) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537050976269) (lf 810733704162213916) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 1008892088102420508) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025097375) (lf 846775145632071692) (lf 123710025097375) (lf 123710025097375)) (node (lf 1148555360443678942) (lf 122055320911886) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15503515811) (lf 963862688562855976) (lf 15503515811) (lf 15503515811)) (node (lf 55531042054213) (lf 7822284261949826400280) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175128777) (lf 15838576691) (lf 16175128777) (lf 16175128777)) (node (lf 3277083) (lf 103364428267546) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 96768029491236) (lf 1335431)) (node (lf 97318121808009) (lf 864786795295408174) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486430125394151096454) (lf 9297915703657241051164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117024664285675688) (lf 1062947929356861476) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 7379454317793767399556) (lf 3408231) (lf 7305793455477668479024) (lf 7379454317793767399556)) (node (lf 35737416622121) (lf 954868683447631936) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513271053890756680) (lf 6862972514117985091624) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 13577380161132323242032) (lf 6493992579054663139336) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 7822230218758660702340) (lf 126456924602470) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2023591) (lf 1035951068926492768) (lf 2023591) (lf 2023591)) (node (lf 1117010369560772760) (lf 8855446078252865290324) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2040053) (lf 7231916387398939181068) (lf 2040053) (lf 2040053))) (node (node (lf 105014032031887) (lf 1116999920441557020) (lf 105014032031887) (lf 105014032031887)) (node (lf 1135012671898730676) (lf 810743600102408238) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1876069) (lf 846754799298174990) (lf 1876069) (lf 1876069)) (node (lf 70926889394241) (lf 882783597659455502) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 11812208688) (lf 4630618117)) (node (lf 401421) (lf 1116988374428614702) (lf 401421) (lf 401421)) (node (lf 13490495625) (lf 8264952078723155656732) (lf 13490495625) (lf 13490495625)) (node (lf 8389533805) (lf 1062952878165819452) (lf 8389533805) (lf 8389533805))) (node (node (lf 1216014783430647814) (lf 3539315) (lf 1071964470836330564) (lf 1216014783430647814)) (node (lf 132504104607889) (lf 1144019867797536832) (lf 132504104607889) (lf 132504104607889)) (node (lf 1531287650685190164) (lf 9150422825756193669166) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2007267) (lf 8781532959386884407304) (lf 2007267) (lf 2007267))) (node (node (lf 31337759285257) (lf 810731505138958360) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416622745) (lf 1135032459752079460) (lf 12416622745) (lf 12416622745)) (node (lf 16846119067) (lf 9372081032898448162936) (lf 16846119067) (lf 16846119067)) (node (lf 9372081034554964132026) (lf 891789697402585100) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1017911383462019235) (lf 954849991749959710) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953575583) (lf 1116994971833925690) (lf 12953575583) (lf 12953575583)) (node (lf 15906676933) (lf 882803943590625306) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 96766955749396) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3260747) (lf 129755660517446) (lf 4764803079)) (node (lf 7315169293) (lf 1008913530995081268) (lf 7315169293) (lf 7315169293)) (node (lf 1925315) (lf 7822320292945868685340) (lf 1925315) (lf 1925315)) (node (lf 69826572574767) (lf 135805524607056) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 79724123619464) (lf 3359103) (lf 79724123619464) (lf 79724123619464)) (node (lf 1482805) (lf 1144024269602144328) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672326) (lf 9371846808334429126708) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121131093) (lf 7305550241306580729868) (lf 8121131093) (lf 8121131093))) (node (node (lf 10404369013426501148690) (lf 1080971123154092056) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1126003273486450842) (lf 1144046256076603504) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690034719) (lf 135798813491208) (lf 53332690034719) (lf 53332690034719)) (node (lf 16980484285) (lf 666610815545278478) (lf 16980484285) (lf 16980484285))) (node (node (lf 1026919682161262724) (lf 783718703467708456) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115624304824) (lf 1135033559599251558) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911075) (lf 13154803780) (lf 16040911075) (lf 16040911075)) (node (lf 3227925) (lf 8191201126827155750932) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9740205152082650513412) (lf 3424599) (lf 8191147092427720228900) (lf 9740205152082650513412)) (node (lf 97318524477583) (lf 954865384912748602) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449731143) (lf 8855464061865049227292) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762366017710) (lf 639585919246123016) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 29139004497941) (lf 107214464483380) (lf 29139004497941) (lf 29139004497941)) (node (lf 466995) (lf 1144030866671910996) (lf 466995) (lf 466995)) (node (lf 16711868617) (lf 8412724209487914467392) (lf 16711868617) (lf 16711868617)) (node (lf 16443547829) (lf 103363488743436) (lf 16443547829) (lf 16443547829))) (node (node (lf 103914386186389) (lf 864776899690758172) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362575901) (lf 900806796556959774) (lf 4362575901) (lf 4362575901)) (node (lf 8265145767599913156766) (lf 891811141905858572) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9408965512754617893054) (lf 6493992582353198022670) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8486285992611741450374) (lf 1026913083346157608) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940565910645915652) (lf 6420178592157042720796) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503794345) (lf 15972810803) (lf 15503794345) (lf 15503794345)) (node (lf 3440927) (lf 122056126218266) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597579) (lf 3359031) (lf 11006509092) (lf 1597579)) (node (lf 11342749833) (lf 954858787842981934) (lf 11342749833) (lf 11342749833)) (node (lf 44535120453701) (lf 7379481341585722294300) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960547) (lf 135800692932644) (lf 7449960547) (lf 7449960547))) (node (node (lf 1155085) (lf 3309933) (lf 891809488611885104) (lf 1155085)) (node (lf 7583703081) (lf 1008911878976176192) (lf 7583703081) (lf 7583703081)) (node (lf 6107619411) (lf 7822257249148155150376) (lf 6107619411) (lf 6107619411)) (node (lf 16175194289) (lf 738665111048454152) (lf 16175194289) (lf 16175194289))) (node (node (lf 2080579607) (lf 136352529252472) (lf 2080579607) (lf 2080579607)) (node (lf 4362543157) (lf 1117015862219309152) (lf 4362543157) (lf 4362543157)) (node (lf 8255168603) (lf 8855446079352376918102) (lf 8255168603) (lf 8255168603)) (node (lf 8389615675) (lf 8707655913298387664908) (lf 8389615675) (lf 8389615675))) (node (node (lf 855771350710796430) (lf 1144021518205829148) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1135012671898681500) (lf 1080959577745129518) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 64328208785445) (lf 16577101844) (lf 64328208785445) (lf 64328208785445)) (node (lf 70926084087873) (lf 8707754993589701623822) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 122058407919676) (lf 10000343173)) (node (lf 892965) (lf 1144009972192886830) (lf 892965) (lf 892965)) (node (lf 876635) (lf 7084387479601361141788) (lf 876635) (lf 876635)) (node (lf 139104396091627) (lf 135802840023108) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 96217938927759) (lf 3424633) (lf 1071965570347958342) (lf 96217938927759)) (node (lf 1080969475564880016) (lf 963880284506996808) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14295916693) (lf 8855446057362144362542) (lf 14295916693) (lf 14295916693)) (node (lf 2023651) (lf 8781541966586139164680) (lf 2023651) (lf 2023651))) (node (node (lf 10268893333) (lf 864774700667502616) (lf 10268893333) (lf 10268893333)) (node (lf 16711688377) (lf 1080990363735162982) (lf 16711688377) (lf 16711688377)) (node (lf 16980385997) (lf 16577003528) (lf 16980385997) (lf 16980385997)) (node (lf 70926889492541) (lf 1062926485121794060) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 3557105701) (lf 1008893187278503966) (lf 3557105701) (lf 3557105701)) (node (lf 17114325179) (lf 1008916277358231624) (lf 17114325179) (lf 17114325179)) (node (lf 15369543845) (lf 12013830180) (lf 15369543845) (lf 15369543845)) (node (lf 3227913) (lf 9932767252) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208302727) (lf 3211601) (lf 15838576720) (lf 11208302727)) (node (lf 3288719375) (lf 1035935128759353396) (lf 3288719375) (lf 3288719375)) (node (lf 8634058124478226382986) (lf 9371846795140289593372) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 110620845065368920025317422) (lf 135804585246814) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 96766755176584) (lf 3309953) (lf 96766755176584) (lf 96766755176584)) (node (lf 93091568025198314593337364) (lf 1008922877850550356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967038163) (lf 8855301948771138011194) (lf 14967038163) (lf 14967038163)) (node (lf 8389566517) (lf 639588121490604044) (lf 8389566517) (lf 8389566517))) (node (node (lf 8043492070650799079562) (lf 1135014318682636312) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362575931) (lf 1144050654123114616) (lf 4362575931) (lf 4362575931)) (node (lf 52232909938719) (lf 639588120886624268) (lf 52232909938719) (lf 52232909938719)) (node (lf 70927023726687) (lf 6051225688587089690638) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 3154452519) (lf 837761898996252712) (lf 3154452519) (lf 3154452519)) (node (lf 1597507) (lf 1144050654458658936) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 13289021510) (lf 16040911015) (lf 16040911015)) (node (lf 3408153) (lf 8781532965983954173972) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92919001325703) (lf 3162463) (lf 8707709969688055742500) (lf 92919001325703)) (node (lf 131403519221903) (lf 1026927929907249210) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449731087) (lf 9298194926834138529820) (lf 7449731087) (lf 7449731087)) (node (lf 9372022478413690945710) (lf 7231817306008113594376) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 83417800140907063963435012) (lf 107215269789760) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515699) (lf 1026938375871692886) (lf 1515699) (lf 1515699)) (node (lf 16711950549) (lf 9372026958916594040896) (lf 16711950549) (lf 16711950549)) (node (lf 1040503) (lf 122055186694156) (lf 1040503) (lf 1040503))) (node (node (lf 12684861595) (lf 954870333855924252) (lf 12684861595) (lf 12684861595)) (node (lf 68723570810909) (lf 1116979578671136798) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371950412022486253726) (lf 135799081926668) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023841345) (lf 738668409583337486) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 26940786647049) (lf 1080956278874701864) (lf 26940786647049) (lf 26940786647049)) (node (lf 7822338331541218279556) (lf 8486213928416270598172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16711983305) (lf 1466496) (lf 16711983305) (lf 16711983305)) (node (lf 3424553) (lf 6936714446720102334490) (lf 3424553) (lf 3424553)))))))
set_option maxRecDepth 524288 in
private def p36793 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x105c00f845d003a17e42ca844b0016100438b870508b6006c8aa915709f6141c28684a722ba44b6560916115260adc89651618f2e1e2c5688ad50e4a1dc48afc3090d9d4576037809b22a22424482891512223e5620483ef216609bc7ca515b83822a8a8abc44b0016007c200828f003a250c4a78953228e162c38082b703a624fc0e08327040e1fec3dc88950ba6108c2109084a2ab01bc04d809900e2454e06b8900a29f0b3c1775127a29e026404d912685e70b3c179514f93fe077c14780130016453c8a9850d22a9454e8ab850722a6456689f845b0896027404c85450a8e06241c882baa2af004c00591558126454e8a889189d8b026c762826f1ced454604d809901ad453e28784f712aa2c0c19681212257083440087b30fc604f259fc28b167e44aa8a6c013001610ec8978090a29713bc2a351499202451e03888e08853112c2a54427884e10a48a2840916560fbc572514595fa0fbc56c514388b6112c2a65141871a152a89fc013001644f60a18092a26b026489a913b847a08fc78f50df8e62437a89cc22b150d44d604c8f07a0f209147834b3f967e17b489d51338876024259fcb3f01360264009800b226644e4229844b0136007c009800b011a23c448e89150bf218142008911082e240489a8409121213b448283ef1ce6097c7535135813639d412f8ea8a267114c225801f0026002c897891d0bf2181427d85070802105c8994b3f88a6112c04d8099003e004c005806f01b2247447688f10bf217b430284011222245420b890100e2238427d85071212241420483ef1f2a097c84b428b813602641458651167e44ac335866d226a01bc06c88ed227a2474470860500e2240289ec09b013201bc06c8915124a116c229844b003e004c005913d082e24742fc84fb0a0e14342008575120224444848905121a156420483ef215d44f604d809900de0364302891ca26b44d489dd12f123944e606c91378876024a89ac09b0132004c00585f90c0a44d404980d911da244448a87010132026c06c81e1219a22543dc87fb226e0cb447051378382082a89ac01308a6105c225800b003e100427d8507225e44ce04889012263244448a8909120a0fbc2048eb0a25f026c04c80daa257026c04c8013001644bc89580db012144ae04d8099225544be04d8099087644ae06c8918967f0a2c04d80990d3e2d3c59f912780de035c48c4e7f8382081a59fc69f13fe0a3c3288e7f159217cc2ff850f167e2cbc4aa870103c20cb4866820d2247225446c87fa9cff1c1434f89ff04fa0a3c328845d08a639fc2f38675167e1c040f0891905562aac193820d0ff620043dc87b3112a1f8c2ea8409160613cc27d8b1b12aa1e5c5a9813d0e4a047c3b98573138d39fe20e87170d3e004c00586110ce2175c5ab8e7f0126024428682ab16363ace3c58aaa9cff2d5c73f8b1b0f16448a73fcb2f08961074005801f08021c1422e845b0132006c27f84f315d2129c1f78e671a9a1b3c73f87390c8a3aca73fc09d1cfe02647338b530e562a0c1a48ead0e9a3ace1228eb48517116c229844b0136007c009800b051244ac20e828b0e1207cc14683b507860f0489789ff169e2aac5ab89c70bce449c2008b2f1636143427f84f3012625545748b030afe01c41f785631d6544be15785ed123944ae04d828922560abc48e912d8c0a2402895c09b05122d3c56487050a122c6c893912395560aac48c428b81360a24147828b224627fc5a78b3f03c21c14380891905562aac19391271636143427f84f312aa2ba458180710242102424d820d09b61fec894c8d910e5449e3cb878b16a62d5c1e191258e4a1dc2891c2af0bf22472145c41d051e184430982af055a2454005801d03a610740098091051623b2735c0991cd608f46994e6b9cd6399c20f8e689a67026473182451d410a2e0f0870108961074005801f0802244447e83270382081c3fd828b0b161ee448488950812174a145c4ed09f6241447083ef00e23a6a144c289061e0a2a698c1b303ed1f6645187d8995b14b40af42ed859e0bb2655c2d10e560d5a1eec2d106a10f661ee830107b132a66568ca90f0632aa67dccfb1a621dfc6994f999f32091476a512187721dca88fc4e30829447604c846b008e02aa420c8b91081446e18783d489bb1c0c26e511988d201140c180a8901f09d417e880f1182208a20bc3e7082d445e04c804908ca02aa88acb5f163e1e2c55747678dfe0ec43b3827511ba20464568810824b049c092857708b6009a063c09b018d444e04d80c5018e0244047812f078244461a090e0a21f0ccc1eb510d87c216741f9510b87c2167401d83f290131bbc36747ab8f562022884c62508bd441e29786cea20b09a405b5103807607fc210910180ae01da87fc223012143f619e83daa1f7234445848479192211a87cc2fd102a43de46c881ea1eb097434082bca1e7085c04850f180b202da877c21f012143b61e2872521c543ae3e190e991921f323f4c8c90fd1439e3f588cb0f9d439624d84d8a1c71c1c2b88772a1c31c240f5831aa1bf0efc1ac50dd877e1cc41aa50db8916032a86cc7070ce2435e0f985e2a1ab162c2d150d3863e0b1c0e2837105b9434611082150635348638087031a4132de1d183a5196d433e034841aa19b162c2e850cb85262e82387c6fd0e1d2fb618f832917d9) (ReplayFast.packedGroup 6 0x454415591588be7026c04c912d01ae17ca427ca27045629ea338ca3f04562a3a2f9c8e1124a1e1c3bd890d124213fc284890100e2150448288e10036002c472811313ed04c6145845b0896026c04c8ec5077244c451b912d0ce204c406c891d121a1c64281879307aa24841c88546826319c451b912d22623b141458131013602644274131a25a0ee4340845d08b6026c04c801f003a006c38c87170be617fc28184f70b2a129c06b82bd0e0e116c229809d013604c42bb819f061a0c54367876b05193ae6196912a9aab200445687e28ce328dc89691311d8a0a2c89b86711aa93a7e1158a269aab026c04c80d7121919c6896809b01321e4c3388725122b035c49046718f261c6489683b90e0e1a0422e8453013602643b987710ce219e448a848d12020aac06c491588ba114c34086790026007c88f8d551d3e0aac13c831b09ca451c48080711d72245420489089d3f026c04c801d00160f5406c88e1124224041c7807111ea073c0df8e9e9aab026c1858d55050a0aac8a446718e0e0ee43b88719225a19c4340809b01320f6c06b82bca26f44b43838681163e14644ac851b0c2a185c56687930dea12842c6848d00e22d6c6aa87250d9d44b6009800b226d28de8988ec507720a2c340801300160cf48a9913f028202441ed83d7055644e48968b1f0f2628da89cc70708ba114c3b987750d8e455433c4a37946e2d6c1c39138a2a70ee4383850f09f22c7c09287930ee61c945ad513f9d8a454489883b90e0e0a2c48e84fb024a1dcc392890d0f26248257ccaf9162e1024560412588b6114c04e809b003e0074009800b0aee04940cf51319d8a0ee4145868108a6026c04c801f002644c4285833d0a1a140427a86150c2e10541ed8b0715da163414790d9146e077c42787030e0e027404d806f227e05040cf89cb0246454c3fd87b910e643942a887730eea1b1c8aac5df0635454e1068209064206e4532914d8dee0bca898c013001644dc762828b0d02161c89851478132026c06b88e0a263026404d80d70772247438c84f307b604c415e4835906a0f3285fc70707861dcc3ba86c704f20c6a7cec41f1aa13e5607b8fca9d8b1c1c1458f95078642fc6998ec50e4a1dcc7ce912d88b6114c04e809b0026002c21d8093028213ec0cf85769f3b026c04c80d71f3a026404d912781ae23f285fcf95051642fc89387190a1a13cc2c3813187861c1c3b986c70261449e1e1870705162abc3ca8b5b0e4a437e2c38772a17f026c04c80db21bd3e5614586811f2a0b0485f90df923a114c225801f0026002c28684ff09e6453428488fd07fe105448082a1228e3aac754841f1d4d42fe47e8f9d8f3e24327cac28b0d02026c04c82bb01b53b16762879f0f262aca762ca9f0f2a2c8a699caaf0f3e2c7a5a1d139146d2cfe377858d0e121174229801d00160aac33d85e306160c3c36783d70e9a0e3c515c1cf0b9104c604e809b0036004c1e18775034a09e4098831a93ef03e473c480388123f8a213c4090ba90a2e59f828b08ba114c40184270d3e2d3c33c867b0e3217cc2f385df13ed286e3da87e493ef2cbc225800b003e100456489ff08ba007400982bd057619240e981c1077227dc4aa80931a6527de382809b0132141c57480d707de0504704831a90070a3c2298013146e275c51986a10bf217b43028417145e23c415b8803064e285a401ca2b0b16275c0f087011436112c005801f0802007400981d30382081c3fd87b9112a174c2048a2309f6024c49980711cd5109e59f809b0132109c5a78803159a10ec427c0d7123906a62b981a890071a8450184530026002c20e89f707da3b142f2841716863e54427809301221c040ef828f013a0adc5578327074a08343fd87ff0f721ec444a883910062c1c20485d50cb62d7c1158a871f330b4486f4803955e0a3c27a8b1f0f2e1e2c5ad86ef10060f327cac09b084a10847ce826f217d3b164fb841d0d42280c00e80130016184c599870907de2bb448e82b703a60704762809312b234ce0388d329d8b2abc22d845309de140458f91150f2e2d6c392876f0ee20f142bb49f7883a1a84225801f001627dc75bc4c107fd39d616887070e621b3a4fbc09913ee09bc7998245217127de04d80991f31109e59f828b08a6112c04d801f0026002c89386a10bf217b43028401082e109c4fd89f713ce39d427d850713de3e544f54e7593ce0264009800b0126213c5808e7308423cdc12290bc9ce70264796824521692c0604c842508463cac57ec2452161213e762884f083e2bf2213c01308a60a2c59f91270c0a17b420b844b0016007c2fc840122aa109c0498ec5109e2bf420f809b0132454a57ec09b1cea09bc75f484f813639cc1378eb690070d6c04e8cab0eb21c941af8a8e884f45540ef801308a618142f684170896002c00f85f908021a8438b828f08b6006c27d85070a1a129c896913122ae0c9c10687fb0ffa1ffc40187b90f5e1ec43da8873112a21ac41c884f084e2c045958ae115fa2c4c380849b0812160c26b4b01a2ba2b9458086e107de126c257515d874a1c042c590cd0ba6196c2048af9161e1e5c58583cd0e4a0d6c3ac515781362a9c5518a9b1f2a2a5a898c01308a6105c225800b003e100415b8091226144b600f845d003a17b42fc85950c0a1c14896515583be004c22986050bda)) (q (ReplayFast.packedGroup 6 0x26c44d289b712ca0a5c07c869f1f6d26b648a89ad12e603e453b49ad823e0b244d680f913af08ac50f49ad865e1bf44b581df2331245604e809b1e9a3f040c68faa903f006c0058113013a24bc4ef89a112ce27ac0a680f91f551abe39287070b0e44822e8c8d9117506a638387b102621bf475c83b9233e161c8d091210eea1b1432889152316199c0d486d30ba224bc496893312a624ec19781df07520b2438988bb0f72207c44a82fd0baa0474091840709d225222e8c6fd0ba226844d289c5135a2a2c0ef83a905921ee48be8895023a46542ea840709d1174637e811f13ae277c5098a811516077c1d787b922fa225435785d093af047c19886fd05920eac8be89d713f6078c8cc517d86621bf454587b9103e0bf40f081df145d2a2e19888998dfa465a0d4c6fd140e25740d4917d1516273c5a3832f05920eac17e881f104a1ee43d988bb1132461248ac131013602648c491ad122a2d4c490813113fe1ec404d80990026002c8d280d703be0a64049917309fa1b5c8d351ad8f1a246411591a49d7304c475c9127a24e1e443c68aaaa24f2d4c3cd8ab29d73026c04c9127140e2574559829d1d72245603789149d7345f40d48eb8a2fb026c0ed81e103be2d1c51d915b8cce0f0c14651278262026c3c886d313c6449c8ad828f052245f450b5127813602640379126a2b70cbc37e871311861ecc4009173041e07848ad85e5154d45ce19786fd22e546ae490879111f946a6456880093ff281c3c689fea34f2bc43c68ae8a34b026c04c91a522a6464a8d2c09b0556468e1ed83030509468604e809b0ae206828cfc09d233b0b443988358a33729a43c68a60a3330bf440f87b9232f22ec38951958242047c4dd519394661e3451d41a98242047c58581a9139d464655b879d164d22fe46088bea31f0dc48b5518d878a137c2bb4b23a31a2c9c3bc8b22a31b1e3c3c18b62a317026c156917ca3132a2c3c68a82a30f26143c1899ca30b1c4c35385d0a2df0adc490514796361e0459347b18262116c225801b00161ec42a38545228e061408b86f322de0f6419983d707724614593878116360adc48651858f321e0c5ab9179856e24928b7c01d001645fc8b787990f3a2aac4f18ab70e4a1d6432081d322b645e28b7d17f003a002c4f98a9f164e1e6c3928b1b0eb219040e98b13038245e28a3c1310f62112c22d85450a8e027404c801d001606248a3835b0722073c8b7879d148e2a5c4f1893f037e03ec7da4a1b9436231217ac2cf05e9460e4978937127646061b2916a8f6304c425c84c509861ec28bfc7830f0a2a7a8b7d16f13e545f63368288a27f0274168913ea2ef1c943ac4fff813a02647e58fff02d23c228b9c20d0e26290e40088ad118526fe167833305e11ec63d8809d0896116c04c81890a9632ac04d801d0016290c16782f505e2074c18083050666067c4df87990f061e7455b8aab0e4a3e563208758937f02744c28a7b153e26fc1bb814d1fdd290e04e844b08b602640c4854b1956007400581cf148627cc52a894b130a06fc8bd8f949487007400581cf013a32ac04c81890f321e0c3ce8a4322fa45dc523893f12ee03dc8b9517d8e4a29b48bd916aa2ef0f643ac9177037e45e28bdc37b06ca25ca8bcc09920320904779517794c229b434e870707721dc28b9c09d01323b847d5816d1f71290e04e8099031224bc4b389db06f603dc7dc47b181320074005916d0a861d3c3ab87b1125e27cc4b3879d13c60e3c4ed81cf01ee3ed411e8ee08fff205c3d788bd0e251ec6197835b14860b3c1c7838b22e629ec54f879b0f0a0e8c14e8b1b164e0f3438388390d9e1ec43ff917705e644d4180869f0ee145de197801d001606e40e9858d162e07841035173859e007400587990f061e7455b8a7115561c1c367917322eb0bcc2d781d2a2e71c1c18087710cda45c61158a1694870d6c8b7879d22d6291c1c38a42a2df45ac52a4a438f321e0c8b58a4314c229b438383b90ee219b41158a0ea2db0d6c22d844b0a9645948b7838d22d945be4f9878f140d45b68b58a550f1e29a28b5c32f0dfa0b1c36c81bf22d31c4c16e9167a25622f28b2d16516461e4454f51658f1e1e745595163837e3ed28b0c3c5033d457600d800b22b3131408c41a5876e067a0d0c1a106220692092c7070249455e24d87b510de12ca0d4c3c503513fde1a48ff6a2a70adc06d514987720f6a8a3c45b0896027404c8189072615123f0c8c10fc144fe1d983508353027404d812f035144e619986f9059e0e3c26282f0a26f21e4898c8ad11311f7e3ef8138915f1ee445786b0a25b44a43ee47df8fbe44ae468881696b71cc43b94b3f8f72207c17e4a0391821ffa4fbc8d9112917ce09c828b85fa43dc3ee4131851604c450185f3167e27dc47648ab915a22aa59fc7050a1a13ec4f9879f0f26278c503812587721c94092877293ef026c04c912a8be7026c04c8a0b0f0e27cc286912d01ae23b2098c28b0d0204c42f98b5f0f0e1e243bd8b1f155e2d6c48e845b08a6112c04d8099003e006c009800b01ae036c21d912d0c2a185c19e850109ea0ffc2538415167d17ce04d80990be63b144fb91370f1244c454f51378136026459391318a1a44ae89680d69d8b1e7c3c38ab693ef23f43c489248be717cc286850f0a0e27dc51bc9250f0e24324fbc681225e) (q (ReplayFast.packedGroup 6 0x23b24d2ca070f22278a4c6c1df22e524a6009800b00de0244897828f12521b644c689ff224e0aac8b981df23252636494835b056e0e5c4c687850f222d8c4d0c3bf233d26368b589e2925329a48cd8791056e291a434c09d0136161c0d084f50a1614040778107028621a436b86d9149d21a643486fd125227ac50d89ee925321a42298013003e105437e809b013224a44d48a4f1496294c091849b0e2622ec45e87b90f5e21cc43590e509b612d42b1842108120fbc5368a5d14b2163486c8a0f03be45cc14780d511e924a616386fd0e2622f43d78817103b06fc17047ff8dfa1ffa3dbc7b7103921a6197832513b5207e16382de884f04c40d48501084e25f436b84f51302126c40f8967065e1bf44c647b18f5e288a213c81f035213d4285850102621ec44ef89e7028621a421349098e0e1c943b748698136026406b89090016112c00f83ff120a240426bc1230dfa027404d86d7093612cc43487b910e6136c4e789fb1fe2107c7fa4427835204c4280850b09ea279c0a1842722a224a447485711342135c54d8785161d268657a8785152d24a64d089e30ae21e1450544d78aa223a42b884d715aa1e1454944d7865e126c36b86fd0e2622ec45e87b90f5e21cc43584d7096a108420f8e8c884f1bf404e809b034226844db89b5137626c4494832f0dae1e1438989d311761c1c39287b90ee61dbc44a83c30ca2199c4d289c503be109a4f3c6fd013a026c2c381a1122a26844db89bb065e1b5c50d49df8f62207c0d484f50a0204c437e809d0136277c50985870342279c1978915136e1b5c38988bd11a226ec24d8a2390d612ca4f3c4f50a0227ac4f789db0dae126c1638325096621bc3da881b06f60b7a4efc1a9067a1ec4280800b0896007c28583ff09ea114c009841508b6027400d814302320e3c89f83d707720edc2bf8a2313ce27bc4ef8a0b134205342b1900d202210847404a238036002c0d4850102320b3c19e86f3071e0bbc0dc83d7076a0f641478143103e13d4098809b0132035c482832f0dfa1b5c38988bd11861ebc3d9886b100212cc103849b03be288a50dc49b131b1c4c4b2c4b3117a2576468886a903f06a4280845b089625744b3881f0a9925760d484f50a16140409886fd065e1ec440f897d12f6260436b871311761ee4439849b0dfa2574204898d0e12286c4b2812321ca15442b1899d0e4a1dbc890866712ee1e6c4c84a1b813a026c0d081270ae2067c4ce83b70f0a25da4fdc123031a43924e7cf6d083e3da24aec09d0136136c26b81230aa206844b2492f9df63be420f8efc903f1404005844b003e142c1ff84f508a6004c20a809d013602642c381a1103e05a47668efb1df23bfc77e818d125d207e04e8099103e3b9a497c41f1369207e04e816f1fde1d5c3f2c2451ff11ec60d48501228506a6098809b0132004c00587b10352207c497833112ba1f943c287791566281c4e7899913f613f4275809315a22c2c03881211cf203dc534813d06661be43f182f30f6606e4400820f051e036c49049fba286273e04e809b12de161c29e8a6903422bc407d8915139d1f9649783310dfa282c5b187910da62adc4fd84fd09d62b54587807102421c4c46287b50fca04f24fdcaf513f603ec07c8a6d12de26724fdc09d0136161c0d0891513a525be04e8099071a06224aec1310352207c49787b10036002c077895d14162d8c3c8878d0da62adc5ab896f13f6044c1c6917907b127ee19886fd09fa13ac56a8b0f00e204843898a1b027525be00d800b12dd257609881a9103e24bc3d8801b00161e043c2877916a62acc4ae896f822214f408b495d8036002c4ae8113071a45bc1ec495d940e03bc19886fd09fa13ac5688b0b00e2048409d87dd0fca1ee43da8873118a1c4c35486d509b62cdc20485e5168d24be4ae877912c1207e3d881310036002c40f854112de24bc4fd8110925f284c49b892f14ee2a061ad916a94ef44fc8c1496f903e29dc509896f00de1ec42a0809d01360264540858701ae068447a80f7122a23a2540c06f0136026406b88e494ef1ec42a0801b0016044440f87b10036002c2a089fba272044a4b7c1310662207c3d8801b001627ec2a0896f01de0444089813b071e0ccc27583d7076e46524b7c7b1103e04c419889fb142625bc09d809d0136004c0058e790b0e024c0d084f1232925be3d8813113f6150404e809b12de287e2c381a092df0cc450f896f01f614ec4be4a1f81ee26a408f813c93f704c419886fd0fca1ed446289fb0dae1c4a4fdc81f03521ec409889fb15ea1e0457485410136026400d80130016044c4be8a13149e03dc73c91530119284e167838f06661bcc17849fb8a761ec24ebc781124926b656a87811591207e0d487b10262027404d801b0016161c2a0853b0342044c40f878512c2267457a893b13a5207e00d800b0226027404d81a112ee2a5c49f893b136106a63d881310036002c38381a90e4a207c2c385410a7646848908113125226b44bb8a97127624fa4d6c01b0016044c3cd895513222ba449dc0f9122924ce11e8fea925b45c4538492993621e6c4e3481f903e1b5c39287070b0e14ec3b983bf0786275c53b481f8d5e46843928707013a006c00585870a8214ec3b9876f02260e841df83c3103e26b449f892d126624ec4948297029a1a7c7f649ad935a) (ReplayFast.packedGroup 6 0x49419d845b0896026c04c801307b6036c1878227011e141c2a349bb88a617d4382845d079e0a941588679224a28da4b7cb5f0f0e2c7a40ec2c70db220724a5c4e30aed23f625c86ce826303543aa8130912b071440ec6fd064a45a2098c01f08ba007409285fd0be21654303881d060e0cec19a8895026206a240ec1250c0e20741898707112a0acc1ed481d824a181c06a88fd103a2252494c227061e0f6a40ec391056617f400f85f108ba00742ca83db061224a422d844b103924a63a786ce91fb24a400f845d003a04942fe85f10b2a06a434f9149026106a639287710352457a098c09b024a04c42fe86070d3e1a6c00e800b225e24340eb88fd0f3a432c89a4929803e117400e81250bfa17c42ca860701aa116c22582cf071e0e4c44a87250d9e207625c854683531c9422d8453121246343b84131878619b40f3828c81ab049409886070262049406a82cf066a1bcc178896f098a24a2098c12501aa0b3c19a86f305de072c22e844b0c921d6439281a881ab0274655812508ba112c00f800b02620354373860b0c0e18041ff894b035220745308a8315d22b2459783ef06ca26d60e2907a92971b9c39288010eb124b63b9890910d30f0c33c481d8016112c00f83ff013a32ac22e801d0c92075c3ac894b0e4a1e1c59d8ad5151e29b457a83650c6a0fbc85540d5824a0354427833b125a21a458f8787103a2d7a434c92d01aa007400589b503ae21a2496c0d5003a002c43489bb03ad213e4278b1b169e1e74555484f9a66213c3cc8a9e90d3035404e8cab024a24b44dd89b5163e1e1c4348b5e936b049422e84530f66213c3cc87070e4a26d454f49bb824a11742298b1b169e1e743d98aab0e0e1c944dac33b07721dc41ea82a512ef17ac33c492d929624b43cc879d12ee2aac19d83d507721eca496c44b08ba19245438a65166624b45a749779296213c3cc8a8315560a941158a329297112c22e864914f6295458d8b13125b07141b2863520fd213e3cd879d1635035604e8cab024a252c4bb80d505522d0c496879d109d26163778f9481ab04c422d844b0a8e252c09289770262261404d809901aa2474486879d11f9261604e80990036002c0c48143022d25de19d83b905660f524a5c125112a0acc1ec49298c12146a44ac929222904c62a181308f67451c3cc878316ad109e2138a9f0f662c9a213cec51d662d5a0d4c09b0132087c10c80d9121a24943c3891882631bc404e8cab024a1174225801d001604c421387250eb245744008a8714ca26541b388690c8206a45994869969e34cc19d881d87720f54158891c9003181c3008648884f049422d84530036002c21391150a06141c27681110aea181c2fa881d10022a7c3d9c7891635109e092845b08a6007c00984270f66140c28384ed082a15d430385f5103a200453d8a55130a252c57c836701ee3f5240ec4530026007c20a8a8f14da26745878ad512c22d2c1b380f708123f52400c78712aa2c0c5308991150603dc2ac83671fad1ece19d845b08a6027458f8a8714ca26545af83670f0e2d3c15983d5076e272c2bd855d029a4022213c1250036002c0888507163e2d7c1ec878705662d3a098d15d024a1bc4213833b013a32ac09887250f6629ec593878116360acc1ea83b51d3d1ece19d87990f062d5c159880107a904c637884270eb220748c3813114aa1e0c5364131813a32ac00e800b0f661e643c18b57151e19041b381d702622cea3d9c09d195600740058a7b164e0d9c3c087b2903b049419d845d08a6112c38383b90ee20f54152869d0cf217ac3244427a2ba109c52a879d148d109e49487250eb20274655801d0016109c53d8985153e0d743cd87b3963619040eb81311625109e04e8cab003a002c3cc879d155625dc8bd8641154606a60eb8131838a3ffa092c09d02621bf40d4842710d21ecc3ce812513c60cbc44a8cab14e225bc52386d90e2622f43d78817103a25dc1b3916a903b1b643ce809d195629c416489e3065e02640c480ef103925be22d844b059e1bcc19b89b505e122564348131084e049449487250e0e1ecc3ce89e30352116c225801d00162a0452382cf0de60cdc1c98547097213148ba86ce824b04c43d98869084e06a422d844b024a22543c18a0b12de2a0453649b78dfa1b5c87287130ba317444394125867a0ee4092839107ad049622d844b024925be04e8cab0f060cf41eb83b910030ed433847b3884e04c43d98801084e06a443487b308b6112c44aca132272041c2a3480193e62954540913f230229ea3d9c131084e27cc197886903521bf44948a9f0e0e1c943cd8b1b12de0a7444a871311861ecc4008207136e463c52a49b78372116c2258337134a26d6083810d0a8d225619786fd0d4e1b4436a86d70db22c4c56e8a5509de14141678337021a26940dc84b9040e1b3c3fd858d0f722c5c57c88950ba526a610382fd21ee1fea4d2c6f305e525be04d81db03c2077c58b915b144d24a68bf919091eb29b407e8af4824b452c09248ed930a1e3c4cc48698262109c8b28b23077206a419e916d07ad109e0d481310026002c280850b084e21a42a088ed12de449c4d288f500de024489782af051e24a48b981df142e1e4451d49298da61b5c57848f5a2a246aa476c09d0132062404d892901ae23d404c809b01ae02740c4835b22d6)))) (q (q (ReplayFast.packedGroup 6 0x274229809b0af615d427281a4924b24743bc8924926f0ee419f83da9233026c1da91a286970b240a6834a922b0b241a54911860a0c040cf48e1813a026c47048d791b2235a482c521031a054a480c31107b523d60718152907f232c41f48e1876e0f6c182819e90d723e4415c22b11e1205e05183f110071f2c41988448f6721fc464885c8f6343ac05a471581f6207a2bfc8d91055135e37e871482630f0414240d581aa161c09842df824626da098c0990136049409887af013a068447480d50a82026404d812502621ebc26b82df0036002c47289051202142c089893b11c1135e16f813101aa0494225809d0136026400f800b083a0ffc2c381a10f5e15fc26b88e88aff049409882df0132026c3d7857f07de24123d7c2b501b515fe2fe857f1221135e26b904a8d5f0e2c655467189361ec22bfc2b5225d135e04e809b1ed206347f8442792d608ac4b942df8a760352098c0d50a7604c409280d50896027404d801f0036002c57485870a8206844c889c705be03bc089850d0a1613d45a783ff1592135c58142df813a026c0d089c715d2114c2258099003e004c005891501f203f44aa8a610682142c27a89a507fe105456481cb125e2cbc0b483ef1fe106a641b83cc8263035429d813101aa1abc06a81310a82049422e84530896007c00d8013001606a430085eb0c0619d41ff841705be04642bf87af013a32ac04d8125084e03542a08587034219c43c0891913951ebe04d80990eae1ebc06d89d7123915fe09281310afe1ecc3ab87ae8f6715fc19d83db0622052410f875713a51ebe10c82230f5e1ecc56647af8f6626b22bfc33b07b20f5c11182ef8622052216fc6ef06760b3c1c781cb05dd06a60928131067603542a0844b003e006c005840503521e044ce8af516760b7c28589ad07de15fc08c82cf0de60e3c177821907b115fe50988f51f750b7e57a86d7133a1bf404e801b0016044c4b08a13066203e45368713058e22f43d7881705be0d6c1b38cab151d06a62a0845d08b6114c04d801b0016200c0c5886b0cea250c21381131426246430584f30afe24fc49b8ae115ea2aec0d48ad8927f114c22e86750a8226244bd899d0352260249bc91501f203f449b49198036002c089809d01362d7c576899512b2161c4a980f91f663d6c0c68fe890d7007c225800b080a150404e809b003617d42fb8aed1666265456683ef10d6044c4ac858701f23f747d6818d1ea921ae5af818b08b6114c27a8b070afe158c8254803813a026c40185f5127d200e00f844b001610142a0845d08a6026c00d8675084e250c0898a13100628fc4b08a6d15ea2cec5a5865501f621ac48c48038a82006c00589430226284c229801312a6246420e84170c1a13cc4a481a914b22cac570894f01f6200a4a4c01b0016044c00f844b080a25244c08ad9228a03e47ef49538cae194c51749438a1a142c30649198a82027404d801b0016044c50989190a1224fe50f89ca9233006c005811314962aec4a180fb1f8906a6229801f0026134420d844b001610142a0801b083a18342868113142624642048653035124665178a5d15ca254c32b80fb10d70fbc7ef4427854a0a220d4c09d01323cec85990131fc60fbc0b4897c826304c406a812508ba114c225801f0026002c0d489b121da2adc3c08aaf0c1617d427f84f30c022a4c20a83ff154e19d454b8a9b1546102432983ef216506a609880d5024a117422d84530896007c00e801b0026002c0c58427155e182c2fa84ff09e61804549841507fe2a9c54b8a9b03522a8c2048ab70afe0fbc2b190ae884f04c406a81250f022adc29d8587084d12662d586ce884f2a5c24c8a9b0936007c00d845b094e1b5c37e8919084e17ac2fb86f315462a4c52383ef064a1c4c43588bc89331b5c39287070dfa13c427a856d152624fc3b9890912320cc418885dd0bd61c4c2748aa3117a12641f7886b8f5e21ac257492d8246126c26d484fa2ce207a098c0d5024a1e6c098884f0bd624b2427c84f0bee24b62c389198e4a1c1c22e84531259213e22e845b003e007400d81a90bea2b34225800b003e100442748738e0e15b43b9831109d11ed63da886f095d213e29d884e8fbf1f7c40f484f96661c94383809d01362bb41f785870ee60f144e587b99ed23fc40c6904a884f1c94383877312120c242eb86ce83531c9438385950c1a1b9c27f84f3094e1b3c18490de82631e243cd80d5024a1174229844b003e004c0058b5f0c1617d428684ff09e618042008ad5082e19d45a5896115ea2c3c59d87010b161b8424d840902420fbc26d90b310e61a0c3dc888b0b41035609880d5084e004c22981250262035442787050dce182c2fa8417003e117400e86010b2a112c0058401013606a433c83c303ce0a1410c8223054e192448c87b315261e7c56047b39cd62c0473989c5084208fc84440d58262049406a860112de2d3c4bb87b292df049406a8601026225dc3d9896e92ef1174229809b0e0e0ee48928977112b079c152828481ab04c409280d51232026c04c82b101b5035609880d508961174324800b071e00740eb838706b626ec44a8a651666071431a9022912b1e6453d8a5516260b2436c8894938b026479f823d211d26ee09280d502620e3c1c8860b137627124e9d135139f1a54348868b218d2716005801d03ae) (ReplayFast.packedGroup 6 0x11063f7844096670f8402b84210f5a21141f84b2f8c4a1a6c3244b139626131e3148627097712ec26386ce9657119c58b4b278f521fb40a84b23806e10845118b1f83820fca58dc5b903a52c5e35085b90c912c4e23186a10b6e1922587c047014d2c2e87480b4960f17743064b0388d201240574b01809211a452e46c98d92172257cc5dd08252bd6030802695e318744284aed94ee0fca574c05322092ade0da8ab695cb10ec28d4ae19162225a0c7c18f10512b7621a83fc95b3229432f4ad581ca057a568c02b01451336230804d099a1012566c4831593177433c4ac180a602d255dc27f01912ade2d785d70b292ace02980b6955f121403380ca955703940894aa7843e024a51fc731077e0d4a519c2691545268601081109313186c1348660930310bc20b494f8bba105a496c0671065237e24280670189236612f8aa291a3014c12f80b6919f00ac51f48cb890e2682464c05b222523062378a32812f11bc04b48b9890e262245bc7031259227e380889e916b08cc89d48b38902447a456c7012199174e38085d28bab1c042ea43f187c20fc21fac3e107e90fde1f083f687e70f841f944d98e061362444c70321c91c4637e87108e271bf438944db8e06136a3b4c6ff0ed11d9637f8764881f0f8c20742db858e0b6a16ec2c705b90b8616382e0881b0f8c206483b85a22602419c483129d201641d88048ff320ec3fc47e790761f9a410c8c110411eb641987ac901720cc40547f190661fc23eac8330fa921464658850800f232c003487b911221ea437c88910dd1fce44487f2911f22b444748b191a222c2446c8d1119d220e468888c901b234440647f591b21fd243fc88311bd1ea645c87a8909722e44254825919220923d2c8c90f492166464887e8d6322dc3584857916a1ac242ac8b30d61110642b844090a72154220485190a61102413c85908812096428844085fb209c17e4823904a0bf2410c82305f91e9e41082fc800f1e9c00347ad8f5a001a3d4c7a9000d1e963d28006954711e48784a9f8086100221bc3e5086d2a6e383912488070f942014a978e0e4482549c09d1959058604e816082bb02740ae4163813a058a0b2c09d02c9106e1f3841a88270f9c20940c38136030a547c09b21b5032e04d80ca95170f9c867476f8e0e1dba543c32b17d90d66168835886af0b441ab47778e0e1dda3b8c7070ee1057e04e815e894f0fa425340ad813202b2057c099015d029e04c80a687ff0f941ff47758e0e1dd2076c2d501d90bc616782f095071c2486b45e38e12178a53dc6e321a510661f38418882b0f9c20a459587d616521fec3e507f910161f2840488030f9420041b785a606da064c09b0191031604d80c48157026405540a9813202a2274c70b09d1171e1f285c692930f944a448a381324462450c6fd1a41220633085691142228c4404a77907e1ef2527c3e1149e0fc22e3c04f08c2132c2e3840494e3120c22f4a1b8a56286a536c3e7085625224a5c481129529a6221844f0a8d299613b831a914b220c4524a618b5a16ec3674a5d87ca13042024a598ebe198252ac48b14a709fc33c4a4f81f201d2525c04b03a5291e02c83e30f7a1f3c424807500ee02d405b840d02420ebc0ef8a3e80bb017402f831a947f258403a8a3b865a26a251bd123040d28be20f8037145e124a519c02b14651f0641987c09467025c517c85f0f8a028a04bc4230925025604a8009012d289e1f284610982013c1ff4a2380ae25820ecc2fd0d6243ec41041d183b2003c0e84195832a0c6a50dc5290d9d285e77e816d1fe9283e45d870e90530bf441d88288fd7232c3f54a0b917e1c3a503c51b0c2e444430649ff8c2e18542c685e293f7183c27b861093e71b9c3ac49ef8082087c0ec49eb87ca118421c80431d6d1f1646587c493cf0fa422f49e387ca013c20049df85a243724edcaa115721e0c558472f8e5e1dca1aac2d1077a0d524ebc2d106a9274e25086ce93972a5422f48b191621ac24e3c0e50231271600b81d280f70f2c831407989521532000c07b000201e23ebc8b90fad221e071815490ef221c46088769377079c143435385a20d4a4d8c05b019a031a4d6c05b007a033404849a58c5a18ac36749a18a4e45dc2bd499d8046117a4c8c133022526263b6857a93031cac1a9497b87d61b3a47ac33b07a910f621e88f48f9720cc3e549778132016c06680c492e702740728cac92df1c2c383857492c300ac03b47ef91461fba4acc2850cfd2556222844b12a70b541698026929f177421684169027220c4094817806e205a00dc01b001a11ac0574949809a118426683fe913f0784866457d9106227a201c04f080515e62be844f0af1250e22884590aed24fe38383bf16b51dce383877292771cac3ac4437808610dc2014925859e041c19b82f086a30b441a8492180ea1f363e688c90f75246622d844b098a1532476c5df03ed216e42d844091d320fc42f48e1892222563e5883310cd0d461de83508f7f22e43df486b91da26520d2d12f206e24640d283db076621aa0d2c1a5225e225419f8925124122564d083b92342225447441a58132026c06d809b1eca02747f688e1031a40c40d289a10772225604e8fed01323bd400e800b013623e41a4814d205223941c6822b047a23c480b8895039d238647088e889cb181c28c41a588b6)) (q (ReplayFast.packedGroup 6 0x28de02380aa928711442c2c9430aea0f143b84553a05200c41f0841d0aa6461c51b455380ae107441e88451082211c3e08861081a01d4248809709a2048409985810d02161488686230d12154a886d1c10bfe145488690411ba6373c656510d8a86410c82088778c4a192a2c2c61d0d1e154e412849f0aa6161443b84d8946f015c01883e107e60fc451b885f10ba218442387bf081e103403a80770e02162c0f0910d23623ee2886c32d02420fc424d83f30dc20f8430e910d10a2081c3fd87fd2252257444484b30a3e03cc45882cb000d28de01883f30b2e025c51b91af238341045979042a3631b8403a8077065a03cc0d8c007035a06be0d881af0fc546be3449044946f12442c0809700620fc425483f30b2e015c1f0861d221a1a1451b88510a3a151c0be8fb920323fbc023821901c6456e8e081d2946f015c3de884900ea01dc207832d146d2b86570889e9fc7142c2a34f29a35220623f3d15b15a91f8e10391d30b4508b681491af207610741168ef701de015c01882450fc61f1441f80a307e60fc40b3823d0b2e1b84794885d10c2211c3df840f081a01d403b858b02421f9a794c4c50922025c2c086810a8e116432490408fc700c43f14a4f8a4e46c2116c41d045a3ee2429c4590c911f8e02b87bd10921f8a116c05700620f84794822d10be21744308a4f107e211c3df8f2507e60fc4207807500ee1a842cb85cb01e607e430780070e3206b47f18f08845b3ca402b803107c212442c091d7107e0fc477b84a90f8a028c0b380f901ea151c03a80070a3a1efc1168852a3af124402b803107c21ef4424807500ee103c2068137026a078477b91d701f203c41f88b33107a06b410387fb045a44a4412849f0aa613628ebc1e107c2028c40b87c7095a210411e83f323ab081c86a91d391061ff2794c0571e52293c77b4f29812e1a3c79451cd907e4732794c2451e51474622c8546a39f140c2a351cd8c6a0fca527c03110be21843e2883f0f7e293c05151cb8972130c7eb51c78d4201242db91c6a39346d424851c7815e10142a1864ea38b14b40b14d338b7234ca3f1c40d081e288c3f18074a3871c1430751c18356001a7d9c64f0c921c9c7d947e38242078419681390fc646a411e8206a37f1ea43e351bd8b6e2cba8ddc435207146e642f849096172c2c42e51b78faa219a8dac7c110cd46ce4258860a36312242bb51af88de40ea8d6c015012546ae29981a6a34f034c58751a588d202ba8d1c6250cf546863ea885a95b3113c0608ad4904f2b64413519f808a02ba8cdc44102a9465e06788a2a32b033c58751938752203a8c8c1f905794636532819b833603128c5c58d0d9d462602c84790169264601883f100ea12a44c85187808a46160c180aea30710d44a4497792ee0f044d840b984d202e28c0c1632166057a464c431090a018420b88c9082945fe03083e7086222ca89ac0612269441623f9104a2eb11a48ba517d907a43a48bc517b864a1c428bcc26f154545d60be80a8a2e30c5414345918b22106a889d113152545be2a585470de21c9c367516d885e253a8b4c06716970f9c5a551658e620efc3b8515f8a8a15dc2ba819d153545763408616a2b70ef40b1515182fa02ba8a5c0d3015516c62d885c10d9d2aee0678abaa28f062c05c51458cbe22943e9513f898210ac1ff513d80921194260843507fd44e60f78593036d44d6219894ea25f161c2a25127828e050418d4a65818a29940635125866e0bc2891c3ef1549448629385870a8d447e0cd819d063529961e08a64a233010402d80d121e544560bc80e502c5444e0cb911188be058c399835290df1ef43e28ad089770ffc20085ad0975215e0e480268a4b018c032831a832b065c0ca45238a461494259886f10ad21b6447886c946f078451b889ea1f71bb438c914ea1ef2cfc3fd820ca1e319ec2f2867e828b051409f831a94e30f9c53850eb807e44f2555c17915554396020808f0126085c06d50df80d60c6a21ec43d0169437607290db807e435e26281430225434e3508648a19f137c25350cd8446074a865c0b521d6028a267c4670ea2133c2a650b3877a20ea073c0e70d9d42be02980749007200c051494f8906253a809c46b015d40462ee8610a01b11ac804c047015d29c63128a709fff178420c4fe989a212a428b4fe38d4216e430781d10dda0bc20e3c1c7004d3f7e08886f902253f761da83d49007200c1f94fd78c523ece31386ce9f57044408986f9229d3e56071816912093d6e01080e1039e0b5c0804f55881e09742e586788f971f2c42d4ec594361b3c314845e9d73165c1f94eb789c2129a759c1f900ed2b2631284830d362b225afc47d16bd3a7e36785d90b29039e07384a697db00840e94a4b94960bc208dc4d10819045608d800d0229170e23385c30b662fb2740c4670c8a39ce3a889e78e96286c4f386ce9cd7086415e4d338432348602581d30042044a656c4670b6a16ac5f6ca1b0a96151c3a588fc96c72d8c05147e7865a168c09c87e711252d8e3e387bf00e92d7e0c680b494bb013c52e4b018b6e2c025adc42d08012d4e02785c508091dde1df87310eed12662da8498969f0f0c3b84b4b885e22ca5a3c6250d36119c32448558b46223c42a4b43888611443244b3ba262208a52ec4630b8a297259bc6250d3a1922574c47f15d1) (q (ReplayFast.packedGroup 6 0x76c1878a9b195245cc67a83ef19f104a628d85110252281c30b8301010e0522619c42520bd306e67b83ef19e530260b7904097df149c240857491eb0ac447a4add88c22b725f5c05308ea2fa68e4807480ab1d4402a8be91f86060c7804be98eaa1d444ebc2412081272e02b842100e925960e0807686f7081c08aca430e25015629c92270de61d4437886ef0eaa045402a85470a4e14b47e184cd209a410437986b512ca272c1bd8377199e275c1b58cc893971bcc37386b513960dec5f4837719a52fa64eb836b1995272e379879d0f061e641bd89cb07b22a7c15b83b919b9272e66a91af127e0f146638c8d029a3fe24b2c6f30dce25944e58c3d0f3a1e646188be71875272e37786e717d20dc437386b50da2272c62a89d706ca312a4e5c32505c244ac4e54be9838a31e43ce879918a631dc5f3c2b707b112ce24d84b292cb1bcc37886ef0dce1b446398c7118c230dc19283ef18b213e4634849b12c9272e45e91da931b0edc54f40558ea2118482687550de21d4437992270a721b9c08a8fc308d2111c09986b50da2050c06f828f20822634748905f1e0210948f688030f8e1efc000921700a2015c02a905713962f962c18b4b20c9272e6398c37064a070c1038f2905c1263606b8f0102da3fe456a80e502c6065c1a9453f876e068c18283d6822b04547e14539a44e1bcc3a886f10dde1d5437386d10a8214fc29c8115139648cc7e1904d131a0f64332904117c70f2c819466598a2199407c8be2931b01bc2c080d3131a2f9c5f2904097cf03440698c51044600e45f3905f1e023dc423a8371245630d461c87c507de46e25f3d03d1e4a3e4405184750f8a217c2488495083a45724c6c28f05560ac40e89041131a2f960b78f00931b263416c9022931b30f4604898d1835272e37886f30a72489c3a886ef0eaa1b9c36889ca91c323840514be381ee3332332c66517c5272e2a0853f1396487420280492082408c1298f00939704542c089cb1f863a44826803107c22f9409b858720be419421284710922217c42e8861107e1efc90783f301f603cc6198c3d108e1c4c21788c320ae223c02b840f00ee1e942c581bd0b452f96018858117ce2fa41f78be50b0e417c8328471092221843df807500ae10bc82b49cb822a41347e1858120823a440b78f0113960f2c81980cf20be3dc4212805308ea124442f8861107e1efc90780f9242d272e4e580f901ee333466c83d90562074464e81c12045272e820816f1e0219941ec80cf20be3dc4212805308ea472490b49c780a611d456087cd242d19965f580fd17dd14e629c853f0a82489c37987510de21bbc3aa86e70cca272c4e341d98b160762606c067090a105257cc48315f12c1e15883d892cb25948ed4a9f867a0f5a4e3d04d138e417a4e5c50b07f9271e748850b084a04cc2c089c70c2e07e400087bf10c2125c248868908de41ac5839056938f04cc340924110c21efc90b805100a6015c7b89057090a19a627a84148ccb021c04480832082185c340905f2482217c3e28c0d0cca3c040b6816f1ff2271c7e14665a0be185c54f904d20820264069903307b21a8c1e591350c26415c3328669083e272a606ca9f209a41048f68c0d1e020f2c0699032a483160424a84710b0e4192606d241181a0f6415b8616a483491461c81bf248149160e09240a4871c4c44188bca48302bc0e88f1323da421a4cec99d02c548fe01e80a8a47b10ac1fe523b884a124291cc4730d1a124a177c33d05de0f5a91bc6f30dde074291ac469146d2ea61af8ba8a467010c202523188f247d2628cbe3186203ec628522f88ea1242916c18d158148ae0b780a2a45311841fe52278ea241b2912c1850229488e2b883c50ee948862348187015d487e18781eb07b60adc048521d809e101290dc37706f60dac663498180ce260290cc03115da485a46dc10d11b532c60ef81e31961485e212803100e9485623a80b6924311d40298921016d484e6c980531a851fbe3f78862a3a71f1442f8492900700dc40148db8df20bca3a1c71d23a61d0c44688daa42311d4249520f80720fc2906c493007247ba8bdc6d922f5482e3db88d4a41315fc466520788de124a902c4751f0d480e38487070ce948060298076a3ff1a4c8d84905a1ce2412208c4e90822146a8fec61b08e620923d8c0530f6115ae0c584d10ad547ee0c585768a9f016420745498a92111c2a741e787820a1a0acc72b02b1023e047809103ce449a8a5c03d229547e63af8568a3ef061c05651f580b210328f9c8950929233e0158053156602d44b08075075e047c14881df119d47c602b840ca3df23a41f851ed806e028a8f5c00922a147a624580c6a29711ac8a551e78862024c27d8414a3cb0784105464f8bf2074a323c6470892193a8f1c07122e5478639287298ada2a5a393c7270e52117a1d8c3b10ec9477e20f8490a3bb0f94230845ea3b71b6438949d78766275a8ecc38d07ad475e0338485018d474e38e8764a3830f0c3368a9aa377199c3ba4355872624920acc15906a946ce3498096a36311d424991b7016d46be3928772a343063429091a10169461e293848708bd425634e848b0cf1154e8d98096845b40f48dd822d1d0d11b62538fb2845b08b42a9846d08de11cc23a9095215a3e3c13f80cf018e002405545538aa640ea886c4a71fad) (ReplayFast.packedGroup 6 0x29c46fb847f0c4609bc11888070f561ea43e980531a9210cc07f8179228e2b52162c46707c20b3416580590f52201c3eb859705891f5e16482cb0c922cdc30c92a51bed0b161f082cd059601643d2883d07e6055620f903c81671f5c1f082cd05920b2c8df91ed0f921f0c3d587e902a2055405982c48faf05b46e642c5887e08c207fcde51b360b1407f816f1b9903fe0588d9b1bca0b140308037013e0b3416391ed0f8e1f5c07f813321ca37341298dbc858b0b140bf8da8858b1d5c2338475006e0b1469c8da9013a14b494c8a710a9612a426184b91bee16047eb8dfd0d12125442f883f07ee165c32650d38b2e434a953c75725314a961378230a547012c4c851bf859a0b2c01b91bf23d921a64348674a19b01048664cc78096331a70cc23d1c314a861f0881690cf11d41f082cd0596014c212803109261eb4433529f807a332a4b9c17912e516c629585b0a53b015c90b4c3588de108c61a529b88ce1d5c94c81a3225f149c89752998a5a05fc2a650f3808243ca94bc5e30c2143fe8938092a1af050c86b4439808610e487f529590be123a45fc8bf10594a4e240845ea523107c885528f823200840eb528d820a009a945c4e3085e2be2944c06722d94a1e22f897b87d225ea889c00d0022444a942c0cf19b14a0e01781ff199d4a06027913ea4ff11cc3428492a4fb20cc93dc009227d464612e9190a4f319e433b83c50c5a438a93bc5b7187949d6231842b0b6e0ff2939c5b724512d4e2318b52a27f118489f4299907a211442090e90f82218405b80770532124a44ac04909822252938c47d016949be75c86488cfb016c0688cd88cef19f42288676a3370d24311919aa4db03940ae466f8cde19cc22f526b8dc6207a934c6e306ca497a933c55b17c9499637c810d22494576083915ca4c7078c32a88aca4c30cbc388525f838a0b7226bc32f09ad282e26282f091a7282c469525d8a0e044292dc23d047e3d2292cc0710419495e3698710a4ab077c10352538dbe207a928c6d905b9493e199924d8de6453a925cf6706923d72924c23f1e01491e1229022a48b3d2411f8f14a4831c7c48a523387861dd2916c3bb06b11ec63d88ad0a44f223445e48a788fe229a90ec8a510ca1252907c54d23f7165c25483f690df00ac029886f00ed47d634e8876a3d30cd437b81cb05e5474e2cb8802a3930edc1eb51b986720bc2629c47918a526fe37c810f137d46161dd83dca2bb027404c8188a1bf1d5c325490d921e243401348858faa221286bc03f235a435a855c18720113ffe3aa86ce9f47019c0134f9185c608740e74f5588fa48b2792c04508d24612764c4570cfd333e02b8423199d33e618a8226999f333c04b4cf7866e0bb22b4c06710ca15a4452843f0cb9229e45380b699eb138c5f74cf380c2024266dc457004d336613f91e899ab3cc412090aa938b00244e248a78fa62294330480b8cbe202c4534cd380c2105a668c47500a6124c667d1b500ed333611e9086999711a40554cc9866a0bb2663c2e5039d32a6033894e91030314063818b04ba22022b4c48510ca217445288590ad215940c584d10196106c12e85cb0cc5214e2238852993b0b241d58828991b07842e9c58b0ba531e623986850929267604e8537069e267261dc479187531c623984928c43186c310885498b3189423391870e5e117a62ac5b908d62cba629c05921d2211c7aa80b698a3074c0e881b505ce1b3a4d8c46b015925de018842507e1023e4d88977011d30f621a84c1245130ee42390e900b247d405a84d123f530de23384590c7e153261ac057081d306e2dc864691670f9c21588b297d7097411849e380ce1aa61f388b2896f10b44f144b1896e1aa42584be582462222572c06b1ffd2b7603490de912b11941ff45398066028c44a9206881b41942c1905e82530f140b2411b810e0d040a440558ea21bc4377805515ba413202acbe500aa14e43a886f10dde1d54373811b20be3a4482080d101a62b940448087025211c423a846f1f4645fc7cf412980723c0430b922b0d02474a08dc11b0ea2417a08dcc1b00aa00e41f08be50a72489c37987510de21bbc37386bb023604a40b7922b102e1f1c3e287bf0fae217c5f5813301f6145461a849109261e7c3cc8cd304a60ac42064c3588e211bc83284e320ad2fae094816f00ea000400181f901fe0b64206c1d1204504a678080cf1ee1046e037803901de02c423a805301ae046c0998515025241942c1849110be217441f90e907e202d407c80fb031a30dc0be8ff882531344234803907c2149c271854720ae05f4052840d1ff2212442680e3107e1f0400383f300ee06ac0fc81bd039e408a08dc05308ea2fac03a85830f761efc83290e9108e218429380b50926062c340868920d604a4243842f0aee046c82b4c33918e1c4a60dc7510eaa41025f2c7510eaa410437786f10ea21bcc9138539083a48a482686b518662f9482f841f1d22415c8bf913520ca41ac3b785830ebe0dc466d4be58dce1bbc37887510de6489c29c8055083a48a48268c33186a30ec15b8c1b17ca3b0c288858309c63b225f2c06117ca417a61dc41d0c2e0ac410c822318363b0c750848d18730b646684c358dce1bbc3788751244e14e402a841d2452413407786bb0252107414786f10dde1b9c35b86d1056a0adc34f86130bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x4afe69c92bd846a410295dc69520d94ad64449137113d4aae64e887c9d5f3abc11c82331d413abe11c8eaea53f11a40c1854ca2e303cc3d24eaf9a7208d475750ffa262230a4c0c485130122664fb889890ab19842c5849d0e422152755c6e11caf435445689f711152a9e020843b154d39366bf8d469c970c448b84e498a42466a718c0e9004d1c4652187109c1b0b3c16981d49aff033494f49ad887626b26bdc6a3178535de45a8f129ad7172c32f421b8436084418d4d69887643aa6acc2391de905de0bb81629aaf10ec87f4d5380720fca6a8c865114a197a6a3d2bb1de934ee1dd82868cbf188c32f482785ca4892047c08f104e2f8c69d8d570842392269dc425083e354a5f1c4852555209e047841d104e35fc72b8e31135a087c1258e14904f1c2c384841d00b6106420f8d7b1c9a38ac4d6821f0496383a047c08f1bce107404d8425083e209c6ac8d471a7635441f3806712a6011c1258d42904f1b2c35d83ed0136016c4138d771c96033401e89ad12a6087c70685c90b3a244a413c05b01360f9c95a8953007a360c6b5824b1ad1023e4138be3011e3aaa863c2610cc13aae75590c6a2a334e4127903ca18f42f42108ec29d5708e47558421213d3cfe2349150811f107479f80cd007a023a862c283033a2a3a79fcbe31e373c6c79f4be3883e10944138be31d7a08e47544d3188d205f4654c52d0a992f8e5f180cd007a1074047c08f088602aa5f1c41f104e3ce411c8f18939f177c698482780ce4af495f92c11696121420e8067082e17642e58ca907ce4b3485190c507c2209c119908e904f428c04d8827139e4322413d0c70c46428c130847b104e14742348d3908be432435183d9207a18bc3968be325954b3611c92cd259f08fc83a52cd9a72090c81e52cb8ebe33fa964c18102314b1e0be92c58a5a0582961c4eb0a994b06242841d00ce105c2f08ca901be079a95fd2bd090a10740478f3f090a023c78dc2391e354af695e84251d0a109411c8e9083cf237c0f391d6a57b1074242808f1dea1074242808f257708e4780465f84c2197a047c05b019a00f404752b9a56e151c3aa8a1aa56f152c2a484c314350bde31282f6a22b14b488a52b58136016c0208952857f09ec06483b7057d215e0e68856a567074450982c297db00345f652b180a23acc4e250e780b6439a0cdc06303354abe11e8e12a55b111c22c864aa5571c24385806708354aa62338647186e1932952c23d0482420292bd0250d12409a928ce930d123a52927c47308de4162915c425083e3a2a6cbc4670eae365a90cd06f0b06419a903c70908353b162338ec4900f110c40351f788ee47c28f9c23d1f9947ae23891e78a4220928edc6a11835476616782d10739471e16a82d102c5470e20f8492a37f107c9034d979b6a11642a54d9191d2125a03cc079046e3712059c44708b2193203cc0b300f236441208d969b2301e40598e190b7208f46c84e198d421eaa357c6f30d5e25cc1784e11a3e6028a6fec011004a073a03cc6a100f136c624480ca9ab7110c228864c97d71bdc8a74bb58972153252cc709238501e603c82411b9908c619991c880f301e411885b90432191c0e8838f05750bde2ee8e02846301e411884670eae36d4323845108b2165c06580511bf908c611882f70316119c3ab8db50c8e11642cb8a59059a0b2401b816702fe028c3e187e902a208f46d84a59806e152c2a6858109520fdc42088611c322964239923b092a1a246ad42318c4a36d203cc25d08ce36d430c845905920b2c3ab86470b2e01e41184a59847a384217dc47b14b10bde05982f7238e02cc17b8beb04a6365a17bc6a117d60344233806f051e0bdc17d82c9058e2b5411191bf057a0b0c314827b06a62e245d38bb5041a43ec55b8805176e2ee446390aa97d71a843ab84670166192c32384590b2e01e46fe805117d608f48e3cad51b212fae3ab84670c96186422882c9059603445f580c6a37f192c06882c9058e088c58b82bd058609ec55b883b174d468617281d0a1cf034406350df88fa468225dc43509752cce0188b32a1bb11a48f550cf884a48624c4c06123cd1a1e3438988a1571e3492b5095807248aa71ac6d50e2538b623591c69c430ccc8ec4e0384fe42526fbc46b0155366e19292508a9f11e42a74d4588d247da6a0c32523b514be29790ce9577122c55d4d3988d242aa4dfc38d137d2ade1c7924e91b70cdc46d43558de60d52405c62b156d201e228864a816702cc40387571016380c3238681046e3512403c80b01661a8440385970b72119c3ab864b08b237f4029823d1a81201e35080b30f571d5c3234079806e201c3d588410f920fdc8f6816700f1202e7108e0301661d5c233803707c2191c597864d0d0237dc22886191a72014402c8d9b0866105c2e5847f05920b2c137880b046134e623f826f1a71380e2dc823d046e380a710cad5047a36f26fec03707c20b3416587a5237e20f40b3807907ed35166a288671c59379687381569a9335242494db588ce437a6cdc2371c4d292e52581d09a9323a41f94d39859a0b2c3d487d1016d2b5623382230d42010458b85b9166e074c0d981b508a210ec00b87d78c22185c8f385e28167090405942c5876a2a7a07fc17921b902ce11b8e21016636d4296809d08ce00dc1f082cd05920b2c35082c51c6a) (ReplayFast.packedGroup 6 0x3c482f40f5848240f2078c7dd01e24cdc0dd80f5048a00dc20687c30f8e1f1487488471082217c1f9822907e1103684a904081eb1f740789337048a00dc1f080f5102e028c40187c30f8a43a4423885f045348bc90891a1081a415a07ac223266e06ec07a824502ce05a47fc852d045220f442090e9108e21849179211232221bc25c84c3081a415c98b854f23122a8c83585cb0316097440581611cea19da206d17f081a41b2437c5810a5a29a4836840d22fe30ec82b4229887637c46fa803707e60fc42cb84a90c2e184438b85cb20da08a442e922f18e21604206906b0a92175c3a791910d9e2fb42974229813e211c2a7919120ae01044c490e50a1a29a207ac475048a00dc340869f2422217c42e87c5107e43a405183f320d605a42cb8ff923224c44137914681e3091474893370fba091401b83e1051e06ec82f81af08ea014c6f98def006e0f8407883f101f203d48578229124106ee1228fc2835f200c40b80a30f8e1efc3e186e100a621bc8579171038206ba078c053006e0f84422883f0f824bf48579201037603c43d641af826e06ba114c7bd0452001a9a5c6110a06183a9a4ca830c1d4d1e180828c899f41142c1903e81cf119c267854d0e96039a9a0c467222a25cc1de9340a68b3dbc238923b2687160c7ba53418f560d4c41d86290c894cfe22c854c9f4b11cc7d2532184464c82997d0e9108e46823eec2410fb9474e0b391d2a5cb08f46df50d7847a3a0a236c85308d923a601b88e8a11710cc20a4dcd847a422a699c43b21ad1f766e68d330fb9468698b93249a6734cc6e88ad52549374612290409a67088c1228d3320be374499d4d33a34234cc8d0803702ce23a63508e191b2e165c2c083f311d248ba8d0c22325ca4cb28c8c23d204537462dc91a09b9b37343ee4d919b220fca6e6cf67048a4ccc11191a10b723dc2699c8030b2e38623eed32f207a091401b809f0fba06e410c8f6701ae41047438dcd1ba211d435092fd057a46443e2825d07e2028c49084a902ce04cc69952a5847a40628c8c83d108a43a43e091908fbb4cbc81e933d267e1f74703c23d1d311f7603c847501de00dc02992a507e6433c41e884521d21f0455980b52402077c1d7811f065a04e43ee8b3f047a381a952c59700f211d401b8467166e4114952868918e2334442e8861038243a43df8e07119d4cfe122907f847a41fa99ec23d1ef14cbe99782e50372091401b821903a2165c2dc83f3107a211487487c1266e37cc748905f1bde11d44675337848a3dc2998c75708ce1932997d32f26624ccc99b9339806e0fcc42088611006059c99c933b847a407a99cc6a1245e16046cb5191a40246445595337806e0fcc4208861108a1f0441e90e9048a3a4482f90f580a6480423a9211016e07e487a5335847a3a82999c23d1ec54cc604f80d6a65f165c70c932d847a491a5a1c6a116854cae8748ab298e31a2463851f988fe14840c691f8a6531d5c9545327857a0b1416152d18b964b42992c54f2462462455181e3115a44de89b9266a1cb10cc03090e4a6470ee433d532180c235a298cd0fb022d09e613c9318a5bb0b5496e531f8e121c1430a531d8876446298dc2cf05a6073a972ccc7002e4b9298cc27d06354c561f983f10b2e12a498a5317954619542a7531580960b940c2928ea627434415e50b392e644548598ca8a0f30b3c83c531182fe2fb45494eb990823ae2987c50b0a914c3603289cea1830ee419f83d69d8f049c0a44ec19d8243042108ec69d83107c2128ec0a61707841bdc32f06f506a689581a8a61311f441250118bba45b42418af92022185427085bd0e3226944348adc9f2b172430944418a4211047ca530780c21062982c75f114d4c0e3838676a6030e2c0b152ff8042003c08c52fd8f7a1f3c46752fb859e0b441ca5011885e404297ccadd0d511236631848d18c147be8f7849299e710cc67952f7a5ea1bbc30b52f58c2e18542c685c891fb130c47e52f380ce1052978c6ff0e021972977c52d02fe152a654c17919514bb60b480a29eb700347ad52eb894e2692974c16d20814b9e21d90eea5cb050c55352e387660e1c41d52e18842288a28ac4d10a2945c68b88074a5bf0cc438952dd859e045a96dc25720e54b6637785c8a5af050c41352cf8286131428d507986660c6a45ad079013e22d2000c001259e091481950ef808243ba96ac7190a314b3e11b8000a59b05a47e141e780ce121420b91d703e6079a8f3c47b23cd4ad638c8614a52b2bc494a51518952152230fc0570c3d18864d288688c3f00c403b91f1081e4a7409092b48aab187c310448f8aaa123a78dc7050a31023e1da8286800300040478f1b22a24b3c85151519a7240f478d824321453c6e82f8f1b22a2417a78dc24b203d393620a85e98bd2106a6bdc2352079351e1dc8774981f10bc6bd4827898a209a047cf1b000339340478d470002303c966823f202d4b4e2c19036a5a3097433b52cd981e0004965cd39048640a2960c68f206d4afe26f86ce9d5f1ccc1ab4c0fa066000611c8eaf257e408c000923920d6303c9449056981f408c0ff80312576333a000c1ff006221843df910300ee415c02892c110c21efc8819057090a00c40ff807700a2000442f883f12ee07fc7928fc301f2091c2179041082e061c62d85f1181d4b06346916d20d5)) (q (ReplayFast.packedGroup 6 0xafc22f80c521a2189c0c582c302a20cfc3f68eb925dd4c068e98135047e033c6a292fd8486406297dc62906b14ace2d585b509723b12923c17d0159148e2918af0a2bf149c8af5113a3a6444c80f4895883a22528e9c13511d3033c91a4135826a23a477e4def81d637ba8c6ca130575161620e8a2689bf11442c384df0b0923a68e98135048a417c2dc8e1901e9103610c85b90d42476c70c81d10c2e1d448dc4135881a010c09a8e608a3f147c26c4135a48e474c20681b9051e3b8447481351e01173e1218ef6895712248c641358d0a35846b28031083e49fc667885f10ca2174430883f10fe211c3df897707e630d48fb929d095a12ac2cc85cf026e04d410387fb100a3c1489488af118e136439d875d0e261e862c187a091d300c410c841f0b721a848ed8e1903a248dc1788f050e324acc638440da48e474c2068043048a3a442dc8e1920fd1036122840d1f8616e47e18e1911d1103620f824525e631c483685b9083e4bcc6388e1908194bce42f88610f8a20fc3df8ad112ee03e494e5247a48e474c9528ef8a48f474c0219247254a3a22977d3490579491e8e99247254a4ba6122904ca54b16fc61e5247a3a608647a785b90d42476c0e88bed14b2214c1678a13057602fc5898fbb20a21a24460816702d2057c7f851d3a3a64a9480f8ef30086091474190230d42491a952d2a522254ace02b841f10be2174430883f108e1efc1f98c3500ee165c2e581f90c1d4a9611e91d3083e06b40218e6100ae3b8401d83e31e0a31c442f885d10c220fc3df917112ed1aee23386baa48f107c23b92250eae1f72912c54f035e160442f923aa3a7474c9528ef31b8636fc9238b1396264892952d1d3047a49dc924529b886a18422d8c5290b614a3e11d9044a4e74cec77e5225886a49ca8f9c5b71c31474e80d823d1df1444e88980cf1a8a19f28bac757030a119c3508e191b6a4ab440385ab0b6a115c2a684bf1d89444e11e8efc935b11a404d91750a5a05f4889443984aa3c8213bc32f040d03467eb933080874c74068805b0872010c0a08277135a35ca13bc043028208f4705404384ee026c02d91d307ca010c4a951d38282016c0688e09047a35c401e87c992aa02aa247c4730f921f0c3e288a5104a217c247865ca34308fc1228f0a84ef26b413b5133847e421213bc27701a2016c21c8141226608fc785513380b6034413b81410872095c80d42c184b2095c83d427781a2016c21c8141209a088c35082c101a210ec04a912704ee0af20a3c23d203505064d6814101a2016c11191328283051c0a080411de5066e244819a828f051c4d6c2231359451e3478f4a828f08fc0a081471e01448634486851e91439e020931a9e4708ec791467d847640f20a3d12122d2016c0688147018a066c873827b04ee19f4350822308764c7c04a89ff228e141c94d51218446051c873827b00b60344062843b012a468409391210345051e06882230d420b0411186a10586114421d8095028e46ae6da83d6a243119c3ab92ef25363ffc28080948583016c068827b01860edc1604fab824e3eaa88cc18521b53ffe3ab84671ffd06be01b87c5107e028c1f983f102ce06ba6cbc1851b2d439623391209fff4a6427e86ba978313140c2854d156e48920a0c43b0281299634084928d771d5c977414181a2088c04a9119028209141f68a6504ee09ec35d86a1263e4b9489346bb812a3e5489382cf0d761b2c70b85c917822e340e18baa94cb03441118a650d420af2532c2452232464215cc74f1ffd050687280d1083a088c04a911907da016c0a3814105722f8c24288df23ae4bcc3548a65078213ec27781a325361aec97a82ad02fe4bea15cc0d1083a088c04a90e50cfa0ae4350931f057a09dc4ff850d0a0e119c3ab92ad0a890ae6068841d0446025488c83ed057209dc13d8f95224e477c20f92ae9f2b1c1438486b30d7e3e5215cc0d1083a088c04a814121ca016c048800d018e030c221844f09120ae41e781a3235605fc8e951df848a37328e9c163070e152a8d5c50102fe4a641c381628573034411182b89fe7070c40e4fbd9fe605a47de50e5a1ca107488c8df2899f133c81e4df3848a37ca872c6a101a21074111809500b643948d0c2230d42034404a827b228f2a7c16150e581862634160507f84823a1a437c04b10dd3d4e9748ff89c0f46ac0b14df3848241fa604cc091f8537be25c84a69313149c4a5486f87e60fc42cb84a9251d06ee1f983f1035f165c25492a881e306ec0d780f115aa4cec56a86a110de1f7612092a4845311bc8ef41bb835e03c43ee82290b2e26246f781ba84532b5435087ab045137be6f988028453090499e41af835e03d407882291bde1a843ab87ab23b6165c99c41af84521f740788def013e3d4c06b8f4f035e090470341af848a0a3c0d7816f254906be01b83e1035d3d4e11480f11bde1a844374f4f8d4208642dc92b323b537be6f7898901e937be4c48df31006165c2338b37006e37cc05187c510be37ba6f9c16f1ecd37be1208f9318e241124c4c75723b64cca490c2bb06064d1a114c22901e21f7449080f50eae476c8f949218d4221bc474c2411f7121be3d591d311d1205e0e88bed10a64c022a7c4670c8e4ab48e9854a881b0904822422981e21f740ddc1bb04823d4a0ddc75723b608f47a740f1848a) (q (ReplayFast.packedGroup 6 0xb44167875707b60e5a16cc5b913dd089e11382d9227a01343e385391b7e375c6ef8d8d08de236487486c110ba37c434991c28d8300f416982cf0b72075a29cc03d00b603343e44227809a14e43668227009a14e489e82331c12109472486c11c2e364c909869307a7097c8d842279b9e013429c86cb10920bfc185828f044e0b4416783d31b7e07fc5c3835d17110f4e02685390d962124147830905fe0f4c185822705a22eb45c5834903fe465c6d948499a86091c6a546cb809a14e436587c7046a488470247c784660132365c04d051e14e405286cb1b9e091c6df46cd8466350a365c30905fe0b4416783db07291b06026828f0a7244f40008e430496382229cd13d009a0a3c16982cf008e1b0406e81d70b7214e2360d13d1bae4474026828f06160c2400082850132011c3608953223a014469c86cb084a34f2365c04d051e000418482ff07a61b2c16882cf172e2e645cd835d1c6e47fc6cc46cb84be3632360c019227a026402382d305aa009c1f38d4d12aa013414782cf03ae073c05585fd01ba16e43018acb00021a4c7214539809a0a3c0008dd681e7012407942d981320b62264c41f01e1104693d88b2881f00f405542d9807a2bd20a8c04702a106c642e8c78826f189434e8db481e70b4c16785c503ad01366e382d9081e37c40268b011bad013616c804d1e4a3672026c2d91b8e01342078df1229634f401884251b1a014c235847506120bfc07980b704ba09bc6fc86250d3a2cdc2cb91ab07e60aec42281f90f824802079c031084a0f8402987cf0fa220fc3df897707e6485c90084ad01e604dc0d8440f881e011c11f8dbe881f46940c38dcf04aa05446df42f7809244fa16ccdc7009a0b646eb82d3059e0bdc6df804f0b7e08640ea43fb884a03c216cc2d91b7e0bde11e8d6285b30bdc21282d91a790bde0788d6285b3085c873404d9b8e0fec0218d3d009a375c212809b06120b4c18682cf05aa0bdc6b180cf19b237e409a8ddf07ce237c5a58027034601140238d9d1b7e08fc6f8842f08d62eac05682d902f6373a17bc40f0822377c5a58deb25ca01346eb80431a7a10942088ddf05ee37e4239804b1b3a38e447085831bfd0bde12282f71be110460218d3d009a375c21282451be200c409a8df90c4a380c2e58c35109221343e2883f0f822b444bb83f325c24a7459181671c7212a42cb81f9026636fc6908d9c881f010c69e804d1bae09146f8809b12a625541f384571bbe04d46fc8e030b9630d458b8849109a36fc41f87c116450fee6e380431a7a01346eb842505aa002402880671bbe04d46fc827f09160fec6b182451be2189434e86790b9630d4424884d0f8a20fc3e08ad102ce38e44c88d9c87f7371c0338ddf026a37e413f8009019e37dc6f8869f047e39ac6df404da27a010c69e82cf05aa358c015804d001201440338ddf08460fec6ce84c916c64b721fdc42308de38e429c8ad10d021f0c3e388470f7e103c4b085cb03f24a6c2db8df10d1e37fa026cd6307ca010c69e809b05fe0b4c18682d5004e01340a48d9d1c722b443e187c7108e1efc2088ddf08de108c4608c3523e2288c47086810b9613440fc8581086a4a6c1fd85128823358c0218d3d07ca026c16982d5004e01346ce8e3915a21f1442f8485085622cc60684171bd611c49448df9082212543448dfe88231b2c36686c1061a104271cc16702d245d46d54b63823204cc0b38b629a9b3e746a684231c713e762128f9ca33709fc24586250d3a19e2470c03311c12bd616982d507ce2bd28cbc17d22e946468098000a2eb14b48e34e49830e1d5c8ec4d3f843216e48ed839303a129de2338fb30ea2191a52cc75723b527ee2da8ec490df0c0c18783d6887310e4785417781ca0d3c0bb47ada586152a25fc6f70d9d10462c083e508c230f426085bb0bce10440a482ff14361b3c393854484f713846f74195832a0c6c13d80ca826b04d48cb8043097e398409a8e49008634f469f809b048a45d474844bf8f5a29644fd8423026a11dc328809b1c92466c25f9191030a1a843ab922523b2376c8ba44bf8056061420384bf05ca26848268a7710dd466e6b18d6722ea3c02724ca59026a026c20386511c921f7425f89d69c933bdc78084bf04763bca52cc1351c9229628afc23f1de539261228185047e39247794a59848a173a4fdcefd048a417c6f48de7026a101c328809b22ea12fc33e901e897f119c350804b04322c5c2dc8a5923b64c6c228845708b2189c0e98bed246e3b140d984bf094e178c4fd5113847e398a599c04b04320b945994eb9889e1532724c2e50096131410c8b338232008466349a180560b940258057144601d40fc81331342331a3d6d1830269147611f8f0882a3086498d4135808604d406791d302a23514255ce8304763a1a0a8d30123a6444c09a80cf02a212ac6a2823b1f7112ae09a911323a64c040a880cf095635140679117047640e2255c135019e351409a911323a64c040a881ad0c46015c0178423019e11dc1f1865108d202b40be823b20823fbc07187a50f5a2ccc41e884d10b612a41f991f70a42165c268903f1686161c8af419b8d1241b20a8c423019e3ed4811802d08d602ac0569117001200440b3901b02fa3fac0718d4520321a846e18dbf08ee0f8c203865101360d248cd8e490a3a4084244819b0956) (ReplayFast.packedGroup 6 0x410481f9045144632542b18d2494471de431c8d2c8e93191c3a48d351a5e18e41c090408e932f7c5c18bbb17c22f543c6814d06d618cc3a44a17942e40f23fcd0d10c2d1d9e620851c8cab123437b86ed05d61cbc08d8616891b123432a472f843218540f982bc8cab0cdc8a78219264d16ce5e78bc90ac62dea246c337229e0864932892516c616cc178894918de44540828133059e0aac79280d71a4629a4397865509f612344c68a9f0196293c1d083b900a2271433d85970bce1d9c5fd8bf918ae1fe462f4767981a1d9c2678a1724322fd409a8a2320a92fd69289219219e04d434290b08ecf32ec1158ce08cab4994492872f14d24c7c19b82f1020a453c16786170c2a16bc50d8547088a439c63a80670e2219ec4ff448d8e5e29a42a482190a2230344c68a9f0eb2032c52783a107721c6c4e2867b0bce123434c86550ece4104591903c8ecf285c4979251245605b4211900a8d3324bc2678a1702da48ac7f84655997e349c6738d2b1a3e196c204836b21591236058828f17f631a424687f917ea30045ff8bf717fa077c32a8766891b31846108c63091a1e1c34c4c69985a2f961158c4e8ff302c41478c6902461fe45f24c6998d6308c6588c690cae1d9e3c387668ff302c443e87f90325348e98f850d09ea185c30a8c0d153e16bc18783b90bc6286c24592eb21e12d8e19b814305e116ce19b82f1020a24948a79265059e119c2d988530a8e2a7c27a84a716c516ce2d98a9f0626286c8de85c2992716e430b4c5d9906321c3c08c88988331741b68c40971733a46498d291716348a8dec4f501cd443632592ad221946d61db9196a35715e45fd903e81930324209806ca33f129c39b86ce8e231c1c1dc9078840b0cbc388820483e70ed438481f320f1465e63d819ea2eb041c0a44b8b86d62e2a8b7c2431e4145861228f52a2770bc435c80ec9c0f31146258783189d31ee703815c988f31ec1b68c4698eb07bc63a512786da147263ac1f503d131be1d98a9e980b09dc3698a430e1d2fee5fd8c0518d2158c63a4c058aba156c6374bfb97fa2fec2ac8c04a223048c884c32f136d440632a8e56a1cf215c5f541e982164a320f2c1e903c942ae44686d30e3e33e611f874086830d0408d808719f10ec639188d704c20ec2800c66d050d3ece31190de9f471894234817d0a5a1a7400d91810c953e7609985189e0f11d441e884121d2211c43091892462156c24841e583ca009a396c72d0edd39fe0c293289cd7026c24591089cab08fc8204bef8b0e149c27186a912962fbc03491608e5f11248e8412b927e0f140d081a70e5e04ac0b14e3da0f60d248004e398b1e06da71bd04106923fe2718c6b50d86172270bc12711bb15c40d146998cae1d9434c88ab11b937ae2048ebe830306046f54e0398aa409a6f8d2a1100628bc3e28df11c0538368c491b70451380e42f82288c7f1d2c31f8751250d0b5606682d4836347f40d84dff88b2314a6fcc4e90a3137c699787c29bdf130c8974095812a024402f9126857f112415f4deb88d6467a3a4c71f0e82482448a474583be0a4473f4335866a4932352c7450d4a1d22505c3391415379e1db81a69bbf113c22887369a1744ec7834cfb919233ec6858cfe8a3b41046f9851c9baf037488e4dcf819a48fa67ec02f03fe4402464c75b19f900ce01992ec85ab0b54464421384264c324e7c213139d1a1e23f86868fcf03943f342e18dca0b8229ac5291bdd09ee29a827a9b8f0cbc8554dbf809a379a6d9c04d1ca9291e23c8a46910311ec4404db183ea487a6ccc09d222115a623d856898a338346284d9388b245ba532c86114c9360e874884726492c2e23a8053161648ea6b7c06121dd358e01e80cd01553536069923493f716ac4fd4d4b8092118a6a1c0cf000134f613791b08977124c8da90ae857f18b425d406399b2018c13f869f057e4c4a58fc0310f7e210458f92009a6f2fb49514be988de108c5f44acd8cea21a4397494f88a21912153c94f0bba2b3403482a7256a09e205cc47f017103a603480e9082a04bc5494b4f8cda2d3a4ddc00d002a0242154c2a9137534866858cfb1a03342c6904cfd9a0233ec6858cfc9a031e043c4877b1a0134863ca8d369a171e6c3c28d0a99fb1e043bc8cfc9a171e4469a4c8fa09a3c5c1258f0a82ef14dc0bb4c3f805a45c2619c00101b114ce299809d07ce4a4a618c4c723b930be01883f297571a3423984949737016c6d84b97823e32746194b8b831613442bc855b207d2e1e16e8f2904150b8619180fb05c12b86380858b15c12d8e18983091f652d6e90d8b5b185e0d7c6184b5b86e20d9461f4b238d1e411257ac0c70782031210dc04103a60cd410d805d1c61288e6858c8f0aba344a096c4a5025a03b24f7c05324e126460268e3c8aa7154c61a4977877225861d987368fd7019c242841682a71fac0a9495584663822052c5b9014905060a080f092a708644a940a585a60b3c05249538b720742052d11d201a02940eb48d9885e177430a48b3884a48e48db8ae885ab026c16982d507ce3e8a426c62508ce461a424c0430001118e23185b716b51f2623191bc8a73130493a42278472360a026c539044e013411c87c7846e360a366c08500fe009a365d0d90c291b0623185b70c8914e6113804d0a7208dc11a8d6e8a730c2417f804d051e)))) (q (q (ReplayFast.packedGroup 6 0x12e426084ef0e22236c5bc8383059e152c221844b088a11242ba8737038e058c0b08021076e069c866821b0002376a0e3c041003a03b40e382eb85d631420e3c445089601fe020807f038d2dee4e28a690196454a5bcc01d071a0e3c059932908ce14042a54b71807a404a5b6c04307b52d8e06d807d019511f653482f2888311f42204b23843e29a64e290ee94471c14385806d1b76397c511897c9487037c0c081489447288c521814d16de1e3c5ba4a4397721e3c5d94a2396f61e3c5c0497d96e62edc0a68b7e92db111422b864c91cb0584096434b87560d2a1e9c059083e0f4a397c44d1d911a665b686d716e5030e02d80c28cd30a445b345b38dae1b746434593948615de19781df0415147631c904c89f30cbc3a2445385221fe21b5d03d1d5a108c85442c1990e300c60b8c6d2222319a00ec01d07b109de5c88b8f07de2e320f8c3b7258906ce2218eb88313350c06e4081810e184a036c5b300da2e0c2ac8b7880db156c2ae8bcc803b0cdc00e851d0366112c22286690a1e01b487380810e5e09dc0d9801d09f20dac63781890a3a19a40f891b500da143c222844b05820a3c93287112356114c15985770372288a2bbc33719ee453c0f4848d8d6e06da229c18906d6499434c871103661124221867b0a3a19a400e844508960cdc03690e70a1e114c146860e88a70cdc0f4802719ee01040a4428d8b2610bc2f1427783e206cc00e808908d2035a0f8c1b300da110c24681b3088a112c19b851d0cd201b4873801d0a1e020615682a503e6183a036c01d0a1e13e41b581b3088e110c0c4851d058231bc229806d161e020403287110aea02f45fd897d235502f61db81a2810306cc224844301020ed415681f1124a480c1464081803a0624229806d0372239428782c1051e499413b406d803a02f4040842f0e5e01b205ec2c10312007422981b309f20dac2238443232a019405e87110aee2fec53491aa924b0ed40f8907891cb0dac0c492650d33086455b85488cd30cdc082913a836706cc229cab70312114a201cc5d0f1a1de464242c58f1e320a0d9c98d058a100c0a1801d09f2142c492870d037204140c486690a3a0b041478c6f24ca08644b6842f045a239434c81e903661c445fd857912fb090477683491c0e3d12472c2ab055a07cc30788e510ad0b1610c89c5058a007427c850b031219a4160897d076e0ee48d58bfb0af229a61208efe92fb499416081890372249463784030286007427c850b0e1a0414334897d14d202f48da4a698b2e10742df80d700ca1c4483c8bfb0af236044018e4092fb0a3c13b496d92d225fc4b686d703e60dec0f0898e92db25b44b4811512fd24960c482c1003a31bc2878a9f18960ed447cc22b18511cbe1878a9e8d3325f44ca8967022a25aa0c4c51d003a041c34c818919ee11a40448a368d330cdc8ba4669a01233dc08580ae8a3b31bc2018107131a49b2201c01d066e100a160c16705820adc28e8c6f0cd200742fd898d0e5e1a848b086991ded20ae0b68ff08e5f49b40ae8bed19ed147658780a7021633da267c1b303a50b0619b86690a3a2fac37b82c106d61af42dc816724ca1d642a442c1866e19a428e86f705e22fac2d781c90582059c00e9265059e286c26782bd076a41e40f881e9088a3f8a267c2cf066e19a428e8beb0b5e1bdc50d82f11e4a31bc88a8105037200742dc85ff0582059c14792650556022428584f90a92151c25380d7142e111436788570e4a02f4267869984863d4c78044cf8af2411426790410d1e2e2c68b8cbf022a32ca334c167003a499410c8335261d147600e851d0a1e183a28ec1f3057a0cdc00e80890292142c0b3926514d21524792924d01ae2714246c98d0195114e00e9265261d100e21d814886d7142c00e42c1803a142c22d844b24ca059c2a3401da4ca0cdc160845300260074225845b08ba45741b582b105560adc2a68547263e1bcc926850d14962a7c18783b921e219a44ff436b85824994225915d08b6151c16092650896457463788f906d6116c19b854d249a1434397436b855a20aa160c33705820bc40a1851d18de123415683370582453c49282b7161e06e417882b3051e49944c68a9f24da0ee451184fb0a1a17e42f685790806271420c836b16d608ac5b4436b96461a641b58bae96470dac5d94a2384ee288c5918b63022a0dac5d84b6386d62eda591c36b1731288e1b58b888ff3077c1bd427796ce2db45b48b73022b077c13b832f0dae04523b3c1351d151d2678181351df5147619b82c1091a453c49282b7161e1a846e88ef688731c14175c7090c250b0637b848d05660adc19b82c119ee2714879814885831bdc93292290dda1bcc35b848d05660adc637810b020e0bac88a8f2525522a7c18782c10d3e184c50b85e319e610e45b19039084a3a1a21cc51d06d60e0467142c18ece0b0421c851c8cab112499f4439988e0fbc51142c1a09a0b0421c448d98de4994167848d0d661b4437986ed0dee195467b80ef020e445479287490ff2320462d8c6318ee320c1f784b112ba22f43878779153e0ee464247f98ff2185c1588b6b06da2dd2511cc4306da319a3fcc6472082185c158863516e11d262a486170ff20ac41d083b70772191c2c384f5142e1d245118b63164641025b1c38106d62ee2511ca2307020dac6754a238c8e) (ReplayFast.packedGroup 6 0x39e27a858d0dee0b3c17289490b924ab407342798a1607b423e801d070609e43a0861484f311f430a801d070607b419b805b229a07340a48403013e0b0423e82cf111a16e41ed83b711a609e2201c2c103da11f402d801d071a0e0c19b82cf08061d0c8a68149039a16e4910888d07b60edc39188d380fa036c54786a28e470f6c1db89bb02ba1c8a446c3cf056e02523a1c1ed080611f400e83830e83162413c47238e460f6c1db897d1dd11c8e1488ba08b130adc25dc1431e4a037a25ac2b70999100e23e8614876319546da42c188fa0cdc384831307b60b0428582b70c290b060f6847d003a0e0c13ccba104562eda0f6c47d003a0e3c19b8b8317ba049613c81251c020cdc5c1847d123a247c0f64279866e2e0c5bd847d17b107b619b83b507b62e0c02d9079124a07b40f48278824b0cdc5c1847d0ef604943838bde824b0cdc1da83db17062dec280805b003a0e3c83c892503da09e417281050dee0b3c27a8125097607a213cc337229a052428590f282ef0ec40bb801d071a11f419b8b8316e505de23e801d071a0cdc1d88b7b0a020e0c1c7835b0b6605dc60b8c0b18261e3446988da82ef00741c7838d08fa14042d9833707622dec1c18279189a320c0bb84031912498439188ba82ef0ed41ed84f502ee42fc2a882c084f30cbc00e838f071a11f428085b3066e0ed41ed828f16f607cc1c1835b059e12d4383871109ea05dc85f827903b615443b8871b0b121e346318c6b05be30022c4c32f051e0d6c93088c3117a46a44468cf9040d12d619785b3080649843a188c3117a46a444688db18fa07848558206876300741c683b1180e12d42858c1e896b00741c7838d18560e0c60e871f08fa30a4369835b066e2de445e888d096a0a3c1ed83b9185a08e43bc8740896b140400e838d184211f4614838f18561b4c5bc88bd111a257446191a9117644a419786fd0706307438f82c900b61bdc1ad8337115645cc103806f0372052427a80ef1846126c45784b50b120fb421085c9116e18c45fb874102ee1de461648ab871e0e3461581db03c21c446138c2d0e121de483c83cf206d0ec6280847d003a0e341c1838f066e0ec22d9c5b30da6319a1d8c3b104562daa1d8c8ab07b60ee45c68291182a305c6058c1917161b4c1d88a0e971b40dc5c68b8b97221de45f248ab86b60a3c1e782b7171622ac5c8c22b18992e3e45d8b78915722ac5c6c22b189522ae455822b181522ae4558dc6971732046418c130eca2de4455c6d3118622f4455888d045631243c686370e861d0434b871b0ca21dc25c1c3b505560f6a5bdc3b5055a0f6a5bcc32f0e2505de1dc857112321dcc05e817702912c8e02d814323d11d9636b86d31a351c8e39183ad11ae08ac3b28c2b0ca607cc63f48db8e3e18dc3a085b30da631923a1cc49189a313c6218c4b0c6e1c742d988d30e811c3e1158cc08d9b08ac66246b7994a328c65086370dba1c3c91386a48d5b3fac11f8ff889770f941f58445221a1722246cc450456309223ec01d071a0e3c283850d0a91071e02081c688bb08e46854437807a029a13bc0df1092036a061c3b7076a030a108c8bd0e25079646188bd111e25742d386ad095d06de2278451233d021623a84ba8107117466d407f88b61154013405b8422050c0db852d0a4e02f422a801d071e0e3403f8501228608440d9850d11b6142c042861303e6020c02d80ca81070cdc00e807f0a1614341c1838f071a14041089143036e115446d80850c2e176c0d9852d0a4e02f430981f316f60bcc35b86d10a562a5c27a843700de2de423e8009010610540f281db061e0f6c147827683cb07cc384838f06b6079483c447d866e007403f850b0a1a0e3c1c685010422450c0db845511b6021430b85db036614b429380bd0c2607cc5bd82f30d6e1b4489c87090a562a5c21b8b7906b636c4013907900c207961d083cf0e86178a042c337010a087c0f286cd091a0bca0dbc21100fe00741c68383066e06dc0b08587123106de03f8587003a0e3c03f8501071a1534108843700de2de41c180bd0a1614340db828f079e088c30b8613056e1c24591847d20f21b440ed827691f323e46254b7fa4923bca5b6cca70456326a13bcb6d22e62e545c882770a392db65ee8b9317a625f431c81c1200506de03f80bd042200741c7838d0a0206cc19b81b707b6016c1da80ca836f01fc00e82110bb6036c222838f071a14048a1843716f20d6c19b81430a16143459183db05e60c3c1d083b9076a1ae436886b701da06dc36686170d461d0e328821b01b61d0c6858c8f052209da3a1cba517462e843bc874292330edc5b68de691b714b429480ec88fb0cdc0a1850b08f9176e01e9220899b020c9108b62843708dc6854211803a0e3c1c6807f0a0219545bc8383066e0b3c0a4850b020a0b94174850d09ea084410d83db06260ee417586170c26175c35142eb9436467a10dc2cf066e007403f838f071a14042858149020a0b94266850d09ea24642c3838304220ba432a8b79079e185c3098f95237641e463a85db08aa467a108c929079e0acc870860c80ff00741c6838f066e15240868149003a0e341c7854911b6010403f81c78422133a03fc01d071a0e3c2a488db0082043425c85070a0a071c22d84550a5a14ac076807f05d5071e00e838d071e152408685050a0e)) (q (ReplayFast.packedGroup 6 0x17c172805b03922c8c0138597071a0e3c09982d7059e01fc38381050b1a152426085c3256e12a427784430896111420a885701c2028497483f710861f6408082451fc213247f2407f80da025402182b7003a0f3c1c1810b066e2e0c03e808900be0b9402d81c91646009c1c6838f00fe067c8da81a702b603ac98f80c3036e1cdc277865480ff07240768c7b01ce01fa076c11501da12e42a4411581d6058429b931f01871bdc167918b02090256036807d066e007408582e5004e016c1c68383071e0f6c18983b900fe1524041c4a303e203b203fc1cd0392020c03f842880db017c00e810b05ca2c8c013805b071a0e0c1c782cf161e025418983b707720f3c061801502ba15242e184ef0b5e15e40368f4304723c72061c1cd012214142a44095866e030c00e838d02162c3c02f82e500b60734591802707060e3c167809518f6005497340958a92141404a80e71acd017e19b801d0216016c0e68b23004e0e341c1838f059e04542778505024a030c04889bb236a017c0ae87110af22fec0d283cf144602520d2c3db076a40c40bbc66916d1049619b801d02160454282805b039a0724591802708fa0e341c78b8300fa049403f81e910ae259c4b58177052206920bbc38d071e26644b3899503720a3c1e782b7263e41e40ed8177180907a6222854a82ef21ac0bb898710ad04961c18b8305ca06e4037838d094603b40f8812507b505de0f48c870f263202092c28f071a0e0c1c788f9091a05dc61586d3024905de47c848d02ee08ac3698c4c836f377c2ba4115866e007408582e500b60734013847d071a0e0c08a8099086e02bc8d3808900fa111422383db0a22215c1db88e4822b0cdc00e810b03722c8c013847d00b60e341c181b7170602242888115076e0f3c21381ec810707340e486f7059e215c041807f019107b603e80db16c62abc5cd844d09d2129442b4115970601bc1c683db051e07b46398c611822045461241ed871a0e0c47c838d071e0e0c2d98177024907a63cc82c4836f042c02d81cd1646009c23e82cf036e0ed421d85110e1602520dbc01d021606e4591806f004e11f41c6838f036d030e02180c307b504961c6838f1856301c455812482ef08ac6268177181506de5b48b6716ea1a645b98b6f052205de0ef81258f1e0812085c05b066e050c8a64105859e41e402e81f681931cdc4bd402780b6009c8f4814300b6009c19b81cb1252085419b8027003a016c0e58929079e47a428580c90dee41e435f84ba819300741c7838d0a02016c01385fd0761009e2858177066e00741c7850103e62dec092810b0b12009c17281050706016c31e86f7059e07a41ed9149061e0edc71c85ab0bca13d40a1919f036e032403f41e983e61a840134177866e007428081f3024a042c172805b004e190c37b83130d7e0f6c28583ff04f1049602d8027066e16e48a640e79b5e05a46cf4027866e07cc5bd80e7024a05dc280858100b61bdc00e838d07060e3c09986550366450c0f6810b020a0b9479291150b12050c28584f50b0e252405e85c91c621afc1f5858d0b1e2a5c013841303d219fc02881db0d460a3c10780a123be096c36981f506f645cc12b8be92191096e5e28bd708122f2a107d24503ea2ee45f08b81029a1b320fac779174a08ac5dd41ed803a0e0c19b81f316f614041c7838d0caa06cc0bb805b059e45340a481ed039a34e42858587123212d496280910b5e017c38881f50cfe1a8a0f9c0e7024a0cbc280847d00b61bdc00e838d07060e3c19b82cf0582453427a8149228606e40e6806f2442142c32a81b30b0e133448c92c50c2a4c7c0f98a1b0a9a111417589bb01da2d8c362828f079e2a5c1079079100a076c463837b09ae1b5c36987650f023472092c33700b60494160914d0b720cdc09282c10a1600741c684f500b645340e6814924420e3c28081772286039c23e86f707060d6c16786550366161c48c92c5099a185498f81f31436153422282eb01da1b1454b867b0b5e1adc12d86cd16d9096e115825a8d6f327c6508ca50f1a1ada366cef11dda1d7c77745af848a1c3a175c6f7059e215c17583b900b9133619b82c100b616bc8a642c18a160b0225dc9490b910b0600e838f071a016c37b847d0a020b9432a89491b6a4bd2092c01d07060cdc5bd81250b122e241158b8484f31a842e441e9820a016c37b801d071a0e0c1c782cf0caa06cc8a182eb07d616342c780c903d1096e64b814d1915049619b8b7b0a0200741c68383071e05240d98587123212d40928b88841316e435141f59ace2232092c14916f608ac5c282b707b60edc0d984cc81cf11f400e8383071e039c65a8ca3024a08ac64c40e780b609e42f280e683db179402d40e780b609e416081ed02ee140423e86f7003a0e341c1838f066e0b3c07383db20f20a3c0fa914d029206e403781db0b1a0d6c32a8a1b0b0e36d448c816104121ff440684bb04b618dc3668cee84b7096c387d2cd1ff112ee3878ce883eb07d40f7805b0b1a1bdc00e838d071e042c08282e50106100c8a18c7488070f94222864b0b91039e0f6801d076e0f3c07384bb0a02016c00e838d071e0cdc8a68149039a48840d98b6281cf0ee4187850b00b609e42c682c103da140437b801d071a0e0c1c78337059e13d4073914d0292073404889bb00c206dc2f1865521e1) (q (ReplayFast.packedGroup 6 0x3d94256858907ca3da40818f6300760fcc420886107ce3dac23785c30afa3b348a58e712476025c3cf8f748afb040c999451582063d8c28a82471ecd1456256858907ca3da40818f6300760fcc420886107ce3dac237845707d6363c6c685150afa3dc42da853708061a048e1457d8206092c7b1451582063d8c6c78d8d0caa092c7b844ad87ca3da40818f630b86363c6c685970b3a3dc425686a11eea3d941e586551ecd12b60818f6307ca3da42ce8f710b2e077622b84450c91040e30e863b07ca3da41f38f6b0afa004422280ab0b723dc40818e7101a608e47b24103802211142dc83e51ed23dc405781670b2e06e41f38f6b004a00c402b83f3108621143ec87c100ee07e40e782d71e4a3d340ee84a902063cfc071815c83bb0f947b4803107ce3dac02b859707e621143e0807502662104430883d108e07742ff8f6d08de08a48f885810a2907761f28f6907ce3dac02b80111e9a00c403b83df157a08e48b884ad03ba0dec91081c9159d187630e85c28c7b4604655461d804a00440e9861d1ee208e410c8f648c3b004401281d30c3a3b3422280ab08ae363c6c686550c923d9c15a863d1ec9195629b896c8c870f947b4858901e118f61e58f748b87170c31dcecd0c3b155c99b45c38ae6155c7b883e51ed20fac00880230b863d8c2ce8aa50b921bd437b861d25923d3230ec5571ee20f947b485c31ec6167455283eb0b921bdc52486f5153215cc07e818712f1170e69c85739ece15cc2abc5571eca170c2e2c2351ecd170e2ab8f65046e3b342d9c0112441155e22b84451b1e36342d985370aad16ce7b38457088a2c5c11d8f628b5f1434049458f8a122a522c4c3e51ed20f9c7b5857d883e3db22b9c2431ee1159e22b84450aaf1a8432545378e9a1d4c4bd45058de60bc226bc1872651133621684bd245112ee0f1865b115912d60ef8297040d12963af82fb0cc610fc2e5856509a24c1a251cbef21ba2d2a246c84110c221143e0883d21d243d223ec487107a37fc175444b82f214b44b987e7034d111e1259028886f09bc160429980a611d40188425053110a638f834a884f4cb45bf4401831a3d542908de487ff24147aa43f786ea4af20a9cf55031a148407181530f9d0dd611b8f01046634e481142eb883e20f44208c3b10c2160411442d39b1e0b165f18de2858310940298b1f0fa248520aec15d1fda08dc77382331fd6011c11a92211fdd096e57a81a2832300c4576920082bb05747738191126505760ae8e7d0322452c356419182ba39f40c88ee715aa1f920c8c15d1a9a39f20aec25b1dce057489e8ff082bb05740c886ac80c7122c031419184b63b9c0c888e91eb906460ae8ff91fea10940188da91b5a014c0c892150f9e20fc03f83f283233fd40ae8ff91b5236b40c88da91b5a01fa0c8c47500a6109401883e107e6433c41e8845108243a43e08861016a480491783af023e077c19688210fee064430e855726110576350825b1dce11ac79282c1030e3fbc11d8feb223a08642dc91db12a62cdc023815d019e48dc17884cf268d0b0612d8ee70d4202646d78dab202640340088feb04763fbc3ab8e190762201c959425b805609147fc825b0f8a20fc568816705a60b047f881bb0eae09047f7425b90be0b4c7fa825b058a3fea169c2451ff23fd46d78dab084a2c4c7f842c598e23ff2160c24524ee3fe212dc24504823fe409b8fee84630b9416c4227858e0e9c87c81f2841f0ecc1c383d6840b2d8c06f41f58dae126c45841f38dbe0dd416e41f186721bb452590fa83db14c42ba413d824204f20e6c38d0461072637691b8836f1bb419c82f2834b041c1c686ed2249067e44788188277048424d80fb09b644b409d41618e5a2424325415d92a608648c691da82b7033c51b4151a01a11a42e28b53098e150c326412d844633ca08ac1871361040621080f0814304040268db301420b3c4a98e13022a35f4724867c822b0b3c4a992ae82030134080804d022a054405041258866334a085c8c91a423412052c10b014208cc0268e13024a029402682371af90496096809f024904b616982cf02b617f409681d682b70b4c16781cf025b011c113412584a21f1a085c6a1009a36cc0858115847e384a085c6a102a236cc0268100820b09146b84101848a35f2076c48500ce30342f7841a81d7109466840e1924e030e3c2891e81430134717409588e2160c24a87b30acd02262b983c5025e1dcc36284e8810b20cc004842d15f2112431683ff08021284530407f884a00c402984750c6a124c8d8808519a221740ef832d21d201fc3a24083a3620214667885d03be0cb4874820700ff02d43fd807d875e047c59f406d884a021202fc053219d00e618983da804f22fc389401d8072009c00e838d071e0cdc2a4810d0291016e11c82451e2d00e6013847d00b600741c68383066e042c17281cd00da022403e8039013202bc8d38445088e0f6c42b83b701060584096851080730074013838d071e454402f810b00b600e42dc8f008073017c036809500860adc00e83cf0706042c04482e500b62c8c23e8597071a04cc16b8efd0c3a3b84782807f0072289c77c407f9d9a11d403f81011eb6038c63d8ee680ff1a3c3ed87d90afa210c431863b07ee12543c78ef90982346202fc06d012a010c00e83cf02160cdc5c1807d0112) (ReplayFast.packedGroup 6 0xa3c42d824904a2423432a90c292030f9c480905a924b11342228e5107d6115c7298567803e39cc2b34901920241142ab8f05124a05b40b78ffd01fe3f1a492c5571e0a418c49283e520a211bc22b844508f228bc4018f750d02165c32488489203155c831804d08ae115422283eb07ca0fa40118f051c02414488c82b91f8e26640b3890111fa15324ccc46f08f228bc7ba86811b6a21224cac33b0a91263e2f585f50df526364c78409130525f61f2905092d743a4423931683d707ac2f1463d922e194c49345b387ce416c22b844d008604d474a906f186a172c52945578022488482285570b66090c86445b38b661a842ab8e5b1cba115c22283eb003e1134132c64904ca192a2d9c5b3206d0dfe22a802312f20dfc31e8ab491d3448c54c455787ca41442d99037002223a46fb80cf22960f9c7608457088a3a542ab803112d6434c1f9496b87ce416c22a844d1e0e0bac834496786be0db455a495986be0d945244949845628f249dc36506fa2a32474c5b3206e00641f3905b20da23a47ba9285026a41ba474c3e520a20f9c82d846f124a16cc81b8457089a2524137906f1276470c474885c92772524137906f07ca414449283e720b616cc81b8457088a0094008844d0d02314c41e910b1276409a4a4c3e720b60f9482889250b6640dc222802500222a8c11f87cf204e20fc49dca370432074c0698597185e3a5218bc457089a1c2418983170e0e256230fc445002202aa2d9c5b30c3d24a62228011015d24961f283e720b6107c828461f846a411214cce0320dd09962da89e6831f07f4101803105320fc41f9805908ea1a4c8d988670aa646c442e88610e02227c13290e9108e1efc30f889d031e2b0248ec02500222c6a48cc68d238524463428d3c9213074c78a4479883e11e46f891ec9203115c222844d02de190c4ce90448cab16e432a48f9846e40da474c69f18a523964bc8a7306de2ad246dc3051201234e030908a917f1a3c34490a691571184260923c911b008c8c0487d846e3f42253c009001a1384253844f082921de47e852e90d74274431c25f1f351446382851090b74114126903690870f8442d483392224722418c72513e5207e07d87b2901b0cec15991488fcb0e3c19982ad1fb90dd61ba90328fc3091482f47df947a1e4451c44fb824e0f142b881a3127e44521a0c6d70e250b6e08f83a7167d067e0cf8bf1067e13ec16d86070c0217d46898d0f1a22152465e92630682225c68a912b071e0e1c66b8ce5064649a22a4c3b5054a0f6a1a0c6db0c6a078c88081c50a910b6e5e3819f17e232bc196833f068213ec5c18cbd05b6345435585498a92335a355c6df037e1aac16e42db865a0e441c78c5f19ae03dc0df82db0d573ca43ed454984560e0c67244fb8fc20f5a1a0c35b033e2fc419f83d923920f5c1478c91076a047c65e834119ae072487d80ef03720864657832d03be04e46aa820686830cfc1ad83d707660d9467242ef864603dc36f837f0fbd067e286819f19ae069400e8507027e284c2a4419f86820bbc6578321033e0cfc28383d709f6341c1ad8d090dca207c352d15710350d061778caf0642143468683b5076e0ecc65e8c9119ca077c28384fb1062341c68492670e064aaa177c6071a261434686833f0a0e18042fa84fb1a0e343c6888d0905de1f941ed42ef876a0edc65e8c91226e498a0cfc50701de14346868d0701fa317c0cf839109f6263454f82ef07b2342464883b50766088c381883124ce32f46728caf10fa077c1908c9c833f03bc19f8d15033e0c846578bc70562240408d419f81de067c68786a5178e06e4355834110191aae158880c8d4b17e4689850d1a1a1e4c68386e506fa18dc352419f833e341a352c6a524160b720cfc6e50d5632bc1be86070bea344c6888633038a0b740cf90d48d571b9407781c3108601bc41981e11a220df42f682dd1a2620643db8633111e23542d186ab0e8d210e372833f09f605242868d09024e34341778c9106b6499c16e87b710f920ce0e1837d170d20c608f812317e213ec684480d837e32ba3f2c2b1178d1f861da83b3197a08ac67247db852249520b8c17124811f6638182fd10f61372292c52501951f3603887448f8f1f8409c417190621fcc0b847b38646494a0b9c8310fe605cc32181708ecb03f407c89388ea743e4929474d9f76190c77c47458dc6070c5c34743a25622f46a047418e02078c03e472d874a077c19390f68e47189434d86748a27146c2898717257d02f609380bc8d4f2ba4134847f228916963e6920088bb169435385a88437117410d8d768e2318c422e470f86462cea366c70b1e351ade31284670916480c4bd8a1b1cd51ab622d8e6a8d33278c5f7467d8a561c9c2a646698a561532331c3bf06b1190e0b4815c8b63160c5d545958d1240da25cc69b10ed0016874861b104a00148824417a56e4ae425c82b887fb1c2c3848412816716c4059401788c214a42958a6107fa132c2278459143617642ca8017082d12f650d84bd134a477231dc3050602069a30ec0fd103d15ce1ad893b16b50ec63ab83b088b714a422d844f13f5155e2ab85730022190c9108ecc8b87090c7b345579eca155c2c4c2391ee115f6012801103a5145622b84450c95040e0818f6c895b115c22285370c95040e0818f63095a08fc7b844ad8a2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbe414d81590c62099422a844507d6007c22683e703ba029434d8a830b4228145a28609159e18fc1f283e70e1638ec2048b08900302c40c945a186561e1459e8b4d0daa162c92185a084930be414d824904ca1904492829b07ca0fa438387251322126217cc29b02b209242b3826508ae11141f283e913ca200417c870723821c9432485b912aa126217ccab10c62216c55c8aad0f06190430485f115422a9454a8aa90daa162c2d0888b110627dc45e82f887ab0cc471a42f98daa1c4c17c83310ba6250420484f515390a6e1ea829a93c32d843bf8b5c85370564124863104ca0fac1f389e51412288c58f87950f2e436450089f513fa1a6c30285f9244648cc4f489f9134615442b686db0b1627c42d084090246222c89484dc82b309242b3826507ca0064226815913ca276414d8a09163e1e543cb8a0113ea1a6c91189e0853709942b3824902b227945b3870513b20f943738b6d14021e2414d8a0d1c462c3a5b6c2650ace09240ac89e516ce1c141f2802500220294320864f0a6e07c41b5837113b92d9e4ec89e507ca00642268a23140a1e743c2879b13ea283450090ed0d362786065833490771c144804159849209940ac89e114322d9c41d8a8e96cf09945b38a410e0e115c22685370612029454d8a350cf21e6c2fa8a3896cf1e243c28a350c0e28e24f0c1590492159c132845707ca11344f08b6d16ce1c1430385370cf6388c1308e4496cf0f9442d8b67155a2ae4052869b0be214dc554865b1c8d2db61f28707132214da5b3c3e510b62db43c28b6716a12db61f28b5916cf029429b82931c492786124856704ca0f9400c844d13c220ec19a80cb10d62bb45ae879d0f0a2c949118b6495db09945a987910efe488c5b0486b84ca2ad455887790f1e2ae49118aa082b305641ea483b88ae111430386010c890cd6435826f04c23e120acc2650ace09240ac83e50032113419a82d1147e20ec3958313077a25ec06586e710b62bb45b68aad14322ae434d85f110d6196c5544aed87ca0daa19ac1590ace092419a83e506d6195e4ac8a7306e229121b5d093046641ea0acc2490ace0dac2dc821d02b2087c1328457088a00642268aed0c8a181c5b3865695db0b4422b844507d6007c226883b0d5f0c4c739415988ae11140128011015e19340eb81590d5d0dae10e85b90492159c012801115da0dac0eb86f305e33c94178436b8b72115c222836b0c912dbe81c8b6d879640aa1b5c21f07ca0f9c3048b6d01b223fc47d890306be0daa5b6c019089a2d9e06f80c695db16e44b6465781b22bb2124c65704920f524f0c457088a113434d86790bd619121eac457088a192c2fe896c8493195c19d856707ca009400889e107aa0e441c7901316ce0294320853703ae389470582491ae52d9e22b844507ca19242dc8b670a6e25564aa8e2296cf0f9471282331c15200622b8445100127862b3831306122d9a397c22b11f5195e2b383eb07ca009400883e713c22db432b80a50d3619044fc81d3156e27740e290711c1614dc1ea830f0bc61cba32bcb6f141a2db42b383e5003211345008b73076a0edc8d189d90196195c4354b738ace0f6a5b7cb6d13c2159c1f280110e0e0ee41ea85371c464c6c4aa4b6d93c2159c5b5c30705fe2d9e29b83d893c3159c13283eb07ce28245b3869b16d628143bc878f141a27d41dc877124461cc44d189e105924524181831d067a0ccc2f1893113ba27f46a088bb0e820a1c4ec4b6b84ca159c5b38b6988ae11142fc864c96cf2824500878d0ef6281449b8a0c96772d8c59d8a0896c7280419d8aac96a71e443cb8b2090c7256c3c889408e5f27f41f28019089a0ed41dc83b713b2283439780cb0cb6218a59dc78d14092c8e181911a963f28243bf8a0c96371c1c587c72512f507ce18f81f295eb115c226880d06762dec33f4aed9246247c3c888fe95a32b3c569877915ad2a3e3ef8a189447288c504408d8a1e0232525c601039d28be51a8a390f1a28f2507ca0f1691288e4f287911409283e5a28791155127ce54a8acf0f222b4a2b3c4570d4236d42b349e790b62d645a887851559159e350826508ae0f942268567060e0c4c38287071c7e480c723868916b22d443c283d7155926ee50081c314c5240622b84451201159e1f2844d088a26441f584570acd26c622a84450a0e14342a2497788ae115419f897707ad26962d98b5516a21e44556499d81ae11dc48d497d92fa2c84592878d163926664cd89930f1a265a4bec97d16aa1e645ae497d8f261e3c5a8492590b62d643c28b509213295c3c58a6e92030fac00f844d1ce5216e42d87890f362d8247cc8f90f121e545b248f996b21dfc5aa485b95721e04558465580e2257a2d9c5b3156a1e3455845b38f361e545ae45578f362c8223bc91f0f1a248a132c97d124a41b413284770d4223e223bc26508ee40dc22b84450c9216e432582491c3a387c29b885a88ef115c22286490b2e099401b865508ee107c1f980f1107a211c2d9447784ca115c22286490b7208f48484265924a155c22b844507d6007c2268d891b163d2413286551202155c7378421006224947a4802500221a04350869b1e96037c7a084771206352430485fb199e07044844925848a155c782465587ce155c79e8655048a430a32ac655206e0f9c492465587ce394c2ab8f3d1ca2) (ReplayFast.packedGroup 6 0x7841038a03940620e41e64b8d87d60f940df81c114d62ce437b85c8971708fc8384b8982b211141f280110cda05dc05582af0d452e1600c844d018a031c3369222970303ec2048fd893370fac1f2899a96db1e7c3038b5493371ba42e4499387d60f942e486011bf90776116897904ca11541f583e507d2008c4cd81dd132e1e743c2879b130e267c4c9870721da1c94052815f057225ec4ef86f312ea25c41ae903883bb08b44bc899b02b209941f583e90e0a07744c3879f0f16264c4cf8a83814a0ae441841dd845a25e44cd86e70e0a0fac1f2801107d2008c29d850d022625fc4958991057225ec0e4872b12e207744ba499b84ca1154222854b133615343c884ff132d232e5a88b590ef22d52419c78316a107a622a81e88ed7368c15c456789fe044a116c56702b22a0c116876b07ca20cc15882190c3e05da419c3e5140220cc5bf8a63037e406a419c45507ca00940118383071a058c494899302ee331c3a6476b845a2a0c2b38159088a0f94008876b146a07c405582b1140220cc19983d7076608ac542483387ca2dfc53181bf210e090c83d476b8ace08b454182ab123508b63b5856702b2099422b83eb07ca0fa422689910d06480c5ba822d067e0ae41eb422d8ed6159c132815907ca1a0c2268457240626441f583e905722a0c2b3826502b20f943418b7507ae08843b58b67051e115c2228011089a0f9c5bf92f716da15040f880ab019e034c79f82ab106608b433d91af1196090c02a4b6d87ca24a40f84b67871e443a3b5c56702b2099422283e500222db4199868316ea0f5c1c680af0ed62d9c17284268ed7008c5b683330ace09940ac83e50d062dd41eb838d08aa0e0c0b1844d08ae480c1678a8300321bb44bd87370ed62e0466c812b11ce248c47d88eb0c6e05348074b81888a0ccc2b38b7507ae0e3400880af089a115c90182cf15061154012801917060ac433c88ed1aae179c83c80d703a6032c0db8127178105de8d0817696ff08646fe4b7588ae11341da932296e7410411d908696db05641f2904d04ca1a3c54183e5004a00445b682b1039e44ca5b6c3e5088a004405582451e591a0e5b6868f0d0642da5b6d0b50d1242e25b5c4ff0a992d9e494856702b2099422a844507d60f941f4802313321d3482681630a9a18d431b8b3916ba1bd43c08e7516c92a0e2b3815904ca115c1f583e5003211341f38a8307b60c3c1da83b9076e19ec06583350bc628d45208a310ca6427434890b895070f640ac802500223e44910821a8acf00442b3861f056e48841ec4a2594d645ac5ae492593ea28a452b86ab164924762c381a28e5f05340ae45b587d60fa415c456782b214541f2904d056e0ab415988f303e246846fe83830e5d14561f2805a875715c449f436b8022008c0888501023107c666a824522dd05de6668f3080b7016c82641598ace145434d8177051205dc5b3891d03e2145434d892502b2159c13283e5066a284451e8a39058e0c8436c87790f1e290451483b90ee2351c2b692230e6228944d38a1502460eac1ed86fd07d60f9c18185e3146207848cc417796ce0dac48e85150d36029449285b502b207e42b3844507ca00441f4801900462a0c1d9838512da02bc2fd83db060e0c0c19e84990222024c1a7874d01be34ec0bb4a8386d6249448e8457088a159c28a80a50d3607c4132815916d6193422b845507d200642268a8307b60c1c1818499050e1cdc91180ca96d71a6c0fc8011003211345b483b922920c0c19e8287018e25b42fd80932442037a5b4cb6916d62ca43bc8b2496d71e0c3c78b6496d32d745b0877d16412d9e48e8515014a24942b3833312da0f6c541c45708aa0fa418983b907661cdc24c491d8a2a0294492815903f2115422283e5003e1134320891d156e2584705863e83e3145405285b502b207e41f280250e0a17e45418537123a07c44b0823520f52a0e5b485158a2a24940ac81f90ace24745b58925156e16d40ac856707ca0a7c5318291037e28d47048e0b0a6e3f72492c36b0b6a24940ac856704ca0a7c55680a50522286434d81f9123a0a7c1448233088a0f941f390831c16421429b823712da27c478584231ac63a6a1b5c5b502b207e42b383e5123a08d41b5466b87d60f9c3358a8296a725542ff8941163e024c0388eb09203053480345b58b6a25b41f285671c4a388c4804961837e070452d45b587ca159c7128e230b7241c42da85370476424a2dac3e50ace388c71283e909320f9c84b892502b209942da8961156a2c7c2fc85e521322ac450784230da607848b94b1f956a09944d28aad0bce1e4c5548b0f954210242798a9c92c3159c0ac81f907ca10741f3909708ae115400880192132108c7538093067a43f48a489608b6b0f942b385b920e216d4492815904ca0fac1f48955161e2b4c28a85f915a239d40df8a75149a0db419982f3047a424c0c08f16961f115c22285fb0c95255654a89550bfe26924f8c955134a17fc56549558bf617e44f9492587ca159c492902a8cab19545694925853a056242dc5b50b72004400c85fb01260e5c1cd8337020e0bca2d0c5a116ca1e2c59245a18f2e1dfc594429b96a62d743ce8b248493009400885b903a905661f2829b02b2264441d41dd86ba03ec7e941598536056422b8445049207748e0864885f313f457541dd8492)) (q (ReplayFast.packedGroup 6 0xe4c82681b703962e4c3c8863916690e5e0ac83e504ca07c411681dd020a0e4c4d2904d036e06e41f583e914460c9c2be85e512ce283c3c8873f03c2278473a829d1512081c1d18a0283e306dc01280110962193c1cb810503ba056413281f10a8220c428ac73d0f3e1e2459441f1836e12bc1cb815908aa0f9437681c914164a7c0f844b1872e06dc0ac845503f2181c34184b10dda07245058219253e1452258c4af036d0e5e0db8397095f00940088a4b03ad0e5e31981dd030e1c140db822d02b2115c22a844500320b3c3768389136225ec5cc8aa70e6e145410c82bb05860e5c06b912f0b0e02fc2768a4e872f115c1f5844d07ce086415d82c321b248cc52980d6836f07741cb84af21f606140db44af872e04140ee822d02b2099422283e5002212bc3c88785072626945b2904d17121f7c149817717164884055817d147e0ad45468a09171a38f21c9c2650a820e4c37d44af872e04140ee815904ca12c425785410df71bcc8bb86e289630f940c38176895f09940ac83e5209a2d7439f823f20f50e5e0ac83e5096212bc40c904d072e18e45ae4397895e12c42cb881903ba0994082829b0a7a1bec11683eb07d21e443c28a6b16ca39d4546835d072e0f944da4819895e04140ee82650a8220642abc86d0aae2c72436c79f0f3a2d4240cc265020a12bc0ee8541096220643ce8a67038a0f9480d481984ca1b8c52b8b21014a1c1c392897b0da20c7c38988bd225629ea371c6e316521e1459046e38f3a1e2c5b0451d93ea1e7450244af820a07740ac8265095e150428e863310621a0c30389f50f162832341c1590c6620c40ee8541020a099422b83e5089a1b8c39e85f50cea1a0a39ecb590f162c72371ca010f3e27d2319c70507d60f941f485bd93220ae228ec4af03ba15042588597020a056413283e50a3a2584704451d8dce1c141f583e507d20ae44bd88310e5624240e1907b06ba29f43c58a90895f12c4082815904ca0f9428e8a6b063e1b8c2578a090386421c2de85ed169207842c585a711261edc40282dd0796081a2dec63516a912be3718105063e077413283eb07d216f429e8af30c0e23e42798b0d093612bc43887b70e2e26c473a895f151a0d7438a45bd84ca2db4592451d82b20f948268639096304140ee822d02b209941f2801100460f9c28e84b10b7a266c59c8a5b13f21e543cb8b31162a17c429e850909e62cb42868ae3158a2bfc4a88117170116f64d28a230bfa2ce43c88b348a3b0fac1f285410a3a4b642d4cb150f3a2cd228ec3eb07d21c144cd8b150f3e1e2c5988a83167912c608281dd04ca12c459c8a5b0f221e5c36f8b35162a14f42798ae315fe126c257887112c21edc0f944b1820a0c9c116815904ca0f94718899b134a41342588b5d13c2299c39f8b4f0d561f7a258c265020a1e448c78a6a820b08b40ac826507d60f9425881050b92266c37786f715622ad44d28a49209a17f439f916b13c9041625881dd045a09941f583e9154a0414052851d156a15042a18aa115321b842de89e50c0e2ac43c18ab90e0e0ae42d48a491a8207140f245bd845a2a9428e8ab502b20f94082904d014a12c40ee83eb07d216f443682b912c2382a2dec22d03ba147455a854315321b842a08aa1096216a452481c30b7a1cf455845bd87ca12c4116851d156a07742a08aa10b5229240e1907b02b21b9c3ac872b12b229ca2d4c22d02b2099437990fb0eb22ac43928783157114760ac83e50a39041625881dd045a056413283e507ce2ab40828ab5134a18cc85890870b5207044f245a9845a2c3c132410587d60f941f4854115421e1c3cc8ab915621c1c41882b9030e041472144b183ba009400885bd096220642d4839303ad20660ee85bd09620d6c1168aa502b20f94826886d14921b8c40c8b99156121b61c98639156912c611685bd154a05641f284b10a3a2ad240ccaa5037200940088a4903aa366c2f888191552223c3dac58b0b4d16a611685bd154a2ad436d81b903ba099455689a50f2618cc55084f30a7a2a7454c849b0b521ed444844b18b7a0774116815904ca15042a18aa1153212c455687870f322ae44188ab08e7b07946a044b1845a2a9437081b902b209942588ab10f062ae40f287251a821d643798a4889632a9437081b9004a004430385ed03aa2aa40e4858b01de169c43684b08b7b0774116815904ca2e842de85410dde1d64550872515721e1c3c18aad0bf22ac22dec22d04ca0f94008801907ce16f44d2860113622d4c4f245bd845a2ad40ac826507d60f941f483e7209a1cfc39e90a91c6616f44aa85fd0bf217944f28ab115521de43c7832f03c2102455c8aa1153a39d404484f5173629ca5d0c1dd030e05fc116815904ca0f941f38ba1156a2e940e589e512aa016c1478baf155a2c7c31b90b0975f06e41f2904d1732179439e8ab126162aa25d2cab504ca00940088397039e180455887791f322ae25d0c18707ca0e4c5bf805a961f181c2fa860b155a2aa454a8793161d2e6e4d98b9712812e6601280110bf2181c0e94b95881213cc57f4b9384ca2d743c28b6502b20f9411689a5209a259c5c887df0526086402d82430456424c546817b1f312e461e1866d0551259e0dc826516ba1e145b2832b045a26941f5802500220fa450481d3039e0a7437b8e750bca2a3450783a312ce) (q (ReplayFast.packedGroup 6 0x53c0778139134a0a6c0db837f021a04444ad811305d20ca454482c9074604644e683c515da13ac2b891bb0cda2c2450788a105dd046608f84290f8e20b2086c16704ca1e5c09c829b036e0dfc1e489a501de0de43c881e9139a04641d3810d09de299c0f88b09058e0c7c9298a890e06048c40a912b0e6224fc59f87f5106e2d3c2a88193079a098c547411981de0de40b38011004604641748a89074605340b841398272141c286850f08162b0a09cc0ef02ce09941f5801107d2008c7ef811309fe140c27685a1069625342728afb1cea17b419489f50e06048453e8b1903c204e416483a305150bbe547812103c617ca0f8c0ef06f2059c008802314ce044418f9253102a15fc21489cd03d30f1470b4175878a438a0a7c14f0afa0e5c0b38265053606dc1bf8791079204141f3817514ce07c427e8fbd13e6107c7df417584ca0a6c1e481e906f20c7c929881b0fe609943c8829b02ce06dc1bf817507ce161c27582ef1f7a3f0426a8b088acf1154222854c88170414132834b15be17e41c9c3ef162908b608286010c0e07ce59883ef15d5053e0b3814f0726059c1328791053606dc1bf864303e3059c132829b036e0dfc1e489a5020a115422283eb07ca00441f483e70a9a1be473a8a890b0e13f44f9815d125e053405489cd2446068434d8d4283d31404431414f82ce09943cb81e9029e05642868a5701fa2b7a0f4c79107920a6c53380f701fa218c2808aee82b31d9452880f7128d053e27f81e8820b04140b3814f02b20e4a0bbc5a115722ad43be8aa082b3159c205814f0e0a04140b3822d02b2099422a844507d60f9400883e900461b9c0bb81f112f60ae43958163015e07ca1c5c51515721e1c55641f1814a14541c54177829e1c141f583e507d216f429d814f0a1a1b9c2b38177020a059c116815904ca115422283e50022008c3ac872b02c607cc0548fbb0cca07c45b780cf143d07ce0f986431e4205ac77541f39fa63eb40b68ee483e3059c011845502be0f9433281f103e6291407b893c8acf05dc0a7810502ce004401185a687bf0044011850d0acd05de0bb83de8a8f14342a345a7a4ba0462205c40b07bd15f60b383928817053c1f286e713222c6a1efc10502ce053c1c9c455088a2dac2a5434b86962d543cf8b2486971e543cb8b1c83cb1bcc58d41698dc6276a0a7c10502ce08b4132816907262ac455a87790f1e2ae4550837f1f3204140b3822d072609940b48ab515621e3c550877915720dfc0ac83e5134a413439d873f0b66115422283e714e60d2c4d9886b0112199c54e8aa90a9a07941f283df07ce401c854903d029e1024205929483cb04140b3822d02d20e641c98ab504ca2ac43bc8ab902b20f94826873f0e761e3c550837f069626cc1e285710ee61ad40b38445098a07940d190090af90d2e5398173829a05cc1a54393820a059c2228011015e0e4a2bec30505e512c637c854c872704140b3826502d20a6c0db837f1f3212c40b4810502ce08b41cc8392896304140b3826502d20a6c0db837f045a0794174839b07250e5e222816708aa15321c9c10502ce09940b4829b036e0dfc11689a507ca0e4c911869f16dd0e4e1f283930f222a240f989cc87270f9454681f313a10ba61f583e913be0ba473a437f88aa008c0b183ab02bd06de4f087910f0a2d920b4c169036e05de0bb810502ce111400880af004604140b3845502b207740b181e587ca1d320bbc15903ba0414011816708aa058c22283e5002205dc0b38445002202bc1f281e510563be20f2c3e5207106de08281670022008c8ac81b683971c1c39280a512f506de11681cb149209940ac822d020a0e2c0b383e503ca2ae43c18aa10a762a6407e81b71fa60d9c1bf8a7287170f940528e43155a1a4405041e58e4a1c1c0b38455088a0fac1f283e900460ae44bd86f11532151c07e90ed1fa6057c1b389df14e5072e13283eb0f3a1e143cd81cb0a761b8c58e87070e4a029447e41cb820a059c22a844507ca151c0f28fbb02ce11541f28023039643b40af89df03e207cc52280fd14f107ce1b0890083e326ac07e89b883cb115422281670a8e0fac1f283e900461d540db81cb0e0e43b473a82b902be02946db89c9029a2a120e5caf701fa29ba0dbc3eb07ca0fa46d2876a82d304140b3822d04ca0fac1f2801107d2008c55881b70a762bbc0b48a6702320dcc07e8da51b4607920b4c265020a08b455881b70a762bbc0b3815908aa0fac1f283e900460b3c0ee816315120d840e5816912b603e46d281e585723f4a0b4c6f3059e059c22283eb07ca0fa419b912505e60ae48048db91b4a05a46b941dd8de61cac1c587588397059c1f28a8906c240e422283e5002205de17280af02ed06de0b38455088a1b8c59087070e4a21b4052897b0de2151a082c22d04ca0fac012801107d2077408281b703e2072c0f985410dc61c1c39281e5164221b405282b9130a075a0f2c265045a077408281b703e2072c0f985410dc61c94383854303720fac1f4832b0f3a1e6c58e8adf014a1b5c15c89850b52079438941f383720a6c29e8dfd134a17f42f88a0f0726224c44187b7117a0e5c53381f316b90e5e3c88d4114d50e4e1c9879115e62ce42c586d70b4d0e4e59a8b5d0db61ed20e5c1cb036e009400883970dee074a0e5c15907ca09940f881dd020a) (ReplayFast.packedGroup 6 0x76452681b709e62afa0dbc1c30642078408283ef0db61c7424d81b70f6e201416e820706b6076e14783d883b31c1422b84550022008c28686ed12f61cdc1d983831c42044c0e441b78b161bfc44e86b109760b1c1648a1d149a29d415683831fb905de3ad8103020a099455a81770ef613fc5568a99032717e42848aa502e30fbc54a4103820a09941e481030eb61dfc0bb81b711f2142427f85f902332b4c087caf307de2ce2081c10316ca099408783c916ba0cac08c8b390daa05c444c813c82e3040c5b28265021e0a6c1e48b5d0656046459c817113e613c458686d50dfa488c8b289d1151a0e9c1648123233209944d281390c12288a0b8cb5d020a09941f78af31c6a22ec46389f7225204f491189d122ca2a340b884eb161905c637e8123193a053613283eb07ce076c2f18a0f03c6102454784dd0aa248ca09ec9a50ca219b43338a8f141e046e0f188ac823304f413283c9021e040c5b289a50bca283c14d8b5d0656046408d8a23027227cc1e1866d169e1dd491187310aa215b44e88a8d161a0e9c164840902461f6209ec2650792043c0818b65134a2d7408c811b144604e44f98105151e0a5c19583e7027a083425a8425084206e45c686a1213d04f61958805118e1c4c1f583e90da208ac73a8a8c827326940f081df141e19ac547411b84ca17f44d24119821e09941e485fb1349043e0818b6504ca0fac1f4810f0c021ba42f385f9141239d45a4834b16aa0c9c15081e1151a1c04279850d05920e8c586895f02422cfc3fd820d0a121952087c103020a099459c810f0696142456983ef09fe2bca087c10316ca17b45a48b39020a0fac1f486070c0a282456983ef15e61bac73a8a8d03c21c041d182c90a0e257c194807109da2c34090828b02790436375810e820709941f583e70f2e0434081811b0232261c2d0834b21b22d3c2fc8b190d6a1cc458a860714fa27d41b1832703c21814561840b0a0e2534038874514ae043e19c810f17320bca08cc11b021a040c08284ff02720464284866b029e13cc1e1866d169e488c3ba871b0e6215442868607029a04241d3819313da2b9c4a38adb02e229e20c9c3ef13f22cb44a88aff14fe05c619381e10242102416487d8829b27a455e8ac5128a2afc53a8ac7064e078436e81210e06126c16483a303b1046609c82650f2a04140f98118827309943ca83c907d60fa430086e90bce14342fc88f915d628044ab8b4109e639d4193870103c22c14542849b02420b241d182fd10f6136c20489f08237043408182650f2a041408d814d09fe05c409c88f90a1217e40a7413984ca1e540828457089a13cc1d5922302ea1c6c28685090272179c2fc86788273194409c8acb13d22af45628abf14ea199c36e849b059205ee5708ac6827307cc333817b07de28b44fc8b2d12a22bfc09c8a7e82f728844f68ae7128e2b6c53c8139852e1c040388121027105c62848607045a2b2a0a7cad7167a0fbc57b414d84ca1e5c1f385a1069628a40448afb0c0e09941a589f5064e077c14b85ed0bf2181458c8b151586102c20485070ba6253444e880524b1046e086810304ca1e5c08d834b1452270430389f5052e09941a585a107d60fa42f6860516322b0c380840b0a0e1bac4a68e75023e01c453e813985921cb208dc10d0206046c303810d020613fc08d85f90a1204142f6813915c628b44e18ac513f22cb42798293064e077c57f81230936102426d850d10f225448d4925882731b6c31c813907de053209cc9e9143a04e4563414d944227b4573813985260c9c0ef81c123a9046e08182650f2a0fac1f488f9146a272427f84f3074a2bac582870302362cc430086e91402143473a832703be0a5c4ab8a8505920d8c16d8834823709943ca810507de04662848aca8213270c1f789b8820709943c883c9003211344cb89a5053606dc08489cd0232040c5448731127e0efc5a7856d0ee22a3c0658b090cce048c50781e3079206dc1df8731134a1e4451f8359071205ec533831f044e247c0df87af1445040e13283c90f220d8c081886304ca04e41a3811b04ca06dc1e483c3134a041422b84451722288c14e891f055e0a247258287000240a4181864d10b6290a08dc3c9023504e60db83c9134a19b408dc22b151d040e16483c904ca1e4414d81b7023204244e683a7134a0ca408f81031042046c333866d141e078c547411b83b609944d283eb07ce178c50781e303c22a3c51183c30551046613289a507d60f9c3808703141e2c2433385e30ada0c3c3ba410384ca1e4408489cd023e0ca41b183a7036e0f244d287f710720f3414781030cda48cc14485511001040e1e48019089a2a3c065825f0205042613281b705360f244d2879107ce0f1457683ab0ae202248dd86510cda2a245848a0f11422a3c65b82c90e3e0d8c0f181090232256c194812105fa20a443d811b0a7a2bba08dc1210f221e541e486dd09361ac426d858b081227c459a411984ca0f244d2829b036e15c41e291bb141e078c0f481270296069c48a80b1170a20bc08d881114460a5c13a410983c60f142b882650f220eac544836305922bb43368cb707ce02248dd88a11612042427d82650f222bbc36e80ef03c60b244ad8329024219c43d3410981de0424087895b150e299c0908752821b09943cb879107920044011816706f2)))) (q (q (ReplayFast.packedGroup 6 0x1a9438a410d82060994558878f1542041c52483250dbe0b1c0bb8ab90aa215b42b88a9d1366048c08e8a7306d204344a0813913e60524444813c8293040c558832510ea44ac38a813d89fa2a6209cc10315620b1c192811d14e604e443d88c51a8104e60818ab102461bf413289a502ee2ae426e840915522e5c333814c823b048c0818ab10dfa09944d2817715720fac1f487311cea45945a786510cce2a3c50783af03c6208c17e913110f622b44448aa50dea2a62086c10302ee2ae41328ab10f1e2a842b68a9d0ae226cc0918551020e29241928501136e2a62083c17702062ae413283eb07d2043455886d30f1e2a8408381391cea04742b88172823b040c1f483eb02ee2ae409c8e7514e60b240868ab10da609943c78aa1020e239438382cf12f61c6c1bf86fd134a041409e89b310d60f140f481a10ca219b433381a3128202c45478a0f023a0cc41d481e31052203c46a828f0e8e18c4000413d87d20fac0bb8103157204e473a810d15621b4c132878f1542041c0c581728273040c0868ab10da609943c78aa1020e115422284b0820f040c558826502ee2ae429e8a99020e27cc2788a9d02721ad437b8175154a26cc091850b12820cc41a089b7117615444fb813d0edd04e655889f309e22a7437e89a5059e1c1c1f583e912f639d438d8a730592255430485ef154a288c507858b065e07d41084107820614f454c8103156209944d282cf02ee2ae4383810507d60fa41f78aa50bca1bdc2fe8a0f12f639d45118a73065e04e45bc88c3235205c44a08107066e0bcc0dc845323ca0dec50c806f051e19b4725814882e309944d285fd144604e40818ab1065e1bf41f28071172e082c4d981b910d61a6c718410d8206041413282e9021a2ab43c98aa109fe13cc286850915322a744a08a9507de126c0908aa50c02179c58f89e51552136c19681e110f244c48d485d50d164962086c1050bf21814086817115490ba6081826505422a843c98aad0c0a2a54081810508aa11142fc8aa507de2a6427f854a82e305c454c42db8bf22a94082850715320fbc2878a94854313fc2b3428792361e4c486427596b21e4c594420d88aa11142a24173804611540b28103136629cc38f897911ca05ca0dbc3b9233905de08182650eb605dc0db88cb041a1de4558827504ca1de414b871d050e0ecc53386df088a0094008802307b20f6c1ad838506760cf40578997140a073c4ad8111054206fc07b87b71f923b8c46a82510e8d0a1e132877915120a5c46d8a6706d20eb436f82c70e3a1bfc1f483e705b628e41da866b16f62d14181831d06760cf41508287140a256c40a865103c2235c3b48b3f0aa204842748b0885b709943bc82a984562a22150c31d06760b740df8a0484eb05dc0818265041a1de4558875b036e232c052802500220a2c5448275071a38841ec8227056e0acc37b861f12da074c893427586660a2c132877915121154011899702c60a5c1ed83b704ea273214bc2b7123d0a2e19983b307060f5a13ac71d06de05ca106c26502ee1d6c0db88cb02062ad41068275071a0a2c1ec42758ace05dc0818ab504ca1d6c0db88cb04ea0a2e15b892284eb1d6c1328177036e232c0528103156a083437c822706660f6a113c45708aa0c4c1d980c8841b05dc5ae8103156a09943ad81b7119629ac192820d067617c45a485fd167238d445d89f70976152451e420d94120834579817714d609943ad81b711962da411384fd14122ce45ae83250c2638d433588c3147a46a427c4227841a2bcc0bb8b5d14d61b6419282c704ca1d6c0db88cb16d217942fd8b4915a2078437f850109d61c4c4af8b0d1176048420489f7167e1d842ea420d82ee2d7453586d9064a040c55a82650eb606dc4658b69020a089c5a48713117627dc13a8a0903c20a2c2fd8ad1041a108432a89230baa0cf45c1865b14790a2e5048b5d064a1b6438988bd22562ce430981c30a160b844af427584ca05dc3ad81b7119604142fe860916720fbc568422782ee09943ad81b7119604142f2822684c70c3c18182b707b5089e59c83ef0bde2b4a106c17716ba1b645bc88c323520c940df91e4836f1e043bd8b5c82ef1d6c1328177036e083427f822703b2098c535810509e614242868b0d15a6257c1f78323167218042f38a09045a2d220ecc4ff059e0762131c2650ef606dc10684ff044e041453184f30a1214345828acb12ae07cc19186010bce28045a0822d80e2102409d422795e61dec575420d841a1dec3be8b1c841b2d543c38b24836f18142fc81b716721d6c08284550022006422683e715a60fbc579820d0bda181c28384ed164a2d2450480930caa2c342ba855908123aea0dbc5f9014a05dc3ad82650efa06dc58a84ff03b214342fc8a5b0a122b1427f8ae30022006401183e712a2045c07d85ed0c0e2cb404989f900e22e5473d41b78c0a09943be875b0dfe11540088019089a0f9c0db81f1041a2b7c28384ed129a181c57d85750bda27d40498121163201c4196840903c232346a78ebb113a1d8c414420d814a05dc3ad84ff03b2143427f8a51041a070c113420d89fe13cc56d85f9041a089e30389ec841b251c012801100320f9c0fc807103aa024c74e84090bda2b9a0f8cac309fe2af20dbc2650efa02940bb833f0eb6041425483ef158617b43038ac713d2) (ReplayFast.packedGroup 6 0xf9c3654149804e09940bb80c9003a02241dc810307d60f9c369878d15960474147814907ae0d6c0b88a01065e064c3658a2e83271aac1158a6305162a120b8c02704ca05dc064808902061b4c3c68acb023a0a3c0a48019089a0ac42a4861f018e0536111899c82930fac1f3833d16c6255c8f181df03c228bc86c8b40823b09943c6802702ee032404483b902060f641ed835b06662d8c8b58a6281132d843c68b58803b03240138177020a029400e833b056620342f8854907b62d845a68a41076e0ecc11386fd0da6078c4ea8a910bfa053c37c8a6f064a2e5c0b8401d8192009c0a4801d0bca022450289fd023a1b4c37e83b92292236c1ec8155063a0cf4199835b13b224c44ee81e3058e1c4c45d88bd00fa44ac4d187b30ae203dc0d1817f12d102260448acf065e240c15b914907b20554199835b143a1aac52640898bca0ee438380a5020a009400c814d067a13d45bd914903ee0a3c15b831b024e247c36985010112064c8948b8e832745cc210890b11d622dc483414d8bca05344ad832d052e45241ec815506660d6c0b9ca390d56299a0a6c6d3065e05cc0ef819322920f640a6835b06661aac49c4193851e0adc8f188e282e71b4c0b9828f055a24d451881e123c505ce8a483d906660d6c0aa916b142105568a483030772400200ec1490192009c0bb826516c22b44506801d14de055452082ad15020f620aac177029209940648ad1141a00745378b61065e1b4c01381df02aa0cf40b983d703130d6c3554173865e1bf41db83b313aa2a4427a8b1116f2048c64e88c682ab28340ef8963029b0a448f1401d82ee03245b086d3014a009c22b845506660a2c37b8b7b0e6e089c520897b07b6077c18c828f003a478c4b14149814a03240138177020a09940a48b61029e2cf45688a0d0da605345bd8a4103be055453786f90a02089c4b183db051e478a0aac1c302aa05c6280896282ab0f540388592829b2cf45b08a0d067a0ccc4b18a6f07aa01c40e188c30c2646a43358577148105260648027029205340088019004e03240a4833d012604140aa80df12da06220aac3d906b60524199891f11de244c7f988f6829b009c199831d056e0ab41e88a3f11de23cc47b893b0d5505265bd9149056e247c477891311e61b4c0e08452821b041c08240c9804e05dc082833f019213fc08685f90a12053c8a482b7020d043606484ff004e0cfc3828177020a04344bb83d706120ee44bd86e90a12053a086c0c90a12043209dc96113f207144ee410d819213fc0138177020a04340ec819f029e2bdc53786010bce13cc2868a0d169a2c444b18321045904361ad80c909fe009c19f8705020a0ee48a4828f014212b408681491252187c7108b83095e266c09d4149804e03241ad833f22921c14082828f014212b4086814d09fe052408380c9004e0ee437489931c420a820a4c027067e032427f810508aa111400c844d1706035c065922324f2179c2a681cd027705240a583ef143a27a409d8a4c829b004400c85ae829728b44fc813b14b505264f68a2102762942086c4ff020a180415881079226240c1f789068193009c19f817704ca009400880190046032413a9149020e0ac41434107804e08343758507021a0cfc1328177019209d48a4870507720f5c14780a1095a0d6c1f583e70292041c4c9861121b2052c3c98957140228d419186aa8297253419189248293111422a914082730e4c56f410d8a060832083ca570f26298a064c02702ee115422280c9020e04340cf4107867e452415b860512050326013833f083a041c09c85f9014a1c140138177020a115c22a814f14de1bac14580c88273009c22a8445077245241eb82b7228223da083c41d004e0cfc5bd85f902ee041408384a907de053c51683b9101a0f5c0a489f8820f1074013833f16f617e40bb8105020e141c0a78a21077220341eb814913d9041e013833f16f6029438281770272181c4bd810712ee24d4498814986b604ee19086aa827310742fc80a50e0a04141f586b50dd6053c2898a96820f0c8c013833f16f617e4052870502ee181c4bd85ed12ee0d6c09c81070d5628b209cca0d2292047615b88ee820f0c8c03887450113077c0f08a30804f05dc081810504ca0fac1f48ab9020e2924013808915421e4c55685f90bda0b6c5528aa912820c8c08e83ef15321bac73a860714e627941b481e10f9904760818027011211542228a95021b140c2a24089804e040c0838a490b1e040c04484f3153a13fc54c810507de2a943008b1f13ca1434190894100e204ea044c4ff1532064c08240278206041c52486df058e05dc55c826507d20f9c4d28ab10f1e0c94550810d127e29cc1b48027153a022427484f5136613ac188894115321dd48dd87150cda283c40a8741151d009e132810302ee2ae40838a490dbe269455883250f1e2a84086893f14e60da438f8139023a21ac0f4866d02962a3c1d480271229047609c8103156209940bb8ab9020e292436f89a5064a1e3c550810d127e29cc1b4811d13e604144d9850115320fbc55285e5141e102445b85d10e2504e6132810302ee2ae40838a490dbe2ac4192878f1542043449f8a7306d204744f9810512823fa409c8a98827b06340ae413994920f9c29e84c512f20e6407b81551fa904762788a9d0a1613f44a08a9901f6)) (q (ReplayFast.packedGroup 6 0x23da108c07111fd072e03888ff004e1e7c3c5891b0387072c49340a98f3a247a038c027038601c4222801101520f641c388fb04220a1c1ed83b5045623ca143c38f060e0cec29b82279bfa086a108c07103db0bfc18483da80e30a3c01380a1044e1bc458d89270542113414382b3051e028401382270de22c6c03882650022070c1f5802507d2008c3c1891f0e0a17e428384ed0c9e1b3c0f68ab702760444471821111ee239c07b8fce854301c44874297852e1e1c3c08b20852f20cc58e4287852e01c41328287121d0a5e14780a1004e089c3788b1b124d0a363738b1a80e301c4483853b004d0a2e22b844507d6007c22686ae850f1e1c48d42818f0e0992113c071120d082e3788b1a8387009c0388543120d064e509854107bd04368948888811b1e043cc8b2880e3043401383eb004a00441f480190046099403887070e4a05940c9890d0386246c04687990d9e1b9c48f41c38ca2009c392870707d60fa405286670d9e245c37786e70de6244c48f88f7113e43fc6a04193804e01c41dc91af0aa2043425490ed23c223ac48581230386246c13a81928387009c03890ed11d647844858123077246bc2a887250e0e04341f583e9011a1b3c3738193a212247a046c29f014101c60828265021a07e42548457089a0f9c4938227121e064c48d8781123e1434046850909e6238c0838903121601c42f38675122e18f46f541938952089c4878105021a009c1f583e504ea247c19781c30dde19042e485fb0bca06e448189170326078445d88c313ee46a4105842100e21754471865b067a2dec47941c38952089c48781051226041c0e188f3050212ec2f789168503070c47984a904ea247c0868913113a201427c41c3895209d448f810d0dae07e401382ad076a1f9487e88f70386238c170916725bd09d608285f90a12041a113c10504ca1e0c3c3891f123617e4302810684230844113410d8952009c477810d02ca249c13a891b04ca04143c0891f0c16180408342758bfa04143048106821b23bc08685f115e9043647784a916ea043419d83da821b115c22682b3054a19e42f585f7021908b61209028842315442ac82111215070e47788f70386244a113c55d11d5084e1f583e9059e12fa0f5c3eb07ce07aa108c3e907ce04bc27441038206007455a4177803a05dc5b240918c6e18d459c408d802200640468090841b156c58841f783722e3208dc529023507d622c894283df16041c541e98dd2264a0ecc0311395073e34a88be839b1b5c25941bf8dca18720a8c3230e2903ce0798150836f010c74341a38df2282a044c7890111067e2df84b683271b5c5bc418983de0a320b9c587131105c6140821282cb0ee454d401d8e7200720aac02b148d052e34f82a682574c7c808411d8a522ed208dc6c509bd03262248d92818f4c7c4ff40898d023402013c923003b009c13280c9003a25f406382b70111031e0138265019200744be8b69101a452419983d906b60c7418183b92002031c0b98a04818f1e3c4924089804a004400c8023123e1e3c486401d803a142c044802702ee009400880230236258c08e83d9018e0ecc145838507b629bc4cf8111067603dc50681cf22c5031e0bb8027018e046c044811d0316041422a802315220594397899f02960ed45bd812b06060004142414b8456290208dc0270112032400e817102aa0f640cf811b151208ac51c411b804e032400e808902e205548a48333101a0c74369802707b20d6c00e80890bde17ec389896d029622ec45e86a313ee44ac328818913fa046c4ec418992c2227c16e8a5e82e3203414782b7055a247c47788f30bf61b4c3fc81c11225031e04480c9004e031c0b883b9101a0dfc7108189056e247c47788f706fa45aa0c4c37f02fe0f620b8c01d01120324013817716c2275408e83b707b20f6c1ad833b0666283453785fb103a070c59e414d9ffe0002063c089004e05dc06389d5076e047446d891c8257009c1ed830707b20224052845708aa11141f483850e6e1264326411d856e249a063c089004e031c1dc81b711b6055446e89a7045626ba063c2b711d61a7c9114089803a0324013817704ca006404483b909e2031c37e878d160a0474147814d14c60a2c7108a8513320dfc164850b12ae0cc4090872f1392488c2b88651025602c466c827f056228bc50081df23250536063801d04ca1e340a6850b12ad0536063801d04ca05dc06480890f1a009c1dc817107ae0d6c3a1814c82e3031c00e82650f1a009c19e833312ae298c6a088bd22560df40a6c81f05f1052600080dc818f099406480c7145e2d440bb8089004e115c2228192818f032401380c70556247a063c0c916a2009c132817701120ee4383810507b20f6c17f80c700de11dc06f80dd095a350a063c0c9004e09940bb808907720f6c1998a670dbe0f9c1f590d9168a040c19d8b3b03c20c741ec835b037e2e1a00ec0c9004e05dc13283eb07ce007404483b90292031c1ed833b029a1b2c51c414d8192009c132817701120ee41ed833314ce040c19d8b3b063a06241ec40c7819200740a4802704ca11140088019089a05c4502833b0562152406380ab029905c6064801d02922d4413281770112009c22b844503f205c451781938c9618dc0c982a9033f0ee43988359070a0dfa0c9ca3f20820db4544417187d6) (q (ReplayFast.packedGroup 6 0x3af421290bc818706fc29d82650186041c07d80a903e61e6c03841bf81860f2407d817585420992061c7070e4a071408380fb0152030c0ba8a5b07de294429d81bf04c907161f583e9055106fe531879914ad030e08380711562082c1dc80c282eb1c9408380fb015205d410581f311d20ee4132879902721ca401382d70a2e2a7c87e835b056204ec40e4175864a0284147830905fe03ec13283db02e9041e0838dbf038505d6184872505421dcc876856d0aa226cc54e8123136e14ec54c413181420a3c0f641178466384a083c0fb020e06fc08b8102817f02fc0984117804e0ee400e8b5d064a0714546817511ea0d9408b4175803a0ee416b8457088a0d6c32581e5152e05d40e689d083cb0f947188dfd043a08641ed41cd864a115c1f585510ada2c34091881d136e06e457986f50805071600e83eb07d21cc473a893f07561ca437a855113a22c3416f8af2837f03ec084c97d04c9041e00e8a6b02060ee438382130e622a3407d83eb07ce099408390d9045628ba083c333004e0f6c158861481f7009c0528107056e007407d81c316ba06fc0848a6a837f009c15b83b921fa007405281c312be0fac1f486d91a8222f489581a91cea1bd45798a3f06b605420d4c01d1276203408bd16b141103ee083801d004e0adc1dc90fd01f6257c5ae8b3906620f5436a88bd2256045c535925f06b60f6208bc027056e0426199914881f7009c08382b7077243f405280a91636082c36886f300e24b8c0f8810907de073408b8d41066203ec1b2884e8213294457181c506ca2072083c0a50152041c08191c11636082c0e190ed0de6042403888e906560e9c10781bf14a22b8c5108293035229ea0dfc0a9041e0cac36883ef022e1c4c45e912b037e0792107c6f304220fbc1078a508423045c107c37303cb15040f241f194f20fbc53f41e592fe0fbc4c54107814a041c0e18102820f079405480a5154a0fbc0838a9883cb0294054826505362c6c10586ef0b520fbc56f879d15dd070e3778b1a820f082c08140fd814a07c2054c107014a03f405481c303ca07c6146810283cb02a407e8a9515860a9456741c3952a2b0c56b878b04c9041e07e8a9501522b0c1538aca81fb02a456181c3020e07941dc90fd03e22b2c07e82ff07b507c60528b1b0de21b9c28d41e5820e070c0548ac315ae079405282650f062b3c38286070bf207c41c783d883e31114012801103aa0f641c88537015e086a0f2cad701522b0c1408aca82f702bc13b41078386009c1558a1d25c605ea07ecb1b04ca1b9c3cc8ace815302a45658107159e03f456b81938f02099207ec0a9159603f40838acf004e09943cd8a9505620cec8a44107815216040c98ad7003a13fc0f88ad30a1a041a0c9c0fd0bea2b1c380834301522b2c013801d15a614344a282650c0213cc3c48ac5157e2a5409082b1132a064c1ed8a1d149a0e840f184bb058e1c3a07ec0fd0387007456940fd81fa2b3c0548acb0b02009c286826509fe07c40838ad70f122a5419f8b83041e28740bdc22b14e9041e13289450dce2b2c0088b1b059e028496e8a4d0d2a03ec6d340fd81521c3430b80a91596099400e879b0f022b4c54a8ad70dde0ee458d80c385fe028414783da8153030c4f480fd159e0cbc00e8ad301522b1436a8713118646a456789e9158a13e450e866b0c2503f64f48027014a16041f5801107d20064382850d0bf213cc0f8801d01262b1455f86e115a6126c37386cf0e5629d40708a9501fa0abc1158a1c81fb00745698705014a0fac1f486e70d9e1cac53a80fd0a6e0a741af902881fb00745698705014a0fac1f486e70d9e1cac53a82c90e3617e456286a30ca217b40bd40e1804e111400882b707b2037c1c880ae8187030c3038ace818717c401382b5014a007456980a9158a030c54a833b07b22bd41ed86a3062614da061c6d5003a2b4c13280a506561e143898ad7117a2c6c89586f314f62932054c027014a111437786410396099458d8ad70f0a2a5415b8541201209da038c0fd15dd009e03880a9020e030c4838071014a009c3788b1b04220384132410789fe09d207ecacf07de2cd2061c4a9020a03f405481c30a1a030c08341c381fa02a40f284f30386030c2548211020a0994489814f07de1e1456741c38152009c1f483e70e4a21ca061c21104ca030c03880270dde070a0f2c0fd095201c405482750a2d07364a283ef12a103f610880a90a1213c428580fd06520cac4ad40fd804e03f40e686ef12250736108807104ca07343c285fb1669073603880a5004e2c6c2fd8b3c822f1bbc3798a5a81fb02a40138117039a03f407d85411255073608b80a9004e07344ad80f90a82265a0e6c21104ca1e140e68071014a009c49c81e512c50736054802701f21504473411780e202940138117123e07341438b1a839b09941088785124d045e48f86e1042202a40138713117a44ac4ae926b06e607342a0898280e309940548071004e004401182b311fe246c47b82ad0f36247c27f86e70a1a241c58d88e3022e0b6e07d8d9c8567009c16786f316360ab6132807111fe246c3c4892685530b3c37986ce854f1e7c13242a58f3a0992054c0a904c9072e1f583e50c821722054c071039623fc054890e8543155c5508ab10f322ab20e5c0270dce072c48741ef83de145455042878de6) (ReplayFast.packedGroup 6 0x9c0458071083a115c22283eb0022006422683e7015e09dc15b82b1055637f433d80c70276024406583b70a12183c2f183151239024601380c304ed022e038841d004e11140128011003211343838725038a024404590ed0126150409880af038609dc0eb82b1055604ec06580c381e23bca049c08b21da1c1c39281c50046024c1ad865713be1504549409381161c9438381c50126030c1bf80e681871504045409384ca024439280c30e0e07143ac9041207a1bbc418868f16622d44531859d1039022e03880930c16009c04580c301220384158817481c305240134093812201c40138011012603843738b1b01424884147843b1865038604982650e0e1c940e280911bfa030c22283eb00220fa41508391015e086c14780a10571024e04880c310620384049802704ca0a8402a83d88127030c04888310e0e1c940e28dfd018e04ec1218093207903860489176818f0fac1f292d881271c1c39281c51bfa38140e190450d1e024a061c7070e4a07140388027014a18242fd8605238225ec6fe826502761b4407080c3147e2f9c80c80c712b228542298a8881c31c1c05283eb07d20ae407040e78cc60e52070c44d2382006487680cb0e0e1c940e280710c1217ec09d8dfd012210740138011147e15048d28227056e03c45ad8f08818f14744f240c38e0e02942da40bf815225c41b08a4481530dcc1ae897481272d4453180a9103902460388457088a024430186090c9102460488093038608cc05040a993762cc2049c7070e4a071409d80918e0e1c940e2824908ae11141f5801f089a39cc043c04d1c2501c601c80a9004e115c222801100320f9c043801d00e202fc0bb8103126e0ee419f82b1056e0f5c049864b16aa0e340df81e9012102fe03880870072009c22b83eb0022006422683e70dce02fc19f8b8302620e4458d83d723920f6418780cb05620adc049867b01ae178c308883b05e207a205fc0870072115c22280c3017e1c9407e86490a86038205fc0c3010e02fc2a180868187021c01c86010bf2030c373801116364c6c06340c384ca15040f740bf8a8202fa038c0e7018600e41a2808708ae1114038813107220a2c1eb40e78072141c132808702061b9c2868355095e031c58d80bf0bf207ba063c0a1009a045a061c0390a0e021c06380e701c2030a073c0390a0e007438280a907d60fa409881a50d9e07a4373810e81c3099401c87050152040c07e86e7038a2c6c0f480a11b661a440f940c78072141c00e808701521b1c35a80c31636040c08781a503d1030e01c850d0a0e021c0bb835503d202fe0bb82650152009c0a781390f0e1e2c0f988e907222f9a043cdbf007202fc373870507d60fa4367874f007202fc3738b1b0186021c013845707d611341f380c7067e0f645c182b705620f5c33d81e9061e4a5a063c0bf018600e43738087015215cc1f3903d083e40ea061cdbf007220ec05fc0390e0a009c05f817702060ee419f893702620adc25683d6817f021c01c80a907d60fa400e817702060ee419f83d703d20e7408786eb1ce9021e01c802707d60fa419c86ed003a021c0bb81031cea2e0c4a48a8c810f00e4167870507d600441f48023010e0ae40e481a30225021e01c8455088a141c2a340718c9a17e432540398072030c01383eb07ca0064226826502ee1bbc03889e70262021c158899506760f6c1ec8313076e14dc06580dd043e1722043c0c304ca01c44f381310072099401389e702ee115c22683e7263e021c1ec82ab21e221bc06340878dde0fac1f2802500220e3c29b8a2a80e300e406181770c82021c0388541004e1114008817a810f030c0bb80710a82008c01c86410dde072c2f285fd010e261439591c504ca02a4013844507ce0adc8048b7f017a02fc9158a16817f004400c809321d6449205ec99f132e1e144bc408782ee150429d80a504ca02a401383eb07ca0fa401183e7057234e413b869f16662dfc0ee8587238a37b404380e7125d021e38583e7131a267c3af8e4e80e300e406181770dde19040e580a504ca009c0b482b70412000418b80c304ca05a40bb83eb07d201c201cc0c3007202fc0434039807207340618457089a038430b8107132a19ea046c0270022099404082b701be464406e4081852e2d840468b5880e30ae41ec403980720734038853b0102009a038c0c3017e01c4043c16904c901c605f81cd00721bc41f583e900e21b3c39580c3004e11542228011089a008c0c984ef0a86021c19e857502c6185c05e82b716f602bc1024193817e07341f583e900e2030c01384550022006422683e70126146415c88f506220edc2bd84e8817f00e429d81cc80e300e40e680c3004e115c22680a50c2e041c043867b0a760284147830b061a030c22a83e9089a0f9c03880bf004d020638480810d9903ee07d8b29041a275207dc0fb138215644de40fb8aba158c57d40718af637e201cc0c302ee09940c980fb014a030c0a780710152009c1f583e70f0a23a415b826301c21a8c2f183d90c26089401c8536839b030c0bb4193818605dc05480fb0186053c0388027088a00440c988e9056e0f641c880af0d3609da0c9c78504c9041e30b81eb0c1903ee03880a90186053c0c981f28187041c07d80c30c2e009c08181cd07720ac41ed41cd82060cec30b41bf837e108420f8ec2837f))))) (q (q (q (ReplayFast.packedGroup 6 0x3f402b846f0846025c2a98ccf10ca2174430870103fa080c45288470f7e47c403a8121046e358477c8d4923de043c2c586e1093602a42aa85a31116044c7824119846e3bca003c05f16020444003868d022f1a5414c4111806200b47928fba800f108c23780970aa6217c318805707c6333c0fc81fd0222045c0238d391e4a3cfc0ae80470b72074c0d5800701c608d47dc41178aa61734211846f012e217442391f100ae21843df80750242333c10181fd10ca22943808dbd203602a46a491ef09a61b842aa85a3204e222c089c2fb04ce2cfa088c631021e406c62a904e821f352475591ee804b00bc2378423004a07fc3de87bb0f7e333c41f88610d261a34248904d00020fcc1f88d831ee104360008f65258200c46e48dc50213108c0738096820f1a4c95d41058846406c8118001031e3d8a081d01b204a00045198f6281fb00ac0188ef881f7165c1f99050818f074c64980c38312183a054c46f084646fc6a491ef0aa6217443086e10b16078442387bf0b46395c8fb81d911160484086405f8186411c02f80a91df6407461e85b704ae415a061c05f1df6031c061869f015240746f1804d084a095c0789057016f466c05ac5d700221894245809b08ce1ab4740405f80be415c05480fa80bf004404c80c701861a7c328828f015240740178de31bc23774026863108d6189432480e10f92165c7b5904700be11d402984251a920fcc0c8883d108207ec10090e910c202d405b922f00fa22a434b8583109a4152063c0a9203a031c11e8efa818f02a40638425208e2c0482b80fb847e4072063c0c320b202447b58053018e244482b40c79602411c82c80c301223dac05484372039030e054901d046640b2054c0c3254a411c21280a91df6091482b821923b6254c2dc86a101e22d0c048905904fe468c15d83b916cd030e05480bf9df608dc81640a9a54a411c0188425017e030c1479057037237846ee80a920b249fc04880e71ed502a695290470062109405f80c30432415c6f1804d01c23dac23a80a9018d039e029847510ba218487487bf016e02d490090af04da09ac08f8a3a818f4a948238425018e124a070c0cf00c5031e9529047084a00c46f08ddd10be20fc1f98597138a4a1403f8f6a8187415c11c902c817f011c23585b9201a31549279059017e08643508953162e34fc26786270bc6183c79281c8817f18c41f081b91bc2377481692390d1a217c4328d4923de229437082610c46197c42a8850817b091482b40a98d1e416a048c651012202a43a44091826a033c04840a9826a024c09a824520ae16e41208e192075024e11e901c812348d480e823b1a8a40ea046c0430ece3a4a045c2cb059a1e92040c35b06ae2d6a038c6f513a501b684d80011f1100e600881790a5a03948c087e712e6228c23480451b32152c56c856f0c763eac0d3402788ce42cc3ab8ca8804b108c67e402384aa111a00cc70b0a21004608280110032040a00fc03100d9007642e91be8033007400c8011003e2d742818070803f0064261870d0022115400f84450a9626fc535802307d60fa41328b691cea06a2011c70d0046007e00c84ff09fa00e200cc3c9002200641dc80250102007c1ed83d904ca0074199833b16760d6c51240238022042200fc0810022009c15882ab0046007400f8b5c8103004400c801d126e4304040850f00e102060138023056228240fb82ab147a2bcc22a844512be0cb43ed87fd22560b84535838d0a99009600c8011004e0adc00e80250bf2181408c4025803a004422b844500722d7430485fb0c9a1a8c336801e8047009c22b8445056e192a00fca0915e628f40fb86d708a500660bb801180e2022c00c8011003e0992008c08d004e0e440118be70021008e0468391160e009a008c08d0722076c050808d07220064045807108aa11140128011089a008c13280810e0a1b9c19f84f70a0617fc8e4857508da074c07d90210372031c55b813a811b023400c808b00e211542228265239e0202046c0710c0a023400c808b004e1114008826502d20adc0bd408d812201c400c808b04ca05a421d808c812336fc41d401f83de18140b440198032008c2a080710a16004427e81131426022c01282650a12279c00f85fb0c12074a00fc6f3059e0fac1f482f505e60c1c15c40198a8201c4285808b0032007c048872b09fa25fc4b8897912561b940548151225622f42848997017a45ea048c0710046004408884fd02b2007c39580190116142413280c3012202fc3a78fb881232ac45248a7312821b5c19283670ffe054200fc0710022008c00f850b022213f40488159009a369a048c023002204444bf897105b624aa00fc0910032022c038801f04ca02f44f3850b09fa0dac30485fb02b20e5404940c395ee2bbc3c28a988127009400881d50cae04ec7e5409185a202441f583e906b20d5c18982b88123111400880af08aa471c01181630e56007c013815f031600642c0808b00e209944f380910126036c0a6918081271acc384808b004e115c22683e7055e0ad433f8dfd039604ec70d8e0f1c2a383409a8d94812311548e383eb07d20ae422a888c803f1c14373897a80331154011801925c6058a00cc13100e202443ab8027088a00440578019089a0f64155801f019610ec06b401f88ae11141f5801f089a47241838e728123) (ReplayFast.packedGroup 6 0xb4012823d0e9101de0dc842680eb00bc02b84230c8e01d44b587bb00ee07e415e82c304ba059490a87d1109630d432981c117a901d60178ccf03822f42016d13d004a001c02f802d209a020c03a40f38b0641b2041c69f07c6015c01780831ee23c947e1906d084611bc1f18057011612442c0802f0b064194243847d0a4e30ec1f987bb12c9022e017885f10ba218441f87bf07e60fc403b81bd187d020e067848b1576228c6a289ad03163f0c820815d1c6e06b40b580e3164d01d683581351ee2108c045807480ab05ac0a9402d8022001c350846901320094017805f08de108c02680f309722cdc312884d0dde1d2c2cb85ab0d6e020c24880970152108c1f98191107a07e40168c530ce6015204bd3431edd020e59b85970c4a12e435080990846013442f8097107e0fcc04140f3800e0094017805f08de108c07980fd0116124c248810312d631c441e80fb1c324a3a081c0110b023c94350846900ae11bc211804d1bf6413c7e281030b2e116c65683f30322059c0be883d1e0e07e40ae90e90fd2211c833843d154647c4175818b04ba1344403857902ca0aea081cdfb009a29dc324811b2431022e017805708de108c1f1885f10ba218441f90e9108e022c3df8aa3231230d48f8807703c60ebc091870104020bf4414887b113a040c32c8825093e157c26c4103a09e227c1f940fd88463dcc7b480fd18e23dd207ec057005e108c42f8861107e1efc4b283f281e7001c0128091019e0454070c23b2085025e0088057084621744308c53005a1efc22784870cde1c9403b81f900a9020e6ed80e11ed1015654b82ba804b0094952805480eb31c4836405580aa009403a80551de6017c6e08dbd000e0a3c04b8f630056009402b846f0846013407990230d0a020c93f40f39b862c4a04bc055004a001c0488075a04a1f242134055a27a0092016c05721d2211c90a92d1186900960128055209a00b41228ef880ab00b4012901b1bb6001c02f805501e61a248284055843216e45f691db246e1a8402685530b96183c30884f70a06119c2364025805a03f4003828f00be108c03a8025026a03c47668f011aca35843428108804b00b402a8075000e03f402f8025048a35946b0810308de108c1f180970aa635248f78ccf10be2174430858b0b36227c57888470f7e225c44d849d23e20764458887b0242147a012c219051e108c0128f0120d603c40b8906d091609fc3408f011bea11bc02682bb02623f0c979923b0b06419408983d1079e0442098cf010846044c98a8185108a1f044d0411393ae3c02088d11f0a49040e3478f0480eb015401680fd000e0a3c02f84230c62009403a80f38b72001c2338b3714b23c0c05bc241208501d609a868901e23c1202ac02d000e017c211804d1b863bcc12280f12046024435080b7204900b623480f3000e0a3c02f8103146e3c940678055209a37646ea8fbb1ed200b4086810880ab001c08180471e7e0574234900902ce28dc0678f251a7203cc04c828f00be01d402a868f0486411202ac04d1bea3f0c7b880e307fe419402a819b20d50156008880b230e18b447e912f00aa1d6203ac031008e11bc21183e3012e154c6a491ef00ea009442f87010b36166416680e30a45040e079800700be408c80d8103006237046de828f08de108c04b85531a9247bc667886510ba21840f0859b0b3221fc42387bf06f647c40ec902709360cb409082070ff627dc89488af113e22243ae873b0f410436347905082071a3c81340f3800e017c07986810206030e69c80471e4a103410c895318aa16e40e981c90185040e08884232036495c0088dc308d60264026884d01c22cdc8108f630b2e3c1c1f940f388d6001c318828f00be01340888f25004a376c80d8fbb146e011c80680cf1e7e059c7b4815d01c60ffc82586a1162e08642dc8a770c52189c5f68876804b11bc2118d4923de46fc2a98ccf0b161b8443081e10f7e1f8c19681d8800f001c012903301e63bd412b802501e63bd4003805f202e040c952902a8207405c01590331b923714211800102263d948e6815481e7001c01280f3047e40ca079c007004a017c079913d205503ce0869032804b009434980072575009602f928300be08dc003802501e64a9477940f380be001c89e8025820600940794103884603f411b8f011df246cc0008ccf10ba3b348748a33031d03ce079904d203634e4127903881e703cc3288001237e21748748103146634e42e240f381e6041611c904c81e711a403780310292333c51b8104800f03cc02f8007026208f477a413182622c048154131a06e00440988099206a213481881390d021894017846708de108c2c1923b10be20fc9374139805e015c237842307c6025c2a98ccf1a9247bc42e8861113e167c0de88470f7e225c8f8895d187e12ca098c595005e11bc2118ccf03823522079c233000d02a6825858320a1001e02f8007202e02a452e902a8153405c0798ef5022602a480b81198b722d1a089c02b00ae11bc2118097199e23046a4885f10c24bcc0fc81670b2e20fc3df8d371f6d03ce6e59017008e03cc7928f3f205604447db815d01c601d4087cc550153165481a407580ae11bc21183e3012e333c6a4885f03f2165c8ad400780be001c03a823714ba3bca03ac6310232119c2dc8075165e1a54346906e80eb)) (q (ReplayFast.packedGroup 6 0x427c01e9221207a091c8444165804a041611e8f3680bb00f4910805c810708cc78c405780ae3c34120907c80af08f4791403b847a41cc126907c804b041462a8105035a0a3c05080250d3a056431281c11efe36d40ac903d035a04148a5828f0142009473b80570f923e5c01d846b23ea026434e8b370dde18942d580831f420f8c7928fa31eae3d842908164838306b434e86251b6a056481e810508d606b48fa80990d3a2cdc377828f014218942d5808322963c947d1815d1d1a417402a8fbe837f2a9c6b49124820b06fc08281ac837f06b4312869d1b6a056481e81bf04763c3a0dfc15901e906f638b85168377119c17a86f90ea215320d6c159205e0564312869b1b6a35ea03dd03d00f640ba0d5c2351da506a615c839e834b046c58b41a388ce4a9a0cdccc7030a0b9497f41938eae0614172839d073e0ecc1ac41558c5205520c7c623218d06260b6903e82f7122410a8221022105e693b8e6c82ef1db433d41758b8e202c2df84bd080905a60c38dce82cb05ac07181ad06921ea43f6888682c71fbc4434159880e001a0aac5310119054e11a8eac803b1a3400e414d89120532084c48b0c4a1a6c901810882a349dc78b414f915e23343a3414d8b0e149c4b78467011a046e23381390235050691080228277472c2a241398ea237ba02ec23300b904c61238f928237046c7eb41238eae48840c38029037502fe7bd804320e102f613f802c812700348d64083890e03542439203220e023202ec23b2051007634a90ba800f017400e8efb017a0174041801d1df6001c7458ad50125020e00e80bf00bb01744f5805d254a020c00390d68023004433e41218022213208bc01113f5041e008885681fb004476240fb8022316206ac0110e4d03460088d98811b004422f4083800e007473089eb00bb020c1228083003a001c730892f1df23564068915f011a3c14347869f042e010431888491d9a01646b3804d2362097415d83cf07a201744e78d5681a300742e78082805f00bc779408d9df23c0c318884901aa3b32041c00701a203ec04181172099020e00380831d1203ec068823d15aa406a041c0d101f6020c09b808c81f7020c1ba801d0106034407e841f01f503f63ab8107035e217c8df82290d0216042a740d1810600740038e61125e3be478080d108ce1d5c8fa8f0308de2b5470c8ef30b2e00ec6a486891e09034600e80071cc203f477980d10c4a16e499840d19dea3c0c77c846f123221944528f030d1a359c026821f05b216e4173933117da034413086230c52189c782887705f63bfa061c69b1b69020e00e80070106030c744904d15aa041e77c80fb846e40aa061c083000e030c07d8107022f3a4442484c8820f0234082c6251655023620f8007011a03c207dc2370459030e041801d000e39847808ad5003a3bdc05ac2351de9020e00e80b5020a020c00e800701f6030c20f8141020d030e74190191f6a010c0b780c2820b00740828113847a043e11b90168213004434d84671cd6116c42941059de603f61198ef48107007404180b59df202d480d40838106001c07e8105083e0504003810784a63a1a082ce832032010c7b1847902da03fc0ae40fd803a03ee779823b1ded030e23c8f6281070074041823b1dee08dc814408381f6405a00ec01d000e35142348a37081e12aa03bc23b1d05018e7dd904b01c624145af401d80c6001c00e80d31ce23a2c03b8d39030e48847418b0300523a2406180fd01063a42061c41f1d2608fc748875722fa06ea03bc01d01a6001c0318e711d163a1c061807701fa040e1218e9081fb107c234869d166e3c9408185971aa639e2061c007003a034c74580631ce23a4c061889501aa38b474840c3803a034c0038e93000e00740698e8b00c639c4744841f01aa3a44350823b01863a0a041c41f252203f40414103883e11f4041cf071d1d007603180dd007a4884041806301ba00744f5902a803b020c81480631eca40b400e8243206503568bc91b724fd0076814823b202e007462a9034803b45e4874810f0039020e03180dd007a488403180dd13d6020c11a903a8107020c06a8103020a020c06a8103020e0f4a081c10318aa40e4123901a8207194407d81b9022e0f4a06ac06301063da42c4841f01ba1a6c06a8f6707b23dd41e5843b19e1020e031846f046a020a07ec41f08de4a442ce803b08fa1a046a440fb846608d480c40d58d2a3dd2041cf67208640e451991b71231018e0038063011a033c94280091995018e0319117010618c40008063000e40ac7448469247e061c055c2352071020e03180071afe3a14748911d00e901de89e8e8880c7001c0668e8500c601d61198e8280c70334023922100bf08d4743402f84ae095477b402d8e124c0a012d2850012122c067869f00c602ac2249202800f001c11f8024800f00b40128077004a001c02f8423009a1a8403a86251b6a020c01780f124ee02d61299038805f00b4026800700ea020c3508ecd24ee00b4012802f00be108c77c80b50b2e0fcc23e8f071dfd02d6008802d1df21894233802500be015c21183e30c8a3c1405a8eff01aa213205ac583245e2c2c045818b031a3b844b9815c81071894350848b2336480c05a4075805a0094003805f010608f403780d71d9a3c0c350802f0846123403a85970b6e0fcc77c4083800e) (q (ReplayFast.packedGroup 6 0x47b43e2885f18e210947478ad504a64082066c4670eae36d4956813a818f00dc0ee81891c2102b60be852d08ce2dc4056801b01ba2a4c0cb80c101a100ee3ab8e4903ca1c1418383130e0e0f6c01d40b788ce1d5c0d1817f1b6a191c08e86f51fad023e664898e80f710bc606407180e2004c830875f016e40bc34580c700f6023a063cde91b7e079411b8efc816f01c400980b7207a033479280e1008e476c10c8953018e0ce42824125826a033c08280ad00ce05f409240e18476407a066c0b701ea3bf205bcde91b7e1d5c0f28c1b24e501c603886950b06001c06680b7019a1d7c00380e100e21a541478583009a004c09381af01ee05841e58f6704d222cc7438431175604ae432885d114a21640954161851e0f6467f87772466488c9638cdf197209a49254127851e004c7b48ddb04d207941ec8b6f19fe48cc65c40cd81c201c434a828f009a004c8278dfb024e07941ec90430796001c5de80cd1d2610942178cf0824f004c6fd8695051e01340f283d920860f2c7b9828f0512097c65c40e180e2004c07040f988ce00dc8f681670c8e4ab490740e18d2a160c00380e1046e02dc78140e18d2a0a3c06d82371e063b343af826917b648cc5cf40b7838a2eaa038c0b701c201c477a81db002640d47b280f72052119c0b081cc80e3119c03880f9019e04546fb80ad001205f40038125890a237c062853f025e2a2c16185f7181903e605b80e100e2004c0ec8f0280e301c40708467002604940b081270b061d7c792914b009a001c0c880f9039a39c4212842f1a2507362c18471092a1d7c432885d10fe21640e691f9190a05f40ae40f988e23d9c7438fb900621094585801f23de04f407c817d190906466da922103ca114400480fa824f3c948a584670b063dcc7e281e31d25049607080b70b06004c781875f024a3bdc23381610ebe160c6958b571ace3b340038471009a1254432885d10fe21640e691f9190a05742a0827b0c8e201c08b412588ce004c3ab8db5100e058430c847102b212545ed886501ae2294330865d0b9609bc0928ed680e301c481540f7822a061c5b880dc80e3004c2c180b7209e1d7c0708467009a03dc0ea8135024e033c03881611bee02b4004817d0a82192c4038d350c323abc4408ced0a420db4803412788e2160c0f08f2a81ef004c05b904f01c2119c77c816101ed01c66da92210f56061c1d884510c52189c004807109fa056447e84151c7503de792914b0ebe119c2c1804d000e3da46ed8e891f7606440ae817d04f6006c8048c8514ee2a4c8e2863b077a45340d38cdd024e03dc5f940e1816e004c344904f01c240d20f2c09908ce36d43ab818708a2047408b864681c31a242c1801308ce3c0c8a592511e4a3f140f18f73019e056c08a80e12049078e21283e100a62c2c917813d011605f4804902483b7004c0f141d58b06413c77c875f035f11ac0b08d2a816f07540d780b703b5078e0ec9034816f160c00981d9016d078624a81c5890a019c3af84710b06071205bc47103ba02da0edc1af03aa004c82781d98ebe11c42c1800700ce121424a81c590ba06b42b4885904ba172c557856b083506be0ea80130d12071481a868908e2160c009804324a2109491d885f03b606ba0eac1d903aa0784238858303ba001c01b875f08ce11c42c1804d00261254708886510ba21fc42c816116ae07347b381e323f209ec0ae41e39ba629dc08b84990e96201a0eec037092a384442f8167107e07720f0c1d903aa0784120903883c336d430c84710b063da4137921d05f50756009904f03aa40d20eec7ab23f60ec20edc757016d07660098689206a071434481d580260fec0268dfb000e3a4c56a902503aa094c82141d78c22185c2ec871701fa1b3c3a5815683ab1d5c6da87ab100e18a424c84e111a507163448013209d023e1478261038a48cc67f8b23051e09840478cc2835b121403386890b0611ec3af886510ba15a445288590b960bec20d843f035907361c083770f45072e11b8f32839308d481f41c59986351c65c41c385122e7a0e0c23504663de20c8cf55110a47e20bbcfd71d3d031e2dc80c682cb1384209406b80d60f7404e808c82af110c4a7414b89160a0c0bb4119885e0462038c70b00e104e62128190826f119c09c412b88f61292052c0a50c7d0486217814a8233278c251410b885e04aa00bc42d002d004e08c8012821324fc1dd8676820f036c5344105800e414a07dc70b240d030e06183651751030e5d38371175902261e283c10cf500ee464810b19f602243c68d02804b041c282864680271894061803b207a0094009823b211102ee0418359010f020c18083b3229a0e7a041c39d07360ccc8a6403b800e004e0098099024200ea035c73506a500ee2358a710906189434d85dd1599004e009803b1e1e01ac11b907480d700ec0098e15004a4224043869d159209f4034403b8026009408292890d36120c31285dd10d22b2401d823d002635f434d84830c4a1774434920300d100ee142806b22d9004e0b280250c4a013404180131e1a3a7434d8109007649dc841403b87f636d401d400382ae000c05d4083804a08f40098083004a04dc79140138bba120c391869b0c4a21a407d801322d906b6268856480d345b40348add21a21c6446c40c584b603120b2d135004a001c84481652296) (ReplayFast.packedGroup 6 0x3aa2022c017001605647548ea72502005c0058e65047a3a5a005c00b002e40aa005d13d0016005c0228071009e24b42458461013602840ac8e2b02e901c60228013002e002c496807102b2065a038c92d0275011600b8071014e056478c82450089029e94080718016005c388802f02b249dc850402f885a01c2005d13d002e002c017801302b249f4850402fa4fa4a940ac92db1e31002e00b815900163e1c76892811eee095c93b8f8a80174a940058017005e029c01792771169029e00b81511e3d00be122815901423c640178f1c8017005c952800a808b2974850400b82b20284022800b082208f4839400b8a4e3c646b68f1f0902002a022c159048a104478c4017802e3a2489e8017008a02a40538a5d02b239a411e8e9c815305641228e68814f056475e404585ee0112042c23f25f901160508017008a05e42169281266a16dc93a84630d4213342658009001e055c09c8176808b005c12292812225005e0038017010a0114009904c808b028400b8085008902560c380a6808b1a7c0858094802f005c02280cf021a44f42348d4502b6056405490a8821b011400b807b819e351424289ad00f501160228006815308ec8414045802e028417b80a908d20114057904d20a2018e3508036808b011408c8f6900a641340ae8fbb00c605ac81c80c98d42020a054c2f71ed2413c054846902fa402404a40af82fa14b413d84690902138c2c3853321ba25bc2c880c8815311d408c87b9158243a442e80a918f1011602281832442404c8048b72812b08fc80d4017802e0254057810d251206ca086c017012a02bc496815900264a948ef40af812a005c05081550366004c82680d70d3e02bc945810d024d06ce009815915f905560aa8016812b005c0aa81c3002e055476a80a102b23cac24180131e6202bc2ee928b085e3bac2098f2f1e6a1484268818d0d1e02520aac085000d015e233848500ad051e2f48c0c80af026c2938155011a161c27181f4802f005c05080571df2051c974411b8b0e25bc08d414794b2051a0d2c58719e9015e77c8057047a376c23386a120a2406c0d2808681f710bc00340579ba209648264017802e001a01dc1591e71005e02b80a101f611845f18485013610b400b803b0fd630348ee85d9036600ac31780d50f5a13040b385450b0241b483584730d1238420d9c09b17c600ec78040fba50218c4213405781f6015c0ea81590365075612280e500af075402b92a502b249dc6e6405782b23ce452e91f300ad0756122815900a63cec342826f047e46c42c28f0c81f7104407d400b88c2118c93a800b098e023207dc0fb000d06ce93b8f9e81f7028407d824501423b342158a27005e08fc788402f8856130489f84a700120034455846102c200bc0f381d521d221740e6849518f2451a017c42b144e00ba07dc16103661a040ee846103b2130489f842b1156076c00680090052129c0f180530b5a16ec0f38139057203ec0b390cb027a419209cc70b027107666da87ab08a217040ec913f0856129c1fe8fd683bb06cc93b81dd03b5078e7d386891f51077689f804f1be5076e8908f4683b3076426341b382c206cc8f98461098229b489f842b1156003400484a703c6079c0ed8581003207720f3c52d02fe4a640af91c5077a069c18c812f0572163420c41e3a27e013c76d8f471e863c4c029826f0c464c1492d41b3a4ee410423081b3033e37ca0d9c23b25023c4a0bbc74b02ed055e2db9275085a1b040ab83fd098d03ee2a681b301f6286a0eeca61002e1d3c2a241db8056384424a864310ba43a47d88fe71eaa3d620ecc3f907f9075609e89ee839b3bfc2c18f0483231a3c092412988ea0642035c3530e6601aa042c0a1090610ac1fe869f0bba0214434806882433dc4084c0131ee502be94580ae80f701ec242806709ce138c06240af890602bc21783fc815f1a7c2ee848322da01a400a827d021221a433b84590251029e241916d085e00241fe80af014e1124090410b8432042a0e1c15925123caa0ddcd3f23b61a842dc8219102d06be2379204832f41cc12b90a0832311cc7c640038a420634001416188e205820b6c58302d9062623a84711db105be19a81c282db04ac24a416188ea3e92092c125206d04ee0ac8f1882731c2420c412783421ee45be40eb806203aa092c23920d904761258f7c81cb056476b40b99aa22eaa002c0050d0e158405c40898cf202248aa40d1885e177406888d881c310cc6b740d18c1a07e42cb8138819b35ac4c040c7807a0b52038c0df03cd00ee00b9275090a30c201cd277006f01c482e8087006e01c4009906720621a2401d903f07b20f2c063852d02fa403481080391f8206ec61c40c7a07e3fdc1308cdf230a32e2043c03700e23bfc11b9030806f01c401b905c81073c943ab8db50f5634e40c38083010e4bea01bc0371e4a452c233828f014201c40099067209637b40038e8f1f8211cc34483e103ca00c421281251ede014c66880b70926483404581f90b2e12a48108bed10a63adc53b403780e200dc82e40b78062033201bc0c700e2004c77f9067209637b401b84730d1202dc81f80d102ce05bc7e080e52682165c6a4842521b63a3a05bc28f014202da063c28f014201c400980c6819b10946a440c79dfe419c8258ded02ba11cc34480c70b02033481f816d01a3)))) (q (q (ReplayFast.packedGroup 6 0x22cc05b91ef10be21942cb84a90dc22294031807706b61d5c26b828901b235746af82610c46063c32f88511746162c24e8721029d01de0318011051e01dc6eb8063002222cc0e0407780c600444598027035501ae0ff824700d63e4c14a80ea80d70b040984063802211cc212923910ca229434680cc804f08dc008401b8062109423a801b242203ac42e82912655006e14a829f0b4a2aca00ac003003e004400580151cc2018c1f6802707da296400d40158006007c008800b251645a47308173034a0f1424080f1083a1a64354817f01d200548b2919680d308fc74e403b82b200ce73482451d79006e019803a800701a4234801f000605f4804801100160fb40358e9900363952035c46902fa402403b401b88d205f4804852d0036057c8c091c5077a0d4c03586b50d86356c13c880680db10bc20c85d911fa06f436740038022000c74380130205000e0058011003e01a40018079000d000e743815d00da39c474980031d1d01e608c806880db11a40ad81b702b201e403680cf114611a40ad81b7090a019c46f80c506a20c14176853f018501e6234815b036e05648b4806d84763a72034c01120fe3982031c2451d21012674881b11d2500ee11e8ea480070d2429084710c4609bc42187d50fe2000a013c6a1010e39ba00fce850023009c005842507da004401d80492066064405b84930b3a2174874806300a6219c075801f158246c40ef832d040e1fec6e4807c80c700047b2403b8016009c0088001206e40cc347803b2516000409481cf016e00046e28dc91eca01fc819403b82b23e1c0d78e291c4e01a2008c027001600c421283ed0026018c01d806d206e00dc34091ef016e12a42cb84d7015a0044013800b00c6037421280fb03422ddc7b2813d20610046003800b084a00c4013801300c600ec1f69037006e1a048f784a900da02dc2cb84d707b240a404c8467090a01e403d900d186e0044046852d25521d4417a808080f7119c031801300da0264242802700160fb481b803701da2f8c212803b0d0202dc2cb849310ba0f84050817d130213842ec80fd0ea2193430c9031038a47ac80240799e4a01b6013801300c600ec0058031084a0fb40368ef5206e021c34091ef016e12a42cb80791cfe08b203cc4250d02124c43087bf10ba43a442f87c5016e165c01891ef095201e48f68167186e4cc4814823d212a36844678f5080db001c01380630016037c8eb825d0026109481b903501e640c2031c0710026009c81a80270016018c01884251dea37146e48f65047a039c81b4063809e001a024c47508e201b201dc47308e24292013c03b004e01ec00340278076002c0508027009100ce3508086804f001c03180a7090a2f8c233801301360fb41f086a1010e41bc8348623004e3f1c019815d0a5a09ec4c0842f011a045c2ec840d0c523f5c70c81d711fa1d440474027802641bc2428be30c4641a4350809b07c213144c0842f004e1764606815d09c247ac07e87c3107a1d4407c40a780c602a2045c6a1014d018e009805781360532027c01300ad012601d800b014201240038063084e12140338be3084a0f8407190651e023f0c9448981085e41ac2e585e10bb2303427384e10c4600cc0ae819506021c64045817f05c6013a045c47107c2410460490952542200c470808b091d00ce23885210f9600ca079c1ad18e1038e10c8f01098a066c4eb408b8952165c2c08681140d018e12284251dfe4a24781927f0d0a07147824055a3be3ce2027c3d10351012601d800700ce011201dc00b0216012401d83ed0d4200dc7ba403b801600ec08580491ee2013c69c85c2809f3dc42128f632216210443093448093042c01d800b00923c9423483ed009e011c8048f3f02ce057402a80e307fe018c834405582ba004c02983e11f823ecc7e2404f9e4a10940278055021a048c35d88410b0221849174055802611d421280550246020c4208a6480ab0574045902100aa4062045c05302ba038c1f0808b21be08bc200408b886e419a027c0131f6a10dc7e24049801600ec085846901423c94003811b0116011c8048f3f02ce057407183ff20ca013c02490668117002c01d810b1e4a046c029842507c2047c8119065011603cc917411f8142013c11f80070092409208dc00701423f0c02780491f890436234852d02fa3cfc006815f2302062c2a585811615042e01d80718232001a01dc00b084a03c4766803b001601c478080a98d420fb4053c0871e0901c6050804f1e060124003406980fe02da01dc00b084a03c403480a100763b6c0ac8ed70026034201dc15900d2002c0508071014e004c024803a80e30564034800b0062109405080710151039e0738c7080e3194403880d188ce1204293842f023614cc34c40719b0a01c2054cd791aea10dc0738c711e7901a6122815901523b5c034928b1db902a600380a10016091403481590092029e6c38f3b00e306942c381731696138c21783c503162b744e387191f3901a6005824500621094239868502b208fc93f80b710c2165c3df804f1dae3b3c9588b4a809f186c3428473084a49fc43288a525e22174874823f00a603ac00f886723622b0408f832d04e609c44d440498bba120c34f842f01a20ff40b287170c4201a2022cb4b000d005e35080871dbd002e00b800b1d4e01140248159227e) (q (ReplayFast.packedGroup 6 0x2c11b8f86802f00040038061001601147b740058002005c002803d087611cc910801f004e098411a80232089009e00f8001002e45fc002803d2442072200fc001000a002c001914b003d005e0008003000a11ac6b1800b0002000c002914b02b23e1c01e9221046a3e3a002c0050d1a000421d8007002e1fac2e584730006013400980d1039a02e200bc001000a0a3c003800b01b603841198ece800b0004013800500863bd2002c0030016001400b8ed0804f000c0268013000245fc02b800b01c9007600080030026001c0638f028037000c009903480170004005821f000616e400d80b10876041c00580030b72000410f843b0872004c058801b0512010402685db1e7e0f640e381d1138a06fc6ab86b5026e0d5c3b781a1078d006e000800b0006085c2dc86a1168643340da80030b72271400081c70082004c21d87d6802b1d5c35080f88017002c11e800b021e001c005809f0006001400086a122fe021c813400b8016005400d801d004e0174000402780060004003843108ea004c80b902504d2008c813401d800200f491081c92061006e0058007000210c400a84750006004c7818eff1dea09a40118f04802b002c0008003229600140454003802a000c1fb4015800200544248003003a006c078841d1ee2001c23a806122fe45b4832906b04de41b4011c0010d1205b200dc01d0002006c0018f00803b000c8194015800a4134001c2450472000c00e92cb0029007e0008007018e3d92001c239003a000c00f8001002a00f400e8140803f001400080bf10923dda001c001002a176c0008007226a00740019043049e40d2001c01d003e11d40138023202e000c5d54027803a007c2c18124803f002c00e823f047241da00ec001002a006e069803d025a001a00ac00b0002005442481891dfe001c766913508663c0c34281cd1e0a1254137812a802b001477c40118a4e161c4b78416801700048bf8006800b27ac000400390ca217445290e900090006000800b047200040ac8003002242c489e8015002200040ac8003254a42c200ac01102b2000c02a40118022000c89e80010016056411990831a7208d48544011a4ee000c0ac80011e5608dc00540038002000c0088eb505ee006a008c0110006006c00a82f7004d006e001801b2502000c000801d00150046017800300023ad400f8465033e00bc00180111d4100be00f8d4b003e000c000800b004e34e40a940278002002c1198e9a803f000c000800b003e08dc736401f8036004c000800b051e00ba00ec2370466398a00dc001001608dc733400380060bdc00d80030002002c940828f0435006e93b8002802b0004005828f1bad000e00180150002002c69c80aa802b0004005828f00b60004005828f002a004c19a81cb0d1a188c00d82371daa3cbc02988a70ebe3cd200dc0010016005400981cb051e0364346816f0c460cd41448003080e120411b8ed500a6485435388a70fa6204c6b988f1037216e45ce8f3508ba222c4fb84670a4e323405282a30efe2e8a00ac00100160054147805a802b004c000800b03960054000800b22d211cc4c085cb0cbe229443282371e5e16c479a40158026000400e800a80230004119800a8007000400582332035000600082390005000600080271d21000e00180010062056400a80111a7201a200ac01f0036028400a80028063006c0508003003e000401381591d7a005604a80148037000c0008033004e3b2c0ac8ebf002a34e411f8ea280230054000802700750006008801b004e00441478149008e1a4c0248007000210942178bc30d4645b42ee8af900a2025c0188425092e36445df88610b2e13cc3df8eb30c250126008828f004e0004019800725163dca023c011051e009c00081210067019c11c800300660284027815900c6019c69c9221030e3c940068009008e2a4c8e2834d069e012431d81a71d8e0c64097853500da01a2024c067000600cc69c804702b2028402780af00d1011e035804f0ca2009c1f0815d1d1e1484023804880d701c40194067804e013c7484063800600cc00f805f819e3512027c033004e0044147814908d2491c0198011051e009c0a48469146e00cc008828f004e0004027824b0c36109491c885d02b222cc1f0811d1ebe04648f38f80809f0a3c00088b31ee100ce0278e61046e05640278027002a00ca027c651004e109400888b3051e1a340ac80df000208dc6078ed6804f001c027805f022a4884004802700c6068c35d84eb01ba1d5c70c86a1100e3932031c04f00be018c027805f022a009c14780dc80c7032400f4027809e017c08a80cf003e34e4013807480bf000c013805e809f009c73082370029011e2c18e94804f001c008828f008e009c02780dd0229013e013804700c6004414784250026013c0b080dd223a01e4249885d21d201ac4688f82809f0464013404780c610940268013008e013c0138123108221840338681092611c48334067830e1d5c32380670761009e031802700263c0a023c063084a004c03b807b00fa011c8068f3f02ce060c02790431f8a419c0ae8471069214840b1849280fb018c0088013046a08cc840407b80c6004403cc0130d2a41ba033c067090a2f8c04d81170942051a03bc02700c6004c79382350021018e0138011051e00c421280130c620f84239868d2472) (ReplayFast.packedGroup 5 0x648c18032803336cc08080f1008a10742c384c50032149c4a586990332138c57292f9028a4b52003c08700aa001c00e92d700b5007600e80072642007400389eb08fe02c4005803500620414078841d003a03fc0a18059044634cc0498185007e0172003c001003a091411e803d15aa001a00ec1130002018411b822d046201b200ac071003a002c01c8017003e3d543e7883f0f8a063400e8041051e028423f87b104a6059c02b80150982118499687570a9a01340594015a65a0054018401f803a011c499401d8072011c00b80530082000400e801f048a00f43118a5d00f600ba00ec047098a019c122804b0039019e2628039002e00ac0298f550fa21efc1208057104e04cc03981f90335012e02d8467030a064c3ab8668808f02c401384c500ce012c3ee81a32659009e00080268083021c02a4001846e021c02a800300b60004082804700620f84047801722fe00e4311844102ba08f4122800b0376010a000c08b011e005c21d840700020104111808703a6071c0da85e30c2209143508042800316e4000409195d2000a047c071013e02c403780d701de09140218f4f011708f40054047a4ee011c95282570015011e21a823d144e011a044c09100a900fe88c803e80cf2aac09f844a807f050c01f8587098a4c64967405d813e019c02e90ca810f004c03bc0770085020611d804680ef091403b401b8466006a03bc05108d202040c380768103402411f800a80ff34e403b407d8d721b2203dc3e121bd01e604e852d011901de121805680e308dc001406d80060944021402584321a842dc895323b634fc4e28bed004a284c490402d805a0222035ce4903c901a6244811080cf04f401c40638476015a000c0010fc10186000887c80bb000450b405b800203d202bc00120790156000906080a3000477e404f80023962026c0011bd101260008ec2808f00048474045800242f2021c00120bd00f60008fe480770004851403980024172019c001216900c60009048805f00047ed402780023efa011c00120c5007e0008fae803b000480a401b8002422200bc0011d19002e000901e800f00047e6400580023db2001d02f0003000411b8005003a0014005810900050006002800b000618c4000801b00860482002c001002e010c0028237000e08f480b40078046000c00080170086001c2198005046e007c606815900160b4c04d8473009a16e410f84e103ae40dc34081e08047000400b8043000a08dc969801f8002005c02180070866001411b89e32061005e002823d0002001404f801701b6007c070800b046e3dda00bc0170aa2000c350803900163dd200fc00502b2))) (q (ReplayFast.packedGroup 4 0x15c0428080802f002c028401580020b1409a80bd009d004604d8000801b0354404400b800e0004005846b02b60062005c017000f2c0400586290d861ad436386c50d7a000423580990a561d2c07e805700be05a49108d39030e4cc4014854d0952000c2cb800100621214003800d0842006a006c03107ea21143e0801480170004235809900ae060491081151a72061c3ab800d0022113c2288d5b001602ea008c05724420024006800108d6017c3ab81871a7239240c0801100f234c48e2834d0c4e015c3ab801f073e1be400e82f2803f0f6c00ec30711f9004602b875700224aa400e839d07361be419982f2803b48b41ac83bd0195004602b87570175002e04680c102bd001e69c8074800b090405a4001800a001c000807f0022002a00bc23b0015004611f80078002001c02180b1002203dc031401180c602c414780a10d42488400681870eae11ac0358083100e0c6418986bf152600440d340078016010c003800180020142003d00d223a026404380b11e4a005c0378006802f34e402b80171a9a006611a8002802b002c0828003220600c2003c02501b900060038017003200ac01380010082001c00a84c521ca059c05187c321d2024200cc0010d42009c00380150b0e365c02d4001848a08dc0038015000202c401d803d0092) (q (ReplayFast.packedGroup 3 0xe11b800280030004002400380060006000800d007200248b48088801b00042a8800d0086004c35080890a7200dc011400d848a005a004c69f0002005414780a104fe0064004814b14aa177c034400980020a3c05080150032002413f8013001e01a40bd806502e223b42ef8021001a14bc03e934a801b0004008827f002a0a3c0508019001e01a42ef817b0c5618b422484890d9e1c5c30786f5001a44ba007c00108b206742c388b88013000400790c50296002415f400f800209fc244806902f6149418a806511da00b400782be80330004110827f05760f4402d8017800201440679235002e014400080cf1a8a) (ReplayFast.packedGroup 0 0x7700020d6c003800300a1000602b800b0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36793 : (runProg 6 (evenMask 217) (s36793,get4 s36793 0) p36793).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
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
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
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
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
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
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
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
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h22 h38 h46 h52 h80 h85 h104 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s36793 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3512,Z7310,(R u1 Z3 1)⟩,⟨Z1003,Z4300,Z1003,Z1003⟩,⟨Z1761,Z5069,Z1761,Z1761⟩,⟨(R u116 Z2688 116),(R (R (R Z6348 u16 16) u80 80) u128 128),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z176,Z3754,Z7520,Z176⟩,⟨Z1193,Z4494,Z1193,Z1193⟩,⟨(R u101 Z1995 101),Z5187,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2859,Z6774,Z2859,Z2859⟩⟩,⟨⟨Z483,(R Z4010 u8 8),Z483,Z483⟩,⟨(R u91 Z1379 91),Z4630,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2262 108),Z5750,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6943 u16 16) u80 80),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z714,Z4158,Z714,Z714⟩,⟨(R u22 Z1520 22),(R Z4782 u8 8),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2435,Z6084,Z2435,Z2435⟩,⟨Z3269,Z7090,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,(R (R Z7406 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u116 Z1033 116),Z4388,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1822,Z5106,Z1822,Z1822⟩,⟨(R u37 Z2714 37),Z6449,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u22 Z264 22),Z3822,Z7657,(R u22 Z264 22)⟩,⟨Z1219,Z4528,Z1219,Z1219⟩,⟨(R u121 Z2093 121),Z5359,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u116 Z2898 116),Z6803,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4042 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1396 27),Z4664,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2291 37),Z5829,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3117 57),Z6982,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z772 u80 80),Z4190,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1553,(R Z4823 u8 8),Z1553,Z1553⟩,⟨(R Z2562 u52 52),Z6187,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3285,(R Z7147 u104 104),Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R (R Z7441 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u22 (R u21 Z1103 21) 22),Z4420,(R u22 (R u21 Z1103 21) 22),(R u22 (R u21 Z1103 21) 22)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5128,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2790,Z6552,Z2790,Z2790⟩⟩,⟨⟨Z335,Z3861,(R (R Z7775 u104 104) u128 128),Z335⟩,⟨Z1252,Z4562,Z1252,Z1252⟩,⟨(R u110 (R u108 Z2154 108) 110),Z5581,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u121 Z2938 121),(R Z6855 u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4080,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1428 91),Z4696,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u110 Z2371 110),Z5973,(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨Z3180,(R (R Z7015 u104 104) u128 128),Z3180,Z3180⟩⟩,⟨⟨(R u22 Z896 22),Z4228,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R u91 Z1596 91),(R Z4862 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2584,(R (R Z6295 u16 16) u80 80),Z2584,Z2584⟩,⟨Z3359,(R (R Z7197 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3691,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u65 Z118 65)⟩,⟨(R u21 Z1152 21),Z4454,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u110 (R u101 Z1936 101) 110),Z5158,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨Z2830,(R (R Z6716 u16 16) u80 80),Z2830,Z2830⟩⟩,⟨⟨Z406,(R Z3974 u8 8),Z406,Z406⟩,⟨Z1331,Z4598,Z1331,Z1331⟩,⟨(R u108 Z2198 108),Z5665,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2954 57),(R (R Z6902 u16 16) u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z668,Z4118,Z668,Z668⟩,⟨Z1503,Z4728,Z1503,Z1503⟩,⟨Z2398,(R (R Z6041 u16 16) u80 80),Z2398,Z2398⟩,⟨Z3220,(R Z7060 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u27 Z945 27),Z4268,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4903 u8 8),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2630 116),(R (R Z6315 u16 16) u80 80),(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3434,Z7262,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,Z7348,(R u65 Z19 65)⟩,⟨(R Z1012 u52 52),Z4308,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1773,Z5075,Z1773,Z1773⟩,⟨(R u116 Z2692 116),Z6362,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z185,Z3763,(R Z7531 u104 104),Z185⟩,⟨(R Z1197 u85 85),Z4504,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1999 101),Z5192,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2867,(R (R Z6783 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z498,(R Z4018 u8 8),Z498,Z498⟩,⟨(R u91 Z1383 91),Z4640,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2266 108),Z5767,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6948,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z718 u80 80),Z4166,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1532,(R Z4787 u8 8),Z1532,Z1532⟩,⟨Z2488,(R Z6098 u128 128),Z2488,Z2488⟩,⟨Z3273,Z7113,Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z35,Z3579,(R (R Z7423 u16 16) u80 80),Z35⟩,⟨(R u22 (R u21 Z1043 21) 22),Z4396,(R u22 (R u21 Z1043 21) 22),(R u22 (R u21 Z1043 21) 22)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5112,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u101 Z2734 101),Z6459,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z295,Z3826,Z7688,Z295⟩,⟨Z1234,Z4536,Z1234,Z1234⟩,⟨Z2117,Z5366,Z2117,Z2117⟩,⟨(R u57 Z2917 57),Z6820,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4050,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1400 27),Z4672,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z5847,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R u121 Z3137 121),(R Z6991 u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z776,Z4202,Z776,Z776⟩,⟨(R u27 Z1564 27),(R Z4827 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2567 u52 52),(R (R Z6233 u16 16) u80 80),(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3321,(R Z7171 u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u65 Z68 65)⟩,⟨(R u22 Z1107 22),Z4428,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u101 Z1892 101),Z5134,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2802 u86 86),(R Z6572 u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z350,Z3866,(R (R Z7816 u104 104) u128 128),Z350⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4574,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2158 108),Z5591,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2942 121),Z6875,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z612 u80 80),Z4090,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u21 Z1455 21),Z4704,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u110 Z2378 110),Z5985,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R Z3184 u46 46),(R Z7035 u128 128),(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨Z918,Z4240,Z918,Z918⟩,⟨Z1606,(R Z4876 u8 8),Z1606,Z1606⟩,⟨Z2592,(R (R Z6303 u16 16) u80 80),Z2592,Z2592⟩,⟨Z3378,Z7203,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3707,(R (R (R Z7482 u16 16) u80 80) u128 128),(R u65 Z129 65)⟩,⟨Z1158,Z4462,Z1158,Z1158⟩,⟨(R u110 (R u101 Z1940 101) 110),Z5165,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨Z2838,Z6722,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z443 65),(R Z3982 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1352,Z4606,Z1352,Z1352⟩,⟨Z2222,Z5702,Z2222,Z2222⟩,⟨(R u121 Z2974 121),Z6920,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z676,Z4128,Z676,Z676⟩,⟨Z1507,(R Z4754 u8 8),Z1507,Z1507⟩,⟨Z2406,Z6046,Z2406,Z2406⟩,⟨Z3237,(R (R Z7072 u16 16) u80 80),Z3237,Z3237⟩⟩,⟨⟨(R u91 Z970 91),Z4276,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4915,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2676 116),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u116 Z2676 116),(R u116 Z2676 116)⟩,⟨Z3441,Z7285,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,Z7365,(R u65 Z23 65)⟩,⟨Z1018,Z4372,Z1018,Z1018⟩,⟨Z1799,Z5081,Z1799,Z1799⟩,⟨(R u116 Z2696 116),(R Z6369 u104 104),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z190,Z3782,(R (R Z7545 u104 104) u128 128),Z190⟩,⟨(R u22 Z1202 22),Z4512,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5276,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2874,(R (R Z6790 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨Z506,(R Z4026 u8 8),Z506,Z506⟩,⟨(R u91 Z1388 91),Z4648,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2270 108),Z5782,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3074 u52 52),Z6954,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R Z747 u16 16),Z4174,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1542,(R Z4793 u8 8),Z1542,Z1542⟩,⟨(R u121 Z2525 121),Z6113,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3277,Z7125,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,(R (R Z7429 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4404,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u108 Z1853 108),Z5116,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2753,(R Z6464 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z300,Z3835,Z7738,Z300⟩,⟨Z1244,Z4544,Z1244,Z1244⟩,⟨(R (R Z2139 u44 44) u46 46),Z5392,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u57 Z2929 57),Z6839,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z560,Z4060,Z560,Z560⟩,⟨(R u27 Z1404 27),Z4680,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2316 101),Z5869,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3144 121),Z6998,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4210,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1571 27),(R Z4840 u8 8),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2573,Z6237,Z2573,Z2573⟩,⟨Z3333,Z7185,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z88,Z3661,(R (R (R Z7452 u16 16) u80 80) u128 128),Z88⟩,⟨(R u22 Z1111 22),Z4436,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u101 Z1896 101),Z5139,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2806,(R Z6598 u128 128),Z2806,Z2806⟩⟩,⟨⟨Z385,Z3875,Z385,Z385⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4582,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2170,Z5604,Z2170,Z2170⟩,⟨Z2946,Z6889,Z2946,Z2946⟩⟩,⟨⟨(R Z639 u5 5),Z4100,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1494 u85 85),Z4712,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2382,Z5994,Z2382,Z2382⟩,⟨(R u110 Z3201 110),Z7041,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨(R Z931 u86 86),Z4248,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1643,(R Z4890 u8 8),Z1643,Z1643⟩,⟨(R Z2616 u52 52),(R (R Z6307 u16 16) u80 80),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3385,(R Z7230 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z161,Z3715,Z7502,Z161⟩,⟨Z1167,Z4470,Z1167,Z1167⟩,⟨(R u37 Z1960 37),Z5172,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2850,(R (R Z6733 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z460,(R Z3994 u8 8),Z460,Z460⟩,⟨Z1356,Z4614,Z1356,Z1356⟩,⟨(R u108 Z2254 108),Z5713,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2978 121),(R Z6931 u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4140,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u22 Z1511 22),(R Z4762 u8 8),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2418,Z6062,Z2418,Z2418⟩,⟨(R Z3259 u128 128),(R (R Z7079 u16 16) u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u91 Z979 91),Z4284,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1734 u38 38),Z5020,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2680 116),(R (R Z6338 u16 16) u80 80),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3449,(R (R Z7297 u16 16) u80 80),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3568,(R (R Z7400 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u116 Z1028 116),Z4380,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1815,Z5087,Z1815,Z1815⟩,⟨Z2700,Z6393,Z2700,Z2700⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3789,(R Z7644 u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1208,Z4520,Z1208,Z1208⟩,⟨Z2064,Z5337,Z2064,Z2064⟩,⟨(R Z2884 u52 52),Z6795,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z510,(R Z4034 u8 8),Z510,Z510⟩,⟨(R u91 Z1392 91),Z4656,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2274 108),Z5811,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z6973,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z766,Z4182,Z766,Z766⟩,⟨Z1549,(R Z4814 u8 8),Z1549,Z1549⟩,⟨Z2547,Z6126,Z2547,Z2547⟩,⟨Z3281,Z7134,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R (R Z7434 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u22 (R u21 Z1099 21) 22),Z4412,(R u22 (R u21 Z1099 21) 22),(R u22 (R u21 Z1099 21) 22)⟩,⟨(R u116 Z1860 116),Z5121,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u22 Z2771 22),Z6534,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3854,Z7766,(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1248 u86 86),Z4552,(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z5538,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u121 Z2933 121),(R Z6848 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4072,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1424 91),Z4688,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u110 Z2358 110),(R (R Z5894 u16 16) u80 80),(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨Z3158,Z7006,Z3158,Z3158⟩⟩,⟨⟨Z883,Z4220,Z883,Z883⟩,⟨(R u91 Z1586 91),(R Z4847 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2580 116),Z6256,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3341,(R (R Z7191 u16 16) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3668,(R (R Z7459 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u22 Z1115 22),Z4446,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u101 Z1901 101),Z5150,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2819,(R Z6624 u104 104),Z2819,Z2819⟩⟩,⟨⟨(R Z402 u104 104),Z3881,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1324,Z4590,Z1324,Z1324⟩,⟨(R Z2193 u44 44),Z5619,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2950 57),Z6896,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z647,Z4110,Z647,Z647⟩,⟨(R Z1499 u85 85),Z4720,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2388,Z6018,Z2388,Z2388⟩,⟨(R Z3206 u128 128),Z7050,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z935 u86 86),Z4260,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z4898 u8 8),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u116 Z2623 116),(R (R Z6311 u16 16) u80 80),(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3417,Z7248,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3721,Z7509,(R Z166 u8 8)⟩,⟨Z1181,Z4480,Z1181,Z1181⟩,⟨(R u37 Z1971 37),Z5180,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2855,(R (R Z6749 u16 16) u80 80),Z2855,Z2855⟩⟩,⟨⟨Z472,(R Z4002 u8 8),Z472,Z472⟩,⟨(R u27 Z1364 27),Z4622,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2258 108),Z5740,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2982 121),(R (R Z6936 u16 16) u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u110 Z704 110),Z4148,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1516,(R Z4776 u8 8),Z1516,Z1516⟩,⟨Z2431,Z6067,Z2431,Z2431⟩,⟨Z3265,Z7084,Z3265,Z3265⟩⟩,⟨⟨Z989,Z4292,Z989,Z989⟩,⟨Z1752,Z5063,Z1752,Z1752⟩,⟨(R u116 Z2684 116),(R (R Z6342 u16 16) u80 80),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3467,(R (R Z7304 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3514,Z7317,(R u1 Z9 1)⟩,⟨Z1006,Z4302,Z1006,Z1006⟩,⟨Z1762,Z5071,Z1762,Z1762⟩,⟨(R u116 Z2689 116),Z6353,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z178,Z3756,Z7522,Z178⟩,⟨Z1194,Z4498,Z1194,Z1194⟩,⟨(R u101 Z1996 101),Z5188,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2861,(R (R Z6779 u16 16) u80 80),Z2861,Z2861⟩⟩,⟨⟨Z484,(R Z4012 u8 8),Z484,Z484⟩,⟨(R u91 Z1380 91),Z4634,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2263 108),Z5751,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6944 u16 16) u80 80),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u110 Z715 110),Z4160,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1527,(R Z4783 u8 8),Z1527,Z1527⟩,⟨Z2443,Z6090,Z2443,Z2443⟩,⟨Z3270,Z7093,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R (R Z7408 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u116 Z1034 116),Z4390,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1825,Z5107,Z1825,Z1825⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6454,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3823,(R Z7664 u104 104),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1226 u8 8),Z4530,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u121 Z2100 121),Z5360,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z2909 u104 104) u128 128),Z6804,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4044 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1397 27),Z4666,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2294 37),Z5832,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z3118 57),Z6983,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z773 u80 80),Z4192,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1554 27),(R Z4824 u8 8),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2563 u52 52),Z6194,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3288,Z7164,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R (R Z7442 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u22 (R u21 Z1104 21) 22),Z4422,(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,⟨(R u101 Z1889 101),Z5129,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2791,Z6558,Z2791,Z2791⟩⟩,⟨⟨Z347,Z3862,(R Z7795 u128 128),Z347⟩,⟨(R Z1253 u86 86),Z4564,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z5583,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u121 Z2939 121),(R Z6860 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4082,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1429 91),Z4698,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u110 Z2374 110),Z5974,(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨(R Z3181 u46 46),Z7028,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z898,Z4232,Z898,Z898⟩,⟨(R u91 Z1597 91),(R Z4864 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2585,(R (R Z6296 u16 16) u80 80),Z2585,Z2585⟩,⟨Z3372,(R (R Z7199 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3692,(R (R (R (R Z7467 u16 16) u80 80) u104 104) u128 128),(R u65 Z125 65)⟩,⟨Z1154,Z4456,Z1154,Z1154⟩,⟨(R u101 Z1937 101),Z5161,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2831,Z6717,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z411 1),(R Z3976 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1344,Z4600,Z1344,Z1344⟩,⟨(R u108 Z2201 108),Z5670,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2955 57),Z6903,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z669,Z4120,Z669,Z669⟩,⟨Z1504,Z4730,Z1504,Z1504⟩,⟨Z2401,(R (R Z6042 u16 16) u80 80),Z2401,Z2401⟩,⟨Z3221,(R (R Z7068 u16 16) u80 80),Z3221,Z3221⟩⟩,⟨⟨(R u27 Z954 27),Z4270,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z4910,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2646,(R (R Z6316 u16 16) u80 80),Z2646,Z2646⟩,⟨Z3436,Z7263,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,Z7353,(R u65 Z20 65)⟩,⟨(R Z1013 u52 52),Z4310,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1782,Z5076,Z1782,Z1782⟩,⟨(R u116 Z2693 116),Z6364,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z186,Z3775,Z7536,Z186⟩,⟨(R Z1198 u85 85),Z4506,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2000 101),Z5194,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2868,(R (R Z6784 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z499,(R Z4020 u8 8),Z499,Z499⟩,⟨(R u91 Z1384 91),Z4642,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2267 108),Z5770,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6949,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z724,Z4168,Z724,Z724⟩,⟨Z1533,(R Z4788 u8 8),Z1533,Z1533⟩,⟨(R u57 Z2490 57),(R Z6100 u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3274,Z7115,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R (R Z7424 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u22 (R u21 Z1044 21) 22),Z4398,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R u108 Z1846 108),Z5113,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u101 Z2738 101),Z6460,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z296 u86 86),Z3829,Z7694,(R Z296 u86 86)⟩,⟨Z1235,Z4538,Z1235,Z1235⟩,⟨Z2126,Z5370,Z2126,Z2126⟩,⟨(R u57 Z2923 57),(R Z6821 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4052,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1401 27),Z4674,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z5849,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨(R u121 Z3138 121),Z6992,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z830,Z4204,Z830,Z830⟩,⟨(R u27 Z1565 27),(R Z4828 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2568 116),(R (R Z6234 u16 16) u80 80),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3326,(R (R Z7173 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,(R (R Z7448 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u22 Z1108 22),Z4430,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u101 Z1893 101),Z5135,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2803 u86 86),Z6590,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z352,Z3868,Z352,Z352⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4576,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u110 Z2160 110),Z5595,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u121 Z2943 121),Z6881,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z618,Z4094,Z618,Z618⟩,⟨Z1470,Z4706,Z1470,Z1470⟩,⟨(R u110 Z2379 110),Z5986,(R u110 Z2379 110),(R u110 Z2379 110)⟩,⟨(R u110 Z3192 110),(R Z7036 u128 128),(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨Z924,Z4242,Z924,Z924⟩,⟨Z1621,(R Z4881 u8 8),Z1621,Z1621⟩,⟨Z2594,(R (R Z6304 u16 16) u80 80),Z2594,Z2594⟩,⟨Z3380,Z7204,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R (R Z7486 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u21 Z1160 21),Z4464,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1941 101),Z5168,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2839,(R Z6723 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z450 65),(R Z3984 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1353,Z4608,Z1353,Z1353⟩,⟨(R u108 Z2250 108),Z5703,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2975 121),Z6922,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z677,Z4134,Z677,Z677⟩,⟨(R u22 Z1508 22),(R Z4756 u8 8),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2407,Z6054,Z2407,Z2407⟩,⟨Z3251,(R (R Z7073 u16 16) u80 80),Z3251,Z3251⟩⟩,⟨⟨(R u91 Z971 91),Z4278,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4980,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2677 116),(R (R Z6330 u16 16) u80 80),(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3443,(R (R Z7293 u16 16) u80 80),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3550,Z7368,(R u65 Z24 65)⟩,⟨(R u116 Z1019 116),Z4374,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1812,Z5084,Z1812,Z1812⟩,⟨(R u116 Z2697 116),(R Z6370 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z191,Z3783,Z7633,Z191⟩,⟨(R u22 Z1203 22),Z4514,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R (R Z2034 u8 8) u38 38),Z5307,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2875,(R (R Z6791 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z507,(R Z4028 u8 8),Z507,Z507⟩,⟨(R u91 Z1389 91),Z4650,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2271 108),Z5785,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z6956,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z749 u16 16),Z4176,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1545,(R Z4796 u8 8),Z1545,Z1545⟩,⟨(R u121 Z2529 121),Z6114,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3278,Z7126,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R (R Z7431 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u22 (R u21 Z1096 21) 22),Z4406,(R u22 (R u21 Z1096 21) 22),(R u22 (R u21 Z1096 21) 22)⟩,⟨(R u116 Z1854 116),Z5117,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2764,Z6495,Z2764,Z2764⟩⟩,⟨⟨Z317,Z3839,Z7739,Z317⟩,⟨Z1245,Z4546,Z1245,Z1245⟩,⟨(R (R Z2140 u44 44) u46 46),Z5399,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u121 Z2930 121),Z6843,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z565,Z4066,Z565,Z565⟩,⟨(R u91 Z1421 91),Z4682,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2317 101),Z5870,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3149 121),Z6999,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4212,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1580 91),(R Z4842 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2574,Z6238,Z2574,Z2574⟩,⟨Z3335,Z7186,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3663,(R (R (R Z7453 u16 16) u80 80) u104 104),(R u1 Z89 1)⟩,⟨(R u22 Z1112 22),Z4438,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u101 Z1897 101),Z5142,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2811,(R Z6600 u128 128),Z2811,Z2811⟩⟩,⟨⟨Z391,Z3876,Z391,Z391⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4584,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2181,Z5605,Z2181,Z2181⟩,⟨(R u57 Z2947 57),Z6890,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4102,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1495 u85 85),Z4714,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2383,Z5996,Z2383,Z2383⟩,⟨Z3202,Z7042,Z3202,Z3202⟩⟩,⟨⟨(R Z932 u86 86),Z4250,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R Z1653 u80 80),(R Z4891 u8 8),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2618 u52 52),(R (R Z6308 u16 16) u80 80),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3388,Z7238,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3716,Z7503,(R Z162 u8 8)⟩,⟨Z1168,Z4472,Z1168,Z1168⟩,⟨(R u37 Z1961 37),Z5175,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2852,Z6738,Z2852,Z2852⟩⟩,⟨⟨Z463,(R Z3996 u8 8),Z463,Z463⟩,⟨Z1357,Z4616,Z1357,Z1357⟩,⟨(R u108 Z2255 108),Z5718,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2979 121),(R (R Z6932 u16 16) u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4142,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1512,(R Z4765 u8 8),Z1512,Z1512⟩,⟨Z2427,Z6064,Z2427,Z2427⟩,⟨(R Z3260 u128 128),(R (R Z7080 u16 16) u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u91 Z980 91),Z4286,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1735 u38 38),Z5053,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2681 116),(R (R Z6339 u16 16) u80 80),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3456,(R (R Z7298 u16 16) u80 80),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3569,(R (R Z7401 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z1029,Z4382,Z1029,Z1029⟩,⟨Z1817,Z5102,Z1817,Z1817⟩,⟨(R u37 Z2703 37),Z6396,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3791,Z7647,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1210,Z4522,Z1210,Z1210⟩,⟨(R u57 Z2067 57),Z5339,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u116 Z2886 116),Z6796,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z511,(R Z4036 u8 8),Z511,Z511⟩,⟨(R u91 Z1393 91),Z4658,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2275 108),Z5812,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3105,(R Z6974 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z768,Z4184,Z768,Z768⟩,⟨(R Z1550 u86 86),(R Z4815 u8 8),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2558,(R (R Z6173 u16 16) u80 80),Z2558,Z2558⟩,⟨Z3282,Z7135,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R (R Z7435 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u22 (R u21 Z1100 21) 22),Z4414,(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5123,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R Z2774 u38 38),Z6536,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z326 u5 5),Z3858,(R Z7768 u128 128),(R Z326 u5 5)⟩,⟨(R Z1249 u86 86),Z4554,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u108 Z2145 108),Z5544,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2934 121),Z6851,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4074,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1425 91),Z4690,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u110 Z2367 110),Z5954,(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨Z3160,Z7007,Z3160,Z3160⟩⟩,⟨⟨(R u22 Z884 22),Z4222,(R u22 Z884 22),(R u22 Z884 22)⟩,⟨(R u91 Z1590 91),(R Z4848 u8 8),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2581 116),Z6276,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3351,(R (R Z7192 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3670,(R (R (R Z7460 u16 16) u80 80) u128 128),(R u65 Z115 65)⟩,⟨(R u22 Z1121 22),Z4448,(R u22 Z1121 22),(R u22 Z1121 22)⟩,⟨(R u101 Z1902 101),Z5153,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2824,(R (R Z6626 u104 104) u128 128),Z2824,Z2824⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3882,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1328,Z4592,Z1328,Z1328⟩,⟨(R Z2194 u44 44),Z5637,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2951 57),Z6898,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z657,Z4112,Z657,Z657⟩,⟨Z1500,Z4722,Z1500,Z1500⟩,⟨Z2389,(R Z6025 u128 128),Z2389,Z2389⟩,⟨Z3211,Z7051,Z3211,Z3211⟩⟩,⟨⟨Z936,Z4262,Z936,Z936⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z4900 u8 8),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2624 116),(R (R Z6312 u16 16) u80 80),(R u116 Z2624 116),(R u116 Z2624 116)⟩,⟨Z3418,(R Z7249 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3722,Z7512,(R Z167 u8 8)⟩,⟨Z1182,Z4486,Z1182,Z1182⟩,⟨(R u37 Z1972 37),Z5181,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2856,Z6755,Z2856,Z2856⟩⟩,⟨⟨Z475,(R Z4004 u8 8),Z475,Z475⟩,⟨(R u27 Z1368 27),Z4624,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2259 108),Z5747,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2998,(R (R Z6937 u16 16) u80 80),Z2998,Z2998⟩⟩,⟨⟨Z705,Z4150,Z705,Z705⟩,⟨(R u22 Z1517 22),(R Z4777 u8 8),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2432,Z6068,Z2432,Z2432⟩,⟨Z3266,Z7085,Z3266,Z3266⟩⟩,⟨⟨Z992,Z4294,Z992,Z992⟩,⟨Z1758,Z5065,Z1758,Z1758⟩,⟨(R u116 Z2685 116),(R (R Z6344 u16 16) u80 80),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3508,(R (R Z7305 u16 16) u80 80),Z3508,Z3508⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3515,Z7341,(R u1 Z11 1)⟩,⟨Z1010,Z4304,Z1010,Z1010⟩,⟨Z1763,Z5072,Z1763,Z1763⟩,⟨(R u116 Z2690 116),Z6358,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨Z181,Z3757,(R Z7523 u104 104),Z181⟩,⟨(R Z1195 u85 85),Z4500,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1997 101),Z5189,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2862,(R (R Z6781 u16 16) u80 80),Z2862,Z2862⟩⟩,⟨⟨Z488,(R Z4014 u8 8),Z488,Z488⟩,⟨(R u91 Z1381 91),Z4636,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2264 108),Z5752,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u110 Z716 110),Z4162,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1529,(R Z4785 u8 8),Z1529,Z1529⟩,⟨(R (R (R Z2458 u16 16) u44 44) u46 46),Z6092,(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R (R Z2458 u16 16) u44 44) u46 46)⟩,⟨Z3271,Z7108,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3577,(R (R Z7409 u16 16) u80 80),(R u65 Z33 65)⟩,⟨(R u116 Z1035 116),Z4392,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1831,Z5108,Z1831,Z1831⟩,⟨(R u101 Z2729 101),Z6456,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z284,Z3824,Z7680,Z284⟩,⟨Z1232,Z4532,Z1232,Z1232⟩,⟨(R u121 Z2106 121),Z5361,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2915 57),(R Z6805 u128 128),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4046 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1398 27),Z4668,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2296 37),Z5833,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3132 121),Z6989,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4198,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1558 27),(R Z4825 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2564 u52 52),Z6196,(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3317,Z7165,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R (R (R Z7443 u16 16) u80 80) u128 128),(R u65 Z66 65)⟩,⟨(R u22 (R u21 Z1105 21) 22),Z4424,(R u22 (R u21 Z1105 21) 22),(R u22 (R u21 Z1105 21) 22)⟩,⟨(R u101 Z1890 101),Z5131,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2800,Z6562,Z2800,Z2800⟩⟩,⟨⟨Z348,Z3863,(R Z7809 u104 104),Z348⟩,⟨Z1254,Z4568,Z1254,Z1254⟩,⟨(R u110 (R u108 Z2156 108) 110),Z5584,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u121 Z2940 121),(R Z6861 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4084,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1430 91),Z4700,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u110 Z2376 110),Z5981,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R Z3182 u46 46),(R Z7030 u128 128),(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨(R u22 Z901 22),Z4234,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R u91 Z1598 91),(R Z4866 u8 8),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2586,(R (R Z6301 u16 16) u80 80),Z2586,Z2586⟩,⟨Z3373,(R (R Z7200 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3694,(R (R Z7480 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1156,Z4458,Z1156,Z1156⟩,⟨(R u101 Z1938 101),Z5162,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2833,Z6719,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z437 65),(R Z3978 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1350,Z4602,Z1350,Z1350⟩,⟨(R u108 Z2203 108),Z5671,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2956 57),Z6907,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z670,Z4122,Z670,Z670⟩,⟨(R u22 Z1505 22),Z4732,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2403,(R (R Z6043 u16 16) u80 80),Z2403,Z2403⟩,⟨Z3233,(R (R Z7070 u16 16) u80 80),Z3233,Z3233⟩⟩,⟨⟨(R u91 Z964 91),Z4272,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4911,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2674 116),(R (R (R Z6317 u16 16) u80 80) u104 104),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3437,(R Z7269 u104 104),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,Z7357,(R u65 Z21 65)⟩,⟨(R Z1014 u52 52),Z4312,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1787,Z5077,Z1787,Z1787⟩,⟨(R u116 Z2694 116),Z6366,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z188,Z3776,(R Z7538 u128 128),Z188⟩,⟨(R Z1200 u85 85),Z4508,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2028,Z5236,Z2028,Z2028⟩,⟨Z2869,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2869,Z2869⟩⟩,⟨⟨Z501,(R Z4022 u8 8),Z501,Z501⟩,⟨(R u91 Z1385 91),Z4644,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2268 108),Z5773,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3052,Z6950,Z3052,Z3052⟩⟩,⟨⟨Z739,Z4170,Z739,Z739⟩,⟨Z1538,(R Z4789 u8 8),Z1538,Z1538⟩,⟨(R u121 Z2516 121),(R (R Z6110 u16 16) u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3275,Z7116,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3593,(R (R Z7425 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u22 (R u21 Z1049 21) 22),Z4400,(R u22 (R u21 Z1049 21) 22),(R u22 (R u21 Z1049 21) 22)⟩,⟨(R u116 Z1847 116),Z5114,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u101 Z2740 101),(R Z6461 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z297 u86 86),Z3830,Z7703,(R Z297 u86 86)⟩,⟨Z1236,Z4540,Z1236,Z1236⟩,⟨Z2137,Z5372,Z2137,Z2137⟩,⟨(R u57 Z2926 57),Z6829,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4054,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1402 27),Z4676,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z5857,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨(R u121 Z3142 121),(R Z6993 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4206,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1566 27),(R Z4838 u8 8),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2570 116),(R (R Z6235 u16 16) u80 80),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3327,Z7178,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R (R Z7450 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u22 Z1109 22),Z4432,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u101 Z1894 101),Z5136,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2804 u86 86),Z6592,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z380,Z3873,Z380,Z380⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4578,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u110 Z2161 110),Z5599,(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R u121 Z2944 121),(R (R Z6886 u16 16) u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z621,Z4096,Z621,Z621⟩,⟨Z1476,Z4708,Z1476,Z1476⟩,⟨(R u110 Z2380 110),Z5990,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3193,(R (R Z7038 u16 16) u80 80),Z3193,Z3193⟩⟩,⟨⟨Z929,Z4244,Z929,Z929⟩,⟨(R Z1627 u16 16),(R Z4882 u8 8),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2606,(R (R Z6305 u16 16) u80 80),Z2606,Z2606⟩,⟨Z3382,(R Z7207 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z139,Z3712,(R (R (R Z7487 u16 16) u80 80) u128 128),Z139⟩,⟨(R u21 Z1162 21),Z4466,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1958,Z5170,Z1958,Z1958⟩,⟨Z2841,Z6728,Z2841,Z2841⟩⟩,⟨⟨Z455,(R Z3986 u8 8),Z455,Z455⟩,⟨Z1354,Z4610,Z1354,Z1354⟩,⟨(R u108 Z2252 108),Z5704,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2976 121),Z6927,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z679,Z4136,Z679,Z679⟩,⟨(R u22 Z1509 22),(R Z4759 u8 8),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2414,Z6056,Z2414,Z2414⟩,⟨Z3257,(R (R (R Z7074 u16 16) u80 80) u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u91 Z973 91),Z4280,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1712,Z4988,Z1712,Z1712⟩,⟨(R u116 Z2678 116),(R (R Z6332 u16 16) u80 80),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3445,(R (R Z7295 u16 16) u80 80),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R Z7374 u104 104),(R u65 Z25 65)⟩,⟨(R u116 Z1022 116),Z4376,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1813,Z5085,Z1813,Z1813⟩,⟨(R u116 Z2698 116),(R Z6372 u104 104),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z192,Z3784,Z7634,Z192⟩,⟨(R u22 Z1205 22),Z4516,(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5308,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2879,(R (R (R Z6792 u16 16) u80 80) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z508,(R Z4030 u8 8),Z508,Z508⟩,⟨(R u91 Z1390 91),Z4652,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2272 108),Z5788,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z6958 u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z761,Z4178,Z761,Z761⟩,⟨(R Z1547 u86 86),(R Z4797 u8 8),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2537,Z6116,Z2537,Z2537⟩,⟨Z3279,Z7128,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R (R Z7432 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u22 (R u21 Z1097 21) 22),Z4408,(R u22 (R u21 Z1097 21) 22),(R u22 (R u21 Z1097 21) 22)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5118,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u22 Z2766 22),Z6497,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3840,(R Z7745 u104 104),(R (R Z322 u5 5) u8 8)⟩,⟨Z1246,Z4548,Z1246,Z1246⟩,⟨(R Z2141 u44 44),Z5415,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2931 121),Z6845,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z567,Z4068,Z567,Z567⟩,⟨(R u91 Z1422 91),Z4684,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2320 101),Z5871,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3150 121),(R Z7000 u128 128),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4214,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1584 91),(R Z4845 u8 8),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2578 116),Z6249,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3337,(R (R Z7188 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,(R (R Z7456 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u22 Z1113 22),Z4442,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u101 Z1898 101),Z5145,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2813,(R Z6618 u104 104),Z2813,Z2813⟩⟩,⟨⟨(R Z400 u80 80),Z3879,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4586,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2188,Z5607,Z2188,Z2188⟩,⟨(R u57 Z2948 57),Z6891,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4106,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1496,Z4716,Z1496,Z1496⟩,⟨Z2385,(R Z5998 u104 104),Z2385,Z2385⟩,⟨(R u110 Z3203 110),Z7043,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z933,Z4252,Z933,Z933⟩,⟨(R Z1654 u128 128),(R Z4893 u8 8),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2619 u52 52),(R (R Z6309 u16 16) u80 80),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3390,Z7239,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3718,(R Z7504 u104 104),(R Z163 u8 8)⟩,⟨Z1173,Z4476,Z1173,Z1173⟩,⟨(R u37 Z1962 37),Z5177,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2853,Z6739,Z2853,Z2853⟩⟩,⟨⟨Z466,(R Z3998 u8 8),Z466,Z466⟩,⟨Z1358,Z4618,Z1358,Z1358⟩,⟨(R u108 Z2256 108),Z5722,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2980 121),(R (R Z6934 u16 16) u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z697 u16 16) u46 46),Z4144,(R (R Z697 u16 16) u46 46),(R (R Z697 u16 16) u46 46)⟩,⟨Z1513,(R Z4766 u8 8),Z1513,Z1513⟩,⟨Z2429,Z6065,Z2429,Z2429⟩,⟨(R Z3262 u128 128),(R (R (R Z7081 u16 16) u80 80) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u91 Z982 91),Z4288,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1736,Z5057,Z1736,Z1736⟩,⟨(R u116 Z2682 116),(R (R Z6340 u16 16) u80 80),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3460,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3570,(R (R Z7402 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u116 Z1030 116),Z4384,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1818,Z5103,Z1818,Z1818⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6398 u128 128),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3792,Z7650,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u22 Z1212 22),Z4524,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u57 Z2070 57),Z5343,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2889,Z6797,Z2889,Z2889⟩⟩,⟨⟨Z512,(R Z4038 u8 8),Z512,Z512⟩,⟨Z1394,Z4660,Z1394,Z1394⟩,⟨Z2276,Z5816,Z2276,Z2276⟩,⟨(R u57 Z3106 57),Z6977,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z770,Z4186,Z770,Z770⟩,⟨(R Z1551 u86 86),(R Z4820 u8 8),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2560,(R (R Z6174 u16 16) u80 80),Z2560,Z2560⟩,⟨Z3283,(R Z7137 u104 104),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u65 Z62 65)⟩,⟨(R u22 (R u21 Z1101 21) 22),Z4416,(R u22 (R u21 Z1101 21) 22),(R u22 (R u21 Z1101 21) 22)⟩,⟨(R u37 Z1879 37),Z5124,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2780,(R Z6538 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z331,Z3859,(R Z7773 u104 104),Z331⟩,⟨(R Z1250 u86 86),Z4556,(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u110 Z2148 110),Z5550,(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u121 Z2935 121),Z6853,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4076,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1426 91),Z4692,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u110 Z2368 110),(R (R Z5970 u16 16) u80 80),(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨Z3169,(R Z7008 u128 128),Z3169,Z3169⟩⟩,⟨⟨Z887,Z4224,Z887,Z887⟩,⟨(R u91 Z1591 91),(R Z4855 u8 8),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2582 116),(R (R Z6293 u16 16) u80 80),(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3352,(R (R Z7193 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3689,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u65 Z116 65)⟩,⟨Z1148,Z4450,Z1148,Z1148⟩,⟨(R u101 Z1903 101),Z5155,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2827,(R (R Z6628 u104 104) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3884,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1329,Z4594,Z1329,Z1329⟩,⟨(R Z2195 u44 44),Z5649,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2952 57),Z6899,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z665,Z4114,Z665,Z665⟩,⟨Z1501,Z4724,Z1501,Z1501⟩,⟨Z2392,Z6029,Z2392,Z2392⟩,⟨Z3213,(R (R Z7053 u16 16) u80 80),Z3213,Z3213⟩⟩,⟨⟨(R u27 Z938 27),Z4264,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z4901 u8 8),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u116 Z2626 116),(R (R Z6313 u16 16) u80 80),(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3432,Z7252,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z172,Z3724,Z7513,Z172⟩,⟨Z1183,Z4488,Z1183,Z1183⟩,⟨(R u37 Z1973 37),Z5183,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2857,(R (R Z6764 u16 16) u80 80),Z2857,Z2857⟩⟩,⟨⟨Z478,(R Z4006 u8 8),Z478,Z478⟩,⟨(R u27 Z1377 27),Z4626,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2260 108),Z5748,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u110 Z706 110),Z4154,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u22 Z1518 22),(R Z4780 u8 8),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2433,(R Z6070 u104 104),Z2433,Z2433⟩,⟨Z3267,Z7086,Z3267,Z3267⟩⟩,⟨⟨Z995,Z4296,Z995,Z995⟩,⟨Z1759,Z5066,Z1759,Z1759⟩,⟨(R u116 Z2686 116),(R (R (R Z6345 u16 16) u80 80) u128 128),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3509,(R (R (R Z7306 u16 16) u80 80) u128 128),Z3509,Z3509⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3521,Z7343,(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1011 u52 52),Z4306,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1765,Z5074,Z1765,Z1765⟩,⟨(R u116 Z2691 116),Z6359,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z184,Z3760,Z7528,Z184⟩,⟨(R Z1196 u85 85),Z4502,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1998 101),Z5190,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2863,(R (R Z6782 u16 16) u80 80),Z2863,Z2863⟩⟩,⟨⟨Z497,(R Z4016 u8 8),Z497,Z497⟩,⟨(R u91 Z1382 91),Z4638,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2265 108),Z5760,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6947,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u110 Z717 110),Z4164,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1530,(R Z4786 u8 8),Z1530,Z1530⟩,⟨(R u110 (R u108 Z2462 108) 110),Z6096,(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,⟨Z3272,Z7109,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,(R (R (R Z7410 u16 16) u80 80) u128 128),(R u65 Z34 65)⟩,⟨Z1036,Z4394,Z1036,Z1036⟩,⟨(R (R Z1843 u44 44) u52 52),Z5110,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u101 Z2732 101),Z6457,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z294 u86 86),Z3825,Z7685,(R Z294 u86 86)⟩,⟨Z1233,Z4534,Z1233,Z1233⟩,⟨Z2112,Z5362,Z2112,Z2112⟩,⟨(R u57 Z2916 57),Z6819,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4048 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1399 27),Z4670,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u110 (R u101 Z2304 101) 110),Z5843,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨(R u121 Z3136 121),Z6990,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4200,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1559 27),(R Z4826 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2565 u52 52),(R Z6202 u104 104),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3319,Z7170,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R (R Z7444 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u22 Z1106 22),Z4426,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u101 Z1891 101),Z5132,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2801 u86 86),Z6564,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z349,Z3864,(R Z7815 u104 104),Z349⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4572,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2157 108),Z5587,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2941 121),(R (R Z6862 u104 104) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4088,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1447,Z4702,Z1447,Z1447⟩,⟨(R u110 Z2377 110),Z5982,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R Z3183 u46 46),Z7034,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z911,Z4238,Z911,Z911⟩,⟨Z1603,(R Z4867 u8 8),Z1603,Z1603⟩,⟨Z2587,(R (R Z6302 u16 16) u80 80),Z2587,Z2587⟩,⟨Z3375,(R (R (R Z7201 u16 16) u80 80) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3696,(R (R Z7481 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1157,Z4460,Z1157,Z1157⟩,⟨(R u110 (R u101 Z1939 101) 110),Z5163,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨Z2837,Z6721,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z441 65),(R Z3980 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1351,Z4604,Z1351,Z1351⟩,⟨(R u108 Z2205 108),Z5689,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2973 121),(R (R Z6917 u16 16) u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z671,Z4126,Z671,Z671⟩,⟨Z1506,(R Z4752 u8 8),Z1506,Z1506⟩,⟨Z2404,(R (R Z6044 u16 16) u80 80),Z2404,Z2404⟩,⟨Z3236,(R (R Z7071 u16 16) u80 80),Z3236,Z3236⟩⟩,⟨⟨(R u91 Z967 91),Z4274,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4912,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2675 116),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3439,Z7284,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3539,Z7359,(R u65 Z22 65)⟩,⟨(R Z1015 u52 52),Z4370,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1788,Z5078,Z1788,Z1788⟩,⟨(R u116 Z2695 116),Z6368,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z189,Z3780,(R Z7543 u104 104),Z189⟩,⟨Z1201,Z4510,Z1201,Z1201⟩,⟨(R Z2032 u38 38),Z5273,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2873,(R (R Z6788 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z504,(R Z4024 u8 8),Z504,Z504⟩,⟨(R u91 Z1387 91),Z4646,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2269 108),Z5778,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z6951 u104 104),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z742,Z4172,Z742,Z742⟩,⟨Z1539,(R Z4790 u8 8),Z1539,Z1539⟩,⟨(R u121 Z2523 121),(R (R Z6112 u16 16) u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3276,Z7119,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3594,(R (R (R Z7426 u16 16) u80 80) u104 104),(R u1 Z38 1)⟩,⟨(R u22 (R u21 Z1051 21) 22),Z4402,(R u22 (R u21 Z1051 21) 22),(R u22 (R u21 Z1051 21) 22)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5115,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R Z2748 u85 85),(R Z6462 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z298 u86 86),Z3833,Z7736,(R Z298 u86 86)⟩,⟨Z1237,Z4542,Z1237,Z1237⟩,⟨(R (R Z2138 u44 44) u46 46),Z5381,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u57 Z2927 57),Z6836,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4058,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1403 27),Z4678,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2313 101),Z5859,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3143 121),Z6996,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4208,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1570 27),(R Z4839 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2571 116),(R (R Z6236 u16 16) u80 80),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3331,(R Z7180 u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3658,(R (R Z7451 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u22 Z1110 22),Z4434,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u101 Z1895 101),Z5137,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2805 u86 86),Z6596,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z382,Z3874,Z382,Z382⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4580,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u110 Z2162 110),Z5601,(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R u121 Z2945 121),Z6887,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z628,Z4098,Z628,Z628⟩,⟨Z1483,Z4710,Z1483,Z1483⟩,⟨(R u110 Z2381 110),Z5993,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u110 Z3194 110),Z7039,(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨(R Z930 u86 86),Z4246,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1634,(R Z4888 u8 8),Z1634,Z1634⟩,⟨Z2613,(R (R Z6306 u16 16) u80 80),Z2613,Z2613⟩,⟨Z3384,Z7210,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z141,Z3713,(R (R (R Z7488 u16 16) u80 80) u128 128),Z141⟩,⟨(R u21 Z1164 21),Z4468,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1959 37),Z5171,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2847,(R Z6730 u128 128),Z2847,Z2847⟩⟩,⟨⟨Z459,(R Z3988 u8 8),Z459,Z459⟩,⟨Z1355,Z4612,Z1355,Z1355⟩,⟨(R u108 Z2253 108),Z5705,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2977 121),Z6930,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z688,Z4138,Z688,Z688⟩,⟨Z1510,(R Z4761 u8 8),Z1510,Z1510⟩,⟨Z2417,Z6058,Z2417,Z2417⟩,⟨(R Z3258 u128 128),(R (R Z7077 u16 16) u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u91 Z977 91),Z4282,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1726,Z5003,Z1726,Z1726⟩,⟨(R u116 Z2679 116),(R (R Z6337 u16 16) u80 80),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3446,(R (R Z7296 u16 16) u80 80),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,(R (R Z7399 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z1027,Z4378,Z1027,Z1027⟩,⟨Z1814,Z5086,Z1814,Z1814⟩,⟨(R u116 Z2699 116),Z6390,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z193,Z3786,Z7643,Z193⟩,⟨Z1206,Z4518,Z1206,Z1206⟩,⟨(R (R Z2037 u8 8) u38 38),Z5328,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R Z2881 u52 52),Z6794,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z509,(R Z4032 u8 8),Z509,Z509⟩,⟨(R u91 Z1391 91),Z4654,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2273 108),Z5798,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z6972,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z764,Z4180,Z764,Z764⟩,⟨(R Z1548 u86 86),(R Z4813 u8 8),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2541,Z6125,Z2541,Z2541⟩,⟨Z3280,(R Z7129 u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R (R (R Z7433 u16 16) u80 80) u128 128),(R u1 Z42 1)⟩,⟨(R u22 (R u21 Z1098 21) 22),Z4410,(R u22 (R u21 Z1098 21) 22),(R u22 (R u21 Z1098 21) 22)⟩,⟨(R u108 Z1859 108),Z5120,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u22 Z2768 22),Z6522,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3841,(R Z7746 u104 104),(R (R Z323 u5 5) u8 8)⟩,⟨Z1247,Z4550,Z1247,Z1247⟩,⟨(R (R Z2143 u44 44) u46 46),Z5529,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u121 Z2932 121),Z6846,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z579,Z4070,Z579,Z579⟩,⟨(R u91 Z1423 91),Z4686,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2322 101),Z5872,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3155,(R Z7001 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R Z878 u85 85),Z4218,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1585 91),(R Z4846 u8 8),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2579 116),Z6254,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3339,(R (R Z7190 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3666,(R (R Z7458 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u22 Z1114 22),Z4444,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u101 Z1899 101),Z5148,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2815,(R Z6620 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3880,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1307,Z4588,Z1307,Z1307⟩,⟨(R Z2191 u44 44),Z5616,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z2949 57),Z6892,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z644 u5 5),Z4108,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1498 u85 85),Z4718,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2386,(R Z6000 u104 104),Z2386,Z2386⟩,⟨(R u110 Z3204 110),(R Z7045 u104 104),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R Z934 u86 86),Z4258,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z4896 u8 8),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u116 Z2621 116),(R (R Z6310 u16 16) u80 80),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3415,Z7243,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3719,Z7507,(R Z164 u8 8)⟩,⟨Z1180,Z4478,Z1180,Z1180⟩,⟨(R u37 Z1970 37),Z5179,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2854,(R Z6740 u104 104),Z2854,Z2854⟩⟩,⟨⟨Z471,(R Z4000 u8 8),Z471,Z471⟩,⟨(R u27 Z1362 27),Z4620,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2257 108),Z5732,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2981 121),(R (R Z6935 u16 16) u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z703,Z4146,Z703,Z703⟩,⟨(R u22 Z1514 22),(R Z4774 u8 8),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2430,Z6066,Z2430,Z2430⟩,⟨Z3263,Z7083,Z3263,Z3263⟩⟩,⟨⟨Z985,Z4290,Z985,Z985⟩,⟨(R Z1737 u38 38),Z5059,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2683 116),(R (R Z6341 u16 16) u80 80),(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3463,(R (R Z7302 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3572,(R (R (R Z7403 u16 16) u80 80) u104 104),(R u65 Z30 65)⟩,⟨(R u116 Z1031 116),Z4386,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1819,Z5105,Z1819,Z1819⟩,⟨(R u37 Z2712 37),(R Z6400 u128 128),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z247,Z3816,(R Z7652 u104 104),Z247⟩,⟨(R u22 Z1214 22),Z4526,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u57 Z2076 57),Z5354,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u116 Z2892 116),(R Z6798 u104 104),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4040 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1395 27),Z4662,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2290 37),Z5819,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3112 57),Z6979,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z771 u80 80),Z4188,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1552 u86 86),(R Z4822 u8 8),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2561,(R (R Z6176 u16 16) u80 80),Z2561,Z2561⟩,⟨Z3284,Z7142,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R (R Z7439 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u22 (R u21 Z1102 21) 22),Z4418,(R u22 (R u21 Z1102 21) 22),(R u22 (R u21 Z1102 21) 22)⟩,⟨(R u37 Z1885 37),Z5127,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2781,(R Z6540 u104 104),Z2781,Z2781⟩⟩,⟨⟨Z334,Z3860,(R Z7774 u104 104),Z334⟩,⟨(R Z1251 u86 86),Z4560,(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R u110 Z2150 110),Z5568,(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u121 Z2936 121),Z6854,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4078,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1427 91),Z4694,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u110 Z2369 110),(R (R Z5972 u16 16) u80 80),(R u110 Z2369 110),(R u110 Z2369 110)⟩,⟨Z3173,(R Z7013 u104 104),Z3173,Z3173⟩⟩,⟨⟨(R u22 Z894 22),Z4226,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u91 Z1592 91),(R Z4861 u8 8),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2583 116),(R (R Z6294 u16 16) u80 80),(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3353,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3690,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u65 Z117 65)⟩,⟨(R u21 Z1151 21),Z4452,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1904 101),Z5156,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2829,(R Z6688 u128 128),Z2829,Z2829⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3891,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1330,Z4596,Z1330,Z1330⟩,⟨(R u108 Z2197 108),Z5659,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2953 57),(R Z6900 u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z666,Z4116,Z666,Z666⟩,⟨(R u22 Z1502 22),Z4726,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2395,Z6031,Z2395,Z2395⟩,⟨Z3219,Z7054,Z3219,Z3219⟩⟩,⟨⟨(R u27 Z941 27),Z4266,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1659,(R Z4902 u8 8),Z1659,Z1659⟩,⟨(R u116 Z2627 116),(R (R Z6314 u16 16) u80 80),(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3433,Z7255,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z175,Z3750,Z7519,Z175⟩,⟨Z1184,Z4492,Z1184,Z1184⟩,⟨(R u37 Z1974 37),Z5185,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2858,Z6769,Z2858,Z2858⟩⟩,⟨⟨Z480,(R Z4008 u8 8),Z480,Z480⟩,⟨(R u91 Z1378 91),Z4628,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2261 108),Z5749,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6941 u16 16) u80 80),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u110 Z707 110),Z4156,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1519,(R Z4781 u8 8),Z1519,Z1519⟩,⟨Z2434,(R Z6072 u104 104),Z2434,Z2434⟩,⟨Z3268,(R Z7087 u104 104),Z3268,Z3268⟩⟩,⟨⟨Z1001,Z4298,Z1001,Z1001⟩,⟨Z1760,Z5068,Z1760,Z1760⟩,⟨(R u116 Z2687 116),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3510,Z7309,Z3510,Z3510⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36793 ok36793)
